"""Common checkpoint and phase checks for regularly spaced frontier batches."""
from collections import Counter
from generate_direct import times
from generate_sparse import walk, snapshot
from generate_frontier import departure_counts
from progress import lean_rows
from verify_frontier import HERE, run
from verify_876 import independent


def choices(w,n):
    return [k for k in range(1,len(w)) if all(w[(k+i)%len(w)]==w[i%len(w)] for i in range(n))]


def check_tracks(lag, module, totals, *, limits=False):
    """Recompute each complete board, phase list and borrowed opening independently."""
    NS, PROOF = f'AtlasFrontier.Short.Through{lag}', f'Frontier{lag}.Verified'
    BOX,BITS,STEP,STOP,STRIDE = module.BOX,module.BITS,module.STEP,module.STOP,module.STRIDE
    frame = ','.join(str(i) for i in (*BOX,BITS))
    details = lean_rows(f'Detail{lag}Export.lean')
    origins = module.donors()
    header = ['import '+PROOF, 'open TurmiteInterop TurmiteInterop.SparseReplay',
              'set_option Elab.async false','set_option maxRecDepth 65536',
              'set_option maxHeartbeats 64000000',
              f'example : {NS}.wide = (⟨{frame}⟩ : Replay.Frame) := by rfl']
    commands = []
    n = 0
    counts = Counter()
    ends = times(STOP,STRIDE)
    if ends != [256, *range(STRIDE,STOP+1,STRIDE)]:
        raise ValueError('Unexpected checkpoint positions')
    for row,ref in zip(details,module.selected(),strict=True):
        w = ref['rule']
        states,_ = independent(w,STOP)
        origin = ''
        if w in origins:
            origin,_,k,sites = origins[w]
            _,other = walk(origin,STEP,1,STEP)
            if (states[STEP]!=other[STEP] or w[:k]!=origin[:k] or
                    sorted(other[STEP][1])!=sites or sum(other[STEP][1].values())!=STEP):
                raise ValueError('Borrowed opening mismatch '+w)
        for t in ends:
            lit = snapshot(BOX,BITS,*states[t],True)
            commands.append(f'example : {NS}.Run{w}.at{t} = {lit} := by decide +kernel')
            n += 1
        p,dx,dy = (int(ref[k]) for k in ('period','dx','dy'))
        m,line = (min(departure_counts(w,p,dx,dy,whole_line=b).values()) for b in (False,True))
        exact,coarse = choices(w,m),choices(w,line)
        expected = [w,str(line),str(bool(coarse)).lower(),origin]
        if limits:
            # Direct string comparisons, independent of the Lean takeWhile implementation.
            doubled = w+w
            cutoffs = [next(j for j in range(len(w)) if doubled[a+j]!=w[j])
                       for a in range(1,len(w))]
            expected.append('|'.join(map(str,cutoffs)))
        if (list(row.values())!=expected or int(ref['min_visits'])!=m or
                not exact or int(ref['alternative'])!=exact[0] or not set(coarse)<=set(exact)):
            raise ValueError('Changed visit or phase data for '+w)
        for f,xs in [('exactOffsets',exact),('lineOffsets',coarse)]:
            commands.append(f'example : {NS}.{f} {NS}.line{w} = {xs} := by decide +kernel')
        counts.update(exact=len(exact),coarse=len(coarse),lost=int(exact!=coarse),failed=int(not coarse))
    if (n,len(origins),counts)!=totals:
        raise ValueError('Unexpected checkpoint or offset totals')
    for i in range(0,len(commands),192):
        run(HERE,'lake','env','lean','--stdin',input='\n'.join(header+commands[i:i+192])+'\n')
    print(f'Matched {n:,} full snapshots, {len(origins)} opening transfers and all {2*len(details)} offset lists.')
