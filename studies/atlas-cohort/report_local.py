"""Search statistics for finite blocks. Maximality is computational."""
from generate_726 import selected, trace, matches, donors
from generate_transfer import SOURCE, TARGET
from generate_local import WORD, longest


def openings():
    chosen = donors()
    times = []
    for w,(other,*_) in chosen.items():
        a,b = trace(w,513),trace(other,513)
        times.append(next(i for i in range(512) if a[i+1][:3] != b[i+1][:3]))
    if (len(chosen),len({d[0] for d in chosen.values()}),min(times),max(times))!=(15,11,268,380):
        raise ValueError('Unexpected opening matches')
    print('Shared moves for 15 chosen pairs',min(times),'to',max(times))
    from verify_576 import NAMES, FOURTH, THIRD, PRIOR, SHORT
    previous = list(SHORT)+list(PRIOR)+list(THIRD)+list(FOURTH)+list(NAMES)
    if len(set(previous))!=615:
        raise ValueError('Changed candidate pool')
    long = []
    for row in selected():
        w = row['rule']
        seen = {}
        for i,(*_,read) in enumerate(trace(w,4096)):
            seen.setdefault(read,i)
        for d in previous:
            if len(w)==len(d):
                # Before the first read of a differing letter the complete
                # states match, because the cyclic writes have equal moduli.
                n = min((seen.get(j,4096) for j,(a,b) in enumerate(zip(w,d)) if a!=b),default=4096)
                if n>=512:
                    long.append((w,d,n))
        previous.append(w)
    if long!=[(SOURCE,TARGET,1327)]:
        raise ValueError('Changed longer openings')
    print('All same-length candidate pairs sharing at least 512 moves',long)


def batch():
    runs = {r['rule']:trace(r['rule']) for r in selected()}
    # Each key stores its first occurrence. Count later targets whose
    # first partner is a nonzero translation. Ranges for different n overlap.
    expected = {8:(2437,13867),16:(271,899),32:(19,31),64:(1,2),128:(0,0),256:(0,0)}
    print('width  equal phases  equal turns  by nonzero displacement from first match')
    for n,ref in expected.items():
        def count(turns):
            return sum(v != (0,0) for w,steps in runs.items()
                       for _,_,v,_ in matches(steps,256,n,w if turns else None))
        pair = count(False),count(True)
        if pair != ref:
            raise ValueError(f'Changed {n}-step matches {pair}')
        print(n,*pair)


def control():
    steps = trace(WORD,65536)
    print('width  aligned targets  of which cross-half')
    for turns,expected in [(False,(1,0)),(True,(281,133))]:
        print('turns' if turns else 'phases')
        for n in (8,16,32,64,128,256):
            hits = list(matches(steps,0,n,WORD if turns else None))
            pair = len(hits),sum(u<32768<=t for u,t,_,_ in hits)
            if (n==16 and pair!=expected) or (n>=128 and hits):
                raise ValueError(f'Changed control at {n}')
            print(n,*pair)
        n,pairs = longest(steps,turns)
        if (n,pairs) != ((50,[(28203,35553)]) if turns else (31,[(13606,50362)])):
            raise ValueError('Changed maximum')
        u,t = pairs[0]
        def key(start):
            return steps[start][2],tuple(WORD[i] if turns else i
                                         for _,_,_,i in steps[start:start+n])
        k = key(t)
        if [j for j in range(32768-n+1) if key(j)==k] != [u]:
            raise ValueError('Nonunique longest source')
        differing = sum(steps[u+i][3]!=steps[t+i][3] for i in range(n))
        if differing!=(11 if turns else 0):
            raise ValueError('Changed reads')
        print('Longest across halves, unrestricted alignment',n,u,t,differing,'different reads')


if __name__=='__main__':
    openings()
    batch()
    control()
