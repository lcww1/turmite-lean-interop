"""Split big Lean hexadecimal constants and bound groups of declarations.

The emitted expressions use only Nat literals, addition and shift. Independently
parse each emitted expression, reconstruct its value and reject any discrepancy.
The actual certificate still checks each move in Lean. See SHORT1600.md.
"""
import re

HEX = re.compile(r'0x([0-9a-fA-F]+)')
SHIFT = re.compile(r' <<< ([0-9]+)\) \+ ')


def read(text):
    """Evaluate only the small grammar produced by the balanced encoder."""
    def parse(i):
        if text.startswith('nat_lit ',i):
            match = HEX.match(text,i+8)
            if not match:
                raise ValueError('Missing hexadecimal leaf')
            return int(match[1],16),match.end()
        if not text.startswith('((',i):
            raise ValueError('Missing subtree')
        hi,i = parse(i+2)
        match = SHIFT.match(text,i)
        if not match:
            raise ValueError('Missing shift')
        bits = int(match[1])
        lo,i = parse(match.end())
        if not text.startswith(')',i) or not bits or bits%4 or lo.bit_length()>bits:
            raise ValueError('Invalid lower half')
        return (hi<<bits)+lo,i+1
    value,i = parse(0)
    if i!=len(text):
        raise ValueError('Trailing text')
    return value


def literal(hex_digits,width=4096):
    """Return a checked Nat expression for an unsigned hexadecimal numeral."""
    if width<1 or not re.fullmatch('[a-fA-F0-9]+',hex_digits):
        raise ValueError('Expected a nonempty numeral and a positive chunk size')
    def pack(s):
        if len(s)<=width:
            return 'nat_lit 0x'+s
        k = len(s)//2
        return f'(({pack(s[:-k])} <<< {4*k}) + {pack(s[-k:])})'
    text = pack(hex_digits)
    if read(text)!=int(hex_digits,16):
        raise ValueError('Reconstructed numeral differs')
    return text


def pack_snapshot(row,width=4096):
    """Convert the ordinary 0x literals in a generator's board declarations."""
    return HEX.sub(lambda m:literal(m[1],width),row)


def groups(rows,overhead=0,cap=45*2**20):
    """Bisect consecutive declarations until each group fits the byte budget.

    Allow for headers and the footer with overhead. Use declarations in order
    so that later groups can import their immediate predecessor.
    """
    if not rows or not 0<=overhead<cap:
        raise ValueError('Expected declarations and a positive payload size')
    offsets = [0]
    for row in rows:
        offsets.append(offsets[-1]+len(row.encode()))
    def split(i,j):
        if offsets[j]-offsets[i]+overhead<=cap:
            yield rows[i:j]
        elif j==i+1:
            raise ValueError('One declaration exceeds the budget')
        else:
            k = (i+j)//2
            yield from split(i,k)
            yield from split(k,j)
    return list(split(0,len(rows)))


def benchmark():
    """Check four of the largest 24,444-step case snapshots with Lean."""
    import subprocess
    from benchmark_short1300 import benchmark as script,check,equality
    from generate_short1600 import inspect,roster,single
    raw,_ = single(inspect(next(r for r in roster() if r['p']=='24444')))
    nums = sorted(HEX.findall(raw),key=len)[-4:]
    if len(nums)!=4:
        raise ValueError('Missing boards')
    subprocess.run(['lean','--version'],check=True)
    print('Hexadecimal digits',list(map(len,nums)),flush=True)
    for name,width in [('ordinary',None),('raw',max(map(len,nums))),('balanced',4096)]:
        code = script(nums,width)
        if width and any(literal(x,width) not in code for x in nums):
            raise ValueError('Different benchmark expression')
        print(name,check(code),flush=True)
    print('Five boundary cases and four full equalities',check(equality(nums)),flush=True)


if __name__=='__main__':
    benchmark()
