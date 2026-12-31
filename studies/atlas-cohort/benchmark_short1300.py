"""Measure Lean literal elaboration on four large snapshots and check exact equality.

Run inside this Lake study on macOS or Linux. Timings include Lean startup and
a small check consuming each number. They exclude generation and the separate
full equality proof. They do not estimate the cost of simulating the walk.
"""
import os
import re
import resource
import subprocess
import time

from generate_short1300 import inspect, packed, roster, single


def boards():
    row = next(r for r in roster() if r['rule']=='LLLRRRLLRRRLRRR')
    source,_ = single(inspect(row))
    literals = re.findall(r'0x([0-9a-fA-F]+)',source)
    if len(literals)!=615:
        raise ValueError('Unexpected number of snapshots')
    return sorted(literals,key=len)[-4:]


def benchmark(nums,width):
    code = [f'noncomputable def x{i} : Nat := {packed(x,width)}'
            for i,x in enumerate(nums)]
    code += [f'example : x{i} % 65536 = {int(x[-4:],16)} := by decide +kernel'
             for i,x in enumerate(nums)]
    return '\n'.join(code)+'\n'


def equality(nums):
    values = [('0',2),('a',2),('10000',2),('abc000123',2),
              ('1'+'0'*4096,4096)] + [(x,4096) for x in nums]
    return ''.join(f'example : ({packed(x,width)} : Nat) = 0x{x} := by decide +kernel\n'
                   for x,width in values)


def check(code):
    start = resource.getrusage(resource.RUSAGE_CHILDREN)
    then = time.monotonic()
    subprocess.run(['lean','--stdin'],text=True,input=code,check=True,
                   env={**os.environ,'LEAN_NUM_THREADS':'1'})
    stop = resource.getrusage(resource.RUSAGE_CHILDREN)
    elapsed = time.monotonic()-then
    cpu = stop.ru_utime-start.ru_utime + stop.ru_stime-start.ru_stime
    return f'{cpu:.2f} CPU s, {elapsed:.2f} elapsed s'


if __name__=='__main__':
    subprocess.run(['lean','--version'],check=True)
    nums = boards()
    print('Hex digits',list(map(len,nums)),flush=True)
    for name,width in [('ordinary',None),('raw',max(map(len,nums))),('balanced',4096)]:
        print(name,check(benchmark(nums,width)),flush=True)
    print('Exact equality on five boundary cases and four full snapshots',
          check(equality(nums)),flush=True)
