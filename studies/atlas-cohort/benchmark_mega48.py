"""Replay matched spacing trials for the 50,331,648-move control.

The same method as Mega40 applies to every refined non-exit interval.
Run with --run via lake env after building Mega48.Shared. With no flags,
validate the checked-in trial ledger and regenerate its Lean inputs.
"""
import generate_mega48
from benchmark_mega40 import main
from generate_mega16 import compact_module
from generate_quad import HERE


if __name__=='__main__':
    main(generate_mega48.MEGA48,generate_mega48,compact_module,HERE/'mega48-spacing.csv',__doc__)
