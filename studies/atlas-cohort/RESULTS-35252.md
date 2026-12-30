# Four clocks for a highway

30 December 2026 · [Proof snapshot](https://github.com/lcww1/turmite-lean-interop/tree/75684c05b1b7bfb4475367bf535b5b88574156b7/studies/atlas-cohort) · [Research note](SHORT62.md) · [62 rows](short62-verified.csv) · [Review and credit](REVIEW35252.md)

When does an ant settle into its highway? For the primitive rule **LLRRRLRLRLRLLLRL**, the positions first repeat up to translation at move **1,951**. The heading joins at **1,952**. The phases read under the head agree from **1,956**. Yet the first rectangle that certifies the motion appears at **2,509**.

What happens during those 553 moves? Marks off the path can still disagree with their translated copies. The ant never needs to read them, but Tim McNamara’s [translated-cycler criterion](https://timclicks.github.io/turmite-autoresearch/experiments/2026-10-highway-decider/) tests the whole forward sweep of the rectangle. His [exact-footprint work](https://timclicks.github.io/turmite-autoresearch/experiments/2026-12-highway-exact-footprint/) explains why the distinction matters.

The [Lean proofs](Short62.lean) cover **62 primitive rules from blank** selected for short replay in the [pinned Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6). In 31 cases the four clocks differ. The cell left immediately before observations settle must carry a discrepancy. In 33 cases it lies inside the first box, forcing failure. In 13 others a different cell blocks that first box. The remaining 16 pass immediately. Every one of these 62 rules passes at every subsequent start at its least lag. [Other highways can have gaps](GAP-TYPES.md).

## How far the proofs reach

At this snapshot the [ledger](PROGRESS.md) covers 4,880 spellings. Lean proves **3,246 visit classifications from blank**. It classifies **all 886 prepared frontier paths**, 867 flexible and 19 rigid. Their numerical entrances matched, but a blank-board theorem still requires proof of entry. The other 748 visit classifications remain survey predictions. These outcomes concern the possibility of changing observations while preserving the path.

The [long control](MEGA40.md) reaches 41,943,040 moves from blank. A further 60,432,395 moves separate that endpoint from the proposed entrance. The [reusable cut theorem](../../TurmiteInterop/ReplayCut.lean) lets a researcher stop inside a certified interval.

## Check the 13-case pilot

From the root of this checkout with Lean 4.37.1 installed, run

```sh
cd studies/atlas-cohort
python3 -B verify_short62.py --pilot
```

For all 62 use `python3 -B verify_short62.py --fresh`. Open [short62.html](short62.html) locally for the interactive replay. The [full guide](../../docs/Verification.md) covers the separate frontier and long replay checks. The classifications, onset proofs and rectangle comparisons build on previously catalogued highways. Please retain the Atlas credits for individual rules.
