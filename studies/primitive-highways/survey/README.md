# Rotation test on the illustrated Highway Atlas

**Follow-up.** The [Lean census](../../atlas-cohort/) now proves the visit counts and classifications from blank for a selected 3,171-row cohort and one separate rigid control. The full survey below records the original computational scope.

**Target population.** Every row of [highways.csv](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/data/highways.csv) at revision [538579e](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6). Each row represents a literal blank-start L/R word with its specified phase, orientation and signed drift. The survey covers 4,880 illustrated entries and excludes none of those rows. The larger coverage ledger, unillustrated certificates, other initial poses and other paths of each rule lie outside this population.

| Counting unit | Flexible | Rigid | Total |
| --- | ---: | ---: | ---: |
| All illustrated spellings | 4,847 | 33 | 4,880 |
| Primitive spellings | 4,810 | 33 | 4,843 |
| Primitive spellings with their own trace file or packed record | 1,755 | 33 | 1,788 |
| Primitive spellings reusing another trace | 3,055 | 0 | 3,055 |
| Distinct trace keys cited by primitive spellings | 1,760 | 33 | 1,793 |
| Proper powers | 37 | 0 | 37 |

The two subgroups of primitive spellings partition the primitive row. The trace-key row counts each reference once. All primitive spellings citing the same key agreed in this snapshot. Separate keys can still represent identical geometry. A primitive word has no shorter literal root. The survey keeps rotations and reflected words exactly as supplied. None of these fractions estimates an unselected population.

## Reading the results

[results.csv](results.csv) gives the literal spelling, source trace key, primitive flag, least period, signed drift, minimum visit count, first nonzero compatible phase (empty when rigid) and outcome. A flexible **path** admits a choice at a group of sites continuing indefinitely. Altering the initial colours can realise all least multiples and an aperiodic observation sequence. The blank run itself retains its original period. Rigid means one forced phase at each sufficiently distant visited site. The transient may still admit alternatives.

For a block with displacement v, group sites that differ by integer multiples of v. Dividing v by a common factor would merge distinct groups. If a block site is b + jv, its visit to b + sv takes place in epoch s − j. At large s all these epochs are nonnegative and the transient has been left behind. Hence the visit count at each such site equals the group size, with chronological rank obtained by sorting on decreasing j, then increasing block phase. See [Jillhewar’s classical criterion](https://github.com/Atharva12456/langtons-ant-highway/blob/899193c4bdbad1333905161a2e4124e5f6e1a637/paper/main.tex#L332-L383) and [McNamara’s multicolour rank argument](https://github.com/timClicks/turmite-autoresearch/blob/6c0d87c942c51828ff31647ab75e5a8447cfa66f/experiments/active/2026-12-highway-exact-footprint/README.md#L616-L659).

On blank, the required turns at an m-visit site are the first m cyclic letters. A nonzero rotation that works for the **smallest** group gives an ambiguous group. If it fails there it cannot work for any larger group. [Plan.rotation_iff](../../../TurmiteInterop/RotationTest.lean) formalises the test given the visit-rank witnesses. It does not prove that a row of external data is an actual highway.

## Checks and limits

* [survey.py](survey.py) checked 1,805 CSV periods and three packed traces. Across the 1,808 trace keys these contain 39,342,758 departures. Every join, signed displacement, least heading period and rank modulo the literal alphabet was checked. Reused traces must match every used letter and cannot introduce a differing alphabet wrap.
* The ordinary CSV check regroups sites independently by determinant and a coordinate residue, compares the group-size distributions and tries offsets directly on the recorded reads. [long.cpp](long.cpp) sorts the three packed periods, up to 34,911,892 moves. A second Python pass verifies a singleton witness for each of those three with phase 0 and alternative 1. The [packed format](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/METHODS.md#reading-a-long-trace) uses old-phase bytes and a physical starting pose.
* [Check.lean](Check.lean) runs the proved rotation test on all 4,880 supplied visit minima. It checks each outcome, first compatible offset and primitive flag, then checks the primitive totals. A positive offset below the word length preserving the entire spelling detects a proper power. The Atlas supplies the evidence that each blank trajectory reaches its stated repeating regime. For a reused trace the letter and wrap checks cover its repeating block. We rely on the Atlas for each spelling’s transient and assignment to that block. The extractor is outside the formal proof. The [study verifier](../verify.py) checks all the totals above and consistency across reused keys. The LLR witnesses themselves are proved separately in [Primitive.lean](../Primitive.lean).

## Reproduce

From the study directory, after `lake build`, use a clean local Atlas checkout at the pinned revision, Python 3.10 or later and a C++17 compiler. The script needs only the four data paths below. The temporary sort holds about 630 MB of arrays for the largest trace.

```sh
work=$(mktemp -d)
atlas="$work/atlas"
git clone --filter=blob:none --no-checkout https://github.com/lcww1/turmite-highway-atlas.git "$atlas"
git -C "$atlas" sparse-checkout init --no-cone
git -C "$atlas" sparse-checkout set --no-cone '/data/highways.csv' '/data/traces/' '/data/fifteen/evidence.zip' '/data/sixteen/evidence.zip'
git -C "$atlas" checkout --detach 538579ebb13f1449365c057ee58bd7f2aa61fea6
python3 -B survey/survey.py "$atlas" "$work/results.csv"
cmp "$work/results.csv" survey/results.csv
lake env lean --run survey/Check.lean
```

## Attribution

Derived from Liam Welsh, [Turmite Highway Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6), © 2026 Liam Welsh, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The results table retains identifiers and geometric facts, and adds primitivity, minimum visits, compatible offset and classification. The derived dataset uses CC BY 4.0 within the scope of the [Atlas reuse terms](https://github.com/lcww1/turmite-highway-atlas/blob/538579ebb13f1449365c057ee58bd7f2aa61fea6/REUSE.md). Third-party rights remain with their holders, including T. S. McNamara's period-118 and period-936 contributions. No source traces or images are redistributed. The accompanying verification code uses the repository's MIT licence.
