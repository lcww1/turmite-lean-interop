# When one wait suffices and two still matter

[Conditional proof](LOSS1662.md) · [Eight blank walks](SHORT4000.md) · [Six cells south, five west](NEXT-LENGTH.md) · [Period-172 control](PILOT-SEVENTY-TWO.md) · [Progress](PROGRESS.md)

A failed rectangle test can have several witnesses. A single physical cell may even explain failures at several lags. On `LRLRLRRLRRRLLRL` we asked which **initial waits** remove the last cell shared by the **interrupted** tests. A waiting test has yet to pass. An interrupted one passed before and will pass again.

## The difference between minimum and minimal

Take offset 6,880 from the proposed entrance. Three cells explain the failures at multipliers 13 and 14. Add multiplier 15 and two survive. Add 26 instead and only the third survives. Together 15 and 26 leave none. Yet **20 alone** also removes all three. The pair is inclusion-minimal because deleting either member spoils it. The singleton has minimum size.

[Lean proves](Loss1662/Example.lean) this example for 108 consecutive starts and allows any multiplier from 26 onwards in place of 26. More generally, the [new classification](Loss1662.lean) covers every choice of waits, including infinite choices.

| How can the last witness disappear? | Starts |
| --- | ---: |
| Only minimal singles | 1,062 |
| Both singles and minimal pairs | 240 |
| Only the pair {22, 23} | 360 |
| **Total** | **1,662** |

This accounts for the [previously open](COVERS.md) **1,302** starts. The first waiting multiplier, 15, works at 672. A later singleton is needed at 630 if we want one test to suffice. The 360 known starts are included once. Across the 240 mixed cases, [228 admit infinitely many minimal pairs](Loss1662/Mixed.lean) and the other 12 have just {15,25}. No chosen family ever needs three members to explain the disappearance on this walk.

The conclusion **assumes** the proposed entrance and marked exterior, with 139 phase readings. It is a theorem about the orbit subject to those conditions. Reaching the proposed clock of 86,636,585 from blank remains unproved. The [separate period-264 pilot](LOSS-PILOT.md) reaches 1,048,576 moves from blank and leaves 41,868,909 moves to its proposed entrance.

## What else has been checked?

The [eight short walks](SHORT4000.md) include four where a rectangle first passes one step after observations start repeating. At lags 806 and 916 all multiples then work. At lag 148 some must wait another seven moves. At lag 228 two larger multiples lose success again. At lag 1,962 the eighth multiple has two interruptions of 938 starts each.

For the [two new residue examples](NEXT-LENGTH.md), Lean proves that covering whole comparison hulls needs at least six cells southward and five westward. The certificates attain both bounds using 12 and 10 endpoint readings. These are costs in a specified comparison model.

Those ten walks add 45,213,743 verified moves. The [437-path sample](Sample437.lean) now accounts for 315,604,239. Of the [4,880 spellings in the fixed survey](../primitive-highways/survey/), the [ledger](PROGRESS.md) has **3,635 spellings proved from blank**, 885 conditional and 360 survey-only. The [period-172 control](PILOT-SEVENTY-TWO.md) reaches 75,497,472 from blank and leaves 24,887,296 moves before its checked suffix.

## Credit and checks

The [Atlas](https://github.com/lcww1/turmite-highway-atlas/tree/538579ebb13f1449365c057ee58bd7f2aa61fea6/data) records prior reports of the highways, including those of the Langton’s Ant Project. The rectangle test is Tim McNamara’s. The residue arguments build on the displacement-class work of Atharva Jillhewar and McNamara. The [earlier survey](wait-covers.csv) reported the minimum sizes numerically. The [reusable cover certificate](GapBlank/Covers.lean) and the complete conditional family classification address the different question of which selections suffice.

See the [verification commands](../../docs/Verification.md#atlas-cohort). Generate the [offline reader](tracker.py) to experiment with the waiting multipliers and compare the 437 walks.
