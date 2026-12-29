# Highway research programme

Updated 29 December 2026. Work is local on `research/primitive-highways`. The previous publication and v0.1.0 remain unchanged.

| Step | Deliverable | Status | Evidence |
| --- | --- | --- | --- |
| 1 | Complete primitive LLR classification | **Verified** | [All tapes](Primitive/Visits.lean), [exact cuts](Primitive/Cuts.lean) and [spectrum and examples](Primitive/Spectrum.lean) proved. |
| 2 | General classification for translating trajectories | **Verified** | [Theorem and constructions](../../TurmiteInterop/Classification.lean), [rotation test](../../TurmiteInterop/RotationTest.lean) and [two applications](Primitive.lean). [Reuse guide](../../docs/Classification.md) includes a compiled client proof. |
| 3 | Apply the criterion to the Highway Atlas | **Complete for the illustrated cohort** | [Reproducible survey](survey/) at revision 538579e. All 4,880 rows processed, including three packed periods. 4,810 of 4,843 primitive spellings were flexible. The extractor and Atlas data remain empirical inputs. |
| 4 | Second research note | **Draft ready for review** | [Which positional highways determine their observations?](Note.md) presents the two theorems, proof arguments, numerical scope and credit to McNamara. Independent review and publication remain open. |

## Checks completed

* Lean 4.37.1 replayed `Primitive.Spectrum` from scratch before the general work was integrated. The new general result recovers every LLR multiple independently of the direct onset calculation and excludes flexibility for LR and RL.
* A clean source export passed the existing root verifier and [study verifier](verify.py). The latter audited 48 declarations, freshly replayed the complete `Primitive` import closure, and checked every recorded classification with the executable Lean rotation test.
* The minimum-visit test and direct phase comparisons agreed on all illustrated records. The [survey protocol](survey/README.md) separates the pinned census from the formal proofs.
* The [source and credit record](../../NOTICE.md) names the prior work. The CI workflow includes the new verification command. Hosted CI has not been run for this local branch.
