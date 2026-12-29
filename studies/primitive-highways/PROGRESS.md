# Highway research programme

The subsequent [Atlas verification programme](../atlas-cohort/PROGRESS.md) tracks its own four priorities, including formal verification of a subset of the survey.

Updated 29 December 2026. The four project steps are complete. The new work is included on `main`. The earlier v0.1.0 release is unchanged.

| Step | Deliverable | Status | Evidence |
| --- | --- | --- | --- |
| 1 | Complete primitive LLR classification | **Verified** | [All tapes](Primitive/Visits.lean), [exact cuts](Primitive/Cuts.lean) and [spectrum and examples](Primitive/Spectrum.lean) proved. |
| 2 | General classification for translating trajectories | **Verified** | [Theorem and constructions](../../TurmiteInterop/Classification.lean), [rotation test](../../TurmiteInterop/RotationTest.lean) and [two applications](Primitive.lean). [Reuse guide](../../docs/Classification.md) includes a compiled client proof. |
| 3 | Apply the criterion to the Highway Atlas | **Complete for the illustrated cohort** | [Reproducible survey](survey/) at revision 538579e. All 4,880 rows processed, including three packed periods. 4,810 of 4,843 primitive spellings were flexible. The extractor and Atlas data remain empirical inputs. |
| 4 | Second research note | **Published** | [Which positional highways determine their observations?](Note.md) presents the two theorems, proof arguments, numerical scope and credit to McNamara. The [review record](REVIEW.md) covers the author’s reading, external automated critique and revisions. |

## Checks completed

* Lean 4.37.1 replayed `Primitive.Spectrum` from scratch before the general work was integrated. The new general result recovers every LLR multiple independently of the direct onset calculation and excludes flexibility for LR and RL.
* A clean source export passed the existing root verifier and [study verifier](verify.py). The latter audited 50 declarations, freshly replayed the complete `Primitive` import closure, and checked every recorded classification with the executable Lean rotation test.
* The minimum-visit test and direct phase comparisons agreed on all illustrated records. The [survey protocol](survey/README.md) separates the pinned census from the formal proofs.
* The [source and credit record](../../NOTICE.md) names the prior work. The [Verify workflow](https://github.com/lcww1/turmite-lean-interop/actions/workflows/check.yml) runs the new verification command on every push to main.
