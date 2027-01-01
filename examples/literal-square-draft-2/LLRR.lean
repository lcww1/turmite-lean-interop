import TurmiteLean.Highways.PairedReturns

open TurmiteLean.Highways

theorem llrr_excluded : ¬ TranslatedTail (fun t => (orbit llrr t).cell) :=
  PairAligned.no_translated_tail (w := llrr) ⟨rfl, by decide, by decide⟩

#print axioms llrr_excluded
