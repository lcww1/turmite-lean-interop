-- Bound the memory needed per kernel reduction.
import Loss1662.Book

namespace AtlasFrontier.LastFailure.Loss1662
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

private def ok (s : Span) : Bool := s.stable && s.valid
private theorem check0 : page0.all ok = true := by decide +kernel
private theorem check1 : page1.all ok = true := by decide +kernel
private theorem check2 : page2.all ok = true := by decide +kernel
private theorem check3 : page3.all ok = true := by decide +kernel
private theorem check4 : page4.all ok = true := by decide +kernel
private theorem check5 : page5.all ok = true := by decide +kernel
private theorem check6 : page6.all ok = true := by decide +kernel
private theorem check7 : page7.all ok = true := by decide +kernel
private theorem check8 : page8.all ok = true := by decide +kernel
private theorem check9 : page9.all ok = true := by decide +kernel
private theorem check10 : page10.all ok = true := by decide +kernel
private theorem check11 : page11.all ok = true := by decide +kernel
private theorem check12 : page12.all ok = true := by decide +kernel
private theorem check13 : page13.all ok = true := by decide +kernel
private theorem check14 : page14.all ok = true := by decide +kernel
private theorem check15 : page15.all ok = true := by decide +kernel
private theorem check16 : page16.all ok = true := by decide +kernel
private theorem check17 : page17.all ok = true := by decide +kernel
private theorem check18 : page18.all ok = true := by decide +kernel
private theorem check19 : page19.all ok = true := by decide +kernel
private theorem check20 : page20.all ok = true := by decide +kernel
private theorem check21 : page21.all ok = true := by decide +kernel
private theorem check22 : page22.all ok = true := by decide +kernel
private theorem check23 : page23.all ok = true := by decide +kernel
private theorem check24 : page24.all ok = true := by decide +kernel
private theorem check25 : page25.all ok = true := by decide +kernel
private theorem check26 : page26.all ok = true := by decide +kernel
private theorem check27 : page27.all ok = true := by decide +kernel
private theorem check28 : page28.all ok = true := by decide +kernel
private theorem check29 : page29.all ok = true := by decide +kernel
private theorem check30 : page30.all ok = true := by decide +kernel
private theorem check31 : page31.all ok = true := by decide +kernel
private theorem check32 : page32.all ok = true := by decide +kernel
private theorem check33 : page33.all ok = true := by decide +kernel
private theorem check34 : page34.all ok = true := by decide +kernel
private theorem check35 : page35.all ok = true := by decide +kernel
private theorem check36 : page36.all ok = true := by decide +kernel
private theorem check37 : page37.all ok = true := by decide +kernel
private theorem check38 : page38.all ok = true := by decide +kernel
private theorem check39 : page39.all ok = true := by decide +kernel
private theorem check40 : page40.all ok = true := by decide +kernel
private theorem check41 : page41.all ok = true := by decide +kernel
private theorem check42 : page42.all ok = true := by decide +kernel
private theorem check43 : page43.all ok = true := by decide +kernel
private theorem check44 : page44.all ok = true := by decide +kernel
private theorem check45 : page45.all ok = true := by decide +kernel
private theorem check46 : page46.all ok = true := by decide +kernel
private theorem check47 : page47.all ok = true := by decide +kernel
private theorem check48 : page48.all ok = true := by decide +kernel
private theorem check49 : page49.all ok = true := by decide +kernel
private theorem check50 : page50.all ok = true := by decide +kernel
private theorem check51 : page51.all ok = true := by decide +kernel
private theorem check52 : page52.all ok = true := by decide +kernel
private theorem check53 : page53.all ok = true := by decide +kernel

theorem validated {s : Span} (h : s ∈ book) : s.stable ∧ s.valid := by
  have all : book.all ok = true := by
    simp only [book,List.all_append,Bool.and_true,
    check0,
    check1,
    check2,
    check3,
    check4,
    check5,
    check6,
    check7,
    check8,
    check9,
    check10,
    check11,
    check12,
    check13,
    check14,
    check15,
    check16,
    check17,
    check18,
    check19,
    check20,
    check21,
    check22,
    check23,
    check24,
    check25,
    check26,
    check27,
    check28,
    check29,
    check30,
    check31,
    check32,
    check33,
    check34,
    check35,
    check36,
    check37,
    check38,
    check39,
    check40,
    check41,
    check42,
    check43,
    check44,
    check45,
    check46,
    check47,
    check48,
    check49,
    check50,
    check51,
    check52,
    check53]
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ h)

end AtlasFrontier.LastFailure.Loss1662
