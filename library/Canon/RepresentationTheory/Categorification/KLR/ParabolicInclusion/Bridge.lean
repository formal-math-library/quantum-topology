import Canon.RepresentationTheory.Categorification.KLR.KlrParabolic

noncomputable section

open QuiverHecke TensorProduct

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k] {ν ν' μ : I →₀ ℕ}

/-- `x 1_ν = x` when `x 1_i = x` and `i ∈ Seq(ν)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, pdf p. 31.
Catalogue: qt-con-klr-parabolic-inclusion-by-juxtaposition. -/
theorem mul_klrUnit_of_mul_gen_idem {i : Fin ν.degree → I} (hi : i ∈ KLR.seq ν.degree ν)
    {x : G.KlrHull k ν.degree} (hx : x * Hull.gen _ _ ∅ (.idem i) = x) :
    x * G.klrUnit k ν = x := by
  classical
  rw [← hx, mul_assoc, gen_idem_mul_klrUnit, if_pos hi]

/-- `y 1_{ν′} = y` when `1_j y = y` and `j ∈ Seq(ν′)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, pdf p. 31.
Catalogue: qt-con-klr-parabolic-inclusion-by-juxtaposition. -/
theorem mul_klrUnit_of_gen_idem_mul {j : Fin ν'.degree → I} (hj : j ∈ KLR.seq ν'.degree ν')
    {y : G.KlrHull k ν'.degree} (hy : Hull.gen _ _ ∅ (.idem j) * y = y) :
    y * G.klrUnit k ν' = y := by
  classical
  rw [← (klrUnit_commute G k ν' y).eq, ← hy, ← mul_assoc, klrUnit_mul_gen_idem, if_pos hj]

end SimpleGraph
