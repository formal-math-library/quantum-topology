import Canon.Lemmas.Links2.NilHecke.PolynomialAction
import Canon.Published2.NilHecke.PDGAlgebra
import Canon.RingTheory.NilHecke.PDG.Categorification

/-!
# Tests for the p-DG nilHecke algebras

The p-DG algebra has the degrees and the differential that the library asks of `(NH_n, ∂_a)`, and
every p-DG algebra which has them is isomorphic to it.
-/

namespace Published2.NilHecke.PDGAlgebraSanity

open _root_.NilHecke

/-- Value. For `p = 3` and `a = 1` the crossing `δ` of two strands goes to `1 - 2 x δ`. -/
theorem d_crossing : (pdgAlgebra (ZMod 3) 2 (1 : ZMod 3)).d (crossing (ZMod 3) (0 : Fin (2 - 1))) =
    (1 - 2 • (dot (ZMod 3) (0 : Fin 2) * crossing (ZMod 3) (0 : Fin (2 - 1))) :
      StrandAlgebra (ZMod 3) 2) := by
  refine (differential_crossing _ _).trans ?_
  rw [ZMod.cast_id', id, map_one, sub_self, zero_smul, add_zero, one_add_one_eq_two,
    ofNat_smul_eq_nsmul]
  rfl

/-- Non-example. The p-DG algebra with parameter `1` is not the one with parameter `0`. -/
theorem not_isNilHeckePDG : ¬ IsNilHeckePDG (0 : ZMod 3) (pdgAlgebra (ZMod 3) 2 (1 : ZMod 3))
    (AlgEquiv.refl : StrandAlgebra (ZMod 3) 2 ≃ₐ[ZMod 3] _) := by
  intro h
  obtain ⟨ρ, -, hx, h1, -⟩ := exists_polynomialAction (ZMod 3) 2
  have h0 : (1 - 2 • (dot (ZMod 3) (0 : Fin 2) * crossing (ZMod 3) (0 : Fin (2 - 1))) :
      StrandAlgebra (ZMod 3) 2) = algebraMap (ZMod 3) _ 0 -
        (0 + 1 : ZMod 3) • (dot (ZMod 3) (leftStrand 0) * crossing (ZMod 3) 0) +
          (0 - 1 : ZMod 3) • (dot (ZMod 3) (rightStrand 0) * crossing (ZMod 3) 0) :=
    d_crossing.symm.trans (h.d_crossing 0)
  have := LinearMap.congr_fun (congrArg ρ h0) 1
  simp [hx, h1] at this

variable {k : Type*} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}

/-- Agreement. It is a p-DG nilHecke algebra with parameter `a`. -/
theorem isNilHeckePDG (a : ZMod p) :
    IsNilHeckePDG (a.cast : k) (pdgAlgebra k n a) (AlgEquiv.refl : StrandAlgebra k n ≃ₐ[k] _) where
  grading_eq _ := (Submodule.map_id _).symm
  d_dot := differential_dot _
  d_crossing := differential_crossing _

end Published2.NilHecke.PDGAlgebraSanity
