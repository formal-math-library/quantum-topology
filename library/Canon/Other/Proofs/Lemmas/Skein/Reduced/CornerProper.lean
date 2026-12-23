import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryCircles
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Canon.Other.Proofs.Lemmas.Skein.Reduced.BadArcTrace
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArcShape
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerInverse
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Kernel
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcRemoval

/-!
# Corner arcs of a triangulated surface are not trivial

A trivial arc is a multiple of the empty tangle, zero when its ends have one sign. A quantum trace
kills the corner arcs with signs `-`, `+`, so if one of them were trivial it would vanish, and then
the corner arc with signs `+` would be invertible in the reduced algebra and zero as well.

## Main results

* `Canon.IdealTriangulation.IsQuantumTrace.isBadArc_cornerArc`
-/

noncomputable section

open MulOpposite
open scoped Manifold

namespace Canon.IdealTriangulation.IsQuantumTrace

open Skein BasedQuantumTorus

variable {S : MarkedSurface} {T : IdealTriangulation S} {R : Type*} [CommRing R] [Nontrivial R]
  {ω : Rˣ} {f : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[R]
    (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}
  {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}

/-- On a surface with a quantum trace every corner arc with signs `-`, `+` is a bad arc. -/
theorem isBadArc_cornerArc (hf : T.IsQuantumTrace ω f) (hψ : IsCornerChart S p ψ) :
    IsBadArc S (hψ.cornerArc (-1) 1) := by
  refine ⟨⟨p, hψ.isCornerArc (-1) 1⟩, fun i hi => ?_⟩
  -- the values of the trivial arc with both kinds of signs
  have key : ∀ ε ε' : ℤˣ, ∃ c : R, (ε = ε' → c = 0) ∧
      StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ (hψ.cornerArc ε ε') = c • 1 := by
    intro ε ε'
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨g, hg, c, hg0, h, hc⟩ := StatedSkeinAlgebra.exists_smul_of_isTrivialArc (u := ω⁻¹)
      (α := hψ.cornerArc ε ε') (hψ.isCornerArc ε ε').isEmbeddedDiagram (i := (0 : Fin 1)) hi
      (T.exists_marked_mem_boundary (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
        ((hψ.cornerArc ε ε').isTangleBand.end_boundary (0 : Fin 1) false)))
      fun s hs => absurd (Subsingleton.elim (α := Fin 1) _ _) hs
    refine ⟨c, hc, h.trans (congrArg (c • ·) ?_)⟩
    have hempty : IsEmpty (Fin (Fintype.card {j : Fin 1 // j ≠ 0})) :=
      ⟨fun k => hg0 k (Subsingleton.elim (α := Fin 1) _ _)⟩
    refine (StatedSkeinAlgebra.mk_congr (β := StatedTangle.empty S.punctured)
      (StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_)).trans rfl
    · simp [Tangle.support, Tangle.restrict, Tangle.empty, StatedTangle.empty,
        Set.iUnion_of_empty]
    · simp [StatedTangle.statedEnds, StatedTangle.empty, Tangle.empty, Set.range_eq_empty]
  obtain ⟨c, -, hc⟩ := key (-1) 1
  obtain ⟨c', hc', hplus⟩ := key 1 1
  -- a multiple of one killed by the trace is zero
  have hone : ∀ r : R, f (r • 1) = 0 → r = 0 := fun r hr => by
    rw [map_smul, map_one] at hr
    have h := congrArg (fun x : (T.gluing.balancedAlgebra ω)ᵐᵒᵖ =>
      ((unop x : T.gluing.balancedAlgebra ω) : T.gluing.ChekhovFockAlgebra ω)) hr
    simp only [unop_smul, unop_one, unop_zero, SetLike.val_smul, ZeroMemClass.coe_zero,
      OneMemClass.coe_one] at h
    rw [← monomial_zero ω T.gluing.skewAdjacency] at h
    simpa [basis_repr_monomial, -monomial_zero] using
      congrArg (fun x => (basis ω T.gluing.skewAdjacency).repr x 0) h
  have hcz : c = 0 := hone c (hc ▸ hf.apply_cornerArc_eq_zero (hψ.isCornerArc (-1) 1))
  -- the corner arc with signs `+` is invertible and zero in the reduced algebra
  have h0 : ReducedStatedSkeinAlgebra.mk S ω⁻¹ (hψ.cornerArc (-1) 1) = 0 := by
    rw [ReducedStatedSkeinAlgebra.mk, hc, hcz, zero_smul, map_zero]
  have h1 := hψ.mk_chordArc_mul_cornerArc_of_eq_zero h0 0 (hb := 1 / 4) (ha := 3 / 4)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  rw [show ReducedStatedSkeinAlgebra.mk S ω⁻¹ (hψ.cornerArc 1 1) = 0 by
    rw [ReducedStatedSkeinAlgebra.mk, hplus, hc' rfl, zero_smul, map_zero], mul_zero] at h1
  obtain ⟨g, hg⟩ := ReducedStatedSkeinAlgebra.exists_comp_quotientMap_eq
    fun α hα => hf.apply_badArc_eq_zero hα
  exact one_ne_zero (hone 1 (by rw [one_smul, map_one, ← map_one g, ← h1, map_zero]))

end Canon.IdealTriangulation.IsQuantumTrace

end
