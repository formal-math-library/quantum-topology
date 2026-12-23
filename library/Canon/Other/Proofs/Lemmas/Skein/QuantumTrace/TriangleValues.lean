import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleModel
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.TriangleCorner
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcTriangle

/-!
# The traces of ideal triangles have the values of Bonahon and Wong

An arc of an ideal triangle with both ends on one side is a scalar in the stated skein algebra,
so every trace takes that scalar on it; on a corner arc a trace has the corner values.

## Main results

* `Canon.IdealTriangulation.IsQuantumTrace.hasTriangleValues`: the values.
-/

noncomputable section

open Set MulOpposite
open scoped Manifold

namespace Canon

open Skein

namespace MarkedSurface.IsIdealTriangle

variable {S : MarkedSurface}

/-- Every boundary circle of a triangulated ideal triangle has a marked point. -/
theorem isPuncturedBordered (hS : S.IsIdealTriangle) (T : IdealTriangulation S) :
    S.IsPuncturedBordered := by
  refine ⟨Finset.card_pos.1 (by rw [hS.2.2]; norm_num), fun x hx => ?_⟩
  rcases T.cover x with h | ⟨i, hi⟩ | ⟨f, z, hz, rfl⟩
  · exact ⟨x, h, mem_connectedComponentIn hx⟩
  · have hcl : IsClosed S.boundary := (𝓡∂ 2).isClosed_boundary (n := 1) one_ne_zero
    have hsub : T.edge i '' Icc 0 1 ⊆ S.boundary := by
      rw [← closure_Ioo zero_ne_one]
      refine ((T.edge i).continuousOn.mono ?_).image_closure.trans
        (closure_minimal (hS.edge_isBoundary T i) hcl)
      rw [closure_Ioo zero_ne_one]
    exact ⟨_, (T.edge i).zero_mem,
      (isPreconnected_Icc.image _ (T.edge i).continuousOn).subset_connectedComponentIn
        (image_mono Ioo_subset_Icc_self hi) hsub
          (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))⟩
  · exact absurd hx
      ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (T.face_mem_interior f hz))

end MarkedSurface.IsIdealTriangle

namespace IdealTriangulation

open Skein.BigonSkeinAlgebra (capValue)

variable {S : MarkedSurface} {T : IdealTriangulation S} {R : Type*} [CommRing R] {ω : Rˣ}

/-- The scalar of a cap whose higher end comes first along the boundary. -/
private lemma neg_pow_mul_capValue (a b : ℤˣ) :
    -((ω⁻¹ : Rˣ) : R) ^ 6 * capValue ω⁻¹ a b =
      if a = b then 0 else if a = 1 then -((ω ^ (-5 : ℤ) : Rˣ) : R) else ((ω⁻¹ : Rˣ) : R) := by
  have h : ((ω⁻¹ : Rˣ) : R) * (ω : R) = 1 := ω.inv_mul
  have e : ((ω ^ (-5 : ℤ) : Rˣ) : R) = ((ω⁻¹ : Rˣ) : R) ^ 5 := by
    rw [zpow_neg, ← inv_zpow, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast,
      Units.val_pow_eq_pow_val]
  rw [capValue, inv_inv]
  split_ifs
  · ring
  · linear_combination e - ((ω⁻¹ : Rˣ) : R) ^ 5 * h
  · linear_combination (((ω⁻¹ : Rˣ) : R) *
      (1 + ((ω⁻¹ : Rˣ) : R) * ω + (((ω⁻¹ : Rˣ) : R) * ω) ^ 2 + (((ω⁻¹ : Rˣ) : R) * ω) ^ 3 +
        (((ω⁻¹ : Rˣ) : R) * ω) ^ 4)) * h

/-- Every homomorphism on the stated skein algebra of an ideal triangle has the values of Bonahon
and Wong on arcs that return to their side, the higher end coming first. -/
theorem algHom_returningArc (hS : S.IsIdealTriangle) (T : IdealTriangulation S) {A : Type*}
    [Ring A] [Algebra R A] (g : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[R] Aᵐᵒᵖ)
    {α : StatedTangle S.punctured} {p q : α.End} (hα : α.IsVerticalArc)
    (hh : (α.endPoint q).height < (α.endPoint p).height)
    (hprec : MarkedSurface.BoundaryPrecedes ((α.endPoint p).proj.1 : S.carrier)
      ((α.endPoint q).proj.1 : S.carrier)) :
    unop (g (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) =
      if α.state p = α.state q then 0
      else if α.state p = 1 then (-((ω ^ (-5 : ℤ) : Rˣ) : R)) • 1
      else ((ω⁻¹ : Rˣ) : R) • 1 := by
  obtain ⟨d, hd⟩ := hS.exists_diffeomorph_model T
  simp only [StatedSkeinAlgebra.mk_returningArc_of_precedes (hS.isPuncturedBordered T) hd hα hh
    hprec, neg_pow_mul_capValue, map_smul, map_one, unop_smul, unop_one]
  split_ifs <;> simp

/-- The traces of an ideal triangle have the values of Bonahon and Wong on arcs. -/
theorem IsQuantumTrace.hasTriangleValues (hS : S.IsIdealTriangle)
    {f : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[R] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}
    (hf : T.IsQuantumTrace ω f) :
    T.HasTriangleValues ω fun α =>
      (unop (f (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
        T.gluing.balancedAlgebra ω) := by
  refine ⟨hf.hasCornerValues hS, fun α p q hα _ i _ _ hh hprec => ?_⟩
  simp only [algHom_returningArc hS T f hα hh hprec]
  split_ifs <;> simp

end IdealTriangulation

end Canon

end
