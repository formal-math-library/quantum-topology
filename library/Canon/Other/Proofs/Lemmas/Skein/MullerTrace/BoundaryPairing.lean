import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryFan
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Localization

/-!
# The pairing of a boundary edge

A boundary edge ends one fan and begins another, so the orientation matrix pairs it with another
edge by the numbers of ends of that edge at its two points. Its pairing with a vector of exponents
depends only on the endpoint degree.

## Main results

* `Canon.IdealTriangulation.orientationMatrix_mulVec_eq_zero`.
-/

noncomputable section

open Matrix

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A boundary edge pairs trivially with exponents of endpoint degree zero. -/
theorem orientationMatrix_mulVec_eq_zero (hb : S.BoundaryMarked) {i : Fin T.numEdges}
    (hi : T.gluing.IsBoundaryEdge i) {a : Fin T.numEdges → ℤ} (ha : T.edgeDegree a = 0) :
    (T.gluing.orientationMatrix *ᵥ a) i = 0 := by
  classical
  obtain ⟨h, hh⟩ := Set.ncard_eq_one.1 hi
  obtain rfl : T.gluing.side h.1 h.2 = i := hh.superset (Set.mem_singleton h)
  set p := T.face h.1 (stdTriangleVertex (h.2 + 1))
  set q := T.face h.1 (stdTriangleVertex h.2)
  let d : S.carrier → Fin T.numEdges → ℤ := fun r x =>
    (Finsupp.single ((T.edge x).toFun 0) (1 : ℤ) + Finsupp.single ((T.edge x).toFun 1) 1 :
      S.carrier →₀ ℤ) r
  have hΛ : ∀ x, T.gluing.orientationMatrix (T.gluing.side h.1 h.2) x = -(d p x - d q x) :=
    fun x => by
      rw [T.gluing.orientationMatrix_skew,
        T.gluing.orientationMatrix_side (T.not_transGen_nextCorner hb) x h,
        T.endsBalance_last hi x, T.endsBalance_first hi x]
      ring
  have hd : ∀ r, ∑ x, d r x * a x = 0 := fun r => by
    have h0 := DFunLike.congr_fun ha r
    rw [edgeDegree, LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply,
      Finsupp.finsetSum_apply] at h0
    simpa [d, add_mul, ite_mul, Finsupp.single_apply] using h0
  simp [mulVec, dotProduct, hΛ, sub_mul, Finset.sum_sub_distrib, hd]

end Canon.IdealTriangulation
