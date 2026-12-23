import Canon.Lemmas.TangleGeneral.SmoothPreimage
import Canon.TangleGeneral.Slices.Proofs.LastShrink
import Canon.TangleGeneral.Slices.Proofs.Setting

/-!
# Normal planes of tangles without critical points of the last time

At every point of a tangle without critical points of the last time some tangent vector of the
fibre has last time one, so the normal plane there does not contain the last basis vector.

## Main definitions

* `TangleGeneral.Slices.gaussLast`: the normal planes, as planes without the last basis vector.

## Main results

* `TangleGeneral.Slices.IsRegular.toFun_zero_apply_ne`: the normal plane misses that vector.
-/

open HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Slices

variable {r e n l : ℕ} {k : Fin (e + (n + 1)) → ℕ} {σ : TangSimplex r e (n + 1) k l}

/-- At a point without critical point of the last time the fibre has a tangent vector with last
time one. -/
theorem IsRegular.exists_mem_tangentSpace (h : IsRegular σ.toPBordSimplex) (s : ExtSimplex l)
    {v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + (n + 1)))} (hv : v ∈ fibre σ.M s) :
    ∃ w ∈ tangentSpace (fibre σ.M s) v, inner ℝ (lastVec r (e + n)) w ≠ 0 := by
  let x : Total r (e + n + 1) l := (fun i => v (Sum.inl i), fun j => v (Sum.inr j), s)
  have hx : x ∈ σ.M := hv
  obtain ⟨w, hw, hw1⟩ : ∃ w ∈ verticalPlane σ.M x, w (Sum.inr (Fin.last (e + n))) = (1 : ℝ) :=
    exists_mem_verticalPlane_last (h x hx)
  have hT : tangentSpace (fibre σ.M x.2.2) (euclid r (e + n + 1) (x.1, x.2.1)) =
      verticalPlane σ.M x := σ.tangentSpace_fibre_eq hx
  have hxv : euclid r (e + n + 1) (x.1, x.2.1) = v := by
    ext (i | j) <;> rfl
  rw [hxv] at hT
  refine ⟨w, hT ▸ hw, ?_⟩
  rw [inner_lastVec, hw1]
  exact one_ne_zero

/-- **The normal plane of a point without critical point of the last time does not contain the
last basis vector.** -/
theorem IsRegular.toFun_zero_apply_ne (h : IsRegular σ.toPBordSimplex) (s : ExtSimplex l)
    (v : fibre σ.M s) :
    ((σ.framing s).toFun v 0).1 (lastVec r (e + n)) ≠ lastVec r (e + n) := by
  obtain ⟨w, hw, hw0⟩ := h.exists_mem_tangentSpace s v.2
  exact (σ.framing s).toFun_zero_apply_ne v hw hw0

/-- **The normal planes** of a tangle without critical points of the last time. -/
def gaussLast (h : IsRegular σ.toPBordSimplex) :
    C(Labels.points σ.M, RegularPlane (r + e) (lastVec r (e + n))) where
  toFun q := ⟨(σ.framing q.1.2).toFun ⟨q.1.1, q.2⟩ 0, h.toFun_zero_apply_ne _ _⟩
  continuous_toFun :=
    (σ.continuous_framing.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- The plane is the Gauss plane of the fibre. -/
theorem toSubmodule_gaussLast (h : IsRegular σ.toPBordSimplex) (q : Labels.points σ.M) :
    (gaussLast h q).1.toSubmodule =
      (StableFraming.self (EuclideanSpace ℝ (Fin r ⊕ Fin (e + (n + 1))))).gaussPlane
        (fibre σ.M q.1.2) q.1.1 :=
  (σ.framing q.1.2).map_zero ⟨q.1.1, q.2⟩

end TangleGeneral.Slices
