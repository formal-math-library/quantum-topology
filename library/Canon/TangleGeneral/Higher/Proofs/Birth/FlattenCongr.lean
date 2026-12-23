import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenTangle
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedCongr

/-!
# Flattenings agreeing over the span of the axis

A flattening keeps the axis coordinate, so flattenings with one magnification and profiles which
agree over the span of the axis of the new boxes pull a tangle with labels back alike.

## Main results

* `TangleGeneral.Higher.moveLabelled_flattenAmbient_congr`: the two tangles are equal.
-/

open Set HigherBord HigherTangle
open TangleGeneral.Generation (AmbientMove positionCoords)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Agree

variable {d l : ℕ} {ax last : Fin d} {g g' : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {Λ Λ' : (Fin (l + 1) → ℝ) → ℝ}

/-- **Flattenings agree where the profiles do**, keeping the axis coordinate. -/
theorem flattenAmbient_apply_eq (hne : ax ≠ last) (hg : ContDiff ℝ ∞ g) (hΛ : ContDiff ℝ ∞ Λ)
    (h0 : ∀ w, 0 ≤ Λ w) (hg' : ContDiff ℝ ∞ g') (hΛ' : ContDiff ℝ ∞ Λ') (h0' : ∀ w, 0 ≤ Λ' w)
    {s : ExtSimplex l} (t : ℝ) {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)}
    (heg : g (v (Sum.inr ax), s.1) = g' (v (Sum.inr ax), s.1)) (heΛ : Λ s.1 = Λ' s.1) :
    ((flattenAmbient hne hg hΛ h0).toFun s t v) (Sum.inr ax) = v (Sum.inr ax) ∧
      (flattenAmbient hne hg hΛ h0).toFun s t v = (flattenAmbient hne hg' hΛ' h0').toFun s t v ∧
      (flattenAmbient hne hg hΛ h0).invFun s t v =
        (flattenAmbient hne hg' hΛ' h0').invFun s t v := by
  have hv : (positionCoords 0 d v).2 ax = v (Sum.inr ax) := rfl
  refine ⟨?_, ?_, ?_⟩
  · show Function.update ((positionCoords 0 d v).2) last _ ax = _
    rw [Function.update_of_ne hne, hv]
  all_goals
    simp [flattenAmbient, AmbientMove.ofCoordinates, unflattenMove, flattenMove, stageProfile,
      stageFactor, hv, heg, heΛ]

end Agree

/-- **Flattenings with profiles agreeing over the span of the axis pull back alike.** -/
theorem moveLabelled_flattenAmbient_congr {k n l : ℕ} {V X : Type} [TopologicalSpace V]
    [TopologicalSpace X] {π : C(X, Plane k n)} {K K' : Fin (k + n) → ℕ} {ax last : Fin (k + n)}
    {g g' : ℝ × (Fin (l + 1) → ℝ) → ℝ} {Λ Λ' : (Fin (l + 1) → ℝ) → ℝ} (hne : ax ≠ last)
    (hg : ContDiff ℝ ∞ g) (hΛ : ContDiff ℝ ∞ Λ) (h0 : ∀ w, 0 ≤ Λ w)
    (hg' : ContDiff ℝ ∞ g') (hΛ' : ContDiff ℝ ∞ Λ') (h0' : ∀ w, 0 ≤ Λ' w)
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l}
    {J : ∀ i, IntSimplex (K' i) l} (α : TwistAction k n V)
    (hJ : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J →
      ((flattenAmbient hne hg hΛ h0).pullback x).2 ∈ boxFamily ρ.I)
    (hcut : (flattenAmbient hne hg hΛ h0).IsCutInto ρ.toPBordSimplex J)
    (hJ' : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J →
      ((flattenAmbient hne hg' hΛ' h0').pullback x).2 ∈ boxFamily ρ.I)
    (hcut' : (flattenAmbient hne hg' hΛ' h0').IsCutInto ρ.toPBordSimplex J)
    (heΛ : ∀ s : ExtSimplex l, Λ s.1 = Λ' s.1)
    (heg : ∀ s : ExtSimplex l, ∀ x ∈ Ioo ((J ax).a 0 s) ((J ax).b (Fin.last _) s),
      g (x, s.1) = g' (x, s.1)) :
    (flattenAmbient hne hg hΛ h0).moveLabelled ρ J hJ hcut
        ((flattenAmbient hne hg hΛ h0).followValue α) =
      (flattenAmbient hne hg' hΛ' h0').moveLabelled ρ J hJ' hcut'
        ((flattenAmbient hne hg' hΛ' h0').followValue α) := by
  have heq := fun (s : ExtSimplex l) (t : ℝ) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))
    (hv : v (Sum.inr ax) ∈ Ioo ((J ax).a 0 s) ((J ax).b (Fin.last _) s)) ↦
      flattenAmbient_apply_eq hne hg hΛ h0 hg' hΛ' h0' t (heg s _ hv) (heΛ s)
  refine AmbientMove.moveLabelled_congr_of_eqOn α hJ hcut hJ' hcut'
    (fun s ↦ {v | v (Sum.inr ax) ∈ Ioo ((J ax).a 0 s) ((J ax).b (Fin.last _) s)})
    (fun s ↦ isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ax)).continuous)
    (fun s v hv ↦ mem_Ioo.2 (hv ax)) (fun s t v hv ↦ ?_) fun s t v hv ↦ (heq s t v hv).2
  show _ ∈ Ioo _ _
  exact ((heq s t v hv).1).symm ▸ hv

end TangleGeneral.Higher
