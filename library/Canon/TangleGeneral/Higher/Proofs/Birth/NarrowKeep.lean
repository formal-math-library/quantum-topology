import Canon.TangleGeneral.Generation.Proofs.TurnCells.AmbientMove
import Canon.TangleGeneral.Higher.Proofs.Birth.RowNarrow

/-!
# Narrowed rows keep charts and stars

Families cut down to smaller boxes keep the charts of their members.  So narrowing the rows keeps
charts and, as it keeps the fold, the stars.

## Main results

* `TangleGeneral.Higher.hasMemberCharts_cutDown`: cut-down members keep their charts.
* `TangleGeneral.Higher.IsNarrowing.isStarMember_narrowed_of_charts`: stars are kept.
-/

open Set Filter HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous (Plane markProj simplexMembers)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}

section Charts

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l)
  (J : ∀ i, IntSimplex (K i) l) (hJ : boxFamily J ⊆ boxFamily σ.I)
  (hcut : ∀ i j, ∀ x ∈ σ.M, x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
    x.2.1 i ≤ (J i).b j x.2.2 →
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M) (cutProj 0 (k + (n + 1)) l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient)

/-- Cut-down members keep their charts. -/
theorem hasMemberCharts_cutDown (hc : HasMemberCharts σ.toPBordSimplex p) :
    HasMemberCharts (σ.cutDown J hJ hcut).toPBordSimplex p :=
  fun s ↦ by
    obtain ⟨dom, φ, F, sh, h⟩ := hc s
    let V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin 1 → ℝ)) :=
      (fun z ↦ (Generation.positionCoords 0 (k + (n + 1))).symm (0, z.1)) ⁻¹'
        {v | (fun j ↦ v (Sum.inr j), s) ∈ boxFamily J}
    have hV : IsOpen V := (isOpen_setOf_mem_boxFamily 0 J s).preimage
      ((Generation.positionCoords 0 (k + (n + 1))).symm.continuous.comp
        (continuous_const.prodMk continuous_fst))
    refine ⟨_, φ, F, sh, { h.inter_open hV with mem_iff := fun y t ↦ ?_ }⟩
    refine Iff.trans ?_ ((h.inter_open hV).mem_iff y t)
    show _ ∈ σ.M ∧ (y, s) ∈ boxFamily J ↔ _ ∈ σ.M ∧ _
    exact Iff.rfl

end Charts

namespace IsNarrowing

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l}
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ} {g R : ExtSimplex l → ℝ}
  (h : IsNarrowing p σ.toPBordSimplex c g R) (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i)
  (hR : ExtSimplex.IsSmooth R)

/-- Narrowed members keep their charts. -/
theorem hasMemberCharts_narrowed (hσ : HasMemberCharts σ.toPBordSimplex p) :
    HasMemberCharts (h.narrowed hc hR).toPBordSimplex p :=
  hasMemberCharts_cutDown σ _ (h.boxFamily_subset hc hR) (h.cut_submersive hc hR) hσ

/-- **The members stay stars** when the family has member charts. -/
theorem isStarMember_narrowed_of_charts (hn : 0 < n) (hσ : HasMemberCharts σ.toPBordSimplex p)
    {s : ExtSimplex l} (hs : IsStarMember (simplexMembers σ s)) :
    IsStarMember (simplexMembers (h.narrowed hc hR) s) :=
  h.isStarMember_narrowed hc hR hn hσ (h.hasMemberCharts_narrowed hc hR hσ) hs

end IsNarrowing

end TangleGeneral.Higher
