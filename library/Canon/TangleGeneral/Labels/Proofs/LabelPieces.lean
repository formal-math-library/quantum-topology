import Canon.TangleGeneral.Excision.Proofs.Existence
import Canon.TangleGeneral.Labels.Proofs.LabelModel
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Small pieces of labelled tangles have their labels in one member of a cover

The families of labelled tangles with all labels over a set contain with a family all its pieces.
A labelled tangle has no positions, so over a compact box its points embed in the times, and by a
Lebesgue number its pieces over small boxes have their labels in one member of a given open cover
of the labels.  So a thin labelled tangle, trimmed enough, is in the last stage of the tower over
a subdiagram containing the families labelled in one member of the cover.

## Main results

* `TangleGeneral.Labels.isHereditary_memberLabelSub`.
* `TangleGeneral.Labels.exists_containsPieces_of_cover`: small pieces lie in one member.
* `TangleGeneral.Labels.isTrimmable_of_isThinWindow`: thin members are trimmable.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision TangleGeneral.Excision.CutModel
open CobordismLow (totalSet)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}

/-- The families with all labels over a set contain with a family all its pieces. -/
theorem isHereditary_memberLabelSub (S : Set X) (i : ℕ) :
    IsHereditary (memberLabelSub π S) i := by
  intro d d' L L' v w c hw hv s e z hz
  rw [hw.eq_regrid s] at hz
  change (regridLabels _ _ (v.1 (c s))).label e = some z at hz
  by_cases he : e ∈ timesInside ((labelModel π).base (w.1 s)).lo ((labelModel π).base (w.1 s)).hi
  · exact hv (c s) e z ((label_regridLabels_of_mem _ he).symm.trans hz)
  · exact (Option.some_ne_none z (hz.symm.trans (label_regridLabels_of_notMem _ he))).elim

/-- **Small pieces of a cover.** A member at one parameter has, over all small boxes inside its
box trimmed by one half, its pieces labelled in one member of an open cover of the labels. -/
theorem exists_containsPieces_of_cover {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
    (v : ((labelModel π).diagram.obj d) _⦋0⦌) {ι : Type*} [Nonempty ι] {U : ι → Set X}
    (hU : ∀ a, IsOpen (U a)) (hcov : ⋃ a, U a = univ)
    {Y : Local.Sub (labelModel π).diagram} (hUY : ∀ a, memberLabelSub π (U a) ≤ Y) :
    ∃ δ > 0, ∀ lo hi : Fin (k + n) → ℝ, (∀ j, hi j - lo j ≤ δ) → halfLo v ≤ lo → hi ≤ halfHi v →
      ContainsPieces Y 0 (L := op ⦋0⦌) v lo hi := by
  have hsub : Subsingleton (Canon.TopologicalSimplex (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  let s₀ : Canon.TopologicalSimplex (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len := stdSimplex.vertex 0
  let W := pointsOver (L := op ⦋0⦌) v s₀ (halfLo v) (halfHi v)
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 (isCompact_pointsOver_half v)
  obtain ⟨w, hw, hwv⟩ := v.2.exists_label
  let f : ↥W → X := fun e ↦ (w ⟨(e.1, s₀), mem_iUnion.2 ⟨0, e.2.1⟩⟩).1.1
  have hf : Continuous f := continuous_fst.comp (continuous_subtype_val.comp
    (hw.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)))
  let t : ↥W → Fin (k + n) → ℝ := fun e ↦ e.1.2
  have ht : Continuous t := continuous_subtype_val.snd
  have hinj : Function.Injective t := fun e e' h ↦ Subtype.ext <| Prod.ext
    ((v.2.fst_eq_zero s₀ _ (mem_iUnion.2 ⟨0, e.2.1⟩)).trans
      (v.2.fst_eq_zero s₀ _ (mem_iUnion.2 ⟨0, e'.2.1⟩)).symm) h
  have hemb := ht.isClosedEmbedding hinj
  choose O hO hOU using fun a ↦ hemb.isInducing.isOpen_iff.1 ((hU a).preimage hf)
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_range ht) hO <| by
    rintro _ ⟨e, rfl⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (f e) : f e ∈ ⋃ a, U a)
    exact mem_iUnion.2 ⟨a, (hOU a).symm.subset ha⟩
  refine ⟨ε / 2, half_pos hε, fun lo hi hd hlo hhi d' L' x c hx hbox ↦ ?_⟩
  -- one member for the box
  obtain ⟨a, ha⟩ : ∃ a, ∀ e : ↥W, t e ∈ Icc lo hi → f e ∈ U a := by
    by_cases hne : ∃ e : ↥W, t e ∈ Icc lo hi
    · obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨a, ha⟩ := hleb (t e₀) (mem_range_self e₀)
      refine ⟨a, fun e he ↦ (hOU a).subset (ha ?_)⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hd j, he.1 j, he.2 j, he₀.1 j, he₀.2 j, half_lt_self hε]
    · exact ⟨Classical.arbitrary ι, fun e he ↦ absurd ⟨e, he⟩ hne⟩
  refine hUY a x fun s e z hz ↦ ?_
  rw [hx.eq_regrid s] at hz
  change (regridLabels _ _ (v.1 (c s))).label e = some z at hz
  by_cases he : e ∈ timesInside ((labelModel π).base (x.1 s)).lo ((labelModel π).base (x.1 s)).hi
  · replace hz : (v.1 (c s)).label e = some z := (label_regridLabels_of_mem _ he).symm.trans hz
    rw [Subsingleton.elim (c s) s₀] at hz
    have hu : e ∈ (v.1 s₀).base.union := by
      by_contra h
      exact Option.some_ne_none z (hz.symm.trans (v.2.label_eq_none s₀ e h))
    have hin : e.2 ∈ Icc lo hi :=
      ⟨fun j ↦ (hbox j (Nat.zero_le _) s).1.trans (he j).1.le,
        fun j ↦ (he j).2.le.trans (hbox j (Nat.zero_le _) s).2⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hu
    obtain rfl := Subsingleton.elim β 0
    have heW : e ∈ W := ⟨hβ, hlo.trans hin.1, hin.2.trans hhi⟩
    have h := ha ⟨e, heW⟩ hin
    rw [← Option.some_injective _
      ((hwv ⟨(e, s₀), mem_iUnion.2 ⟨0, hβ⟩⟩).1.symm.trans hz)]
    exact h
  · exact (Option.some_ne_none z (hz.symm.trans (label_regridLabels_of_notMem _ he))).elim

/-- **Excision, at one parameter.** A thin labelled tangle is trimmable into the last stage over
a subdiagram which contains the families labelled in one member of an open cover. -/
theorem isTrimmable_of_isThinWindow {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
    (v : ((labelModel π).diagram.obj d) _⦋0⦌) {ι : Type*} [Nonempty ι] {U : ι → Set X}
    (hU : ∀ a, IsOpen (U a)) (hcov : ⋃ a, U a = univ)
    {Y : Local.Sub (labelModel π).diagram} (hUY : ∀ a, memberLabelSub π (U a) ≤ Y)
    (hthin : IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v)) :
    (trimming (labelModel π)).IsTrimmable (stageTower Y (k + n)) v := by
  obtain ⟨δ, hδ, h⟩ := exists_containsPieces_of_cover v hU hcov hUY
  exact isTrimmable_stageTower v hthin hδ h

end TangleGeneral.Labels
