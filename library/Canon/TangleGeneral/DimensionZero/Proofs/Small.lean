import Canon.TangleGeneral.DimensionZero.Proofs.Labelled
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Small configurations

A cut of a finite set of curves in some direction is a part which lies strictly below the other
curves in that direction at every parameter.  A configuration is small when any two of its curves
are separated by a cut.  Small configurations form a subdiagram; as distinct points differ in some
coordinate, every small enough affine piece of a configuration is small, so the small
configurations include at each level by a weak equivalence.

## Main definitions

* `TangleGeneral.DimensionZero.IsCut`, `Labelled.IsSmall`: cuts and small configurations.
* `TangleGeneral.DimensionZero.smallSub d`: the small configurations.

## Main results

* `TangleGeneral.DimensionZero.Labelled.exists_isCut_of_two_le`: in a small configuration every
  part with two or more curves has a proper cut.
* `TangleGeneral.DimensionZero.isWeakEquivalence_smallSub_ι_app`: small configurations suffice.
-/

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (TopologicalSimplex)
open Canon.TopologicalSimplex (affinePoint)

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d q m : ℕ} {K K' : Fin d → SimplexCategory}

/-- In the direction `i` the curves in `A` lie strictly below the other curves of `S`. -/
def IsCut (S : Finset (Curve d q)) (i : Fin d) (A : Finset (Curve d q)) : Prop :=
  A ⊆ S ∧ ∀ a ∈ A, ∀ b ∈ S, b ∉ A → ∀ t, a.toFun t i < b.toFun t i

open Classical in
/-- The curves of a configuration. -/
def Labelled.curves (σ : Labelled K q) : Finset (Curve d q) :=
  σ.points.image Prod.fst

namespace Labelled

variable {σ : Labelled K q}

/-- The curves are those with a cell. -/
theorem mem_curves {c : Curve d q} : c ∈ σ.curves ↔ ∃ p, (c, p) ∈ σ.points := by
  classical
  simp [curves]

/-- Curves which meet are one. -/
theorem curves_eq_of_toFun_eq {a b : Curve d q} (ha : a ∈ σ.curves) (hb : b ∈ σ.curves)
    {t : TopologicalSimplex q} (h : a.toFun t = b.toFun t) : a = b := by
  obtain ⟨p, hp⟩ := mem_curves.1 ha
  obtain ⟨p', hp'⟩ := mem_curves.1 hb
  exact congrArg Prod.fst (σ.eq_of_toFun_eq _ hp _ hp' t h)

/-- The curves of a pullback are the pullbacks of the curves. -/
theorem mem_curves_pull {x : Fin (m + 1) → TopologicalSimplex q} {c' : Curve d m} :
    c' ∈ (σ.pull x).curves ↔ ∃ c ∈ σ.curves, c.pull x = c' := by
  simp only [mem_curves, mem_pull]
  exact ⟨fun ⟨p, c, hc, e⟩ => ⟨c, ⟨p, hc⟩, e⟩, fun ⟨c, ⟨p, hc⟩, e⟩ => ⟨p, c, hc, e⟩⟩

/-- There are as many curves as points. -/
theorem card_curves (σ : Labelled K q) : σ.curves.card = σ.points.card := by
  classical
  exact Finset.card_image_of_injOn fun a ha b hb e =>
    σ.eq_of_toFun_eq a ha b hb (stdSimplex.vertex 0)
      (congrArg (fun c : Curve d q => c.toFun (stdSimplex.vertex 0)) e)

/-- Any two curves are separated by a cut. -/
def IsSmall (σ : Labelled K q) : Prop :=
  ∀ a ∈ σ.curves, ∀ b ∈ σ.curves, a ≠ b →
    ∃ i A, IsCut σ.curves i A ∧ ¬(a ∈ A ↔ b ∈ A)

/-- Pullbacks keep cuts. -/
theorem isSmall_pull (x : Fin (m + 1) → TopologicalSimplex q) (h : σ.IsSmall) :
    (σ.pull x).IsSmall := by
  classical
  intro a' ha' b' hb' hne
  obtain ⟨a, ha, rfl⟩ := mem_curves_pull.1 ha'
  obtain ⟨b, hb, rfl⟩ := mem_curves_pull.1 hb'
  obtain ⟨i, A, ⟨hA, hlt⟩, hsep⟩ := h a ha b hb fun e => hne (e ▸ rfl)
  have hiff : ∀ c ∈ σ.curves, c.pull x ∈ A.image (Curve.pull x) ↔ c ∈ A := fun c hc => by
    refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
    obtain ⟨c', hc', e⟩ := Finset.mem_image.1 h
    obtain rfl := curves_eq_of_toFun_eq hc (hA hc') (t := affinePoint x (stdSimplex.vertex 0))
      (congrArg (fun c : Curve d m => c.toFun (stdSimplex.vertex 0)) e).symm
    exact hc'
  refine ⟨i, A.image (Curve.pull x), ⟨?_, fun c' hc' e' he' hne' t => ?_⟩, ?_⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    exact mem_curves_pull.2 ⟨c, hA hc, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨e, he, rfl⟩ := mem_curves_pull.1 he'
    exact hlt c hc e he (fun h => hne' (Finset.mem_image_of_mem _ h)) _
  · rwa [hiff a ha, hiff b hb]

/-- Relabellings keep cuts. -/
theorem isSmall_reindex (g : K' ⟶ K) (h : σ.IsSmall) : (σ.reindex g).IsSmall := by
  classical
  have hsub : (σ.reindex g).curves ⊆ σ.curves := fun c hc => by
    obtain ⟨p, hp⟩ := mem_curves.1 hc
    obtain ⟨p', hp', -⟩ := mem_reindex.1 hp
    exact mem_curves.2 ⟨p', hp'⟩
  intro a ha b hb hne
  obtain ⟨i, A, ⟨hA, hlt⟩, hsep⟩ := h a (hsub ha) b (hsub hb) hne
  refine ⟨i, A ∩ (σ.reindex g).curves, ⟨Finset.inter_subset_right, fun c hc e he hne' t => ?_⟩,
    ?_⟩
  · exact hlt c (Finset.mem_inter.1 hc).1 e (hsub he)
      (fun h => hne' (Finset.mem_inter.2 ⟨h, he⟩)) t
  · simpa [ha, hb] using hsep

/-- A part with two or more curves of a small configuration has a proper cut. -/
theorem exists_isCut_of_two_le (h : σ.IsSmall) {U : Finset (Curve d q)} (hU : U ⊆ σ.curves)
    (h2 : 2 ≤ U.card) : ∃ i A, IsCut U i A ∧ A.Nonempty ∧ A ≠ U := by
  classical
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.1 h2
  obtain ⟨i, A, ⟨hA, hlt⟩, hsep⟩ := h a (hU ha) b (hU hb) hne
  refine ⟨i, A ∩ U, ⟨Finset.inter_subset_right, fun c hc e he hne' t =>
    hlt c (Finset.mem_inter.1 hc).1 e (hU he) (fun h => hne' (Finset.mem_inter.2 ⟨h, he⟩)) t⟩,
    ?_, ?_⟩
  · by_cases h' : a ∈ A
    · exact ⟨a, Finset.mem_inter.2 ⟨h', ha⟩⟩
    · exact ⟨b, Finset.mem_inter.2 ⟨by_contra fun hb' => hsep (iff_of_false h' hb'), hb⟩⟩
  · intro e
    exact hsep (iff_of_true (Finset.mem_inter.1 (e ▸ ha)).1 (Finset.mem_inter.1 (e ▸ hb)).1)

/-- Configurations with at most one curve are small. -/
theorem isSmall_of_card_le_one (h : σ.points.card ≤ 1) : σ.IsSmall :=
  fun a ha b hb hne =>
    absurd (Finset.card_le_one.1 (σ.card_curves.trans_le h) a ha b hb) hne

end Labelled

/-- The small configurations. -/
def smallSub (d : ℕ) : Local.Sub (labelled d) :=
  Local.Sub.ofMem (fun {_ _} σ => Labelled.IsSmall σ)
    (fun _ _ h => Labelled.isSmall_pull _ h) fun g _ _ h => Labelled.isSmall_reindex g.unop h

/-- The parameters at which the curves keep the strict orders they have at `t₀` form an open
set. -/
theorem Labelled.isOpen_keepsOrder (S : Finset (Curve d q)) (t₀ : TopologicalSimplex q) :
    IsOpen {t | ∀ c ∈ S, ∀ e ∈ S, ∀ i, c.toFun t₀ i < e.toFun t₀ i →
      c.toFun t i < e.toFun t i} := by
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun c _ => isOpen_biInter_finset fun e _ =>
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((continuous_apply i).comp c.continuous_toFun)
        ((continuous_apply i).comp e.continuous_toFun)

/-- A configuration is small on every affine piece of small diameter. -/
theorem Labelled.exists_isSmall_pull {n : ℕ} (σ : Labelled K n) :
    ∃ δ > 0, ∀ (m : ℕ) (x : Fin (m + 1) → TopologicalSimplex n),
      (∀ i j, dist (x i) (x j) < δ) → (σ.pull x).IsSmall := by
  classical
  let S := σ.curves
  let U : TopologicalSimplex n → Set (TopologicalSimplex n) := fun t₀ =>
    {t | ∀ c ∈ S, ∀ e ∈ S, ∀ i, c.toFun t₀ i < e.toFun t₀ i → c.toFun t i < e.toFun t i}
  have hU : ∀ t₀, IsOpen (U t₀) := fun t₀ => Labelled.isOpen_keepsOrder S t₀
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU
    fun t _ => Set.mem_iUnion.2 ⟨t, fun _ _ _ _ _ h => h⟩
  refine ⟨δ, hδ, fun m x hx => ?_⟩
  obtain ⟨t₀, ht₀⟩ := hball (x 0) trivial
  have hin : ∀ z, affinePoint x z ∈ U t₀ := fun z => ht₀ (by
    rw [Metric.mem_ball, Subtype.dist_eq]
    exact (convex_ball (x 0).1 δ).sum_mem (fun k _ => z.2.1 k) z.2.2 fun k _ =>
      Metric.mem_ball.2 (hx k 0))
  intro a' ha' b' hb' hne
  obtain ⟨a, ha, rfl⟩ := Labelled.mem_curves_pull.1 ha'
  obtain ⟨b, hb, rfl⟩ := Labelled.mem_curves_pull.1 hb'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : a.toFun t₀ = b.toFun t₀ =>
    hne (by rw [Labelled.curves_eq_of_toFun_eq ha hb e])
  refine ⟨i, ((Labelled.pull x σ).curves).filter fun c' =>
      ∃ c ∈ S, c.pull x = c' ∧ c.toFun t₀ i ≤ min (a.toFun t₀ i) (b.toFun t₀ i),
    ⟨Finset.filter_subset _ _, fun c' hc' e' he' hn z => ?_⟩, ?_⟩
  · obtain ⟨-, c, hc, rfl, hle⟩ := Finset.mem_filter.1 hc'
    obtain ⟨e, he, rfl⟩ := Labelled.mem_curves_pull.1 he'
    exact hin z c hc e he i (hle.trans_lt (not_le.1 fun h =>
      hn (Finset.mem_filter.2 ⟨he', e, he, rfl, h⟩)))
  · have hiff : ∀ c ∈ S, (∃ e ∈ S, e.pull x = c.pull x ∧
        e.toFun t₀ i ≤ min (a.toFun t₀ i) (b.toFun t₀ i)) ↔
          c.toFun t₀ i ≤ min (a.toFun t₀ i) (b.toFun t₀ i) := fun c hc =>
      ⟨fun ⟨e, he, h, hle⟩ => by
        rwa [← Labelled.curves_eq_of_toFun_eq he hc (t := affinePoint x (stdSimplex.vertex 0))
          (congrArg (fun c : Curve d m => c.toFun (stdSimplex.vertex 0)) h)],
        fun h => ⟨c, hc, rfl, h⟩⟩
    simp only [Finset.mem_filter, ha', hb', true_and, hiff a ha, hiff b hb]
    rcases hi.lt_or_gt with h | h <;>
      simp [min_eq_left h.le, min_eq_right h.le, not_le.2 h]

/-- **Small configurations suffice**: at each level their inclusion is a weak equivalence. -/
theorem isWeakEquivalence_smallSub_ι_app (K : (Fin d → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((smallSub d).ι.app K) :=
  (labelledPullback K).isWeakEquivalence_of_local (A := (smallSub d).set K)
    (fun x _ h => Labelled.isSmall_pull x h) fun _ σ =>
      Labelled.exists_isSmall_pull (show Labelled K.unop _ from σ)

end TangleGeneral.DimensionZero
