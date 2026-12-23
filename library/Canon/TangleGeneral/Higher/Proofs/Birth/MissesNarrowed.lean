import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossLeg

/-!
# The labels of the contraction across the axis of a new leg

Where a member has no vertical vector near its axis, a family flattened from it has none at the
sources of a contraction whose rows are within this distance and whose last time is within the
magnified one: the move back keeps the rows, divides the last time by the magnification and keeps
the vertical.  So after a flattened and shrunk family of a new leg has its rows narrowed, the
labels follow the contraction into the boxes squeezed again.

## Main results

* `TangleGeneral.Higher.axisGap_le`: rows and last time within a distance give this gap.
* `TangleGeneral.Higher.fderiv_unflattenMove_lastUnit`: the move back stretches the vertical.
* `TangleGeneral.Higher.missesVertical_flattened`: the labels, from the margins before.
* `TangleGeneral.Higher.missesVertical_shifted`: after flattening onto a shifted profile.
* `TangleGeneral.Higher.missesVertical_shrinkImage`: **the labels at the numbers of a new leg.**
* `TangleGeneral.Higher.missesVertical_birthNarrowStage`: **the labels in the chain.**
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- **Rows and last time within a distance give this gap**, over one axis value. -/
theorem axisGap_le {y a : Fin (k + (n + 1)) → ℝ} {r : ℝ}
    (hX : y (axisDir k n) = a (axisDir k n))
    (hrow : ∀ i, IsNarrowRow k n p i → |y i - a i| ≤ r)
    (hl : |y (Fin.last (k + n)) - a (Fin.last (k + n))| ≤ r) : axisGap p y a ≤ r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hl
  refine max_le ((pi_norm_le_iff_of_nonneg hr).2 fun i ↦ ?_) hl
  by_cases h : HasRow p i
  · have h₁ := Fin.le_def.1 h.1
    have h₂ := h.2
    rw [readRows_apply h _ ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ (by simp only; omega)]
    change |y ⟨k + n + i - ((p : ℕ) + 1), _⟩ - a ⟨k + n + i - ((p : ℕ) + 1), _⟩| ≤ r
    rcases eq_or_lt_of_le h₁ with e | e
    · rw [show (⟨k + n + i - ((p : ℕ) + 1), by omega⟩ : Fin (k + (n + 1))) = axisDir k n from
        Fin.ext (by simp [axisDir]; omega), hX, sub_self, abs_zero]
      exact hr
    · exact hrow _ ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
  · simpa [readRows_of_not_hasRow h] using hr

/-- **The move back stretches the vertical vector.** -/
theorem fderiv_unflattenMove_lastUnit (hn : 1 ≤ n) {g : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {Λ : (Fin (l + 1) → ℝ) → ℝ} {w : Fin (l + 1) → ℝ} (hg : ContDiff ℝ ∞ fun X ↦ g (X, w))
    (y : Fin (k + (n + 1)) → ℝ) :
    DifferentiableAt ℝ
        (fun y ↦ unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (y, w)) y ∧
      fderiv ℝ (fun y ↦ unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (y, w)) y
        (lastUnit k n) = (1 + Λ w)⁻¹ • lastUnit k n := by
  set G := fun y ↦ unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (y, w)
  have hd : DifferentiableAt ℝ G y := differentiableAt_pi.2 fun i ↦ by
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
    · simp only [G, unflattenMove, update_self]
      exact ((((contDiff_apply ℝ ℝ (Fin.last (k + n))).add (contDiff_const.mul
        (hg.comp (contDiff_apply ℝ ℝ (axisDir k n))))).div_const _).differentiable
          (by simp)).differentiableAt
    · simp only [G, unflattenMove, update_of_ne hi]
      exact ((contDiff_apply ℝ ℝ (n := ∞) i).differentiable (by simp)).differentiableAt
  refine ⟨hd, ?_⟩
  rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
  have e : (fun t : ℝ ↦ G (y + t • lastUnit k n)) =
      fun t ↦ G y + t • ((1 + Λ w)⁻¹ • lastUnit k n) := funext fun t ↦ funext fun i ↦ by
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
    · simp [G, unflattenMove, lastUnit, axisDir_ne_last (k := k) hn, div_eq_mul_inv]
      ring
    · simp [G, unflattenMove, lastUnit, hi]
  rw [e]
  exact (CobordismGeneral.Sites.hasDerivAt_add_smul (G y) _ 0).deriv

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K K' K'' : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {τ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K' l}
  {J : ∀ i, IntSimplex (K'' i) l} {T : (Fin (l + 1) → ℝ) → ℝ}
  {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {Λ : (Fin (l + 1) → ℝ) → ℝ}
  {b : ExtSimplex l → ℝ → ℝ}

/-- **The labels follow the contraction of a flattened family**, from the margins before it. -/
theorem missesVertical_flattened (hg : ∀ s : ExtSimplex l, ContDiff ℝ ∞ fun X ↦ g (X, s.1))
    (hb : ∀ s, ContDiff ℝ ∞ (b s)) (h₃ : ∀ s X, 0 < iteratedDeriv 3 (b s) X)
    (hroom : IsAcrossRoom p τ.toPBordSimplex J) (hn : 1 ≤ n)
    (hΛ : ∀ s : ExtSimplex l, 0 ≤ Λ s.1)
    (hτ : ∀ (s : ExtSimplex l) y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔ (y, s) ∈ boxFamily τ.I ∧
      ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (y, s.1), s) ∈ σ.M)
    (haxis : ∀ (s : ExtSimplex l),
      ∀ X ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s),
        ∃ a ∈ foldPoints σ (X, s), (a, s) ∈ Z ∧
          b s X = a (Fin.last (k + n)) + Λ s.1 * (a (Fin.last (k + n)) - g (X, s.1)))
    (hcharts : HasMemberCharts σ p) (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
    (lo hi W eps r : ExtSimplex l → ℝ)
    (hfree : ∀ s, IsFreeNearAxis p σ Z s (r s))
    (hnarrow : ∀ s, IsCrossNarrow p σ Z s (lo s) (hi s) (eps s) (r s))
    (hW : ∀ s, 2 * W s ≤ (1 + Λ s.1) * r s)
    (hsource : ∀ z ∈ acrossSet p τ.M T J,
      ∀ a ∈ foldPoints τ.toPBordSimplex (z.2.1 (axisDir k n), z.2.2),
        (∀ i, i ≠ Fin.last (k + n) → |z.2.1 i - a i| < eps z.2.2) →
          (unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ
            (acrossSource p τ.M T z, z.2.2.1), z.2.2) ∈ Z)
    (hcore : ∀ z ∈ acrossSet p τ.M T J, z.2.1 (axisDir k n) ∈ uIcc (lo z.2.2) (hi z.2.2) ∧
      ∀ a ∈ foldPoints τ.toPBordSimplex (z.2.1 (axisDir k n), z.2.2),
        |z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n))| ≤ W z.2.2 ∧
          ∀ i, IsNarrowRow k n p i → |z.2.1 i - a i| ≤ r z.2.2) :
    MissesVertical p τ T J := by
  have hcτ : HasMemberCharts τ.toPBordSimplex p := fun s ↦
    let ⟨D, ψ, G, sg, g, _⟩ := hroom.exists_chart s
    ⟨D, ψ, G, sg, g⟩
  have hne : axisDir k n ≠ Fin.last (k + n) := axisDir_ne_last (k := k) hn
  set G := fun q : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦
    unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (q.1, q.2.1)
  have hGX : ∀ q, G q (axisDir k n) = q.1 (axisDir k n) := fun q ↦ by simp [G, unflattenMove, hne]
  -- the points which come from the core as near its fold as the margins
  set Z' := {q | ∃ a ∈ foldPoints σ (q.1 (axisDir k n), q.2),
    (a, q.2) ∈ Z ∧ (G q, q.2) ∈ Z ∧ axisGap p (G q) a ≤ r q.2}
  refine missesVertical_of_isFreeNearAxis (Z := Z') hn hcτ hT01 (fun s ↦ max (r s) (W s))
    (fun s ↦ (hfree s).of_map (G := fun y ↦ G (y, s)) (fun y hy ↦ ⟨((hτ s y).1 hy).2,
      (1 + Λ s.1)⁻¹, inv_ne_zero (by linarith [hΛ s]),
      fderiv_unflattenMove_lastUnit hn (hg s) y⟩)
      fun y _ ⟨a', ha', haZ, hyZ, hle⟩ a _ _ _ ↦
        ⟨hyZ, a', by rwa [hGX], haZ, hle⟩) fun z hz ↦ ?_
  obtain ⟨M, dom, φ, F, sh, hM, h, x, hx, he⟩ := exists_isBirthChart_acrossPath hn hz
  obtain ⟨a, ha⟩ : (foldPoints τ.toPBordSimplex (z.2.1 (axisDir k n), z.2.2)).Nonempty := by
    refine ⟨_, hM ((h.mem_iff _ z.2.2).2 ⟨_, hx.1, rfl⟩), h.isFoldTangent_single hn hM hx.1,
      (h.part_axisDir hn hx.1).trans ?_⟩
    rw [← he, ← axisDir_eq_row p (by omega)]
    simpa using (h.acrossPath_axis hn (q := (x, z.2.2.1)) hx).symm
  obtain ⟨hX, hall⟩ := hcore z hz
  obtain ⟨hl, hrow⟩ := hall a ha
  obtain ⟨ha₀, haZ, -⟩ := unflattenMove_mem_foldPoints hg hb h₃ hn hΛ hτ haxis hcharts ha
  obtain ⟨hT₀, hT₁⟩ := hT01 z.2.2
  have hs := acrossSource_eq_update hn hz hcτ ha
  have hsX : acrossSource p τ.M T z (axisDir k n) = z.2.1 (axisDir k n) := by
    simp [hs, hne, ha.2.2]
  have hGa : axisGap p (G (a, z.2.2)) (G (a, z.2.2)) ≤ r z.2.2 :=
    axisGap_le rfl (fun i hi ↦ by simpa using (abs_nonneg _).trans (hrow i hi))
      (by simpa using (hnarrow z.2.2).1.le)
  refine ⟨⟨G (a, z.2.2), by dsimp only; rwa [hsX], haZ, hsource z hz a ha fun i hi' ↦
      (hnarrow z.2.2).abs_sub_lt_flattened hg hb h₃ hroom hn hΛ hτ haxis hcharts (hT01 _) hz hX ha
        hrow ((mul_le_mul_of_nonneg_left hl zero_le_two).trans (hW _)) hi', ?_⟩,
    a, ha, ⟨G (a, z.2.2), by dsimp only; rw [ha.2.2]; exact ha₀, haZ, haZ, hGa⟩,
    axisGap_le ha.2.2.symm (fun i hi ↦ (hrow i hi).trans (le_max_left _ _))
      (hl.trans (le_max_right _ _))⟩
  refine axisGap_le (by simp [hGX, hsX, ha.2.2]) (fun i hi ↦ ?_) ?_
  · have e : G (acrossSource p τ.M T z, z.2.2) i - G (a, z.2.2) i =
        T z.2.2.1 * (z.2.1 i - a i) := by
      simp [G, unflattenMove, hi.ne.2, hs]
    rw [e, abs_mul, abs_of_nonneg hT₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hT₁).trans (hrow i hi)
  · have e : G (acrossSource p τ.M T z, z.2.2) (Fin.last (k + n)) -
        G (a, z.2.2) (Fin.last (k + n)) =
          T z.2.2.1 ^ 2 * (z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n))) /
            (1 + Λ z.2.2.1) := by
      simp only [G, unflattenMove, update_self, hsX, ha.2.2]
      simp only [hs, update_self]
      ring
    rw [e, abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (show 0 < 1 + Λ z.2.2.1 by linarith [hΛ z.2.2]),
      div_le_iff₀ (by linarith [hΛ z.2.2])]
    have := mul_le_of_le_one_left (abs_nonneg (z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n))))
      (pow_le_one₀ hT₀ hT₁ (n := 2))
    nlinarith [hW z.2.2, abs_nonneg (z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n)))]

/-- **The labels after flattening onto a shifted profile and narrowing the rows**, into the boxes
squeezed again. -/
theorem missesVertical_shifted {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    {τ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
    (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (hcτ : HasMemberCharts τ.toPBordSimplex p)
    (C : FoldStar σ) (D : FoldStar τ.toPBordSimplex) {e : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {Λ : (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ) (hΛ : ∀ s : ExtSimplex l, 0 ≤ Λ s.1)
    (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
    (hτ : ∀ (s : ExtSimplex l) y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔ (y, s) ∈ boxFamily τ.I ∧
      ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n)) (C.shiftedLevel e) Λ
        (y, s.1), s) ∈ σ.M)
    (lo hi : ExtSimplex l → ℝ)
    (hlo : ∀ s, lo s = (foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
    (hhi : ∀ s,
      hi s = (foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s)
    (hspan : ∀ s, Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) ⊆
      Icc (lo s) (hi s))
    (hwin : ∀ s, (σ.I (Fin.last (k + n))).a 0 s ≤ (τ.I (Fin.last (k + n))).a 0 s ∧
      (τ.I (Fin.last (k + n))).b (Fin.last _) s ≤ (σ.I (Fin.last (k + n))).b (Fin.last _) s)
    (W eps r gap : ExtSimplex l → ℝ)
    (hgap : ∀ s, IsRowGap σ lo hi s (gap s)) (heps : ∀ s, eps s ≤ gap s)
    (hwidth : ∀ s, (σ.I (Fin.last (k + n))).b (Fin.last _) s -
      (σ.I (Fin.last (k + n))).a 0 s ≤ W s)
    (hW : ∀ s, 2 * W s ≤ (1 + Λ s.1) * r s)
    (hlevel : ∀ s, 12 * W s ≤ (1 + Λ s.1) * ((σ.I (Fin.last (k + n))).b 0 s -
        (σ.I (Fin.last (k + n))).a 0 s) ∧
      12 * W s ≤ (1 + Λ s.1) * ((σ.I (Fin.last (k + n))).b (Fin.last _) s -
        (σ.I (Fin.last (k + n))).a (Fin.last _) s))
    (hfree : ∀ s, IsFreeNearAxis p σ (legCore σ.I) s (r s))
    (hnarrow : ∀ s, IsCrossNarrow p σ (legCore σ.I) s (lo s) (hi s) (eps s) (r s))
    (hrows : ∀ s, ∀ X ∈ foldSet τ.toPBordSimplex s, ∀ i, IsNarrowRow k n p i →
      ∀ v ∈ Ioo ((τ.I i).a 0 s) ((τ.I i).b (Fin.last _) s),
        |v - foldPoint σ (X, s) i| ≤ r s) :
    MissesVertical p τ T (foldIntervals D.toProfile D.isSmooth fun _ ↦ 1) := by
  obtain rfl : lo = fun s ↦ _ := funext hlo
  obtain rfl : hi = fun s ↦ _ := funext hhi
  have hJ := boxFamily_foldIntervals_subset D.toProfile D.isSmooth (fun _ ↦ 1) hn
  refine missesVertical_flattened
    (fun s ↦ hR.contDiff_shiftedLevel.comp (contDiff_id.prodMk contDiff_const))
    (b := fun s ↦ C.shiftedProfile e (Λ s.1) s) (fun s ↦ hR.contDiff_shiftedProfile _ s)
    (fun s ↦ hR.third s _ ⟨hΛ s, le_rfl⟩) (isAcrossRoom_squeezed hn hcτ D) hn hΛ hτ
    (fun s X hX ↦ C.exists_foldPoint_shifted hn hc e Λ (hspan s hX)) hc hT01 _ _ W eps r hfree
    hnarrow hW (fun z hz a ha hnear ↦ unflattenMove_acrossSource_mem_legCore hn hc hcτ hR hΛ hT01
      hτ hspan hwin W gap hgap hwidth hlevel hJ hz ha fun i hi ↦ (hnear i hi).trans_le (heps _))
    fun z hz ↦ ⟨Icc_subset_uIcc (hspan z.2.2 (mem_Ioo.2 (hJ hz.1 (axisDir k n)))), fun a ha ↦ ?_⟩
  obtain ⟨-, -, hai⟩ := foldPoints_shifted hn hc hR hΛ hτ hspan ha
  obtain ⟨h₁, h₂⟩ := hJ hz.1 (Fin.last (k + n))
  obtain ⟨h₃, h₄⟩ := τ.subset_box _ ha.1 (Fin.last (k + n))
  obtain ⟨h₅, h₆⟩ := hwin z.2.2
  dsimp only at h₁ h₂ h₃ h₄
  refine ⟨(abs_le.2 ⟨by linarith, by linarith⟩).trans (hwidth _), fun i hi ↦ ?_⟩
  rw [hai i hi.ne.2]
  exact hrows _ _ ⟨a, ha⟩ i hi _ (mem_Ioo.2 (hJ hz.1 i))

section Leg

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {U : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (r : (U : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (U : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (U : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (U : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)
  (flat : SmoothMargins (U : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (U : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})
  (α : TwistAction k (n + 1) V)

/-- **The labels of the contraction across the axis of a new leg**: of a part of a flattened and
shrunk family with rows in the narrowed intervals, into its boxes squeezed again. -/
theorem missesVertical_shrinkImage {L : SimplexCategoryᵒᵖ} (z : (U : SSet).obj L)
    {τ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len}
    (hcτ : HasMemberCharts τ.toPBordSimplex p) (D : FoldStar τ.toPBordSimplex)
    (hM : ∀ x, x ∈ τ.M ↔ x ∈ (shrinkImage r hfold hn hcharts hdown flat hflat α (fun _ ↦ 1) z).M ∧
      x.2 ∈ boxFamily τ.I)
    (hends : ∀ i, axisDir k n ≤ i → ∀ s, (reachedEnd r hfold z i).a 0 s ≤ (τ.I i).a 0 s ∧
      (τ.I i).b (Fin.last _) s ≤ (reachedEnd r hfold z i).b (Fin.last _) s)
    (hI : ∀ i, i < axisDir k n → ∀ j s, ∃ c,
      (narrowIntervals p (reachedFamily r z).I (isSmooth_legCentre r hfold hn hcharts hdown z)
          (isSmooth_legRate r hfold hn hcharts z)
          (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i).a c s ≤ (τ.I i).a j s ∧
        (τ.I i).b j s ≤ (narrowIntervals p (reachedFamily r z).I
          (isSmooth_legCentre r hfold hn hcharts hdown z)
          (isSmooth_legRate r hfold hn hcharts z)
          (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i).b c s)
    {T : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hT01 : ∀ s : ExtSimplex L.unop.len, T s.1 ∈ Icc (0 : ℝ) 1) :
    MissesVertical p τ T (foldIntervals D.toProfile D.isSmooth fun _ ↦ 1) := by
  have hτ := unflattenMove_mem_iff_of_shrinkImage r hfold hn hcharts hdown flat hflat α z hM
    (boxFamily_subset_reachedEnd r hfold hn hcharts hdown z hends hI)
  have hspan : ∀ s, Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) ⊆
      Icc ((spanStart r hfold hn).value z s) ((spanEnd r hfold hn).value z s) :=
    fun s x hx ↦ ⟨(hends _ le_rfl s).1.trans hx.1.le, hx.2.le.trans (hends _ le_rfl s).2⟩
  exact missesVertical_shifted hn (hcharts z) hcτ (hfold z).some D
    (isShiftRoom_legShift r hfold hn hcharts hdown flat hflat z)
    (fun s ↦ ((legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2 s.1).le)
    hT01 hτ ((spanStart r hfold hn).value z) ((spanEnd r hfold hn).value z) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hspan (fun s ↦ last_window_subset r hfold hn z (hends _ (Fin.le_last _) s))
    ((legSetting r hfold hn hcharts).width.value z) ((legEps r hfold hn hcharts).value z)
    ((legNear r hfold hn hcharts).value z) ((rowGapValue r hfold hn hcharts).value z)
    (fun s ↦ (gapMargins r hfold hn hcharts).allows_choice z s)
    (fun s ↦ div_le_self (rowGapValue_pos r hfold hn hcharts z s).le (by norm_num))
    (fun _ ↦ le_rfl) (fun s ↦ two_mul_width_le r hfold hn hcharts hdown flat hflat z s)
    (fun s ↦ legMagnification_twelfth r hfold hn hcharts hdown flat hflat z s)
    (fun s ↦ (legNear_spec r hfold hn hcharts z s).2.1)
    (fun s ↦ (legNear_spec r hfold hn hcharts z s).2.2.1)
    fun s Y hY i hi v hv ↦ abs_sub_fold_le_legNear r hfold hn hcharts hdown flat hflat z hτ hspan
      (hends _ (Fin.le_last _)) hI s Y hY i hi (Ioo_subset_Icc_self hv)

end Leg

section Chain

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (flat : SmoothMargins (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
  (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})
  (C : NarrowChoice (stageEnd T (birthHalveStage h hn hπ hB hBP hall T flat hflat)) p)
  (hcentre : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L), C.centre z =
      legCentre (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
        (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
        (hasMemberCharts_birthNewMap h hn hπ _ hB _)
        (descends_birthNewMap h hn hBP hπ _ hB _ hall) z)
  (hrate : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s, C.rate z s =
      (legRate (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
        (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
        (hasMemberCharts_birthNewMap h hn hπ _ hB _)).value z s)

include hcentre hrate in
/-- **The labels in the chain of the new leg**: narrowing about the centres of the leg at its rate
leads to families whose labels follow the contraction into the boxes squeezed again. -/
theorem missesVertical_birthNarrowStage {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    MissesVertical p ((squeezeAgainMap T
        (birthNarrowStage h hn hB hBP _
          (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C)).app L z :
          LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
            (fun i ↦ (d.unop i).len) L.unop.len)
      (acrossScale w)
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
        (hasBirthForm_birthNarrowStage h hn hB hBP _
          (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C) z) := by
  set last := birthNarrowStage h hn hB hBP _
    (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C
  have hval := squeezeAgainMap_birthNarrowStage h hn hπ hB hBP hall T flat hflat C z
  have hcτ := hasMemberCharts_of_hasBirthForm _ (hasBirthForm_squeezeAgainMap T last
    (hasBirthForm_birthNarrowStage h hn hB hBP _
      (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C) z)
  obtain ⟨hM, hbox, hrows⟩ := mem_birthHalveStage_iff h hn hπ hB hBP hall T flat hflat z
  obtain ⟨hM', hends, hI⟩ := narrowed_part _ _ hn _ _ flat hflat (markTwistAction k n) z hM hbox
    hrows (C.isNarrowing_rateAt (fun _ ↦ 1) z) (C.isSmooth_centre z)
    (C.isSmooth_rateAt (fun _ ↦ 1) z) (hcentre z)
    fun s ↦ by simp [NarrowChoice.rateAt, hrate z s, Generation.vertexRamp_one]
  have key := fun D ↦ missesVertical_shrinkImage _ _ hn _ _ flat hflat (markTwistAction k n) z
    (hval ▸ hcτ) D hM' hends (fun i hi j s ↦ ⟨j, hI i hi j s⟩) (T := acrossScale w)
    fun s ↦ acrossScale_mem w s.1
  have hgen : ∀ (τ : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len),
      τ = innerCut (C.image (fun _ ↦ 1) z) (fun _ ↦ 1) → ∀ D : FoldStar τ.toPBordSimplex,
        MissesVertical p τ (acrossScale w) (squeezedEnd τ D) := by
    rintro τ rfl D
    exact key D
  exact hgen _ hval _

end Chain

end TangleGeneral.Higher
