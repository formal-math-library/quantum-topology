/-
Tests for level-preserving isotopies of homeomorphisms.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Published2.LevelIsotopy
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for level-preserving isotopies

The inverse stages, the equivalence relation, the comparison with `Homeomorph.IsotopicB`, the
Alexander trick, and the Dehn twist of the annulus, which is isotopic to the identity but not
relative to the boundary.
-/

namespace Published2.LevelIsotopyTests

open scoped unitInterval

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

section Properties

/-- A family of maps is an isotopy exactly when every stage has an inverse and both the stages and
their inverses depend continuously on the time and the point together. -/
theorem isLevelIsotopy_iff_exists_inverse {h : I → X → Y} :
    IsLevelIsotopy h ↔ Continuous (fun p : I × X => h p.1 p.2) ∧
      ∃ k : I → Y → X, Continuous (fun p : I × Y => k p.1 p.2) ∧
        ∀ t, Function.LeftInverse (k t) (h t) ∧ Function.RightInverse (k t) (h t) := by
  constructor
  · intro hh
    let H := hh.homeomorph
    have hH : ∀ t x, H (t, x) = (t, h t x) := fun t x => rfl
    have h1 : ∀ t y, (H.symm (t, y)).1 = t := by
      intro t y
      have e : H (H.symm (t, y)) = (t, y) := H.apply_symm_apply _
      exact congrArg Prod.fst e
    refine ⟨continuous_snd.comp hh.continuous, fun t y => (H.symm (t, y)).2,
      continuous_snd.comp H.symm.continuous, fun t => ⟨fun x => ?_, fun y => ?_⟩⟩
    · show (H.symm (t, h t x)).2 = x
      rw [← hH, H.symm_apply_apply]
    · have e : H (H.symm (t, y)) = (t, y) := H.apply_symm_apply _
      have e' : H.symm (t, y) = (t, (H.symm (t, y)).2) := Prod.ext (h1 t y) rfl
      rw [e', hH] at e
      exact congrArg Prod.snd e
  · rintro ⟨hc, k, kc, hk⟩
    let H : I × X ≃ₜ I × Y :=
      { toFun := fun p => (p.1, h p.1 p.2)
        invFun := fun p => (p.1, k p.1 p.2)
        left_inv := fun p => Prod.ext rfl ((hk p.1).1 p.2)
        right_inv := fun p => Prod.ext rfl ((hk p.1).2 p.2)
        continuous_toFun := continuous_fst.prodMk hc
        continuous_invFun := continuous_fst.prodMk kc }
    exact H.isHomeomorph

/-- Every stage of an isotopy is a homeomorphism. -/
theorem isHomeomorph_stage {h : I → X → Y} (hh : IsLevelIsotopy h) (t : I) :
    IsHomeomorph (h t) := by
  obtain ⟨hc, k, kc, hk⟩ := isLevelIsotopy_iff_exists_inverse.1 hh
  let e : X ≃ₜ Y :=
    { toFun := h t
      invFun := k t
      left_inv := (hk t).1
      right_inv := (hk t).2
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := kc.comp (continuous_const.prodMk continuous_id) }
  exact e.isHomeomorph

/-- For a compact `X` and a Hausdorff `Y` a homotopy through bijections is an isotopy. -/
theorem isLevelIsotopy_of_compact [CompactSpace X] [T2Space Y] {h : I → X → Y}
    (hc : Continuous fun p : I × X => h p.1 p.2) (hb : ∀ t, Function.Bijective (h t)) :
    IsLevelIsotopy h := by
  refine isHomeomorph_iff_continuous_bijective.2 ⟨continuous_fst.prodMk hc, ?_, ?_⟩
  · rintro ⟨s, x⟩ ⟨t, y⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact Prod.ext rfl ((hb s).1 e)
  · rintro ⟨t, y⟩
    obtain ⟨x, hx⟩ := (hb t).2 y
    exact ⟨(t, x), Prod.ext rfl hx⟩

/-- Isotopy relative to a subset is an equivalence relation. -/
theorem levelIsotopicRel_equivalence (A : Set X) :
    Equivalence (LevelIsotopicRel A : (X ≃ₜ Y) → (X ≃ₜ Y) → Prop) := by
  refine ⟨fun f => ⟨fun _ => f, ?_, rfl, rfl, fun t => Set.eqOn_refl _ _⟩, ?_, ?_⟩
  · exact ((Homeomorph.refl I).prodCongr f).isHomeomorph
  · rintro f g ⟨h, hh, h0, h1, hA⟩
    refine ⟨fun t => h (σ t), ?_, ?_, ?_, fun t x hx => ?_⟩
    · have e : (fun p : I × X => (p.1, h (σ p.1) p.2)) =
          (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl Y)) ∘
            (fun p : I × X => (p.1, h p.1 p.2)) ∘
              (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl X)) := by
        funext p
        simp
      show IsHomeomorph fun p : I × X => (p.1, h (σ p.1) p.2)
      rw [e]
      exact (Homeomorph.isHomeomorph _).comp (IsHomeomorph.comp hh (Homeomorph.isHomeomorph _))
    · simpa using h1
    · simpa using h0
    · have e1 := hA 1 hx
      rw [h1] at e1
      exact (hA (σ t) hx).trans e1.symm
  · rintro f g k ⟨h, hh, h0, h1, hA⟩ ⟨h', hh', h0', h1', hA'⟩
    refine ⟨fun t x => h' t (g.symm (h t x)), ?_, ?_, ?_, fun t x hx => ?_⟩
    · have e : (fun p : I × X => (p.1, h' p.1 (g.symm (h p.1 p.2)))) =
          (fun p : I × X => (p.1, h' p.1 p.2)) ∘
            ((Homeomorph.refl I).prodCongr g.symm) ∘ (fun p : I × X => (p.1, h p.1 p.2)) := by
        funext p
        simp
      show IsHomeomorph fun p : I × X => (p.1, h' p.1 (g.symm (h p.1 p.2)))
      rw [e]
      exact IsHomeomorph.comp hh' ((Homeomorph.isHomeomorph _).comp hh)
    · funext x
      simp [h0, h0']
    · funext x
      simp [h1, h1']
    · have e1 := hA 1 hx
      rw [h1] at e1
      show h' t (g.symm (h t x)) = f x
      rw [hA t hx, ← e1, g.symm_apply_apply, hA' t hx]

/-- Isotopy is isotopy relative to the empty set. -/
theorem levelIsotopicRel_empty_iff {f g : X ≃ₜ Y} :
    LevelIsotopicRel ∅ f g ↔ LevelIsotopic f g := by
  constructor
  · rintro ⟨h, hh, h0, h1, -⟩
    exact ⟨h, hh, h0, h1⟩
  · rintro ⟨h, hh, h0, h1⟩
    exact ⟨h, hh, h0, h1, fun t => Set.eqOn_empty _ _⟩

/-- Homeomorphisms that are isotopic relative to a subset are isotopic, and agree on the subset. -/
theorem eqOn_of_levelIsotopicRel {A : Set X} {f g : X ≃ₜ Y} (h : LevelIsotopicRel A f g) :
    LevelIsotopic f g ∧ Set.EqOn f g A := by
  obtain ⟨h, hh, h0, h1, hA⟩ := h
  refine ⟨⟨h, hh, h0, h1⟩, fun x hx => ?_⟩
  rw [← h1]
  exact (hA 1 hx).symm

/-- Isotopic homeomorphisms are isotopic in the weaker sense of `Homeomorph.IsotopicB`. -/
theorem isotopicB_of_levelIsotopic {f g : X ≃ₜ Y} (h : LevelIsotopic f g) : f.IsotopicB g := by
  obtain ⟨h, hh, h0, h1⟩ := h
  refine Homeomorph.isotopic_iff.2 ⟨⟨fun p => h p.1 p.2, continuous_snd.comp hh.continuous⟩,
    fun x => congrFun h0 x, fun x => congrFun h1 x, fun t => isHomeomorph_stage hh t⟩

/-- For a compact `X` and a Hausdorff `Y` isotopy is `Homeomorph.IsotopicB`. -/
theorem levelIsotopic_iff_isotopicB [CompactSpace X] [T2Space Y] {f g : X ≃ₜ Y} :
    LevelIsotopic f g ↔ f.IsotopicB g := by
  refine ⟨isotopicB_of_levelIsotopic, fun h => ?_⟩
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopic_iff.1 h
  exact ⟨fun t x => F (t, x), isLevelIsotopy_of_compact F.continuous fun t => (hF t).bijective,
    funext h0, funext h1⟩

end Properties

section Examples

/-- The factor by which the example below shrinks the vertical line at the distance `u` from the
origin at the time `t`: it is small only for `t` near `u`. -/
noncomputable def factor (t u : ℝ) : ℝ := min 1 (u + |t - u| / u ^ 2)

theorem factor_nonneg {t u : ℝ} (hu : 0 ≤ u) : 0 ≤ factor t u :=
  le_min zero_le_one (by positivity)

theorem factor_pos {t u : ℝ} (hu : 0 < u) : 0 < factor t u :=
  lt_min one_pos (by positivity)

theorem factor_eq_one (t : ℝ) (ht : 0 ≤ t) : ∃ δ > 0, ∀ u, 0 < u → u < δ → factor t u = 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · refine ⟨1, one_pos, fun u hu hu1 => min_eq_left ?_⟩
    have h : |0 - u| / u ^ 2 = u⁻¹ := by
      rw [zero_sub, abs_neg, abs_of_pos hu]
      field_simp
    rw [h]
    have := (one_le_inv₀ hu).2 hu1.le
    linarith
  · refine ⟨min (t / 2) 1, by positivity, fun u hu hu1 => min_eq_left ?_⟩
    have h2 : u < t / 2 := hu1.trans_le (min_le_left _ _)
    have h3 : u < 1 := hu1.trans_le (min_le_right _ _)
    have h4 : 1 ≤ |t - u| / u ^ 2 := by
      rw [le_div_iff₀ (by positivity), abs_of_pos (by linarith)]
      nlinarith
    linarith

/-- A homotopy through homeomorphisms need not be an isotopy: the open right half plane with the
origin has such a homotopy whose inverse stages do not depend continuously on the time and the
point together. -/
theorem exists_homotopy_not_isLevelIsotopy :
    ∃ h : I → {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} → {p : ℝ × ℝ // 0 < p.1 ∨ p = 0},
      Continuous (fun p : I × {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} => h p.1 p.2) ∧
        (∀ t, IsHomeomorph (h t)) ∧ ¬ IsLevelIsotopy h := by
  have hnn : ∀ p : {p : ℝ × ℝ // 0 < p.1 ∨ p = 0}, 0 ≤ p.1.1 := by
    rintro ⟨p, hp | rfl⟩
    · exact hp.le
    · exact le_rfl
  have hmem : ∀ (c : ℝ) (p : {p : ℝ × ℝ // 0 < p.1 ∨ p = 0}),
      0 < p.1.1 ∨ (p.1.1, c * p.1.2) = 0 := by
    rintro c ⟨p, hp | rfl⟩
    · exact Or.inl hp
    · exact Or.inr (by simp)
  let h : I → {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} → {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} := fun t p =>
    ⟨(p.1.1, factor t p.1.1 * p.1.2), hmem _ p⟩
  let k : I → {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} → {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} := fun t p =>
    ⟨(p.1.1, (factor t p.1.1)⁻¹ * p.1.2), hmem _ p⟩
  have hk : ∀ t, Function.LeftInverse (k t) (h t) ∧ Function.RightInverse (k t) (h t) := by
    intro t
    constructor
    · rintro ⟨p, hp | rfl⟩
      · refine Subtype.ext (Prod.ext rfl ?_)
        show (factor t p.1)⁻¹ * (factor t p.1 * p.2) = p.2
        rw [inv_mul_cancel_left₀ (factor_pos hp).ne']
      · exact Subtype.ext (Prod.ext rfl (by simp [h, k]))
    · rintro ⟨p, hp | rfl⟩
      · refine Subtype.ext (Prod.ext rfl ?_)
        show factor t p.1 * ((factor t p.1)⁻¹ * p.2) = p.2
        rw [mul_inv_cancel_left₀ (factor_pos hp).ne']
      · exact Subtype.ext (Prod.ext rfl (by simp [h, k]))
  have hcf : ∀ (t : ℝ) (u : ℝ), 0 < u →
      ContinuousAt (fun q : ℝ × ℝ => factor q.1 q.2) (t, u) := by
    intro t u hu
    unfold factor
    refine continuousAt_const.min (continuousAt_snd.add (ContinuousAt.div ?_ ?_ ?_))
    · fun_prop
    · fun_prop
    · exact (pow_pos hu 2).ne'
  have hc : Continuous (fun p : I × {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} => h p.1 p.2) := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    rw [continuous_iff_continuousAt]
    rintro ⟨t, ⟨p, hp | rfl⟩⟩
    · refine ContinuousAt.mul ?_ (by fun_prop)
      exact ContinuousAt.comp (g := fun q : ℝ × ℝ => factor q.1 q.2)
        (f := fun q : I × {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} => ((q.1 : ℝ), q.2.1.1))
        (hcf t p.1 hp) (by fun_prop)
    · have h0 : Filter.Tendsto (fun q : I × {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} => |q.2.1.2|)
          (nhds (t, ⟨0, Or.inr rfl⟩)) (nhds 0) := by
        have hcont : Continuous fun q : I × {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} => |q.2.1.2| := by
          fun_prop
        simpa using hcont.tendsto (t, ⟨0, Or.inr rfl⟩)
      show Filter.Tendsto _ _ (nhds (factor t (0 : ℝ × ℝ).1 * (0 : ℝ × ℝ).2))
      rw [Prod.snd_zero, mul_zero]
      refine squeeze_zero_norm (fun q => ?_) h0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (factor_nonneg (hnn q.2))]
      exact mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)
  refine ⟨h, hc, fun t => ?_, fun hh => ?_⟩
  · let e : {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} ≃ₜ {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} :=
      { toFun := h t
        invFun := k t
        left_inv := (hk t).1
        right_inv := (hk t).2
        continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
          rw [continuous_iff_continuousAt]
          rintro ⟨p, hp | rfl⟩
          · refine ContinuousAt.mul (ContinuousAt.inv₀ ?_ (factor_pos hp).ne') (by fun_prop)
            exact ContinuousAt.comp (g := fun q : ℝ × ℝ => factor q.1 q.2)
              (f := fun q : {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} => ((t : ℝ), q.1.1))
              (hcf t p.1 hp) (by fun_prop)
          · obtain ⟨δ, hδ, hδ'⟩ := factor_eq_one t t.2.1
            have hcont : Continuous fun q : {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} => q.1.2 := by fun_prop
            refine hcont.continuousAt.congr ?_
            have hopen : IsOpen {q : {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} | q.1.1 < δ} :=
              isOpen_lt (by fun_prop) continuous_const
            filter_upwards [hopen.mem_nhds (by simpa using hδ)]
            rintro ⟨q, hq | rfl⟩ hqδ
            · rw [hδ' q.1 hq hqδ, inv_one, one_mul]
            · simp }
    exact e.isHomeomorph
  · obtain ⟨-, k', kc, hk'⟩ := isLevelIsotopy_iff_exists_inverse.1 hh
    have hkk : ∀ t y, k' t y = k t y := fun t y => by
      obtain ⟨x, rfl⟩ := (hk t).2.surjective y
      rw [(hk' t).1, (hk t).1]
    let u : ℕ → I := fun n => ⟨1 / ((n : ℝ) + 1), by positivity,
      (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    have hu0 : ∀ n, 0 < (u n : ℝ) := fun n => by
      show 0 < 1 / ((n : ℝ) + 1)
      positivity
    have hut : Filter.Tendsto (fun n => (u n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    let y : ℕ → {p : ℝ × ℝ // 0 < p.1 ∨ p = 0} := fun n => ⟨(u n, u n), Or.inl (hu0 n)⟩
    have hy : Filter.Tendsto (fun n => (u n, y n)) Filter.atTop
        (nhds ((0 : I), (⟨0, Or.inr rfl⟩ : {p : ℝ × ℝ // 0 < p.1 ∨ p = 0}))) := by
      refine Filter.Tendsto.prodMk_nhds ?_ ?_
      · exact tendsto_subtype_rng.2 hut
      · exact tendsto_subtype_rng.2 (hut.prodMk_nhds hut)
    have h1 := (kc.tendsto _).comp hy
    have h2 : Filter.Tendsto (fun n => (k' (u n) (y n)).1.2) Filter.atTop
        (nhds (k' 0 ⟨0, Or.inr rfl⟩).1.2) :=
      ((continuous_snd.comp continuous_subtype_val).tendsto _).comp h1
    have h3 : ∀ n, (k' (u n) (y n)).1.2 = 1 := by
      intro n
      rw [hkk]
      show (factor (u n) (u n))⁻¹ * (u n : ℝ) = 1
      have : factor (u n) (u n) = u n := by
        simp [factor, (u n).2.2]
      rw [this, inv_mul_cancel₀ (hu0 n).ne']
    have h4 : (k' 0 ⟨0, Or.inr rfl⟩).1.2 = 0 := by
      rw [hkk]
      simp [k]
    simp only [h3, h4] at h2
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- The Alexander trick: a homeomorphism of the closed unit ball that fixes the unit sphere
pointwise is isotopic to the identity relative to the sphere. -/
theorem levelIsotopicRel_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1)
    (hf : ∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x) :
    LevelIsotopicRel {x : Metric.closedBall (0 : E) 1 | ‖(x : E)‖ = 1} (Homeomorph.refl _) f := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompactSpace (Metric.closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨F, h0, h1, hF, hs⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one f hf
  exact ⟨fun t x => F (t, x), isLevelIsotopy_of_compact F.continuous fun t => (hF t).bijective,
    funext h0, funext h1, fun t x hx => hs t x hx⟩

/-- The reflection of the line is not isotopic to the identity. -/
theorem not_levelIsotopic_neg_refl : ¬ LevelIsotopic (Homeomorph.neg ℝ) (Homeomorph.refl ℝ) := by
  rintro ⟨h, hh, h0, h1⟩
  have hc : Continuous fun t : I => h t 1 - h t 0 := by
    have := continuous_snd.comp hh.continuous
    exact (this.comp (by fun_prop : Continuous fun t : I => (t, (1 : ℝ)))).sub
      (this.comp (by fun_prop : Continuous fun t : I => (t, (0 : ℝ))))
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hc
    (show (0 : ℝ) ∈ Set.Icc (h 0 1 - h 0 0) (h 1 1 - h 1 0) by simp [h0, h1])
  exact one_ne_zero ((isHomeomorph_stage hh t).injective (sub_eq_zero.1 ht))

/-- The Dehn twist `(z, s) ↦ (z e^{2πis}, s)` of the annulus `S¹ × [0, 1]` fixes the boundary and is
isotopic to the identity, but not relative to the boundary: the image of a radius winds once
around the annulus. -/
theorem exists_not_levelIsotopicRel :
    ∃ f : Circle × I ≃ₜ Circle × I, Set.EqOn f id {p | p.2 = 0 ∨ p.2 = 1} ∧
      LevelIsotopic (Homeomorph.refl _) f ∧
        ¬ LevelIsotopicRel {p | p.2 = 0 ∨ p.2 = 1} (Homeomorph.refl _) f := by
  let f : Circle × I ≃ₜ Circle × I :=
    { toFun := fun p => (p.1 * Circle.exp (2 * Real.pi * p.2), p.2)
      invFun := fun p => (p.1 * (Circle.exp (2 * Real.pi * p.2))⁻¹, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hf : ∀ p, f p = (p.1 * Circle.exp (2 * Real.pi * p.2), p.2) := fun p => rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro ⟨z, s⟩ (rfl | rfl) <;> simp [hf]
  · refine ⟨fun t p => (p.1 * Circle.exp (2 * Real.pi * (t * p.2)), p.2),
      isLevelIsotopy_of_compact (by fun_prop) fun t => ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨z, s⟩ ⟨w, r⟩ e
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      exact Prod.ext (mul_right_cancel e1) rfl
    · rintro ⟨z, s⟩
      exact ⟨(z * (Circle.exp (2 * Real.pi * (t * s)))⁻¹, s), by simp⟩
    · funext p
      simp
    · funext p
      simp [hf]
  · rintro ⟨h, hh, h0, h1, hA⟩
    have hc : Continuous fun q : I × I => (h q.1 (1, q.2)).1 :=
      continuous_fst.comp ((continuous_snd.comp hh.continuous).comp
        (by fun_prop : Continuous fun q : I × I => (q.1, ((1 : Circle), q.2))))
    have key : (Circle.loop 0 0).Homotopic (Circle.loop 0 1) := by
      refine ⟨⟨⟨⟨fun q => (h q.1 (1, q.2)).1, hc⟩, fun s => ?_, fun s => ?_⟩, ?_⟩⟩
      · simp [h0, Circle.loop]
      · simp [h1, Circle.loop, hf, mul_comm]
      · rintro t s (rfl | rfl)
        · have := hA t (show ((1 : Circle), (0 : I)) ∈ {p : Circle × I | p.2 = 0 ∨ p.2 = 1} from
            Or.inl rfl)
          simp [this, Circle.loop]
        · have := hA t (show ((1 : Circle), (1 : I)) ∈ {p : Circle × I | p.2 = 0 ∨ p.2 = 1} from
            Or.inr rfl)
          simp [this, Circle.loop]
    have e : Path.Homotopic.Quotient.mk (Circle.loop 0 0) =
        Path.Homotopic.Quotient.mk (Circle.loop 0 1) := Quotient.sound key
    have e0 := Circle.fundamentalGroupEquiv_loop 0 0
    rw [e, Circle.fundamentalGroupEquiv_loop] at e0
    exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd e0)

end Examples

end Published2.LevelIsotopyTests
