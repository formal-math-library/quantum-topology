import Canon.Published3.Surface.CuspChart
import Canon.Lemmas.TopManifold.DomainImage
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Tests for cusp charts

* The powers of `γ` act on the strip as the integral translations and map its image onto itself;
  two points of the strip have images in one orbit of the group exactly when they differ by an
  integral translation.  So the closed disc without its centre is embedded in the quotient.
* On a surface the image of the open strip is open.
* The group `Γ₁(3)` acting on the upper half-plane, with the cusp at infinity: the horoball above
  the height `c` has the chart `(x, t) ↦ x + i c / t`, which is a cusp chart for the translation by
  one exactly when `1 / 3 < c`.
* The strip `1 ≤ im z < 2` is no neighbourhood of a cusp: it is not closed.
* The square of the translation is no generator of the group of the cusp, so it has no cusp chart
  on a horoball.
-/

namespace Published3.IsCuspChart

open Set Topology

open scoped Pointwise MatrixGroups UpperHalfPlane

section General

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {γ : G}
  {h : ℝ × Ioc (0 : ℝ) 1 → X}

/-- Property. The powers of `γ` act on the strip as the integral translations. -/
theorem apply_add_int (H : IsCuspChart γ h) (x : ℝ) (t : Ioc (0 : ℝ) 1) (n : ℤ) :
    h (x + n, t) = γ ^ n • h (x, t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ), zpow_add, zpow_one, mul_smul, ← ih, ← H.apply_add_one]
    push_cast
    ring_nf
  | pred n ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, mul_smul, ← ih, eq_inv_smul_iff,
      ← H.apply_add_one]
    push_cast
    ring_nf

/-- Property (precise invariance). The powers of `γ` map the image of the strip onto itself. -/
theorem smul_range (H : IsCuspChart γ h) {g : G} (hg : g ∈ Subgroup.zpowers γ) :
    g • range h = range h := by
  have key : ∀ n : ℤ, γ ^ n • range h ⊆ range h := by
    rintro n _ ⟨_, ⟨⟨x, t⟩, rfl⟩, rfl⟩
    exact ⟨(x + n, t), H.apply_add_int x t n⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  exact (key n).antisymm (subset_smul_set_iff.2 (by rw [← zpow_neg]; exact key (-n)))

/-- Property (the punctured disc in the quotient). Two points of the strip have images in one orbit
of the group exactly when an integral translation carries one to the other. -/
theorem exists_smul_eq_iff (H : IsCuspChart γ h) (p q : ℝ × Ioc (0 : ℝ) 1) :
    (∃ g : G, h p = g • h q) ↔ ∃ n : ℤ, p = (q.1 + n, q.2) := by
  constructor
  · rintro ⟨g, hg⟩
    by_cases hγ : g ∈ Subgroup.zpowers γ
    · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
      exact ⟨n, H.isClosedEmbedding.injective (by rw [hg, H.apply_add_int])⟩
    · exact (disjoint_left.1 (H.disjoint_smul g hγ) ⟨_, mem_range_self q, hg.symm⟩
        (mem_range_self p)).elim
  · rintro ⟨n, rfl⟩
    exact ⟨γ ^ n, H.apply_add_int _ _ n⟩

/-- Property. On a surface the image of the open strip `0 < t < 1` is open, so that the image of the
strip is a neighbourhood of the cusp. -/
theorem isOpen_image [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (H : IsCuspChart γ h) :
    IsOpen (h '' {p | (p.2 : ℝ) < 1}) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 < v 1 ∧ v 1 < 1}
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 := by fun_prop
  have hU : IsOpen U := (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
  let f : U → X := fun v => h (v.1 0, ⟨v.1 1, v.2.1, v.2.2.le⟩)
  have hf : Continuous f := H.isClosedEmbedding.continuous.comp (by fun_prop)
  have hi : Function.Injective f := fun v w hvw => by
    have h2 := H.isClosedEmbedding.injective hvw
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [congrArg Prod.fst h2, congrArg (fun p => (p.2 : ℝ)) h2]
  have hopen : IsOpenMap f := TopManifold.isOpenMap_of_injective_of_euclidean_charts
    (fun x => have : Nonempty U := ⟨x⟩
      ⟨hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (fun v : U => v.1), by simp⟩)
    (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) hf hi
  convert hopen.isOpen_range using 1
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    exact ⟨⟨!₂[x, t], t.2.1, ht⟩, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, v.2.2, rfl⟩

end General

section CongruenceSubgroup

open CongruenceSubgroup ModularGroup UpperHalfPlane

/-- The translation by one, as an element of the group `Γ₁(3)`. -/
abbrev translation : Gamma1 3 :=
  ⟨T, (Gamma1_mem 3 T).2 ⟨by simp [coe_T], by simp [coe_T], by simp [coe_T]⟩⟩

private theorem mem_zpowers_iff (g : Gamma1 3) :
    g ∈ Subgroup.zpowers translation ↔ (g : SL(2, ℤ)) 1 0 = 0 := by
  constructor
  · rintro ⟨n, rfl⟩
    simp [coe_T_zpow]
  · intro hc
    obtain ⟨h0, h1, -⟩ := (Gamma1_mem 3 g).1 g.2
    have hd := (g : SL(2, ℤ)).det_coe
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
    refine Subgroup.mem_zpowers_iff.2 ⟨(g : SL(2, ℤ)) 0 1, ?_⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with (⟨ha, hd⟩ | ⟨ha, -⟩)
    · refine Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, ha, hd, hc]
    · rw [ha] at h0
      exact absurd h0 (by decide)

private theorem isClosedEmbedding_of_apply {c : ℝ} (hc : 0 < c) {h : ℝ × Ioc (0 : ℝ) 1 → ℍ}
    (hh : ∀ p, (h p : ℂ) = ⟨p.1, c / p.2⟩) : IsClosedEmbedding h ∧ range h = {z | c ≤ z.im} := by
  have hre : ∀ p, (h p).re = p.1 := fun p => congrArg Complex.re (hh p)
  have him : ∀ p, (h p).im = c / p.2 := fun p => congrArg Complex.im (hh p)
  have hcont : Continuous h := by
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
    rw [show UpperHalfPlane.coe ∘ h = fun p => (p.1 : ℂ) + (c / p.2 : ℝ) * Complex.I from
      funext fun p => (hh p).trans (Complex.mk_eq_add_mul_I _ _)]
    have h2 : Continuous fun p : ℝ × Ioc (0 : ℝ) 1 => c / (p.2 : ℝ) :=
      continuous_const.div (by fun_prop) fun p => p.2.2.1.ne'
    fun_prop
  let f : ℍ → ℝ × Ioc (0 : ℝ) 1 := fun z =>
    (z.re, ⟨min (c / z.im) 1, lt_min (div_pos hc z.im_pos) one_pos, min_le_right _ _⟩)
  have hf : Continuous f := by
    refine UpperHalfPlane.continuous_re.prodMk (Continuous.subtype_mk ?_ _)
    exact (continuous_const.div UpperHalfPlane.continuous_im fun z => z.im_pos.ne').min
      continuous_const
  have hl : Function.LeftInverse f h := fun p => by
    refine Prod.ext (hre p) (Subtype.ext ?_)
    change min (c / (h p).im) 1 = p.2
    rw [him, div_div_cancel₀ hc.ne', min_eq_left p.2.2.2]
  refine ⟨hl.isClosedEmbedding hf hcont, ext fun z => ⟨?_, fun hz => ?_⟩⟩
  · rintro ⟨p, rfl⟩
    rw [mem_ofPred_eq, him, le_div_iff₀ p.2.2.1]
    exact mul_le_of_le_one_right hc.le p.2.2.2
  · refine ⟨(z.re, ⟨c / z.im, div_pos hc z.im_pos, (div_le_one z.im_pos).2 hz⟩),
      UpperHalfPlane.ext ?_⟩
    rw [hh]
    exact Complex.ext rfl (div_div_cancel₀ hc.ne')

private theorem im_smul (g : Gamma1 3) (z : ℍ) : (g • z).im =
    z.im / (((g : SL(2, ℤ)) 1 0 * z.re + (g : SL(2, ℤ)) 1 1) ^ 2 +
      ((g : SL(2, ℤ)) 1 0 * z.im) ^ 2) := by
  change ((g : SL(2, ℤ)) • z).im = _
  rw [ModularGroup.im_smul_eq_div_normSq, denom_apply, Complex.normSq_apply]
  simp [sq]

/-- Example and non-example. In the group `Γ₁(3)`, acting on the upper half-plane, the map
`(x, t) ↦ x + i c / t` onto the horoball `c ≤ im z` is a cusp chart for the translation by one if
and only if `1 / 3 < c`.  The horoball of height `1 / 3` touches its image under
`z ↦ z / (3 z + 1)`. -/
theorem isCuspChart_translation_iff {c : ℝ} (hc : 0 < c) {h : ℝ × Ioc (0 : ℝ) 1 → ℍ}
    (hh : ∀ p, (h p : ℂ) = ⟨p.1, c / p.2⟩) : IsCuspChart translation h ↔ 1 / 3 < c := by
  obtain ⟨he, hr⟩ := isClosedEmbedding_of_apply hc hh
  constructor
  · intro H
    by_contra! hc3
    let g : Gamma1 3 := ⟨⟨!![1, 0; 3, 1], by simp⟩, (Gamma1_mem 3 _).2 (by simp; rfl)⟩
    let z : ℍ := ⟨⟨-1 / 3, 1 / 3⟩, by norm_num⟩
    have hz : z ∈ range h := by
      rw [hr]
      exact hc3
    have hg : g ∉ Subgroup.zpowers translation := by
      rw [mem_zpowers_iff]
      decide
    refine disjoint_left.1 (H.disjoint_smul g hg) (smul_mem_smul_set hz) ?_
    rw [hr, mem_ofPred_eq, im_smul]
    have h1 : ((g : SL(2, ℤ)) 1 0 : ℝ) = 3 := by simp [g]
    have h2 : ((g : SL(2, ℤ)) 1 1 : ℝ) = 1 := by simp [g]
    have h3 : z.re = -1 / 3 := rfl
    have h4 : z.im = 1 / 3 := rfl
    rw [h1, h2, h3, h4]
    norm_num
    exact hc3
  · intro hc3
    refine ⟨he, fun x t => ?_, fun g hg => ?_⟩
    · refine UpperHalfPlane.ext_re_im ?_ ?_
      · change _ = (T • h (x, t)).re
        rw [re_T_smul]
        exact (congrArg Complex.re (hh _)).trans
          (congrArg (· + 1) (congrArg Complex.re (hh (x, t)))).symm
      · change _ = (T • h (x, t)).im
        rw [im_T_smul]
        exact (congrArg Complex.im (hh _)).trans (congrArg Complex.im (hh (x, t))).symm
    · rw [hr, disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hgz
      change c ≤ z.im at hz
      change c ≤ (g • z).im at hgz
      rw [mem_zpowers_iff] at hg
      have h3 : (3 : ℤ) ∣ (g : SL(2, ℤ)) 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ((Gamma1_mem 3 g).1 g.2).2.2
      obtain ⟨k, hk⟩ := h3
      have hk1 : 1 ≤ (k : ℝ) ^ 2 := by
        have : k ≠ 0 := fun h0 => hg (by rw [hk, h0, mul_zero])
        exact_mod_cast Int.add_one_le_iff.2 (sq_pos_of_ne_zero this)
      have hz0 := z.im_pos
      have h9 : 9 * z.im ^ 2 ≤ ((g : SL(2, ℤ)) 1 0 * z.re + (g : SL(2, ℤ)) 1 1) ^ 2 +
          ((g : SL(2, ℤ)) 1 0 * z.im) ^ 2 := by
        rw [hk]
        push_cast
        nlinarith [sq_nonneg (3 * k * z.re + (g : SL(2, ℤ)) 1 1), mul_le_mul_of_nonneg_right hk1
          (sq_nonneg z.im)]
      rw [im_smul, le_div_iff₀ (lt_of_lt_of_le (by positivity) h9)] at hgz
      have h10 : c * (9 * z.im ^ 2) ≤ z.im := (mul_le_mul_of_nonneg_left h9 hc.le).trans hgz
      have h11 : 9 * (c * z.im) ≤ 1 := by
        refine le_of_mul_le_mul_right ?_ hz0
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hz hc.le]

/-- Non-example (no closed subset). The map `(x, t) ↦ x + i (2 - t)` onto the strip `1 ≤ im z < 2`
is an embedding with the other two properties, but its image is not closed: it ends in the surface.
-/
theorem not_isCuspChart_of_isBounded {h : ℝ × Ioc (0 : ℝ) 1 → ℍ}
    (hh : ∀ p, (h p : ℂ) = ⟨p.1, 2 - p.2⟩) : ¬ IsCuspChart translation h := by
  intro H
  let φ : ℝ → ℍ := fun s => ⟨⟨0, max (2 - s) 1⟩, lt_max_of_lt_right one_pos⟩
  have hφ : Continuous φ := by
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
    rw [show UpperHalfPlane.coe ∘ φ = fun s => ((0 : ℝ) : ℂ) + (max (2 - s) 1 : ℝ) * Complex.I from
      funext fun s => Complex.mk_eq_add_mul_I _ _]
    fun_prop
  have h1 : Ioc (0 : ℝ) 1 ⊆ φ ⁻¹' range h := fun s hs => ⟨(0, ⟨s, hs⟩), UpperHalfPlane.ext (by
    rw [hh]
    exact Complex.ext rfl (max_eq_left (by linarith [hs.2])).symm)⟩
  have h2 := (H.isClosedEmbedding.isClosed_range.preimage hφ).closure_subset_iff.2 h1
  rw [closure_Ioc zero_ne_one] at h2
  obtain ⟨p, hp⟩ := h2 ⟨le_rfl, zero_le_one⟩
  have h3 : 2 - (p.2 : ℝ) = max (2 - 0) 1 :=
    (congrArg Complex.im (hh p)).symm.trans (congrArg UpperHalfPlane.im hp)
  rw [sub_zero, max_eq_left one_le_two] at h3
  linarith [p.2.2.1]

/-- Non-example (no generator). The map `(x, t) ↦ 2 x + i / t` onto the horoball `1 ≤ im z` makes
the translation of the strip by one the square of the translation of the horoball, but the horoball
is not precisely invariant under the group of this square. -/
theorem not_isCuspChart_translation_sq {h : ℝ × Ioc (0 : ℝ) 1 → ℍ}
    (hh : ∀ p, (h p : ℂ) = ⟨2 * p.1, 1 / p.2⟩) : ¬ IsCuspChart (translation ^ 2) h := by
  intro H
  have hg : translation ∉ Subgroup.zpowers (translation ^ 2) := by
    rintro ⟨n, hn⟩
    have h1 : (T ^ (2 * n)) 0 1 = T 0 1 := by
      rw [zpow_mul]
      exact congrArg (fun g : Gamma1 3 => (g : SL(2, ℤ)) 0 1) hn
    simp [coe_T_zpow, coe_T] at h1
    omega
  refine disjoint_left.1 (H.disjoint_smul _ hg)
    (smul_mem_smul_set (mem_range_self (0, ⟨1, one_pos, le_rfl⟩)))
    ⟨(1 / 2, ⟨1, one_pos, le_rfl⟩), UpperHalfPlane.ext_re_im ?_ ?_⟩
  · change _ = (T • h _).re
    rw [re_T_smul]
    refine (congrArg Complex.re (hh _)).trans ?_
    rw [show (h (0, ⟨1, one_pos, le_rfl⟩)).re = 2 * 0 from congrArg Complex.re (hh _)]
    norm_num
  · change _ = (T • h _).im
    rw [im_T_smul]
    exact (congrArg Complex.im (hh _)).trans
      (congrArg Complex.im (hh (0, ⟨1, one_pos, le_rfl⟩))).symm

end CongruenceSubgroup

end Published3.IsCuspChart
