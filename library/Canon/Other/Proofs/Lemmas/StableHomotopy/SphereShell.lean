import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereThom

/-!
# Deformations of the shell

A point of `ℝ^ι ⊕ ℝ^q` has a radius on a frame and an orthogonal part. Two functions of the radius
with values in the interval, read as a new radius and as a last coordinate, move it to a point with
one more coordinate or to infinity. Three deformations of such pairs of functions take the sweep
followed by the lines to the suspension in the last coordinate.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Set Filter
open scoped unitInterval

/-- The interpolation of two parameters of the interval. -/
def interpolate (b u v : I) : I :=
  Set.projIcc 0 1 zero_le_one ((1 - (b : ℝ)) * u + b * v)

/-- At time zero an interpolation is its first parameter. -/
theorem interpolate_zero (u v : I) : interpolate 0 u v = u := by simp [interpolate]

/-- At time one an interpolation is its second parameter. -/
theorem interpolate_one (u v : I) : interpolate 1 u v = v := by simp [interpolate]

/-- The interpolation of a parameter with itself is that parameter. -/
theorem interpolate_self (b u : I) : interpolate b u u = u := by
  simp [interpolate, show (1 - (b : ℝ)) * u + b * u = u by ring]

/-- Interpolation is continuous. -/
theorem continuous_interpolate : Continuous fun p : I × I × I => interpolate p.1 p.2.1 p.2.2 :=
  continuous_projIcc.comp (((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

/-- An interpolation is above every bound of the two parameters. -/
theorem le_interpolate {b u v : I} {x : ℝ} (hu : x ≤ (u : ℝ)) (hv : x ≤ (v : ℝ)) :
    x ≤ (interpolate b u v : ℝ) := by
  have hb := b.2
  have h : (1 - (b : ℝ)) * u + b * v ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hb.1, hb.2, u.2.1, u.2.2, v.2.1, v.2.2]
  simp only [interpolate, Set.projIcc_of_mem _ h]
  nlinarith [hb.1, hb.2]

/-- The radii below a half spread over the interval, the others at its end. -/
def halfRadius (r : ℝ) : I := Set.projIcc 0 1 zero_le_one (2 * r)

/-- Half radii are continuous. -/
theorem continuous_halfRadius : Continuous halfRadius :=
  continuous_projIcc.comp (continuous_const.mul continuous_id)

/-- From a half on, the half radius is one. -/
theorem halfRadius_of_le {r : ℝ} (hr : 1 / 2 ≤ r) : halfRadius r = 1 :=
  Set.projIcc_of_right_le _ (by linarith)

/-- The radius read in the interval. -/
def fullRadius (r : ℝ) : I := Set.projIcc 0 1 zero_le_one (r / (1 + |r|))

/-- Full radii are continuous. -/
theorem continuous_fullRadius : Continuous fullRadius :=
  continuous_projIcc.comp (continuous_id.div (continuous_const.add continuous_abs)
    fun r => by have := abs_nonneg r; positivity)

/-- A radius read in the interval is `r / (1 + r)`. -/
theorem fullRadius_of_nonneg {r : ℝ} (hr : 0 ≤ r) : fullRadius r = shrink r hr := by
  have h : r / (1 + |r|) = r / (1 + r) := by rw [abs_of_nonneg hr]
  exact (congrArg (Set.projIcc 0 1 zero_le_one) h).trans
    (Set.projIcc_val zero_le_one (shrink r hr))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- A vector with its radius on the frame replaced by the length of a parameter. -/
def stretchVector (a : I) (f : Frame ι q) (x : Ambient ι q) : OnePoint (Ambient ι q) :=
  if a = 1 then ∞ else
    ((perp f x + ∑ i, (stretch a * (frameCoord f x i / frameRadius f x)) • f.1 i : Ambient ι q) :
      OnePoint (Ambient ι q))

/-- Before the end a stretched vector is finite. -/
theorem stretchVector_coe {a : I} (ha : a ≠ 1) (f : Frame ι q) (x : Ambient ι q) :
    stretchVector a f x =
      ((perp f x + ∑ i, (stretch a * (frameCoord f x i / frameRadius f x)) • f.1 i : Ambient ι q) :
        OnePoint (Ambient ι q)) := if_neg ha

/-- The direction of a vector on a frame has coordinates of absolute value at most one. -/
theorem abs_frameCoord_div_le (f : Frame ι q) (x : Ambient ι q) (i : ι) :
    |frameCoord f x i / frameRadius f x| ≤ 1 := by
  have h0 : 0 ≤ frameRadius f x := Real.sqrt_nonneg _
  rw [abs_div, abs_of_nonneg h0]
  refine div_le_one_of_le₀ ?_ h0
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ => sq_nonneg (frameCoord f x j)) (Finset.mem_univ i))

/-- A stretched vector has the orthogonal part of the vector. -/
theorem perp_stretch (c : ℝ) (f : Frame ι q) (x : Ambient ι q) :
    perp f (perp f x + ∑ i, (c * (frameCoord f x i / frameRadius f x)) • f.1 i) = perp f x :=
  perp_add_sum f _ (sum_mul_perp f x) _

/-- A stretched vector has the new length on the frame. -/
theorem frameRadius_stretch {c : ℝ} (hc : 0 ≤ c) (f : Frame ι q) (x : Ambient ι q)
    (h : frameRadius f x = 0 → c = 0) :
    frameRadius f (perp f x + ∑ i, (c * (frameCoord f x i / frameRadius f x)) • f.1 i) = c := by
  by_cases hr : frameRadius f x = 0
  · have e : ∀ j, frameCoord f (perp f x) j = 0 := fun j => sum_mul_perp f x j
    simp [frameRadius, h hr, e]
  · have hs : ∑ i, frameCoord f x i ^ 2 = frameRadius f x ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)).symm
    conv_lhs => rw [frameRadius]
    simp only [frameCoord_add_sum f _ (sum_mul_perp f x), mul_pow, div_pow, ← Finset.mul_sum,
      ← Finset.sum_div, hs, div_self (pow_ne_zero 2 hr), mul_one, Real.sqrt_sq hc]

/-- The radius itself gives the vector back. -/
theorem stretchVector_fullRadius (f : Frame ι q) (x : Ambient ι q) :
    stretchVector (fullRadius (frameRadius f x)) f x = (x : OnePoint (Ambient ι q)) := by
  have hr : 0 ≤ frameRadius f x := Real.sqrt_nonneg _
  rw [fullRadius_of_nonneg hr, stretchVector_coe (shrink_ne_one _ hr), stretch_shrink]
  refine congrArg OnePoint.some ?_
  by_cases h : frameRadius f x = 0
  · have hc : ∀ i, frameCoord f x i = 0 := fun i => by
      have h0 := (Real.sqrt_eq_zero (Finset.sum_nonneg fun j _ =>
        sq_nonneg (frameCoord f x j))).1 h
      exact (pow_eq_zero_iff two_ne_zero).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0 i (Finset.mem_univ i))
    simp [perp, hc]
  · simp only [fun i => mul_div_cancel₀ (frameCoord f x i) h]
    simp [perp]

section Continuity

variable {X : Type} [TopologicalSpace X] {A B : X × ℝ → I}

/-- The moved point: the new radius, and the new last coordinate. -/
def shellVector (A B : X × ℝ → I) (p : (X × Frame ι q) × OnePoint (Ambient ι q)) :
    OnePoint (Ambient ι (q + 1)) :=
  OnePoint.elim p.2 ∞ fun x => appendVector q (B (p.1.1, frameRadius p.1.2 x),
    stretchVector (A (p.1.1, frameRadius p.1.2 x)) p.1.2 x)

omit [TopologicalSpace X] in
/-- The moved point of a finite vector. -/
theorem shellVector_coe (A B : X × ℝ → I) (z : X) (f : Frame ι q) (x : Ambient ι q) :
    shellVector A B ((z, f), (x : OnePoint (Ambient ι q))) =
      appendVector q (B (z, frameRadius f x), stretchVector (A (z, frameRadius f x)) f x) := rfl

/-- Stretching is continuous when the parameter is continuous and vanishes with the radius. -/
theorem continuous_stretchVector (hA : Continuous A) (hA0 : ∀ z, A (z, 0) = 0) :
    Continuous fun p : (X × Frame ι q) × Ambient ι q =>
      stretchVector (A (p.1.1, frameRadius p.1.2 p.2)) p.1.2 p.2 := by
  have hfx : Continuous fun p : (X × Frame ι q) × Ambient ι q => (p.1.2, p.2) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hrad : Continuous fun p : (X × Frame ι q) × Ambient ι q => frameRadius p.1.2 p.2 :=
    continuous_frameRadius.comp (f := fun p : (X × Frame ι q) × Ambient ι q => (p.1.2, p.2)) hfx
  have ha : Continuous fun p : (X × Frame ι q) × Ambient ι q =>
      A (p.1.1, frameRadius p.1.2 p.2) :=
    hA.comp ((continuous_fst.comp continuous_fst).prodMk hrad)
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  by_cases h1 : A (p₀.1.1, frameRadius p₀.1.2 p₀.2) = 1
  · intro O hO
    replace hO : O ∈ 𝓝 (∞ : OnePoint (Ambient ι q)) :=
      (show stretchVector (A (p₀.1.1, frameRadius p₀.1.2 p₀.2)) p₀.1.2 p₀.2 = ∞ from if_pos h1) ▸ hO
    obtain ⟨K, ⟨-, hK⟩, hKO⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hO
    obtain ⟨M₁, hM₁⟩ := (isCompact_univ (X := Frame ι q).prod hK).exists_bound_of_continuousOn
      continuous_frameRadius.continuousOn
    refine Filter.mem_map.2 (mem_nhds_iff.2 ⟨{p | max M₁ 0 / (1 + max M₁ 0) <
      (A (p.1.1, frameRadius p.1.2 p.2) : ℝ)}, ?_,
      isOpen_lt continuous_const (continuous_subtype_val.comp ha), ?_⟩)
    · intro p hp
      refine hKO ?_
      by_cases hp1 : A (p.1.1, frameRadius p.1.2 p.2) = 1
      · exact Or.inr (if_pos hp1)
      refine Or.inl ⟨_, fun hy => ?_, (stretchVector_coe hp1 _ _).symm⟩
      have hr := hM₁ (p.1.2, perp p.1.2 p.2 + ∑ i, (stretch (A (p.1.1, frameRadius p.1.2 p.2)) *
        (frameCoord p.1.2 p.2 i / frameRadius p.1.2 p.2)) • p.1.2.1 i) ⟨mem_univ _, hy⟩
      rw [frameRadius_stretch (stretch_nonneg _) _ _ fun h => by rw [h, hA0, stretch_zero],
        Real.norm_eq_abs, abs_of_nonneg (stretch_nonneg _)] at hr
      linarith [lt_stretch (le_max_right M₁ 0) hp1 hp, le_max_left M₁ 0]
    · show max M₁ 0 / (1 + max M₁ 0) < _
      rw [h1, Set.Icc.coe_one, div_lt_one (by positivity)]
      linarith
  have hs : ContinuousAt (fun p : (X × Frame ι q) × Ambient ι q =>
      stretch (A (p.1.1, frameRadius p.1.2 p.2))) p₀ :=
    ((continuous_subtype_val.comp ha).continuousAt.div
      (continuousAt_const.sub (continuous_subtype_val.comp ha).continuousAt) (one_sub_pos h1).ne')
  have hperp : Continuous fun p : (X × Frame ι q) × Ambient ι q => perp p.1.2 p.2 :=
    continuous_perp.comp (f := fun p : (X × Frame ι q) × Ambient ι q => (p.1.2, p.2)) hfx
  have hv : ∀ i, Continuous fun p : (X × Frame ι q) × Ambient ι q => p.1.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hterm : ∀ i, ContinuousAt (fun p : (X × Frame ι q) × Ambient ι q =>
      stretch (A (p.1.1, frameRadius p.1.2 p.2)) *
        (frameCoord p.1.2 p.2 i / frameRadius p.1.2 p.2)) p₀ := by
    intro i
    by_cases hr : frameRadius p₀.1.2 p₀.2 = 0
    · have h0 : stretch (A (p₀.1.1, frameRadius p₀.1.2 p₀.2)) = 0 := by
        rw [hr, hA0, stretch_zero]
      simp only [ContinuousAt, h0, zero_mul]
      refine squeeze_zero_norm (fun p => ?_) (h0 ▸ hs.tendsto)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stretch_nonneg _)]
      exact mul_le_of_le_one_right (stretch_nonneg _) (abs_frameCoord_div_le _ _ i)
    · exact hs.mul ((((continuous_frameCoord i).comp
        (f := fun p : (X × Frame ι q) × Ambient ι q => (p.1.2, p.2)) hfx).continuousAt).div
          hrad.continuousAt hr)
  have hsum : ContinuousAt (fun p : (X × Frame ι q) × Ambient ι q =>
      perp p.1.2 p.2 + ∑ i, (stretch (A (p.1.1, frameRadius p.1.2 p.2)) *
        (frameCoord p.1.2 p.2 i / frameRadius p.1.2 p.2)) • p.1.2.1 i) p₀ :=
    hperp.continuousAt.add
      (tendsto_finsetSum Finset.univ fun i _ => (hterm i).smul (hv i).continuousAt)
  refine (OnePoint.continuous_coe.continuousAt.comp hsum).congr ?_
  filter_upwards [(isOpen_ne.preimage ha).mem_nhds (show _ ≠ _ from h1)] with p hp
  exact (stretchVector_coe hp _ _).symm

/-- The moved point depends continuously on the parameter, the frame and the vector, when far out
either the last coordinate is at an end or the new radius is not less than the old one. -/
theorem continuous_shellVector (hA : Continuous A) (hB : Continuous B)
    (hA0 : ∀ z, A (z, 0) = 0) (R : ℝ)
    (hout : ∀ z r, R ≤ r → 0 ≤ r → B (z, r) = 0 ∨ B (z, r) = 1 ∨ r / (1 + r) ≤ (A (z, r) : ℝ)) :
    Continuous (shellVector (ι := ι) (q := q) A B) := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨z, v⟩
  induction v using OnePoint.rec with
  | coe x =>
    let c : (X × Frame ι q) × Ambient ι q → (X × Frame ι q) × OnePoint (Ambient ι q) :=
      Prod.map id (↑)
    have hc : IsOpenEmbedding c := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    have hg : Continuous (shellVector A B ∘ c) :=
      (continuous_collapseMap (isOpenEmbedding_appendChart q)).comp
        ((hB.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_frameRadius.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).prodMk
            (continuous_stretchVector hA hA0))
    exact (hc.continuousAt_iff (x := (z, x))).1 hg.continuousAt
  | infty =>
    intro O hO
    obtain ⟨K, ⟨-, hK⟩, hKO⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hO
    have hK₂ : IsCompact ((fun w => (splitLast q w).2) '' K) :=
      hK.image (continuous_snd.comp (splitLast q).continuous)
    obtain ⟨M₁, hM₁⟩ := (isCompact_univ (X := Frame ι q).prod hK₂).exists_bound_of_continuousOn
      continuous_frameRadius.continuousOn
    obtain ⟨M₂, hM₂⟩ := (isCompact_univ (X := Frame ι q).prod hK₂).exists_bound_of_continuousOn
      continuous_perp.continuousOn
    let C : Set (Ambient ι q) :=
      Metric.closedBall 0 (M₂ + Fintype.card ι * max (max M₁ R) 0)
    have hC : IsClosed ((↑) '' C : Set (OnePoint (Ambient ι q))) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    refine Filter.mem_map.2 (mem_nhds_iff.2 ⟨univ ×ˢ ((↑) '' C)ᶜ, ?_,
      isOpen_univ.prod hC.isOpen_compl, ⟨mem_univ _, fun h => by simp at h⟩⟩)
    rintro ⟨⟨z', f⟩, w⟩ ⟨-, hw⟩
    refine hKO ?_
    induction w using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      rw [shellVector_coe]
      rcases intervalChart_cases (B (z', frameRadius f x)) with h | h | ⟨τ, hτ⟩
      · exact Or.inr (appendVector_collapse q _ _ (.inl h))
      · exact Or.inr (appendVector_collapse q _ _ (.inr (.inl h)))
      by_cases ha : A (z', frameRadius f x) = 1
      · exact Or.inr (appendVector_collapse q _ _ (.inr (.inr (if_pos ha))))
      rw [← hτ, stretchVector_coe ha, appendVector_chart]
      refine Or.inl ⟨_, fun hy => hw ⟨x, ?_, rfl⟩, rfl⟩
      have hy₂ : (⟨f, perp f x + ∑ i, (stretch (A (z', frameRadius f x)) *
          (frameCoord f x i / frameRadius f x)) • f.1 i⟩ : Frame ι q × Ambient ι q) ∈
            univ ×ˢ ((fun w => (splitLast q w).2) '' K) :=
        ⟨mem_univ _, _, hy, by simp⟩
      have hr := hM₁ _ hy₂
      rw [frameRadius_stretch (stretch_nonneg _) _ _ fun h => by rw [h, hA0, stretch_zero],
        Real.norm_eq_abs, abs_of_nonneg (stretch_nonneg _)] at hr
      have hp := hM₂ _ hy₂
      rw [perp_stretch] at hp
      have hpos : 0 ≤ frameRadius f x := Real.sqrt_nonneg _
      have hle : frameRadius f x ≤ max (max M₁ R) 0 := by
        by_contra hlt
        push Not at hlt
        have hR : R ≤ frameRadius f x :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans hlt.le
        have hM : M₁ ≤ max (max M₁ R) 0 := (le_max_left _ _).trans (le_max_left _ _)
        rcases hout z' _ hR hpos with h | h | h
        · have e := congrArg Subtype.val (hτ.trans h)
          simp only [intervalChart, Set.Icc.coe_zero] at e
          linarith [(orderIsoIooNegOneOne ℝ τ).2.1]
        · have e := congrArg Subtype.val (hτ.trans h)
          simp only [intervalChart, Set.Icc.coe_one] at e
          linarith [(orderIsoIooNegOneOne ℝ τ).2.2]
        · have hge : frameRadius f x ≤ stretch (A (z', frameRadius f x)) := by
            rw [div_le_iff₀ (by linarith)] at h
            rw [stretch, le_div_iff₀ (one_sub_pos ha)]
            linarith
          linarith
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_of_perp f x).trans
        (add_le_add hp (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)))

end Continuity

/-- The parameters of the three deformations: the radius first. -/
def shellRadius : Fin 3 → (I × I) × ℝ → I
  | 0, p => interpolate p.1.1
      (Set.projIcc 0 1 zero_le_one ((2 * (p.1.2 : ℝ) - 1) * halfRadius p.2)) (halfRadius p.2)
  | 1, p => halfRadius p.2
  | 2, p => interpolate p.1.1 (halfRadius p.2) (fullRadius p.2)

/-- The last coordinates of the three deformations. -/
def shellHeight : Fin 3 → (I × I) × ℝ → I
  | 0, p => radial (p.2 + 2 * max (1 - 2 * (p.1.2 : ℝ)) 0)
  | 1, p => interpolate p.1.1 (radial (p.2 + 2 * max (1 - 2 * (p.1.2 : ℝ)) 0)) (σ p.1.2)
  | 2, p => σ p.1.2

/-- The parameters of the deformations are continuous. -/
theorem continuous_shellRadius (j : Fin 3) : Continuous (shellRadius j) := by
  have hb : Continuous fun p : (I × I) × ℝ => p.1.1 := continuous_fst.comp continuous_fst
  have ht : Continuous fun p : (I × I) × ℝ => (p.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hh : Continuous fun p : (I × I) × ℝ => halfRadius p.2 :=
    continuous_halfRadius.comp continuous_snd
  fin_cases j
  · have hl : Continuous fun p : (I × I) × ℝ =>
        Set.projIcc (0 : ℝ) 1 zero_le_one ((2 * (p.1.2 : ℝ) - 1) * halfRadius p.2) :=
      continuous_projIcc.comp (((continuous_const.mul ht).sub continuous_const).mul
        (continuous_subtype_val.comp hh))
    exact continuous_interpolate.comp (hb.prodMk (hl.prodMk hh))
  · exact hh
  · exact continuous_interpolate.comp
      (hb.prodMk (hh.prodMk (continuous_fullRadius.comp continuous_snd)))

/-- The last coordinates of the deformations are continuous. -/
theorem continuous_shellHeight (j : Fin 3) : Continuous (shellHeight j) := by
  have hb : Continuous fun p : (I × I) × ℝ => p.1.1 := continuous_fst.comp continuous_fst
  have ht : Continuous fun p : (I × I) × ℝ => σ p.1.2 :=
    unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)
  have hr : Continuous fun p : (I × I) × ℝ =>
      radial (p.2 + 2 * max (1 - 2 * (p.1.2 : ℝ)) 0) :=
    continuous_projIcc.comp ((continuous_snd.add (continuous_const.mul ((continuous_const.sub
      (continuous_const.mul (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst)))).max continuous_const))).sub continuous_const)
  fin_cases j
  · exact hr
  · exact continuous_interpolate.comp (hb.prodMk (hr.prodMk ht))
  · exact ht

/-- The new radius vanishes with the radius. -/
theorem shellRadius_zero (j : Fin 3) (z : I × I) : shellRadius j (z, 0) = 0 := by
  have h : halfRadius 0 = 0 := by simp [halfRadius]
  have h' : fullRadius 0 = 0 := by simp [fullRadius]
  fin_cases j <;> simp [shellRadius, h, h', interpolate_self]

/-- Far out the last coordinate is at an end or the new radius is not less than the old. -/
theorem shell_out (j : Fin 3) (z : I × I) (r : ℝ) (hr : 3 / 2 ≤ r) (h0 : 0 ≤ r) :
    shellHeight j (z, r) = 0 ∨ shellHeight j (z, r) = 1 ∨
      r / (1 + r) ≤ (shellRadius j (z, r) : ℝ) := by
  have hh : halfRadius r = 1 := halfRadius_of_le (by linarith)
  have hle : r / (1 + r) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  fin_cases j
  · have h : (1 : ℝ) ≤ r + 2 * max (1 - 2 * (z.2 : ℝ)) 0 - 1 / 2 := by
      linarith [le_max_right (1 - 2 * (z.2 : ℝ)) 0]
    exact Or.inr (Or.inl (Set.projIcc_of_right_le zero_le_one h))
  · exact Or.inr (Or.inr (by simp [shellRadius, hh, hle]))
  · refine Or.inr (Or.inr (le_interpolate (by simp [hh, hle]) ?_))
    rw [fullRadius_of_nonneg h0]
    exact le_rfl

/-- At the ends of the time every deformation is at infinity. -/
theorem shellVector_end (j : Fin 3) (b : I) {t : I} (ht : t = 0 ∨ t = 1) (f : Frame ι q)
    (v : OnePoint (Ambient ι q)) :
    shellVector (shellRadius j) (shellHeight j) (((b, t), f), v) = ∞ := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe x =>
    rw [shellVector_coe]
    have hr : 0 ≤ frameRadius f x := Real.sqrt_nonneg _
    refine appendVector_collapse q _ _ ?_
    rcases ht with rfl | rfl
    · have h1 : radial (frameRadius f x + 2) = 1 :=
        Set.projIcc_of_right_le zero_le_one (by linarith)
      fin_cases j <;> refine Or.inr (Or.inl ?_) <;> simp [shellHeight, h1, interpolate_self]
    · by_cases hlt : frameRadius f x < 1 / 2
      · have h1 : radial (frameRadius f x) = 0 :=
          Set.projIcc_of_le_left zero_le_one (by linarith)
        fin_cases j <;> refine Or.inl ?_ <;> simp [shellHeight, h1, interpolate_self]
      · have hh : halfRadius (frameRadius f x) = 1 := halfRadius_of_le (not_lt.1 hlt)
        fin_cases j
        · refine Or.inr (Or.inr (if_pos ?_))
          norm_num [shellRadius, hh, interpolate_self, Set.projIcc]
        · exact Or.inr (Or.inr (if_pos (by simp [shellRadius, hh])))
        · exact Or.inl (by simp [shellHeight])

/-- Consecutive deformations agree where they meet. -/
theorem shellVector_meet (j : Fin 2) (t : I) (f : Frame ι q) (v : OnePoint (Ambient ι q)) :
    shellVector (shellRadius j.castSucc) (shellHeight j.castSucc) (((1, t), f), v) =
      shellVector (shellRadius j.succ) (shellHeight j.succ) (((0, t), f), v) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe x =>
    fin_cases j <;> simp [shellVector_coe, shellRadius, shellHeight, interpolate_zero,
      interpolate_one]

/-- The last deformation ends in the suspension in the last coordinate, reversed. -/
theorem shellVector_last (t : I) (f : Frame ι q) (v : OnePoint (Ambient ι q)) :
    shellVector (shellRadius 2) (shellHeight 2) (((1, t), f), v) = appendVector q (σ t, v) := by
  induction v using OnePoint.rec with
  | infty => exact (appendVector_collapse q _ _ (.inr (.inr rfl))).symm
  | coe x => simp [shellVector_coe, shellRadius, shellHeight, interpolate_one,
      stretchVector_fullRadius]

/-- In the first half of the time the deformations begin with the sweep. -/
theorem shellVector_sweep {t : I} (ht : (t : ℝ) ≤ 1 / 2) (u : I) (hu : (u : ℝ) = 1 - 2 * t)
    (f : Frame ι q) (v : OnePoint (Ambient ι q)) :
    shellVector (shellRadius 0) (shellHeight 0) (((0, t), f), v) = sweepVector ((u, f), v) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe x =>
    have h0 : shellRadius 0 (((0 : I), t), frameRadius f x) = 0 := by
      refine (interpolate_zero _ _).trans (Set.projIcc_of_le_left _ ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (halfRadius _).2.1
    rw [shellVector_coe, sweepVector_coe, h0, stretchVector_coe zero_ne_one, stretch_zero]
    have hmax : max (1 - 2 * (t : ℝ)) 0 = (u : ℝ) := by rw [hu]; exact max_eq_left (by linarith)
    simp [shellHeight, hmax]

/-- In the second half they begin with the lines from the collapse along the direction of the
vector. -/
theorem shellVector_line {t : I} (ht : 1 / 2 ≤ (t : ℝ)) (s : I) (hs : (s : ℝ) = 2 * t - 1)
    (m : ι) (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q) (v : OnePoint (Ambient ι q))
    (hA : ∀ x : Ambient ι q, v = (x : OnePoint (Ambient ι q)) →
      ∀ j, frameRadius f x * A.1 m j = frameCoord f x j) :
    shellVector (shellRadius 0) (shellHeight 0) (((0, t), f), v) =
      lineVector m s (A • f.append) (collapseVector (f, v)) := by
  induction v using OnePoint.rec with
  | infty => exact (lineVector_infty m s _).symm
  | coe x =>
    have hh : shellHeight 0 (((0 : I), t), frameRadius f x) = radial (frameRadius f x) := by
      have : max (1 - 2 * (t : ℝ)) 0 = 0 := max_eq_right (by linarith)
      simp [shellHeight, this]
    rw [shellVector_coe, hh, collapseVector_coe]
    rcases intervalChart_cases (radial (frameRadius f x)) with h | h | ⟨τ, hτ⟩
    · rw [appendVector_collapse q _ _ (.inl h), appendVector_collapse q _ _ (.inl h),
        lineVector_infty]
    · rw [appendVector_collapse q _ _ (.inr (.inl h)), appendVector_collapse q _ _ (.inr (.inl h)),
        lineVector_infty]
    have hr : 1 / 2 < frameRadius f x := by
      by_contra hle
      push Not at hle
      have h0 : radial (frameRadius f x) = 0 := Set.projIcc_of_le_left _ (by linarith)
      have e := congrArg Subtype.val (hτ.trans h0)
      simp only [intervalChart, Set.Icc.coe_zero] at e
      linarith [(orderIsoIooNegOneOne ℝ τ).2.1]
    have hs' : shellRadius 0 (((0 : I), t), frameRadius f x) = s := by
      refine (interpolate_zero _ _).trans ?_
      rw [halfRadius_of_le hr.le, Set.Icc.coe_one, mul_one, ← hs]
      exact Set.projIcc_val _ s
    rw [hs', ← hτ]
    by_cases h1 : s = 1
    · rw [h1, lineVector_one]
      exact appendVector_collapse q _ _ (.inr (.inr (if_pos rfl)))
    rw [stretchVector_coe h1, appendVector_chart, appendVector_chart, lineVector_coe h1]
    refine congrArg OnePoint.some ?_
    have hAm : ∀ j, A.1 m j = frameCoord f x j / frameRadius f x := fun j => by
      rw [← hA x rfl j, mul_div_cancel_left₀ _ (by linarith : frameRadius f x ≠ 0)]
    ext (k | k)
    · simp [splitLast, Frame.smul_coe, Frame.append, hAm, Finset.mul_sum, mul_assoc]
    · induction k using Fin.lastCases <;>
        simp [splitLast, Frame.smul_coe, Frame.append, hAm, Finset.mul_sum, mul_assoc]

/-- A stretched vector depends on the span of the frame only. -/
theorem stretchVector_smul (a : I) (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q)
    (x : Ambient ι q) : stretchVector a (A • f) x = stretchVector a f x := by
  have e : ∀ g : Frame ι q, ∑ i, (stretch a * (frameCoord g x i / frameRadius g x)) • g.1 i =
      (stretch a / frameRadius g x) • (x - perp g x) := fun g => by
    rw [perp, sub_sub_cancel, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; congr 1; ring
  by_cases ha : a = 1
  · simp [stretchVector, ha]
  · rw [stretchVector_coe ha, stretchVector_coe ha, e, e,
      ThomDatum.SphereFibration.frameRadius_smul, ThomDatum.SphereFibration.perp_smul]

/-- A moved point depends on the span of the frame only. -/
theorem shellVector_smul {X : Type} (A B : X × ℝ → I) (g : Matrix.orthogonalGroup ι ℝ) (z : X)
    (f : Frame ι q) (v : OnePoint (Ambient ι q)) :
    shellVector A B ((z, g • f), v) = shellVector A B ((z, f), v) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe x =>
    simp only [shellVector_coe, stretchVector_smul, ThomDatum.SphereFibration.frameRadius_smul]

end StableHomotopy

end Canon

end
