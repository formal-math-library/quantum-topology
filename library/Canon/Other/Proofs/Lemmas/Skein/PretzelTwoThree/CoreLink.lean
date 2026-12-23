import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TopCurveLink
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.AnnulusLoops
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.DiscShadow

/-!
# Circles round the left puncture in the annulus coordinates

Circles of constant radius in annulus coordinates at the middle height are copies of the left loop
inside the radius of the right puncture and of the outer loop outside. For radii between `2 / 3`
and `8 / 9` their images in the knot complement lie inside the top level.

## Main definitions

* `Canon.PretzelTwoThree.IsCoreRadii`
* `Canon.PretzelTwoThree.coreLink`

## Main results

* `Canon.PretzelTwoThree.mk_coreLink`
* `Canon.PretzelTwoThree.sq_lt_of_mem_image_coreLink`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff
open Canon.Skein Canon.Skein.TwicePuncturedDisc

namespace Canon.PretzelTwoThree

variable {m : ℕ} {c : Fin m → ℝ}

/-- Distinct radii near that of the right puncture. -/
structure IsCoreRadii (c : Fin m → ℝ) : Prop where
  injective : Injective c
  mem : ∀ i, c i ∈ Ioo (2 / 3 : ℝ) (8 / 9)
  ne : ∀ i, c i ≠ 4 / 5

lemma IsCoreRadii.mem_unit (h : IsCoreRadii c) (i : Fin m) : c i ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [(h.mem i).1], by linarith [(h.mem i).2]⟩

/-- A radius gives a closed curve that winds once. -/
lemma IsCoreRadii.isAnnulusLoop (h : IsCoreRadii c) (i : Fin m) :
    IsAnnulusLoop id (fun _ => c i) 1 where
  continuous := continuous_id
  continuous_radius := continuous_const
  add_one t := by simp
  periodic _ := rfl
  radius_mem _ := h.mem_unit i
  avoids _ e := absurd e (h.ne i)

/-- The planar coordinates of the circles. -/
def coreCoord (c : Fin m → ℝ) (i : Fin m) (t : ℝ) : ℝ × ℝ := annulusPoint t (c i)

lemma contDiff_annulusPoint {u r : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hr : ContDiff ℝ ∞ r)
    (h : ∀ t, r t ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ fun t => annulusPoint (u t) (r t) := by
  have hv : ContDiff ℝ ∞ fun t => annulusCoord (u t) (r t) :=
    (Complex.ofRealCLM.contDiff.comp hr).neg.mul
      (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hu)).mul contDiff_const).cexp)
  exact Complex.equivRealProdCLM.contDiff.comp
    ((((contDiff_const (𝕜 := ℝ) (c := (8 : ℂ))).mul hv).sub contDiff_const).mul
      (((contDiff_const (𝕜 := ℝ) (c := (2 : ℂ))).sub hv).inv fun t =>
        two_sub_annulusCoord_ne_zero (h t)))

theorem IsCoreRadii.isDiscLink (h : IsCoreRadii c) :
    IsDiscLink (coreCoord c) fun _ _ => 1 / 2 where
  smooth i := contDiff_annulusPoint contDiff_id contDiff_const fun _ => h.mem_unit i
  smooth_height _ := contDiff_const
  mem i _ := annulusPoint_mem (h.mem_unit i) fun e => absurd e (h.ne i)
  height_mem _ _ := by norm_num
  periodic i t := (annulusPoint_eq_iff (h.mem_unit i) (h.mem_unit i)).2 ⟨rfl, -1, by simp⟩
  periodic_height _ _ := rfl
  injective i j _ _ e _ := by
    obtain ⟨e₁, k, e₂⟩ := (annulusPoint_eq_iff (h.mem_unit i) (h.mem_unit j)).1 e
    exact ⟨h.injective e₁, k, e₂⟩
  immersion i t := deriv_annulusPoint_ne_zero (hasDerivAt_id t) (hasDerivAt_const t (c i))
    (h.mem_unit i) (.inl one_ne_zero)

/-- The vertically framed circles at the middle height. -/
def coreLink (h : IsCoreRadii c) : FramedLink discModel (twicePuncturedDisc × openUnitInterval) :=
  discLink 1 one_ne_zero h.isDiscLink

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The number of the standard loop that a circle is a copy of, as an exponent vector. -/
def coreExponent (r : ℝ) : Fin 3 → ℕ := Pi.single (if r < 4 / 5 then 0 else 2) 1

/-- A simple curve on a circle of the annulus coordinates is the left or the outer loop. -/
lemma mk_flatLift_eq_of_circle {i : Fin m} (h : IsCoreRadii c)
    (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc)
    (hγ : ∀ t, γ t = toDisc (annulusPoint t (c i))) :
    SkeinAlgebra.mk orientation R A γ.flatLift = loopMonomial R A (coreExponent (c i)) := by
  have hloop := h.isAnnulusLoop i
  have hL : loopSign (fun t => punctureDirection notMem_puncture_left (γ t)) = -1 := by
    simp only [hγ]
    exact (loopSign_left_annulusLoop hloop).trans (pow_one _)
  have hR : loopSign (fun t => punctureDirection notMem_puncture_right (γ t)) =
      if c i < 4 / 5 then 1 else -1 := by
    split_ifs with hlt
    · simp only [hγ]
      exact loopSign_right_annulusLoop hloop fun _ => hlt
    · rw [← loopSign_left_eq_right_of_avoids γ.continuous γ.periodic fun t ht => hlt ?_, hL]
      rw [hγ] at ht
      exact ((toDisc_annulusPoint_mem_middleSegment_iff (h.mem_unit i)
        fun e => absurd e (h.ne i)).1 ht).1
  have hnb : ¬γ.BoundsDisc := fun hb => by
    rw [LayeredTriple.loopSign_eq_one_of_boundsDisc
        (continuous_punctureDirection notMem_puncture_left) hb] at hL
    exact absurd hL (by decide)
  obtain ⟨j, hj⟩ := exists_isIsotopic_standardLoop γ hnb
  have hsame : ∀ {a : ℝ} (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc),
      loopSign (fun t => punctureDirection ha (γ t)) =
        loopSign fun t => punctureDirection ha (standardLoop j t) := fun ha => by
    rw [← LayeredTriple.windingSign_flatLift, ← LayeredTriple.windingSign_flatLift]
    exact FramedLink.windingSign_eq_of_isIsotopic
      ((continuous_punctureDirection ha).comp continuous_fst) hj.flatLift
  rw [hsame] at hL hR
  obtain ⟨-, hl, hr, -, -, ho⟩ := LayeredTriple.loopSign_standardLoop
  have hj' : j = if c i < 4 / 5 then 0 else 2 := by
    fin_cases j
    · by_contra hne
      rw [if_neg fun hlt => hne (if_pos hlt).symm] at hR
      exact absurd (hl.symm.trans hR) (by decide)
    · exact absurd (hr.symm.trans hL) (by decide)
    · by_contra hne
      rw [if_pos (by_contra fun hlt => hne (if_neg hlt).symm)] at hR
      exact absurd (ho.symm.trans hR) (by decide)
  rw [coreExponent, ← hj', loopMonomial_single]
  exact SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ hj.flatLift

lemma prod_ofFn_loopMonomial : ∀ {k : ℕ} (f : Fin k → Fin 3 → ℕ),
    (List.ofFn fun i => loopMonomial R A (f i)).prod = loopMonomial R A (∑ i, f i)
  | 0, f => by simp [loopMonomial_zero]
  | k + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_loopMonomial, Fin.sum_univ_succ,
      loopMonomial_add]

lemma sum_coreExponent (h : IsCoreRadii c) :
    ∑ i, coreExponent (c i) = ![(Finset.univ.filter fun i => c i < 4 / 5).card, 0,
      (Finset.univ.filter fun i => 4 / 5 < c i).card] := by
  have hR : ∀ i, 4 / 5 < c i ↔ ¬c i < 4 / 5 := fun i =>
    ⟨fun h' => h'.not_gt, fun h' => lt_of_le_of_ne (not_lt.1 h') (h.ne i).symm⟩
  funext k
  rw [Finset.sum_apply]
  simp only [coreExponent, Pi.single_apply, hR, Finset.card_filter]
  fin_cases k
  · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
  · exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp_all
  · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all

/-- The circles are the monomial in the left and outer loops. -/
theorem mk_coreLink (h : IsCoreRadii c) :
    SkeinAlgebra.mk orientation R A (coreLink h) =
      loopMonomial R A ![(Finset.univ.filter fun i => c i < 4 / 5).card, 0,
        (Finset.univ.filter fun i => 4 / 5 < c i).card] := by
  have hv : (coreLink h).IsVerticallyFramed := fun i t => ⟨1, one_pos, rfl⟩
  have hinj : ∀ i j s t, ((coreLink h).curve i s).1 = ((coreLink h).curve j t).1 →
      i = j ∧ ∃ k : ℤ, t = s + k := fun i j s t e =>
    (coreLink h).isFramedLinkBand.injective i j s t (Prod.ext e rfl)
  obtain ⟨d, hd, hdis⟩ := FramedLink.exists_simpleClosedCurves_of_isVerticallyFramed hv hinj
  rw [SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed orientation R A hv d hd hdis,
    ← sum_coreExponent h, ← prod_ofFn_loopMonomial]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i =>
    mk_flatLift_eq_of_circle R A h (d i) (hd i)))

variable {R A}

/-- The circles lie inside the top level. -/
theorem sq_lt_of_mem_image_coreLink {n : ℤ} (h : IsCoreRadii c) :
    ∀ p ∈ ((coreLink h).map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
      (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv).image,
      (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2 := by
  refine sq_lt_of_mem_image_map fun p hp => ?_
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
  have hr := topRadius_mem
  have hmem := h.isDiscLink.mem i t
  have hz : discToSpace ((coreLink h).curve i t) = (coreCoord c i t, 1 / 2) :=
    discToSpace_spaceToDisc (p := (coreCoord c i t, 1 / 2)) ⟨hmem, by norm_num⟩
  have hs : chordHeight (1 / 2) = 0 := by norm_num [chordHeight]
  erw [hz]
  rw [sideCoord]
  simp only [hs, coreCoord, annulusPoint, ContinuousLinearEquiv.symm_apply_apply]
  have hn : ‖annulusCoord t (c i)‖ = c i := by
    rw [annulusCoord, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (h.mem_unit i).1.le]
  rw [discCoord_discCoordInv (hn.trans_lt (h.mem_unit i).2), hn]
  obtain ⟨h1, h2⟩ := h.mem i
  have h4 : (0 : ℝ) < 4 - 3 * c i := by linarith
  have ha : |annulusHeight (c i)| ≤ 1 / 3 := by
    rw [annulusHeight, abs_div, abs_of_pos h4, div_le_iff₀ h4, abs_le]
    constructor <;> linarith
  have hsq : annulusHeight (c i) ^ 2 ≤ (1 / 3) ^ 2 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  have h5 : (1 / 5 : ℝ) ^ 2 < topRadius ^ 2 := pow_lt_pow_left₀ hr.1 (by norm_num) two_ne_zero
  rw [mul_pow, neg_sq, sq_sqrt (by norm_num)]
  show _ < topRadius ^ 2
  nlinarith

end Canon.PretzelTwoThree

end
