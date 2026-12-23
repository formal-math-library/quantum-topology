import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rounded standard handlebodies

The planar profile of the disc with `g` holes is a constant, the edge, less one bump for each
boundary circle: it is flat over the middle of the disc, near each circle it depends only on the
distance to the centre of that circle, and it is positive exactly inside. The points with squared
height below the profile form a region with smooth boundary, carried diffeomorphically onto the
open standard handlebody of genus `g` by squeezing the height.
-/

noncomputable section

open Set Module
open scoped ContDiff Topology

namespace Canon.HandlebodyProfile

/-- The factor of a boundary circle: positive inside the outer circle, outside a hole. -/
def factor (g : ℕ) : Option (Fin g) → EuclideanSpace ℝ (Fin 3) → ℝ
  | none => fun q => (3 * (g : ℝ) + 2) ^ 2 - (q 0 ^ 2 + q 1 ^ 2)
  | some i => fun q => (q 0 - 3 * ((i : ℕ) + 1)) ^ 2 + q 1 ^ 2 - 1

/-- The bump: flat at zero and increasing after it. -/
def bump (t : ℝ) : ℝ := expNegInvGlue (expNegInvGlue t)

/-- The value of the bump at one. -/
def edge : ℝ := bump 1

/-- The profile: the edge less a bump in a thin collar of each circle. -/
def profile (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  edge - ∑ k, bump (1 - 2 * factor g k q)

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump := expNegInvGlue.contDiff.comp expNegInvGlue.contDiff

/-- The bump is nowhere negative. -/
theorem bump_nonneg (t : ℝ) : 0 ≤ bump t := expNegInvGlue.nonneg _

/-- The bump vanishes up to zero. -/
theorem bump_of_nonpos {t : ℝ} (h : t ≤ 0) : bump t = 0 :=
  expNegInvGlue.zero_of_nonpos (expNegInvGlue.zero_of_nonpos h).le

/-- The bump is positive after zero. -/
theorem bump_pos {t : ℝ} (h : 0 < t) : 0 < bump t :=
  expNegInvGlue.pos_of_pos (expNegInvGlue.pos_of_pos h)

/-- The edge is positive. -/
theorem edge_pos : 0 < edge := bump_pos one_pos

/-- The derivative of the flat function at a positive point is positive. -/
theorem deriv_expNegInvGlue_pos {t : ℝ} (h : 0 < t) : 0 < deriv expNegInvGlue t := by
  have e : expNegInvGlue =ᶠ[𝓝 t] fun x => Real.exp (-x⁻¹) :=
    (eventually_gt_nhds h).mono fun x hx => by simp [expNegInvGlue, not_le.2 hx]
  have hd : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    simpa using (hasDerivAt_inv h.ne').neg.exp
  rw [e.deriv_eq, hd.deriv]
  exact mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos h 2))

/-- The derivative of the bump at a positive point is positive. -/
theorem deriv_bump_pos {t : ℝ} (h : 0 < t) : 0 < deriv bump t := by
  have hd : Differentiable ℝ expNegInvGlue := expNegInvGlue.contDiff.differentiable
      (n := 1) one_ne_zero
  show 0 < deriv (expNegInvGlue ∘ expNegInvGlue) t
  rw [deriv_comp t (hd _) (hd t)]
  exact mul_pos (deriv_expNegInvGlue_pos (expNegInvGlue.pos_of_pos h))
    (deriv_expNegInvGlue_pos h)

/-- The bump increases strictly from zero on. -/
theorem strictMonoOn_bump : StrictMonoOn bump (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_bump.continuous.continuousOn fun t ht =>
    deriv_bump_pos (by simpa using ht)

/-- The bump increases. -/
theorem monotone_bump : Monotone bump := expNegInvGlue.monotone.comp expNegInvGlue.monotone

/-- Each factor is smooth. -/
theorem contDiff_factor (g : ℕ) (k : Option (Fin g)) : ContDiff ℝ ∞ (factor g k) := by
  cases k <;> simp only [factor] <;> fun_prop

/-- The profile is smooth. -/
theorem contDiff_profile (g : ℕ) : ContDiff ℝ ∞ (profile g) :=
  contDiff_const.sub (ContDiff.sum fun k _ =>
    contDiff_bump.comp (contDiff_const.sub (contDiff_const.mul (contDiff_factor g k))))

/-- Two circles are apart: where one factor is less than one half every other is at least one
half. -/
theorem half_le_factor {g : ℕ} {k l : Option (Fin g)} {q : EuclideanSpace ℝ (Fin 3)}
    (hk : factor g k q < 1 / 2) (hkl : k ≠ l) : 1 / 2 ≤ factor g l q := by
  have hb : ∀ i : Fin g, (0 : ℝ) ≤ (i : ℕ) ∧ ((i : ℕ) : ℝ) + 1 ≤ g := fun i =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast i.2⟩
  have key : ∀ (i : Fin g), (q 0 - 3 * ((i : ℕ) + 1)) ^ 2 + q 1 ^ 2 < 3 / 2 →
      q 0 ^ 2 + q 1 ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 - 1 / 2 := fun i hi => by
    obtain ⟨h0, h1⟩ := hb i
    have hu : q 0 - 3 * ((i : ℕ) + 1) ≤ 5 / 4 := by nlinarith [sq_nonneg (q 1)]
    nlinarith [sq_nonneg (q 1), sq_nonneg (q 0 - 3 * ((i : ℕ) + 1) - 5 / 4)]
  cases k with
  | none =>
    cases l with
    | none => exact absurd rfl hkl
    | some j =>
      simp only [factor] at hk ⊢
      by_contra h
      linarith [key j (by linarith [not_le.1 h])]
  | some i =>
    cases l with
    | none =>
      simp only [factor] at hk ⊢
      linarith [key i (by linarith)]
    | some j =>
      simp only [factor] at hk ⊢
      have hij : (1 : ℝ) ≤ (((i : ℕ) : ℝ) - (j : ℕ)) ^ 2 := by
        have h : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
          have : (i : ℕ) ≠ j := fun e => hkl (congrArg some (Fin.ext e))
          omega
        have h' : (1 : ℤ) ≤ (((i : ℕ) : ℤ) - (j : ℕ)) ^ 2 := by
          nlinarith [Int.one_le_abs h, abs_nonneg (((i : ℕ) : ℤ) - (j : ℕ)),
            sq_abs (((i : ℕ) : ℤ) - (j : ℕ))]
        exact_mod_cast h'
      nlinarith [sq_nonneg (2 * q 0 - 3 * ((i : ℕ) + 1) - 3 * ((j : ℕ) + 1)), sq_nonneg (q 1)]

/-- Two circles are apart: where one factor is not positive every other is positive. -/
theorem factor_pos_of_nonpos {g : ℕ} {k l : Option (Fin g)} {q : EuclideanSpace ℝ (Fin 3)}
    (hk : factor g k q ≤ 0) (hkl : k ≠ l) : 0 < factor g l q := by
  linarith [half_le_factor (k := k) (l := l) (q := q) (by linarith) hkl]

/-- Where all factors are at least one half the profile is the edge. -/
theorem profile_eq_edge {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ k, 1 / 2 ≤ factor g k q) : profile g q = edge := by
  rw [profile, Finset.sum_eq_zero fun k _ => bump_of_nonpos (by linarith [h k]), sub_zero]

/-- Near one circle the profile is the edge less the bump of that circle. -/
theorem profile_eq_of_factor_lt {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} {k : Option (Fin g)}
    (hk : factor g k q < 1 / 2) : profile g q = edge - bump (1 - 2 * factor g k q) := by
  rw [profile, Finset.sum_eq_single k (fun l _ hl => bump_of_nonpos
    (by linarith [half_le_factor hk (Ne.symm hl)])) (fun h => absurd (Finset.mem_univ k) h)]

/-- The profile is at most the edge. -/
theorem profile_le_edge (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : profile g q ≤ edge :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => bump_nonneg _)

/-- Where the profile is not negative, no factor is negative. -/
theorem factor_nonneg {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} (h : 0 ≤ profile g q)
    (k : Option (Fin g)) : 0 ≤ factor g k q := by
  by_contra hk
  rw [not_le] at hk
  rw [profile_eq_of_factor_lt (k := k) (by linarith)] at h
  have : bump 1 < bump (1 - 2 * factor g k q) :=
    strictMonoOn_bump (mem_Ici.2 zero_le_one) (mem_Ici.2 (by linarith)) (by linarith)
  rw [edge] at h
  linarith

/-- The profile is positive exactly where all factors are. -/
theorem profile_pos_iff {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} :
    0 < profile g q ↔ ∀ k, 0 < factor g k q := by
  refine ⟨fun h k => lt_of_le_of_ne (factor_nonneg h.le k) fun e => ?_, fun h => ?_⟩
  · rw [profile_eq_of_factor_lt (k := k) (by linarith), ← e] at h
    simp [edge] at h
  · by_cases hs : ∀ k, 1 / 2 ≤ factor g k q
    · rw [profile_eq_edge hs]; exact edge_pos
    · push Not at hs
      obtain ⟨k, hk⟩ := hs
      rw [profile_eq_of_factor_lt hk, sub_pos, edge]
      exact strictMonoOn_bump (mem_Ici.2 (by linarith)) (mem_Ici.2 zero_le_one)
        (by linarith [h k])

/-- The profile depends on the horizontal coordinates alone. -/
theorem profile_congr {g : ℕ} {q q' : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = q' 0)
    (h1 : q 1 = q' 1) : profile g q = profile g q' :=
  congrArg (edge - ·) (Finset.sum_congr rfl fun k _ => by cases k <;> simp [factor, h0, h1])

/-- The profile is non-negative where all factors are. -/
theorem profile_nonneg_of_factor_nonneg {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ k, 0 ≤ factor g k q) : 0 ≤ profile g q := by
  by_cases hs : ∀ k, 1 / 2 ≤ factor g k q
  · rw [profile_eq_edge hs]; exact edge_pos.le
  · push Not at hs
    obtain ⟨k, hk⟩ := hs
    rw [profile_eq_of_factor_lt hk, sub_nonneg, edge]
    exact monotone_bump (by linarith [h k])

/-- Squared height subtracted from the profile. -/
def rounded (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ := profile g q - q 2 ^ 2

/-- The rounded profile is smooth. -/
theorem contDiff_rounded (g : ℕ) : ContDiff ℝ ∞ (rounded g) :=
  (contDiff_profile g).sub (by fun_prop)

/-- The derivative of the rounded profile does not vanish on its zero set. -/
theorem fderiv_rounded_ne_zero {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} (h : rounded g q = 0) :
    fderiv ℝ (rounded g) q ≠ 0 := by
  intro h0
  have hd : ∀ w : EuclideanSpace ℝ (Fin 3), deriv (fun t : ℝ => rounded g (q + t • w)) 0 = 0 :=
    fun w => by
    have e : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have := (((contDiff_rounded g).differentiable (by simp))
        (q + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) e
    simp only [zero_smul, add_zero, h0, zero_apply] at this
    exact this.deriv
  by_cases h2 : q 2 = 0
  · have hp : profile g q = 0 := by simpa [rounded, h2] using h
    obtain ⟨k, hk⟩ : ∃ k, factor g k q = 0 := by
      by_contra hne
      push Not at hne
      exact absurd hp (profile_pos_iff.2 fun k =>
        lt_of_le_of_ne (factor_nonneg hp.ge k) (hne k).symm).ne'
    let w : EuclideanSpace ℝ (Fin 3) :=
      match k with
      | none => !₂[q 0, q 1, 0]
      | some i => !₂[q 0 - 3 * ((i : ℕ) + 1), q 1, 0]
    have hfk : HasDerivAt (fun t : ℝ => factor g k (q + t • w))
        (if k = none then -2 * (3 * (g : ℝ) + 2) ^ 2 else 2) 0 := by
      cases k with
      | none =>
        simp only [factor] at hk
        simp only [factor, w, if_true]
        have e : HasDerivAt (fun t : ℝ => (3 * (g : ℝ) + 2) ^ 2 -
            ((1 + t) ^ 2 * (q 0 ^ 2 + q 1 ^ 2))) (-(2 * (q 0 ^ 2 + q 1 ^ 2))) 0 := by
          simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow 2).mul_const
            (q 0 ^ 2 + q 1 ^ 2)).const_sub ((3 * (g : ℝ) + 2) ^ 2)
        convert e using 1
        · funext t; simp; ring
        · linarith
      | some i =>
        simp only [factor] at hk
        simp only [factor, w, if_false, reduceCtorEq]
        have e : HasDerivAt (fun t : ℝ =>
            (1 + t) ^ 2 * ((q 0 - 3 * ((i : ℕ) + 1)) ^ 2 + q 1 ^ 2) - 1)
            (2 * ((q 0 - 3 * ((i : ℕ) + 1)) ^ 2 + q 1 ^ 2)) 0 := by
          simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow 2).mul_const
            ((q 0 - 3 * ((i : ℕ) + 1)) ^ 2 + q 1 ^ 2)).sub_const 1
        convert e using 1
        · funext t; simp; ring
        · linarith
    have hcur : HasDerivAt (fun t : ℝ => rounded g (q + t • w))
        (2 * deriv bump 1 * (if k = none then -2 * (3 * (g : ℝ) + 2) ^ 2 else 2)) 0 := by
      have hw : w 2 = 0 := by cases k <;> simp [w]
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, factor g k (q + t • w) < 1 / 2 :=
        ((contDiff_factor g k).continuous.comp (by fun_prop)).continuousAt.eventually_lt
          continuousAt_const (by simp [hk])
      have hb : HasDerivAt (fun t : ℝ => edge - bump (1 - 2 * factor g k (q + t • w)))
          (-(deriv bump 1 * -(2 * if k = none then -2 * (3 * (g : ℝ) + 2) ^ 2 else 2))) 0 := by
        refine (HasDerivAt.comp (h₂ := bump) (0 : ℝ) ?_ ((hfk.const_mul 2).const_sub 1)).const_sub _
        simpa [hk] using ((contDiff_bump.differentiable (by simp)) (1 : ℝ)).hasDerivAt
      refine (hb.congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with t ht
      simp [rounded, profile_eq_of_factor_lt ht, h2, hw]
    have := hcur.deriv.symm.trans (hd w)
    rcases mul_eq_zero.1 this with h | h
    · linarith [deriv_bump_pos one_pos]
    · split_ifs at h <;> nlinarith [Nat.cast_nonneg (α := ℝ) g]
  · have e : (fun t : ℝ => rounded g (q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
        fun t => profile g q - (q 2 + t) ^ 2 := by
      funext t
      simp [rounded, profile_congr (g := g) (q := q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (q' := q) (by simp) (by simp)]
    have := hd (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have hder : HasDerivAt (fun t : ℝ => profile g q - (q 2 + t) ^ 2) (-(2 * q 2)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (q 2)).pow 2).const_sub (profile g q)
    rw [e, hder.deriv] at this
    exact h2 (by linarith)

/-- The rounded profile as a function with no critical zero. -/
def regular (g : ℕ) : RegularFunction :=
  ⟨rounded g, contDiff_rounded g, fun _ => fderiv_rounded_ne_zero⟩

/-- Where the rounded profile is not negative the points are bounded. -/
theorem isBounded_rounded_nonneg (g : ℕ) : Bornology.IsBounded {q | 0 ≤ rounded g q} := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := √((3 * g + 2) ^ 2 + edge))).subset fun q hq => ?_
  have hp : q 2 ^ 2 ≤ profile g q := sub_nonneg.1 hq
  have hn := factor_nonneg ((sq_nonneg (q 2)).trans hp) none
  simp only [factor] at hn
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp [Fin.sum_univ_three]
  linarith [profile_le_edge g q]

/-- The zero set of the rounded profile: the boundary surface of genus `g`. -/
abbrev Surface (g : ℕ) : Type := (regular g).ZeroSet

instance (g : ℕ) : CompactSpace (Surface g) :=
  RegularFunction.compactSpace_zeroSet
    ((isBounded_rounded_nonneg g).subset fun _ h => (ge_of_eq h : _))

/-- The open standard handlebody of genus `g` in the coordinates of space. -/
theorem mem_handlebody {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ standardHandlebodyUnion [g] ↔ 0 < profile g p ∧ 0 < p 2 ∧ p 2 < 1 := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 : ‖planeCoord p‖ < 3 * g + 2 ↔ 0 < factor g none p := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), hsq]
    simp [planeCoord_apply, factor, sub_pos]
  have h2 : ∀ i : Fin g, 1 < ‖planeCoord p - 3 * ((i : ℂ) + 1)‖ ↔ 0 < factor g (some i) p :=
    fun i => by
    rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), hsq]
    simp [planeCoord_apply, factor, sub_pos]
  rw [mem_standardHandlebodyUnion, profile_pos_iff, Option.forall]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : (k : ℕ) = 0 := Nat.lt_one_iff.1 k.2
    have hg : [g].get k = g := by simp
    obtain ⟨a, b, c⟩ := hk
    simp only [hk0, Nat.cast_zero, mul_zero, sub_zero, mem_Ioo] at c
    refine ⟨⟨h1.1 (by simpa [hg] using a), fun i => (h2 i).1 ?_⟩, c⟩
    simpa using b (Fin.cast hg.symm i)
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨⟨0, by simp⟩, h1.2 a, fun i => (h2 i).2 (b i), by simpa using c⟩

/-- Squeezing of the height. -/
def squeeze (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, 1 / 2 + q 2 / (2 * √(profile g q))]

/-- The inverse of squeezing. -/
def unsqueeze (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, (2 * p 2 - 1) * √(profile g p)]

/-- Squeezing keeps the profile. -/
theorem profile_squeeze (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    profile g (squeeze g q) = profile g q :=
  profile_congr (by simp [squeeze]) (by simp [squeeze])

/-- Unsqueezing keeps the profile. -/
theorem profile_unsqueeze (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    profile g (unsqueeze g q) = profile g q :=
  profile_congr (by simp [unsqueeze]) (by simp [unsqueeze])

/-- Where the rounded profile is positive, so is the profile. -/
theorem profile_pos_of_rounded_pos {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} (h : 0 < rounded g q) :
    0 < profile g q := by
  unfold rounded at h
  nlinarith [sq_nonneg (q 2)]

/-- Squeezing lands in the handlebody. -/
theorem squeeze_mem {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} (h : 0 < rounded g q) :
    squeeze g q ∈ standardHandlebodyUnion [g] := by
  have hp := profile_pos_of_rounded_pos h
  have hs := Real.sqrt_pos.2 hp
  have ha : |q 2| < √(profile g q) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (sub_pos.1 h)
  rw [mem_handlebody, profile_squeeze]
  have hlt : |q 2 / (2 * √(profile g q))| < 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √(profile g q)), div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hlt
  exact ⟨hp, by simp [squeeze]; linarith, by simp [squeeze]; linarith⟩

/-- Unsqueezing undoes squeezing where the rounded profile is positive. -/
theorem unsqueeze_squeeze {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} (h : 0 < rounded g q) :
    unsqueeze g (squeeze g q) = q := by
  have hs := Real.sqrt_pos.2 (profile_pos_of_rounded_pos h)
  ext i
  fin_cases i <;> simp [unsqueeze, profile_squeeze] <;> simp [squeeze]
  field_simp
  ring

/-- Squeezing undoes unsqueezing on the handlebody. -/
theorem squeeze_unsqueeze {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : p ∈ standardHandlebodyUnion [g]) : squeeze g (unsqueeze g p) = p := by
  have hs := Real.sqrt_pos.2 (mem_handlebody.1 h).1
  ext i
  fin_cases i <;> simp [squeeze, profile_unsqueeze] <;> simp [unsqueeze]
  field_simp; ring

/-- Unsqueezing carries the handlebody into the rounded region. -/
theorem rounded_unsqueeze_pos {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : p ∈ standardHandlebodyUnion [g]) : 0 < rounded g (unsqueeze g p) := by
  obtain ⟨hp, h0, h1⟩ := mem_handlebody.1 h
  rw [rounded, profile_unsqueeze]
  simp [unsqueeze, mul_pow, Real.sq_sqrt hp.le]
  have : (2 * p 2 - 1) ^ 2 < 1 := by nlinarith
  nlinarith

/-- Squeezing is smooth on the rounded region. -/
theorem contDiffAt_squeeze {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} (h : 0 < rounded g q) :
    ContDiffAt ℝ ∞ (squeeze g) q := by
  have hs : ContDiffAt ℝ ∞ (fun q => √(profile g q)) q :=
    (contDiff_profile g).contDiffAt.sqrt (profile_pos_of_rounded_pos h).ne'
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q i) q := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  refine contDiffAt_piLp _ |>.2 fun i => ?_
  fin_cases i
  · simpa [squeeze] using hc 0
  · simpa [squeeze] using hc 1
  · simpa [squeeze] using contDiffAt_const.add ((hc 2).div (contDiffAt_const.mul hs)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (profile_pos_of_rounded_pos h)).ne'))

/-- Unsqueezing is smooth on the handlebody. -/
theorem contDiffAt_unsqueeze {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : p ∈ standardHandlebodyUnion [g]) : ContDiffAt ℝ ∞ (unsqueeze g) p := by
  have hs : ContDiffAt ℝ ∞ (fun q => √(profile g q)) p :=
    (contDiff_profile g).contDiffAt.sqrt (mem_handlebody.1 h).1.ne'
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q i) p := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  refine contDiffAt_piLp _ |>.2 fun i => ?_
  fin_cases i
  · simpa [unsqueeze] using hc 0
  · simpa [unsqueeze] using hc 1
  · simpa [unsqueeze] using ((contDiffAt_const.mul (hc 2)).sub contDiffAt_const).mul hs

end Canon.HandlebodyProfile

end
