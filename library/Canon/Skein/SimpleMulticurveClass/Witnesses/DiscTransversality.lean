import Canon.Lemmas.Skein.AffineTransversality
import Canon.Skein.SimpleMulticurveClass.Witnesses.DiscPerturbation

/-!
# Every multicurve of the disc is homotopic to a transverse multicurve

Let the marked points of the closed unit disc lie on the boundary circle. The curves of a finite
family are moved by small perturbations which depend on finitely many coefficients
(`Skein.DiscPerturbation.moved`). The coefficients for which two strands touch, three strands
meet, or two ends of arcs have parallel velocities form sets of smaller dimension, so other
coefficients exist arbitrarily close to zero, and for these the moved curves form a transverse
multicurve.
-/

noncomputable section

open Set Module Manifold Topology
open scoped Manifold ContDiff Real

namespace Skein.DiscTransversality

open HomotopicMulticurves TransverseFamily DiscCurves DiscPerturbation Interpolation

attribute [local instance] DiscCurves.fact_finrank

variable {ι : Type*} {B : Set (ClosedBall 2)}

section Equations

/-- The value at `t` of the combination with the coefficients of the index `i`. -/
def value (loops : ι → Bool) (i : ι) (t : ℝ) : (ι → Coeff) →L[ℝ] ℂ :=
  (comb fun k => products (loops i) k t).comp (ContinuousLinearMap.proj i)

/-- The derivative at `t` of the combination with the coefficients of the index `i`. -/
def slope (loops : ι → Bool) (i : ι) (t : ℝ) : (ι → Coeff) →L[ℝ] ℂ :=
  (comb fun k => deriv (products (loops i) k) t).comp (ContinuousLinearMap.proj i)

variable {loops : ι → Bool}

/-- The parameters `s` and `t` of the curves number `i` and `j` belong to different strands. -/
def Distinct (loops : ι → Bool) (i j : ι) (s t : ℝ) : Prop := i = j → Apart (loops i) s t

/-- The value and the derivative at one strand can be prescribed while the combination vanishes
to second order at another strand. -/
theorem exists_value_slope [DecidableEq ι] {i j : ι} {s t : ℝ} (h : Distinct loops i j s t)
    (v w : ℂ) :
    ∃ a, value loops i s a = v ∧ slope loops i s a = w ∧ value loops j t a = 0 ∧
      slope loops j t a = 0 := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨c, h1, h2, h3, h4⟩ := exists_jet (h rfl) v w
    refine ⟨Pi.single i c, ?_, ?_, ?_, ?_⟩ <;> simpa [value, slope]
  · obtain ⟨c, h1, h2, -, -⟩ := exists_jet (apart_add_half (loops i) s) v w
    refine ⟨Pi.single i c, ?_, ?_, ?_, ?_⟩
    · simpa [value]
    · simpa [slope]
    · simp [value, Pi.single_eq_of_ne (Ne.symm hij)]
    · simp [slope, Pi.single_eq_of_ne (Ne.symm hij)]

/-- The value at one strand can be prescribed while the combination vanishes at two other
strands. -/
theorem exists_value_zero [DecidableEq ι] {i j k : ι} {s t u : ℝ} (ht : Distinct loops i j s t)
    (hu : Distinct loops i k s u) (v : ℂ) :
    ∃ a, value loops i s a = v ∧ value loops j t a = 0 ∧ value loops k u a = 0 := by
  have h : ∀ {j : ι} {t : ℝ}, Distinct loops i j s t → ∃ t', Apart (loops i) s t' ∧
      ∀ c : Coeff, comb (fun k => products (loops i) k t') c = 0 →
        value loops j t (Pi.single i c) = 0 := fun {j t} hj => by
    by_cases hij : i = j
    · subst hij
      exact ⟨t, hj rfl, fun c hc => by simpa [value]⟩
    · exact ⟨_, apart_add_half _ _, fun c _ => by
        simp [value, Pi.single_eq_of_ne (Ne.symm hij)]⟩
  obtain ⟨t', ht', h1⟩ := h ht
  obtain ⟨u', hu', h2⟩ := h hu
  obtain ⟨c, hc, hc1, hc2⟩ := Interpolation.exists_value ht' hu' v
  exact ⟨Pi.single i c, by simpa [value], h1 c hc1, h2 c hc2⟩

/-- The parameters at which a curve is not at a marked point. -/
def inner (loop : Bool) : Set ℝ := {t | loop = true ∨ t ∈ Ioo 0 1}

theorem isOpen_inner (loop : Bool) : IsOpen (inner loop) := by
  cases loop
  · have h : inner false = Ioo 0 1 := by
      ext t
      simp [inner]
    exact h ▸ isOpen_Ioo
  · simp [inner]

theorem inner_subset_domain (loop : Bool) : inner loop ⊆ MarkedCurve.domain loop := fun t ht => by
  cases loop
  · exact Ioo_subset_Icc_self (ht.resolve_left Bool.false_ne_true)
  · exact mem_univ t

theorem isOpen_apart (loop : Bool) : IsOpen {p : ℝ × ℝ | Apart loop p.1 p.2} := by
  cases loop
  · exact isOpen_ne_fun continuous_fst continuous_snd
  · have h : {p : ℝ × ℝ | Apart true p.1 p.2} =
        ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' range ((↑) : ℤ → ℝ))ᶜ := by
      ext p
      simp [Apart, eq_comm]
    rw [h]
    exact (Int.isClosedEmbedding_coe_real.isClosed_range.preimage
      (continuous_fst.sub continuous_snd)).isOpen_compl

theorem isOpen_distinct (i j : ι) : IsOpen {p : ℝ × ℝ | Distinct loops i j p.1 p.2} := by
  by_cases hij : i = j
  · simpa [Distinct, hij] using isOpen_apart (loops j)
  · simp [Distinct, hij]

theorem contDiff_value [Fintype ι] (loops : ι → Bool) (i : ι) : ContDiff ℝ ∞ (value loops i) :=
  (contDiff_comb (contDiff_products (loops i))).clm_comp contDiff_const

theorem contDiff_slope [Fintype ι] (loops : ι → Bool) (i : ι) : ContDiff ℝ ∞ (slope loops i) :=
  (contDiff_comb fun k => (contDiff_infty_iff_deriv.1 (contDiff_products (loops i) k)).2).clm_comp
    contDiff_const

/-- The part of a moved path which does not depend on the coefficients. -/
def base (loop : Bool) (γ : ℝ → ℂ) (ε t : ℝ) : ℂ := γ t - ε * weight loop t * γ t

/-- The part of the velocity of a moved path which does not depend on the coefficients. -/
def baseSlope (loop : Bool) (γ : ℝ → ℂ) (ε t : ℝ) : ℂ :=
  derivWithin γ (MarkedCurve.domain loop) t - ε * (deriv (weight loop) t * γ t +
    weight loop t * derivWithin γ (MarkedCurve.domain loop) t)

theorem moved_one (i : ι) (γ : ℝ → ℂ) (ε : ℝ) (a : ι → Coeff) (t : ℝ) :
    moved (loops i) γ ε (a i) 1 t =
      base (loops i) γ ε t + (weight (loops i) t • value loops i t) a := by
  simp only [moved, base, value, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.real_smul, Complex.ofReal_one]
  ring

theorem movedVelocity_one (i : ι) (γ : ℝ → ℂ) (ε : ℝ) (a : ι → Coeff) (t : ℝ) :
    movedVelocity (loops i) ε (a i) 1 t (γ t) (derivWithin γ (MarkedCurve.domain (loops i)) t) =
      baseSlope (loops i) γ ε t + (deriv (weight (loops i)) t • value loops i t +
        weight (loops i) t • slope loops i t) a := by
  simp only [movedVelocity, baseSlope, value, slope, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.real_smul, Complex.ofReal_one]
  ring

theorem contDiffOn_base {B : Set (ClosedBall 2)} {loop : Bool} {γ : ℝ → ℂ}
    (h : IsDiscPath B loop γ) (ε : ℝ) : ContDiffOn ℝ ∞ (base loop γ ε) (inner loop) := by
  have h1 := h.contDiffOn.mono (inner_subset_domain loop)
  have h2 : ContDiff ℝ ∞ fun t => (weight loop t : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_weight loop)
  exact h1.sub ((contDiff_const.mul h2).contDiffOn.mul h1)

theorem contDiffOn_baseSlope {B : Set (ClosedBall 2)} {loop : Bool} {γ : ℝ → ℂ}
    (h : IsDiscPath B loop γ) (ε : ℝ) : ContDiffOn ℝ ∞ (baseSlope loop γ ε) (inner loop) := by
  have h1 := h.contDiffOn.mono (inner_subset_domain loop)
  have h2 : ContDiff ℝ ∞ fun t => (weight loop t : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_weight loop)
  have h3 : ContDiff ℝ ∞ fun t => ((deriv (weight loop) t : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.1 (contDiff_weight loop)).2
  have h4 : ContDiffOn ℝ ∞ (derivWithin γ (MarkedCurve.domain loop)) (inner loop) :=
    (h.contDiffOn.derivWithin (uniqueDiffOn_domain loop) (by simp)).mono (inner_subset_domain loop)
  exact h4.sub (contDiffOn_const.mul ((h3.contDiffOn.mul h1).add (h2.contDiffOn.mul h4)))

/-- The position of a moved path as a linear function of the coefficients. -/
def position (loops : ι → Bool) (i : ι) (t : ℝ) : (ι → Coeff) →L[ℝ] ℂ :=
  weight (loops i) t • value loops i t

/-- The velocity of a moved path as a linear function of the coefficients. -/
def velocity (loops : ι → Bool) (i : ι) (t : ℝ) : (ι → Coeff) →L[ℝ] ℂ :=
  deriv (weight (loops i)) t • value loops i t + weight (loops i) t • slope loops i t

theorem contDiff_position [Fintype ι] (loops : ι → Bool) (i : ι) :
    ContDiff ℝ ∞ (position loops i) :=
  (contDiff_weight (loops i)).smul (contDiff_value loops i)

theorem contDiff_velocity [Fintype ι] (loops : ι → Bool) (i : ι) :
    ContDiff ℝ ∞ (velocity loops i) :=
  ((contDiff_infty_iff_deriv.1 (contDiff_weight (loops i))).2.smul (contDiff_value loops i)).add
    ((contDiff_weight (loops i)).smul (contDiff_slope loops i))

/-- Position and velocity at one strand can be prescribed while both vanish at another one. -/
theorem exists_position_velocity [DecidableEq ι] {i j : ι} {s t : ℝ} (hs : s ∈ inner (loops i))
    (h : Distinct loops i j s t) (v w : ℂ) :
    ∃ a, position loops i s a = v ∧ velocity loops i s a = w ∧ position loops j t a = 0 ∧
      velocity loops j t a = 0 := by
  have hw : ((weight (loops i) s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos hs).ne'
  obtain ⟨a, h1, h2, h3, h4⟩ := exists_value_slope h (v / weight (loops i) s)
    ((w - deriv (weight (loops i)) s * (v / weight (loops i) s)) / weight (loops i) s)
  refine ⟨a, ?_, ?_, ?_, ?_⟩ <;>
    simp only [position, velocity, add_apply, smul_apply,
      h1, h2, h3, h4, Complex.real_smul, mul_zero, add_zero]
  · field_simp
  · field_simp
    ring

variable {γ : ι → ℝ → ℂ}

/-- The coefficients for which two strands of the moved paths touch form a set of smaller
dimension. -/
theorem dimH_touching_le [DecidableEq ι] [Fintype ι] (h : ∀ i, IsDiscPath B (loops i) (γ i))
    (ε : ℝ) (i j : ι) :
    dimH {a : ι → Coeff | ∃ s ∈ inner (loops i), ∃ t ∈ inner (loops j), ∃ r : ℝ,
      Distinct loops i j s t ∧
      base (loops i) (γ i) ε s + position loops i s a =
        base (loops j) (γ j) ε t + position loops j t a ∧
      baseSlope (loops i) (γ i) ε s + velocity loops i s a =
        r * (baseSlope (loops j) (γ j) ε t + velocity loops j t a)} ≤
      (finrank ℝ (ι → Coeff) - 1 : ℕ) := by
  let P : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ inner (loops i) ∧ p.2.1 ∈ inner (loops j) ∧
    Distinct loops i j p.1 p.2.1}
  let L : ℝ × ℝ × ℝ → (ι → Coeff) →L[ℝ] ℂ × ℂ := fun p =>
    (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (position loops i p.1 - position loops j p.2.1) +
    (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (velocity loops i p.1 - p.2.2 • velocity loops j p.2.1)
  let b : ℝ × ℝ × ℝ → ℂ × ℂ := fun p =>
    (base (loops j) (γ j) ε p.2.1 - base (loops i) (γ i) ε p.1,
      p.2.2 * baseSlope (loops j) (γ j) ε p.2.1 - baseSlope (loops i) (γ i) ε p.1)
  have hP : IsOpen P := ((isOpen_inner _).preimage continuous_fst).inter
    (((isOpen_inner _).preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_distinct i j).preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_const.clm_comp (((contDiff_position loops i).comp contDiff_fst).sub
      ((contDiff_position loops j).comp h2))).add
    (contDiff_const.clm_comp (((contDiff_velocity loops i).comp contDiff_fst).sub
      (h3.smul ((contDiff_velocity loops j).comp h2))))
  have hb : ContDiffOn ℝ ∞ b P :=
    (((contDiffOn_base (h j) ε).comp h2.contDiffOn fun p hp => hp.2.1).sub
      ((contDiffOn_base (h i) ε).comp contDiff_fst.contDiffOn fun p hp => hp.1)).prodMk
    (((Complex.ofRealCLM.contDiff.comp h3).contDiffOn.mul
      ((contDiffOn_baseSlope (h j) ε).comp h2.contDiffOn fun p hp => hp.2.1)).sub
      ((contDiffOn_baseSlope (h i) ε).comp contDiff_fst.contDiffOn fun p hp => hp.1))
  refine (dimH_mono ?_).trans (AffineTransversality.dimH_solutions_le hP
    (hL.of_le (by simp)).contDiffOn (hb.of_le (by simp)) (fun p hp => ?_) (by simp))
  · rintro a ⟨s, hs, t, ht, r, hst, e1, e2⟩
    refine ⟨(s, t, r), ⟨hs, ht, hst⟩, Prod.ext ?_ ?_⟩
    · simp only [L, b, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, sub_apply,
        Prod.fst_add, add_zero]
      linear_combination e1
    · simp only [L, b, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, sub_apply,
        smul_apply, Complex.real_smul, Prod.snd_add, zero_add]
      linear_combination e2
  · rintro ⟨v, w⟩
    obtain ⟨a, h1, h2, h3, h4⟩ := exists_position_velocity hp.1 hp.2.2 v w
    refine ⟨a, Prod.ext ?_ ?_⟩ <;>
      simp [L, h1, h2, h3, h4]

theorem Distinct.symm {i j : ι} {s t : ℝ} (h : Distinct loops i j s t) :
    Distinct loops j i t s := fun e => by
  subst e
  exact (h rfl).symm

/-- The position at one strand can be prescribed while two other strands stay at the centre. -/
theorem exists_position_zero [DecidableEq ι] {i j k : ι} {s t u : ℝ} (hs : s ∈ inner (loops i))
    (ht : Distinct loops i j s t) (hu : Distinct loops i k s u) (v : ℂ) :
    ∃ a, position loops i s a = v ∧ position loops j t a = 0 ∧ position loops k u a = 0 := by
  have hw : ((weight (loops i) s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos hs).ne'
  obtain ⟨a, h1, h2, h3⟩ := exists_value_zero ht hu (v / weight (loops i) s)
  refine ⟨a, ?_, ?_, ?_⟩ <;>
    simp only [position, smul_apply, h1, h2, h3, Complex.real_smul, mul_zero]
  exact mul_div_cancel₀ v hw

/-- The coefficients for which three strands of the moved paths meet form a set of smaller
dimension. -/
theorem dimH_triple_le [DecidableEq ι] [Fintype ι] (h : ∀ i, IsDiscPath B (loops i) (γ i))
    (ε : ℝ) (i j k : ι) :
    dimH {a : ι → Coeff | ∃ s ∈ inner (loops i), ∃ t ∈ inner (loops j), ∃ u ∈ inner (loops k),
      Distinct loops i j s t ∧ Distinct loops i k s u ∧ Distinct loops j k t u ∧
      base (loops i) (γ i) ε s + position loops i s a =
        base (loops k) (γ k) ε u + position loops k u a ∧
      base (loops j) (γ j) ε t + position loops j t a =
        base (loops k) (γ k) ε u + position loops k u a} ≤
      (finrank ℝ (ι → Coeff) - 1 : ℕ) := by
  let P : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ inner (loops i) ∧ p.2.1 ∈ inner (loops j) ∧
    p.2.2 ∈ inner (loops k) ∧ Distinct loops i j p.1 p.2.1 ∧ Distinct loops i k p.1 p.2.2 ∧
    Distinct loops j k p.2.1 p.2.2}
  let L : ℝ × ℝ × ℝ → (ι → Coeff) →L[ℝ] ℂ × ℂ := fun p =>
    (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (position loops i p.1 - position loops k p.2.2) +
    (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (position loops j p.2.1 - position loops k p.2.2)
  let b : ℝ × ℝ × ℝ → ℂ × ℂ := fun p =>
    (base (loops k) (γ k) ε p.2.2 - base (loops i) (γ i) ε p.1,
      base (loops k) (γ k) ε p.2.2 - base (loops j) (γ j) ε p.2.1)
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hP : IsOpen P := ((isOpen_inner _).preimage h1.continuous).inter
    (((isOpen_inner _).preimage h2.continuous).inter
      (((isOpen_inner _).preimage h3.continuous).inter
        (((isOpen_distinct i j).preimage (h1.continuous.prodMk h2.continuous)).inter
          (((isOpen_distinct i k).preimage (h1.continuous.prodMk h3.continuous)).inter
            ((isOpen_distinct j k).preimage (h2.continuous.prodMk h3.continuous))))))
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_const.clm_comp (((contDiff_position loops i).comp h1).sub
      ((contDiff_position loops k).comp h3))).add
    (contDiff_const.clm_comp (((contDiff_position loops j).comp h2).sub
      ((contDiff_position loops k).comp h3)))
  have hbk : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => base (loops k) (γ k) ε p.2.2) P :=
    (contDiffOn_base (h k) ε).comp h3.contDiffOn fun p hp => hp.2.2.1
  have hb : ContDiffOn ℝ ∞ b P :=
    (hbk.sub ((contDiffOn_base (h i) ε).comp h1.contDiffOn fun p hp => hp.1)).prodMk
    (hbk.sub ((contDiffOn_base (h j) ε).comp h2.contDiffOn fun p hp => hp.2.1))
  refine (dimH_mono ?_).trans (AffineTransversality.dimH_solutions_le hP
    (hL.of_le (by simp)).contDiffOn (hb.of_le (by simp)) (fun p hp => ?_) (by simp))
  · rintro a ⟨s, hs, t, ht, u, hu, hst, hsu, htu, e1, e2⟩
    refine ⟨(s, t, u), ⟨hs, ht, hu, hst, hsu, htu⟩, Prod.ext ?_ ?_⟩
    · simp only [L, b, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, sub_apply,
        Prod.fst_add, add_zero]
      linear_combination e1
    · simp only [L, b, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, sub_apply,
        Prod.snd_add, zero_add]
      linear_combination e2
  · rintro ⟨v, w⟩
    obtain ⟨hs, ht, hu, hst, hsu, htu⟩ := hp
    obtain ⟨a, a1, a2, a3⟩ := exists_position_zero hs hst hsu v
    obtain ⟨c, c1, c2, c3⟩ := exists_position_zero ht hst.symm htu w
    refine ⟨a + c, Prod.ext ?_ ?_⟩ <;>
      simp [L, a1, a2, a3, c1, c2, c3]

theorem deriv_weight_false (t : ℝ) : deriv (weight false) t = 1 - 2 * t := by
  have h : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 * (1 - t) + t * -1) t :=
    (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)
  exact h.deriv.trans (by ring)

/-- The coefficients for which two ends of the moved paths have parallel velocities form a set
of smaller dimension. -/
theorem dimH_ends_le [DecidableEq ι] [Fintype ι] (γ : ι → ℝ → ℂ) (ε : ℝ) {i j : ι}
    (hi : loops i = false) (hj : loops j = false) {s t : ℝ} (hs : s = 0 ∨ s = 1)
    (ht : t = 0 ∨ t = 1) (h : Distinct loops i j s t) :
    dimH {a : ι → Coeff | ∃ r : ℝ, baseSlope (loops i) (γ i) ε s + velocity loops i s a =
        r * (baseSlope (loops j) (γ j) ε t + velocity loops j t a)} ≤
      (finrank ℝ (ι → Coeff) - 1 : ℕ) := by
  have hvel : ∀ {i : ι} {s : ℝ}, loops i = false → (s = 0 ∨ s = 1) →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ a, velocity loops i s a = c * value loops i s a := by
    intro i s hi hs
    refine ⟨1 - 2 * s, ?_, fun a => ?_⟩
    · rcases hs with rfl | rfl <;> norm_num
    · have hw : weight (loops i) s = 0 := by
        rw [hi]
        rcases hs with rfl | rfl <;> simp [weight]
      simp only [velocity, add_apply, smul_apply, hw,
        zero_smul, add_zero, Complex.real_smul]
      rw [hi, deriv_weight_false]
  let L : ℝ → (ι → Coeff) →L[ℝ] ℂ := fun r => velocity loops i s - r • velocity loops j t
  let b : ℝ → ℂ := fun r =>
    r * baseSlope (loops j) (γ j) ε t - baseSlope (loops i) (γ i) ε s
  have hL : ContDiff ℝ 1 L := contDiff_const.sub (contDiff_id.smul contDiff_const)
  have hb : ContDiff ℝ 1 b := (Complex.ofRealCLM.contDiff.mul contDiff_const).sub contDiff_const
  refine (dimH_mono ?_).trans (AffineTransversality.dimH_solutions_le isOpen_univ
    hL.contDiffOn hb.contDiffOn (fun r _ => ?_) (by simp))
  · rintro a ⟨r, e⟩
    refine ⟨r, mem_univ r, ?_⟩
    simp only [L, b, sub_apply, smul_apply,
      Complex.real_smul]
    linear_combination e
  · intro v
    obtain ⟨c, hc, hc'⟩ := hvel hi hs
    obtain ⟨d, -, hd'⟩ := hvel hj ht
    obtain ⟨a, h1, -, h3, -⟩ := exists_value_slope h (v / c) 0
    refine ⟨a, ?_⟩
    simp only [L, sub_apply, smul_apply, hc', hd', h1, h3,
      mul_zero, smul_zero, sub_zero]
    exact mul_div_cancel₀ v (Complex.ofReal_ne_zero.2 hc)

end Equations

/-- Curves which follow one path are equal. -/
theorem curve_congr {loop : Bool} {γ δ : ℝ → ℂ} (e : γ = δ) (h : IsDiscPath B loop γ)
    (h' : IsDiscPath B loop δ) : curve h = curve h' := by
  subst e
  rfl

/-- Different parameters of one curve belong to different strands. -/
theorem distinct_of_ne {loops : ι → Bool} {i j : ι} {t u : ℝ}
    (ht : t ∈ MarkedCurve.params (loops i)) (hu : u ∈ MarkedCurve.params (loops j))
    (h : (i, t) ≠ (j, u)) : Distinct loops i j t u := by
  rintro rfl
  have htu : t ≠ u := fun e => h (by rw [e])
  cases hl : loops i
  · exact htu
  · intro m hm
    rw [hl] at ht hu
    have ht' : t ∈ Ico (0 : ℝ) 1 := ht
    have hu' : u ∈ Ico (0 : ℝ) 1 := hu
    have h1 : (m : ℝ) < 1 := by rw [← hm]; linarith [ht'.2, hu'.1]
    have h2 : (-1 : ℝ) < m := by rw [← hm]; linarith [ht'.1, hu'.2]
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero, sub_eq_zero] at hm
    exact htu hm

theorem params_subset_domain (loop : Bool) : MarkedCurve.params loop ⊆ MarkedCurve.domain loop := by
  cases loop
  · exact subset_rfl
  · exact subset_univ _

/-- There are arbitrarily small coefficients for which no two strands of the moved paths touch, no
three strands meet, and no two ends of arcs have parallel velocities. -/
theorem exists_coefficients [DecidableEq ι] [Fintype ι] [Nonempty ι] {loops : ι → Bool}
    {γ : ι → ℝ → ℂ} (h : ∀ i, IsDiscPath B (loops i) (γ i)) (ε : ℝ) {V : Set (ι → Coeff)}
    (hV : V ∈ 𝓝 0) : ∃ a ∈ V,
      (∀ i j, ∀ s ∈ inner (loops i), ∀ t ∈ inner (loops j), Distinct loops i j s t →
        base (loops i) (γ i) ε s + position loops i s a =
          base (loops j) (γ j) ε t + position loops j t a →
        ∀ r : ℝ, baseSlope (loops i) (γ i) ε s + velocity loops i s a ≠
          r * (baseSlope (loops j) (γ j) ε t + velocity loops j t a)) ∧
      (∀ i j k, ∀ s ∈ inner (loops i), ∀ t ∈ inner (loops j), ∀ u ∈ inner (loops k),
        Distinct loops i j s t → Distinct loops i k s u → Distinct loops j k t u →
        base (loops i) (γ i) ε s + position loops i s a =
          base (loops k) (γ k) ε u + position loops k u a →
        base (loops j) (γ j) ε t + position loops j t a ≠
          base (loops k) (γ k) ε u + position loops k u a) ∧
      ∀ i j, loops i = false → loops j = false → ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
        Distinct loops i j s t → ∀ r : ℝ, baseSlope (loops i) (γ i) ε s + velocity loops i s a ≠
          r * (baseSlope (loops j) (γ j) ε t + velocity loops j t a) := by
  obtain ⟨a, ha, hZ⟩ := AffineTransversality.exists_notMem (Z := Sum.elim
    (fun q : ι × ι => {a : ι → Coeff | ∃ s ∈ inner (loops q.1), ∃ t ∈ inner (loops q.2), ∃ r : ℝ,
      Distinct loops q.1 q.2 s t ∧
      base (loops q.1) (γ q.1) ε s + position loops q.1 s a =
        base (loops q.2) (γ q.2) ε t + position loops q.2 t a ∧
      baseSlope (loops q.1) (γ q.1) ε s + velocity loops q.1 s a =
        r * (baseSlope (loops q.2) (γ q.2) ε t + velocity loops q.2 t a)})
    (Sum.elim (fun q : ι × ι × ι => {a : ι → Coeff | ∃ s ∈ inner (loops q.1),
      ∃ t ∈ inner (loops q.2.1), ∃ u ∈ inner (loops q.2.2),
      Distinct loops q.1 q.2.1 s t ∧ Distinct loops q.1 q.2.2 s u ∧ Distinct loops q.2.1 q.2.2 t u ∧
      base (loops q.1) (γ q.1) ε s + position loops q.1 s a =
        base (loops q.2.2) (γ q.2.2) ε u + position loops q.2.2 u a ∧
      base (loops q.2.1) (γ q.2.1) ε t + position loops q.2.1 t a =
        base (loops q.2.2) (γ q.2.2) ε u + position loops q.2.2 u a})
    (fun q : (ι × ι) × ({0, 1} : Set ℝ) × ({0, 1} : Set ℝ) => {a : ι → Coeff |
      loops q.1.1 = false ∧ loops q.1.2 = false ∧ Distinct loops q.1.1 q.1.2 q.2.1 q.2.2 ∧ ∃ r : ℝ,
      baseSlope (loops q.1.1) (γ q.1.1) ε q.2.1 + velocity loops q.1.1 q.2.1 a =
        r * (baseSlope (loops q.1.2) (γ q.1.2) ε q.2.2 + velocity loops q.1.2 q.2.2 a)})))
    (by
      rintro (q | q | q)
      · exact dimH_touching_le h ε q.1 q.2
      · exact dimH_triple_le h ε q.1 q.2.1 q.2.2
      · by_cases hq : loops q.1.1 = false ∧ loops q.1.2 = false ∧
            Distinct loops q.1.1 q.1.2 q.2.1 q.2.2
        · exact (dimH_mono fun a ha => ha.2.2.2).trans
            (dimH_ends_le γ ε hq.1 hq.2.1 q.2.1.2 q.2.2.2 hq.2.2)
        · refine (dimH_mono (t := ∅) fun a ha => hq ⟨ha.1, ha.2.1, ha.2.2.1⟩).trans ?_
          rw [dimH_empty]
          exact zero_le)
    finrank_pos hV
  exact ⟨a, ha, fun i j s hs t ht hst e r e' => hZ (Sum.inl (i, j)) ⟨s, hs, t, ht, r, hst, e, e'⟩,
    fun i j k s hs t ht u hu h1 h2 h3 e e' =>
      hZ (Sum.inr (Sum.inl (i, j, k))) ⟨s, hs, t, ht, u, hu, h1, h2, h3, e, e'⟩,
    fun i j hi hj s hs t ht hst r e =>
      hZ (Sum.inr (Sum.inr ((i, j), ⟨s, hs⟩, ⟨t, ht⟩))) ⟨hi, hj, hst, r, e⟩⟩

/-- When the vectors along which two curves leave a common point are proportional, so are the
velocities of the paths which the curves follow. -/
theorem exists_velocity_eq {c d : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B} {γ δ : ℝ → ℂ} {v w : ℂ}
    {t u : ℝ} (ht : t ∈ MarkedCurve.domain c.loop) (hu : u ∈ MarkedCurve.domain d.loop)
    (hγ : ∀ t ∈ MarkedCurve.domain c.loop, coord (c.toFun t) = γ t)
    (hδ : ∀ t ∈ MarkedCurve.domain d.loop, coord (d.toFun t) = δ t)
    (hv : HasDerivWithinAt γ v (MarkedCurve.domain c.loop) t)
    (hw : HasDerivWithinAt δ w (MarkedCurve.domain d.loop) u) (e : c.toFun t = d.toFun u) {r : ℝ}
    (h : c.outward t = r • d.outward u) : ∃ r : ℝ, v = r * w := by
  have hsign : ∀ (t : ℝ) (v : ℂ), ∃ x : ℝ, x ≠ 0 ∧ (if t = 1 then -v else v) = x * v := by
    intro t v
    split_ifs
    exacts [⟨-1, by norm_num, by simp⟩, ⟨1, one_ne_zero, by simp⟩]
  obtain ⟨x, hx, h1⟩ := hsign t v
  obtain ⟨y, -, h2⟩ := hsign u w
  rw [← mfderiv_outward contMDiff_coord hγ ht hv] at h1
  rw [← mfderiv_outward contMDiff_coord hδ hu hw] at h2
  rw [e, h] at h1
  have h3 : ((r : ℂ) * (y * w) : ℂ) = x * v :=
    ((map_smul (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) coord (d.toFun u)) r (d.outward u)).trans
      (congrArg (r • ·) h2)).symm.trans h1
  refine ⟨r * y / x, ?_⟩
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  push_cast
  field_simp
  linear_combination -h3

theorem mem_inner_of_notMem {c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B} {t : ℝ}
    (ht : t ∈ MarkedCurve.params c.loop) (h : c.toFun t ∉ B) : t ∈ inner c.loop := by
  cases hl : c.loop
  · have hends := c.2.2.2.2.2.1 hl
    rw [hl] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    refine Or.inr ⟨ht'.1.lt_of_ne ?_, ht'.2.lt_of_ne ?_⟩
    · rintro rfl
      exact h hends.1
    · rintro rfl
      exact h hends.2
  · exact Or.inl rfl

theorem eq_end_of_mem {c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B} {t : ℝ}
    (ht : t ∈ MarkedCurve.params c.loop) (h : c.toFun t ∈ B) :
    c.loop = false ∧ t ∈ ({0, 1} : Set ℝ) := by
  have h' : ¬(c.loop = true ∨ t ∈ Ioo 0 1) := fun h' => c.2.2.2.2.2.2 t h' h
  rw [not_or, Bool.not_eq_true] at h'
  refine ⟨h'.1, ?_⟩
  rw [h'.1] at ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht
  by_contra hne
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hne
  exact h'.2 ⟨ht'.1.lt_of_ne (Ne.symm hne.1), ht'.2.lt_of_ne hne.2⟩

open Classical in
/-- **Every multicurve of the disc is homotopic to a transverse one.** Curves of the closed unit
disc, with marked points on the boundary circle, can be deformed to curves which form a transverse
multicurve. -/
theorem exists_isTransverseMulticurve [Fintype ι] [Nonempty ι]
    (hB : ∀ p ∈ B, ‖coord p‖ = 1) (c : ι → MarkedCurve (𝓡∂ 2) (ClosedBall 2) B) :
    ∃ c' : ι → MarkedCurve (𝓡∂ 2) (ClosedBall 2) B, (∀ i, (c i).Homotopic (c' i)) ∧
      IsTransverseMulticurve (Finset.univ.val.map c') := by
  obtain ⟨loops, hloops⟩ : ∃ loops : ι → Bool, loops = fun i => (c i).loop := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ι → ℝ → ℂ, γ = fun i t => coord ((c i).toFun t) := ⟨_, rfl⟩
  have h : ∀ i, IsDiscPath B (loops i) (γ i) := fun i => by
    rw [hloops, hγ]
    exact isDiscPath_coord (c i)
  obtain ⟨ε, hε⟩ := (Filter.eventually_all.2 fun i => eventually_isDiscPath_moved hB (h i)).exists
  have hsmall : ∀ᶠ a in 𝓝 (0 : ι → Coeff), ∀ i, ∀ σ ∈ Icc (0 : ℝ) 1,
      IsDiscPath B (loops i) (moved (loops i) (γ i) ε (a i) σ) :=
    Filter.eventually_all.2 fun i =>
      ((continuous_apply i).tendsto (0 : ι → Coeff)).eventually (hε i)
  obtain ⟨a, ha, hZ1, hZ2, hZ3⟩ := exists_coefficients h ε hsmall
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨d, hd⟩ : ∃ d : ι → MarkedCurve (𝓡∂ 2) (ClosedBall 2) B,
      d = fun i => curve (ha i 1 h1) := ⟨_, rfl⟩
  have hdl : ∀ i, (d i).loop = loops i := fun i => by rw [hd]; rfl
  have hdc : ∀ i, ∀ t ∈ MarkedCurve.domain (d i).loop,
      coord ((d i).toFun t) = moved (loops i) (γ i) ε (a i) 1 t := fun i t ht => by
    rw [hdl] at ht
    rw [hd]
    exact coord_curve _ ht
  have hdv : ∀ i, ∀ t ∈ MarkedCurve.domain (d i).loop,
      HasDerivWithinAt (moved (loops i) (γ i) ε (a i) 1)
        (baseSlope (loops i) (γ i) ε t + velocity loops i t a) (MarkedCurve.domain (d i).loop) t :=
    fun i t ht => by
      rw [hdl] at ht ⊢
      exact movedVelocity_one i (γ i) ε a t ▸ hasDerivWithinAt_moved (h i) ε (a i) 1 ht
  have hc : ∀ i, curve (h i) = c i := by
    subst hloops hγ
    exact fun i => curve_coord (c i)
  have hpd : ∀ i, MarkedCurve.params (d i).loop ⊆ MarkedCurve.domain (d i).loop :=
    fun i => params_subset_domain _
  have hdist : ∀ i j, ∀ t ∈ MarkedCurve.params (d i).loop, ∀ u ∈ MarkedCurve.params (d j).loop,
      (i, t) ≠ (j, u) → Distinct loops i j t u := fun i j t ht u hu hne =>
    distinct_of_ne (hdl i ▸ ht) (hdl j ▸ hu) hne
  have hpos : ∀ i j, ∀ t ∈ MarkedCurve.params (d i).loop, ∀ u ∈ MarkedCurve.params (d j).loop,
      (d i).toFun t = (d j).toFun u →
      base (loops i) (γ i) ε t + position loops i t a =
        base (loops j) (γ j) ε u + position loops j u a := fun i j t ht u hu e => by
    rw [position, position, ← moved_one, ← moved_one, ← hdc i t (hpd i ht), ← hdc j u (hpd j hu), e]
  refine ⟨d, fun i => ?_, isTransverseMulticurve_of_family ?_ ?_⟩
  · have k := curve_homotopic (ha i) (contDiffOn_moved (h i) ε (a i)) fun hl s _ => by
      rw [hl]
      exact ⟨(moved_ends _ _ _ _).1.trans (moved_ends _ _ _ _).1.symm,
        (moved_ends _ _ _ _).2.trans (moved_ends _ _ _ _).2.symm⟩
    rw [curve_congr (moved_zero _ _ _ _) (ha i 0 h0) (h i), hc] at k
    rw [hd]
    exact k
  · intro i j t ht u hu hne e
    have hv : ∀ r : ℝ, (d i).outward t = r • (d j).outward u → ∃ r : ℝ,
        baseSlope (loops i) (γ i) ε t + velocity loops i t a =
          r * (baseSlope (loops j) (γ j) ε u + velocity loops j u a) := fun r hr =>
      exists_velocity_eq (hpd i ht) (hpd j hu) (hdc i) (hdc j) (hdv i t (hpd i ht))
        (hdv j u (hpd j hu)) e hr
    refine ⟨fun hm hray => ?_, fun hm hspan => ?_⟩
    · have hi := eq_end_of_mem ht hm
      have hj := eq_end_of_mem hu (e ▸ hm)
      obtain ⟨r, -, hr⟩ := hray.exists_nonneg_right (outward_ne_zero (d j) (hpd j hu))
      obtain ⟨r', hr'⟩ := hv r hr
      exact hZ3 i j (hdl i ▸ hi.1) (hdl j ▸ hj.1) t hi.2 u hj.2 (hdist i j t ht u hu hne) r' hr'
    · have hi := hdl i ▸ mem_inner_of_notMem ht hm
      have hj := hdl j ▸ mem_inner_of_notMem hu (e ▸ hm)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
        (hspan ▸ Submodule.mem_span_singleton_self ((d i).outward t))
      obtain ⟨r', hr'⟩ := hv r hr.symm
      exact hZ1 i j t hi u hj (hdist i j t ht u hu hne) (hpos i j t ht u hu e) r' hr'
  · intro i j k t ht u hu v hv h12 h13 h23 e12 e13
    by_contra hm
    have hi := hdl i ▸ mem_inner_of_notMem ht hm
    have hj := hdl j ▸ mem_inner_of_notMem hu (e12 ▸ hm)
    have hk := hdl k ▸ mem_inner_of_notMem hv (e13 ▸ hm)
    exact hZ2 i j k t hi u hj v hk (hdist i j t ht u hu h12) (hdist i k t ht v hv h13)
      (hdist j k u hu v hv h23) (hpos i k t ht v hv e13) (hpos j k u hu v hv (e12.symm.trans e13))

end Skein.DiscTransversality

end
