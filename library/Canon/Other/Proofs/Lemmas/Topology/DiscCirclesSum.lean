import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Manifold.LinkingClass
import Canon.Other.Proofs.Lemmas.Topology.PeriodicLoops

/-!
# Circles in a disc with holes on a line

In the closed unit disc without finitely many places on the real axis the unit circle is, in
homology, the sum of small circles about the places, all run in the same direction. To see it the
disc is read as the half of a plane section that concentric rings in a plane pierce at the places:
the linking numbers of the lifted circles with the rings decide.

## Main results

* `Canon.loopHomologyClass_unitCircle_eq_sum`
-/

noncomputable section

open Set Real Function
open scoped ContDiff

namespace Canon

namespace DiscCircles

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- A point of the half plane over the first axis beyond the centre of the rings. -/
private def lift (w : ℂ) : E3 := !₂[3 + w.re, 0, w.im]

/-- The points of the half plane, read in the disc. -/
private def proj (x : E3) : ℂ :=
  (max 1 ‖(⟨√(x 0 ^ 2 + x 1 ^ 2) - 3, x 2⟩ : ℂ)‖)⁻¹ • (⟨√(x 0 ^ 2 + x 1 ^ 2) - 3, x 2⟩ : ℂ)

/-- The concentric rings through the places. -/
private def rings (p : Fin n → ℝ) (hinj : Injective p) (hp : ∀ i, |p i| < 1) : Link where
  numComponents := n
  curve i t := !₂[(3 + p i) * cos (2 * π * t), (3 + p i) * sin (2 * π * t), 0]
  smooth i := contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
  periodic i t := by simp [mul_add]
  deriv_ne_zero i t h := by
    have h2 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hx := h2.cos.const_mul (3 + p i)
    have hy := h2.sin.const_mul (3 + p i)
    have hz := hasDerivAt_const t (0 : ℝ)
    have hd : HasDerivAt
        (fun t => (!₂[(3 + p i) * cos (2 * π * t), (3 + p i) * sin (2 * π * t), 0] : E3))
        !₂[(3 + p i) * (-sin (2 * π * t) * (2 * π)), (3 + p i) * (cos (2 * π * t) * (2 * π)), 0]
        t :=
      (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_pi (φ := fun t => ![(3 + p i) * cos (2 * π * t),
          (3 + p i) * sin (2 * π * t), 0]) (φ' := ![(3 + p i) * (-sin (2 * π * t) * (2 * π)),
          (3 + p i) * (cos (2 * π * t) * (2 * π)), 0])).2 fun j => by
          fin_cases j
          exacts [hx, hy, hz]) :)
    rw [hd.deriv] at h
    have hne : 3 + p i ≠ 0 := by linarith [(abs_lt.1 (hp i)).1]
    have e0 := congrArg (fun x : E3 => x 0) h
    have e1 := congrArg (fun x : E3 => x 1) h
    simp [hne, pi_ne_zero] at e0 e1
    simpa [e0, e1] using sin_sq_add_cos_sq (2 * π * t)
  eq_imp i j s t h := by
    have e0 := congrArg (fun x : E3 => x 0) h
    have e1 := congrArg (fun x : E3 => x 1) h
    simp at e0 e1
    have hi : 0 < 3 + p i := by linarith [(abs_lt.1 (hp i)).1]
    have hj : 0 < 3 + p j := by linarith [(abs_lt.1 (hp j)).1]
    have hij : p i = p j := by
      have : (3 + p i) ^ 2 = (3 + p j) ^ 2 := by
        linear_combination ((3 + p i) * cos (2 * π * s) + (3 + p j) * cos (2 * π * t)) * e0 +
          ((3 + p i) * sin (2 * π * s) + (3 + p j) * sin (2 * π * t)) * e1 -
          (3 + p i) ^ 2 * sin_sq_add_cos_sq (2 * π * s) +
          (3 + p j) ^ 2 * sin_sq_add_cos_sq (2 * π * t)
      linarith [(sq_eq_sq₀ hi.le hj.le).1 this]
    rw [← hij, mul_right_inj' hi.ne'] at e0 e1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj e0 e1 : ((2 * π * s : ℝ) : Real.Angle) = (2 * π * t : ℝ))
    exact ⟨hinj hij, -k, mul_left_cancel₀ two_pi_pos.ne'
      (by push_cast; linear_combination -hk)⟩

variable {p : Fin n → ℝ} {η σ : ℝ}

private lemma lift_mem_ring_iff {hinj : Injective p} {hp : ∀ i, |p i| < 1} {w : ℂ}
    (hw : -3 < w.re) (i : Fin n) :
    lift w ∈ range ((rings p hinj hp).curve i) ↔ w = (p i : ℂ) := by
  constructor
  · rintro ⟨t, ht⟩
    have e0 := congrArg (fun x : E3 => x 0) ht
    have e1 := congrArg (fun x : E3 => x 1) ht
    have e2 := congrArg (fun x : E3 => x 2) ht
    simp [rings, lift] at e0 e1 e2
    have hi : 0 < 3 + p i := by linarith [(abs_lt.1 (hp i)).1]
    have hs := e1.resolve_left hi.ne'
    have hc : cos (2 * π * t) ^ 2 = 1 := by simpa [hs] using sin_sq_add_cos_sq (2 * π * t)
    rcases sq_eq_one_iff.1 hc with hc | hc <;> rw [hc] at e0
    · exact Complex.ext (by simp; linarith) (by simp [← e2])
    · linarith
  · rintro rfl
    exact ⟨0, by ext j; fin_cases j <;> simp [rings, lift]⟩

/-- A circle about `c` of radius `ρ`, run by the sign `σ`. -/
private def circle (σ c ρ : ℝ) (t : ℝ) : ℂ :=
  ⟨c + ρ * cos (2 * π * t), σ * ρ * sin (2 * π * t)⟩

private lemma circle_eq_iff (hσ : σ ^ 2 = 1) {c ρ t x : ℝ}
    (h : circle σ c ρ t = (x : ℂ)) : |x - c| = |ρ| := by
  have e0 := congrArg Complex.re h
  have e1 := congrArg Complex.im h
  simp [circle] at e0 e1
  rcases e1 with (h1 | h1) | h1
  · simp [h1] at hσ
  · simp [h1] at e0
    simp [h1, e0]
  · have hc : cos (2 * π * t) ^ 2 = 1 := by simpa [h1] using sin_sq_add_cos_sq (2 * π * t)
    rw [show x - c = ρ * cos (2 * π * t) by linarith, abs_mul]
    rcases sq_eq_one_iff.1 hc with h | h <;> simp [h]

private lemma areDisjointLoops_lift {hinj : Injective p} {hp : ∀ i, |p i| < 1} {c ρ : ℝ}
    (hσ : σ ^ 2 = 1) (hc : |c| + |ρ| < 3) (i : Fin n) (hi : |p i - c| ≠ |ρ|) :
    AreDisjointLoops ((rings p hinj hp).curve i) (fun t => lift (circle σ c ρ t)) where
  contDiff_left := ((rings p hinj hp).smooth i).of_le (by simp)
  contDiff_right := contDiff_piLp' 2 fun j => by
    fin_cases j <;> simp [lift, circle] <;> fun_prop
  periodic_left := (rings p hinj hp).periodic i
  periodic_right t := by simp [lift, circle, mul_add]
  apply_ne s t h := hi (circle_eq_iff hσ ((lift_mem_ring_iff (by
    simp only [circle]
    nlinarith [abs_le.1 (le_refl |c|), abs_le.1 (abs_cos_le_one (2 * π * t)), le_abs_self ρ,
      neg_abs_le ρ]) i).1 ⟨s, h⟩))

/-- The linking number of a ring with a lifted circle about a place off it is zero. -/
private lemma linkingNumber_lift_eq_zero {hinj : Injective p} {hp : ∀ i, |p i| < 1} {c ρ : ℝ}
    (hσ : σ ^ 2 = 1) (hc : |c| + |ρ| < 3) (i : Fin n) (hi : |ρ| < |p i - c|) :
    linkingNumber (areDisjointLoops_lift (hinj := hinj) (hp := hp) hσ hc i hi.ne') = 0 := by
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, |p i - c| ≠ |(1 - u) * ρ| := fun u hu => by
    refine (lt_of_le_of_lt ?_ hi).ne'
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.1])
  have h0 : |c| + |(0 : ℝ)| < 3 := by
    simp only [abs_zero, add_zero]
    linarith [abs_nonneg ρ]
  rw [GridPolygon.linkingNumber_eq_of_segments (areDisjointLoops_lift hσ hc i hi.ne')
    (areDisjointLoops_lift (σ := σ) (c := c) (ρ := 0) hσ h0 i
      (by simpa using hne 1 ⟨zero_le_one, le_rfl⟩)) fun u hu t s h => ?_]
  · have : deriv (fun t => lift (circle σ c 0 t)) = fun _ => 0 := by
      simp [lift, circle]
    simp [linkingNumber, gaussLinkingIntegral, this, Matrix.det_fin_three]
  · refine hne u hu (circle_eq_iff (t := t) hσ ((lift_mem_ring_iff (hinj := hinj) (hp := hp) ?_ i).1
      ⟨s, h.trans ?_⟩))
    · simp only [circle]
      have h1 : |(1 - u) * ρ * cos (2 * π * t)| ≤ |ρ| := by
        rw [abs_mul, abs_mul]
        exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
          (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩))
      nlinarith [abs_le.1 (le_refl |c|), abs_le.1 h1]
    · ext j; fin_cases j <;> simp [lift, circle] <;> ring

/-- A ring links the lifted unit circle as it links a lifted circle about its own place. -/
private lemma linkingNumber_lift_unit {hinj : Injective p} {hp : ∀ i, |p i| < 1} (hσ : σ ^ 2 = 1)
    (hη : 0 < η) (i : Fin n) (hpi : |p i| + η < 1) (h1 : |(0 : ℝ)| + |(1 : ℝ)| < 3)
    (n1 : |p i - 0| ≠ |(1 : ℝ)|) (h2 : |p i| + |η| < 3) (n2 : |p i - p i| ≠ |η|) :
    linkingNumber (areDisjointLoops_lift (hinj := hinj) (hp := hp) hσ h1 i n1) =
      linkingNumber (areDisjointLoops_lift (hinj := hinj) (hp := hp) hσ h2 i n2) := by
  refine GridPolygon.linkingNumber_eq_of_segments _ _ fun u hu t s h => ?_
  have hu0 := hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hm := circle_eq_iff (σ := σ) (c := u * p i) (ρ := (1 - u) + u * η) (t := t) hσ
    ((lift_mem_ring_iff (hinj := hinj) (hp := hp) ?_ i).1 ⟨s, h.trans ?_⟩)
  · rw [show p i - u * p i = (1 - u) * p i by ring, abs_mul, abs_of_nonneg hu1,
      abs_of_nonneg (by positivity : 0 ≤ 1 - u + u * η)] at hm
    rcases hu0.lt_or_eq with h0 | h0
    · nlinarith [mul_pos h0 hη]
    · subst h0; simp at hm; linarith
  · simp only [circle]
    have := abs_lt.1 (hp i)
    have := abs_le.1 (abs_cos_le_one (2 * π * t))
    nlinarith [abs_nonneg (p i), hu.2, mul_nonneg hu0 hη.le,
      mul_le_mul_of_nonneg_left this.1 (by positivity : 0 ≤ 1 - u + u * η),
      mul_le_mul_of_nonneg_left (le_abs_self (p i)) hu0,
      mul_le_mul_of_nonneg_left (neg_abs_le (p i)) hu0]
  · ext j; fin_cases j <;> simp [lift, circle] <;> ring

end DiscCircles

open DiscCircles in
/-- In a disc with holes at places `p` of the real axis the unit circle, seen by a continuous map,
has the sum of the classes of circles of radius `η` about the places; `σ = ±1` gives the
direction. -/
theorem loopHomologyClass_unitCircle_eq_sum {Y : Type} [TopologicalSpace Y] {S : Set Y} {n : ℕ}
    (p : Fin n → ℝ) {η σ : ℝ} (hσ : σ ^ 2 = 1) (hη : 0 < η) (hp : ∀ i, |p i| + η < 1)
    (hsep : ∀ i j, i ≠ j → η < |p i - p j|) {f : ℂ → Y}
    (hf : ContinuousOn f {w | ‖w‖ ≤ 1 ∧ ∀ i, w ≠ p i})
    (hS : ∀ w : ℂ, ‖w‖ ≤ 1 → (∀ i, w ≠ p i) → f w ∈ S) (a : C(Circle, ↥S))
    (ha : ∀ t : ℝ, (a (Circle.exp (2 * π * t)) : Y) =
      f ⟨cos (2 * π * t), σ * sin (2 * π * t)⟩)
    (b : Fin n → C(Circle, ↥S)) (hb : ∀ j (t : ℝ), (b j (Circle.exp (2 * π * t)) : Y) =
      f ⟨p j + η * cos (2 * π * t), σ * η * sin (2 * π * t)⟩) :
    loopHomologyClass a = ∑ j, loopHomologyClass (b j) := by
  classical
  have hp1 : ∀ i, |p i| < 1 := fun i => by linarith [hp i]
  have hinj : Injective p := fun i j h => by
    by_contra hne
    linarith [(hsep i j hne).trans_le (by simp [h] : |p i - p j| ≤ 0)]
  set L := rings p hinj hp1
  -- the complement of the rings, read in the disc with holes
  have hproj : ∀ x : ↥L.complement, ‖proj x.1‖ ≤ 1 ∧ ∀ i, proj x.1 ≠ p i := fun x => by
    set w : ℂ := ⟨√(x.1 0 ^ 2 + x.1 1 ^ 2) - 3, x.1 2⟩ with hwdef
    have hm : 0 < max 1 ‖w‖ := lt_max_of_lt_left one_pos
    have hnorm : ‖proj x.1‖ = (max 1 ‖w‖)⁻¹ * ‖w‖ := by
      rw [proj, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm.le)]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hnorm, inv_mul_le_iff₀ hm, mul_one]
      exact le_max_right _ _
    · have hlt : ‖proj x.1‖ < 1 := by rw [hi]; simpa using hp1 i
      have hw1 : ‖w‖ ≤ 1 := by
        by_contra! hlt'
        rw [hnorm, max_eq_right hlt'.le, inv_mul_cancel₀ (by linarith)] at hlt
        exact lt_irrefl _ hlt
      have hw : w = p i := by
        rw [← hi, proj, max_eq_left hw1, inv_one, one_smul]
      have e0 := congrArg Complex.re hw
      have e2 := congrArg Complex.im hw
      simp [hwdef] at e0 e2
      have hi0 : 0 < 3 + p i := by linarith [(abs_lt.1 (hp1 i)).1]
      have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 = (3 + p i) ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ x.1 0 ^ 2 + x.1 1 ^ 2)]
        congr 1
        linarith
      set z : ℂ := ⟨x.1 0, x.1 1⟩
      have hz : ‖z‖ = 3 + p i := by
        rw [Complex.norm_def, Complex.normSq_mk,
          show x.1 0 * x.1 0 + x.1 1 * x.1 1 = (3 + p i) ^ 2 by linear_combination hsq,
          Real.sqrt_sq hi0.le]
      refine x.2 (mem_iUnion.2 ⟨i, z.arg / (2 * π), ?_⟩)
      have hπ : 2 * π * (z.arg / (2 * π)) = z.arg := mul_div_cancel₀ _ two_pi_pos.ne'
      ext j
      fin_cases j <;> simp [L, rings, hπ, ← hz, Complex.norm_mul_cos_arg,
        Complex.norm_mul_sin_arg, z, e2]
  let G : C(↥L.complement, ↥S) := ⟨fun x => ⟨f (proj x.1), hS _ (hproj x).1 (hproj x).2⟩, by
    refine (hf.comp_continuous ?_ fun x => hproj x).subtype_mk _
    have hmk : Continuous fun x : E3 => (⟨√(x 0 ^ 2 + x 1 ^ 2) - 3, x 2⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (f := fun x : E3 => √(x 0 ^ 2 + x 1 ^ 2) - 3) (g := fun x : E3 => x 2)
          (by fun_prop) (by fun_prop))
    exact (((continuous_const.max hmk.norm).inv₀ fun x =>
      (lt_max_of_lt_left one_pos).ne').smul hmk).comp continuous_subtype_val⟩
  have hG : ∀ w : ℂ, -3 < w.re → ‖w‖ ≤ 1 → proj (lift w) = w := fun w h1 h2 => by
    have : √((lift w) 0 ^ 2 + (lift w) 1 ^ 2) - 3 = w.re := by
      simp [lift, Real.sqrt_sq (by linarith : 0 ≤ 3 + w.re)]
    simp only [proj, this, show (lift w) 2 = w.im by simp [lift], Complex.eta, max_eq_left h2,
      inv_one, one_smul]
  -- lifted circles
  have hlift : ∀ {c ρ : ℝ}, |c| + |ρ| ≤ 1 → (∀ i, |p i - c| ≠ |ρ|) →
      ∀ γ : C(Circle, ↥S), (∀ t, (γ (Circle.exp (2 * π * t)) : Y) = f (circle σ c ρ t)) →
        ∃ c' : C(Circle, ↥L.complement),
          (∀ t : ℝ, (c' (Circle.exp (2 * π * t)) : E3) = lift (circle σ c ρ t)) ∧
          loopHomologyClass γ = singularHomologyMap 1 G (loopHomologyClass c') := by
    intro c ρ hcρ hne γ hγ
    have hw : ∀ t, -3 < (circle σ c ρ t).re ∧ ‖circle σ c ρ t‖ ≤ 1 := fun t => by
      have h1 : |(circle σ c ρ t).re| ≤ |c| + |ρ| := by
        simp only [circle]
        exact (abs_add_le _ _).trans (add_le_add le_rfl
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)))
      refine ⟨by linarith [(abs_le.1 (h1.trans hcρ)).1], ?_⟩
      have : circle σ c ρ t = (c : ℂ) + ρ * ⟨cos (2 * π * t), σ * sin (2 * π * t)⟩ := by
        apply Complex.ext <;> simp [circle] <;> ring
      rw [this]
      refine (norm_add_le _ _).trans (le_trans ?_ hcρ)
      have h2 : ‖(⟨cos (2 * π * t), σ * sin (2 * π * t)⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, show cos (2 * π * t) * cos (2 * π * t) +
          σ * sin (2 * π * t) * (σ * sin (2 * π * t)) = 1 by
            linear_combination sin (2 * π * t) ^ 2 * hσ + sin_sq_add_cos_sq (2 * π * t), sqrt_one]
      rw [norm_mul, h2]
      simp
    obtain ⟨c', hc'⟩ := exists_circleLoop (S := L.complement)
      (f := fun t => lift (circle σ c ρ t))
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
        fin_cases j <;> simp [circle] <;> fun_prop))
      (fun t => by simp [lift, circle, mul_add]) fun t ht => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 ht
        exact hne i (circle_eq_iff hσ ((lift_mem_ring_iff (hw t).1 i).1 hi))
    refine ⟨c', hc', ?_⟩
    rw [singularHomologyMap_loopHomologyClass]
    refine congrArg _ (ContinuousMap.ext fun z => Subtype.ext ?_)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [show θ = 2 * π * (θ / (2 * π)) from (mul_div_cancel₀ _ two_pi_pos.ne').symm]
    refine (hγ _).trans ?_
    show _ = f (proj (c' _).1)
    rw [hc', hG _ (hw _).1 (hw _).2]
  obtain ⟨k, hk⟩ := L.exists_eq_sum_linkingNumber_smul (singularHomologyMap 1 G)
  have habs : ∀ j, |p j| + |η| ≤ 1 := fun j => by rw [abs_of_pos hη]; exact (hp j).le
  have hc1 : |(0 : ℝ)| + |(1 : ℝ)| < 3 := by norm_num
  have hne1 : ∀ i, |p i - 0| ≠ |(1 : ℝ)| := fun i => by simpa using (hp1 i).ne
  have hcη : ∀ j, |p j| + |η| < 3 := fun j => by linarith [habs j]
  have hneη : ∀ j i, |p i - p j| ≠ |η| := fun j i => by
    rw [abs_of_pos hη]
    rcases eq_or_ne i j with rfl | hij
    · simpa using hη.ne
    · exact (hsep i j hij).ne'
  obtain ⟨ca, hca, hea⟩ := hlift (c := 0) (ρ := 1) (by norm_num) hne1 a fun t => by
    simpa [circle] using ha t
  choose cb hcb heb using fun j =>
    hlift (c := p j) (ρ := η) (habs j) (hneη j) (b j) fun t => hb j t
  rw [hea, hk ca _ (fun i => (areDisjointLoops_lift hσ hc1 i (hne1 i)).symm) hca]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ ((heb j).trans
    (hk (cb j) _ (fun i => (areDisjointLoops_lift hσ (hcη j) i (hneη j i)).symm) (hcb j))).symm
  rw [Finset.sum_eq_single j]
  · refine congrArg (· • k j) ?_
    exact (linkingNumber_comm (areDisjointLoops_lift hσ hc1 j (hne1 j))).trans
      ((linkingNumber_lift_unit hσ hη j (hp j) hc1 (hne1 j) (hcη j) (hneη j j)).trans
        (linkingNumber_comm (areDisjointLoops_lift hσ (hcη j) j (hneη j j))).symm)
  · intro i _ hij
    refine smul_eq_zero_of_left ?_ _
    exact (linkingNumber_comm (areDisjointLoops_lift hσ (hcη j) i (hneη j i))).trans
      (linkingNumber_lift_eq_zero hσ (hcη j) i (by rw [abs_of_pos hη]; exact hsep i j hij))
  · simp

end Canon

end
