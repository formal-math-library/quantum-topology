import Canon.Other.Proofs.Lemmas.Skein.StackComm
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedBoundary
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedLines

/-!
# Curves of every slope on the punctured torus

All lines of one slope that avoid the puncture have the same skein class, and an integral matrix
of determinant one permutes these classes as it permutes slopes. So two slopes of determinant one
multiply as `x₁` and `x₂` do, every such class is a polynomial in `x₁`, `x₂`, `x₃`, and the
peripheral loop commutes with all of them.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

variable {p q : ℤ}

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The skein class of the lines of slope `(p, q)` off the puncture. -/
def slopeClass (h : IsCoprime p q) : SkeinAlgebra puncturedOrientation R A :=
  puncturedClass A (puncturedLine p q h)

lemma slopeClass_congr {p' q' : ℤ} (h : IsCoprime p q) (h' : IsCoprime p' q') (hp : p = p')
    (hq : q = q') : slopeClass A h = slopeClass A h' := by
  subst hp hq
  rfl

/-- A curve with the points of a straight line of the slope has the class of the slope. -/
lemma puncturedClass_eq_slopeClass (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
    (h : IsCoprime p q) (a : Torus) (g : ℝ ≃ ℝ)
    (hγ : ∀ t, (γ t : Torus) = curve a p q h (g t)) :
    puncturedClass A γ = slopeClass A h := by
  have ha : ∀ t, curve a p q h t ≠ puncture := fun t => by
    rw [← g.apply_symm_apply t, ← hγ]
    exact (γ (g.symm t)).2
  refine (SkeinAlgebra.mk_eq_of_isIsotopic _ R A (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq
    (δ := restrictToPunctured (curve a p q h) ha) ?_)).trans
    (SkeinAlgebra.mk_eq_of_isIsotopic _ R A
      (restrictToPunctured_curve_isIsotopic a h ha).flatLift)
  rw [SimpleClosedCurve.range, SimpleClosedCurve.range,
    ← g.surjective.range_comp (restrictToPunctured (curve a p q h) ha).toFun]
  exact congrArg range (funext fun t => Subtype.ext (hγ t))

/-- Slopes carry no direction. -/
theorem slopeClass_neg (h : IsCoprime p q) (h' : IsCoprime (-p) (-q)) :
    slopeClass A h' = slopeClass A h :=
  puncturedClass_eq_slopeClass A _ h (slopePoint (-p) (-q) (punctureValue (-p) (-q) + π))
    (Equiv.neg ℝ) fun t => by
      show line _ (-p) (-q) t = line _ p q (-t)
      simp [line]

/-- The first standard curve has slope `(1, 0)`. -/
theorem puncturedClass_x₁ : puncturedClass A x₁ = slopeClass A isCoprime_one_left (q := 0) :=
  puncturedClass_eq_slopeClass A _ _ 1 (Equiv.refl ℝ) fun _ => rfl

/-- The second standard curve has slope `(0, 1)`. -/
theorem puncturedClass_x₂ : puncturedClass A x₂ = slopeClass A isCoprime_one_right (p := 0) :=
  puncturedClass_eq_slopeClass A _ _ 1 (Equiv.refl ℝ) fun _ => rfl

/-- The third standard curve has slope `(1, 1)`. -/
theorem puncturedClass_x₃ : puncturedClass A x₃ = slopeClass A isCoprime_one_left (q := 1) :=
  puncturedClass_eq_slopeClass A _ _ (1, Circle.exp π) (Equiv.refl ℝ) fun _ => rfl

/-- The other resolution of the first two standard curves has slope `(1, -1)`. -/
theorem puncturedClass_otherResolution :
    puncturedClass A otherResolution = slopeClass A isCoprime_one_left (q := -1) :=
  puncturedClass_eq_slopeClass A _ _ (1, Circle.exp π) (Equiv.refl ℝ) fun _ => rfl

variable {a b c d : ℤ}

/-- The automorphism of the skein algebra of the punctured torus given by an integral matrix of
determinant one and the translation that keeps the puncture in place. -/
def puncturedLinear (h : a * d - b * c = 1) :
    SkeinAlgebra puncturedOrientation R A →ₐ[R] SkeinAlgebra puncturedOrientation R A :=
  puncturedSymmetry (z₀ := puncture / linearMap a b c d puncture) h (div_mul_cancel _ _) A

/-- The matrix automorphism moves the class of a slope to that of its image. -/
theorem puncturedLinear_slopeClass (h : a * d - b * c = 1) {p' q' : ℤ} (hpq : IsCoprime p q)
    (hpq' : IsCoprime p' q') (hp : p' = a * p + b * q) (hq : q' = c * p + d * q) :
    puncturedLinear A h (slopeClass A hpq) = slopeClass A hpq' := by
  subst hp hq
  set z₀ := puncture / linearMap a b c d puncture
  set u := slopePoint p q (punctureValue p q + π)
  have hline : ∀ (w : ℝ × ℝ) (r s : ℤ) (t : ℝ),
      line (angleMap 1 w) r s t = angleMap 1 (w.1 + 2 * π * r * t, w.2 + 2 * π * s * t) :=
    fun w r s t => by simp [line, angleMap, Circle.exp_add]
  obtain ⟨w, hw⟩ : ∃ w, angleMap 1 w = z₀ := ⟨(Complex.arg z₀.1, Complex.arg z₀.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  obtain ⟨v, hv⟩ : ∃ v, angleMap 1 v = u := ⟨(Complex.arg u.1, Complex.arg u.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  have key : ∀ t, affineMap z₀ a b c d (line u p q t) =
      line (affineMap z₀ a b c d u) (a * p + b * q) (c * p + d * q) t := fun t => by
    rw [← hw, ← hv, hline, affineMap_angleMap, affineMap_angleMap, hline]
    refine congrArg _ (Prod.ext ?_ ?_) <;> (dsimp only; push_cast; ring)
  have hb : ∀ t, curve (affineMap z₀ a b c d u) _ _ hpq' t ≠ puncture := fun t e => by
    have h1 : affineMap z₀ a b c d (line u p q t) = puncture := (key t).trans e
    exact (puncturedLine p q hpq t).2
      (affineMap_injective z₀ h (h1.trans (div_mul_cancel _ _).symm))
  have hcoe : ∀ t, (puncturedLine p q hpq t : Torus) = line u p q t := fun _ => rfl
  refine (puncturedSymmetry_mk h (div_mul_cancel _ _) A (puncturedLine p q hpq)
    (restrictToPunctured (curve (affineMap z₀ a b c d u) _ _ hpq') hb) (Equiv.refl ℝ)
    fun t => ?_).trans ?_
  · rw [hcoe]
    exact key t
  · exact puncturedClass_eq_slopeClass A _ hpq' (affineMap z₀ a b c d u) (Equiv.refl ℝ)
      fun _ => rfl

/-- Slopes of determinant one multiply by resolving their single crossing. -/
theorem slopeClass_mul_slopeClass {r s : ℤ} (hdet : p * s - q * r = 1) (h : IsCoprime p q)
    (h' : IsCoprime r s) (hadd : IsCoprime (p + r) (q + s)) (hsub : IsCoprime (p - r) (q - s)) :
    slopeClass A h * slopeClass A h' =
      (A : R) • slopeClass A hadd + (↑A⁻¹ : R) • slopeClass A hsub := by
  have hd : p * s - r * q = 1 := by linear_combination hdet
  have e := congrArg (puncturedLinear A hd) (x₁_mul_x₂ (R := R) A)
  simp only [map_mul, map_add, map_smul] at e
  change puncturedLinear A hd (puncturedClass A x₁) * puncturedLinear A hd (puncturedClass A x₂) =
    (A : R) • puncturedLinear A hd (puncturedClass A x₃) +
      (↑A⁻¹ : R) • puncturedLinear A hd (puncturedClass A otherResolution) at e
  rw [puncturedClass_x₁, puncturedClass_x₂, puncturedClass_x₃,
    puncturedClass_otherResolution,
    puncturedLinear_slopeClass A hd _ h (by ring) (by ring),
    puncturedLinear_slopeClass A hd _ h' (by ring) (by ring),
    puncturedLinear_slopeClass A hd _ hadd (by ring) (by ring),
    puncturedLinear_slopeClass A hd _ hsub (by ring) (by ring)] at e
  exact e

/-- The subalgebra generated by the three standard curves. -/
abbrev threeCurveSubalgebra : Subalgebra R (SkeinAlgebra puncturedOrientation R A) :=
  Algebra.adjoin R {puncturedClass A x₁, puncturedClass A x₂, puncturedClass A x₃}

lemma puncturedClass_mem_threeCurveSubalgebra :
    puncturedClass A x₁ ∈ threeCurveSubalgebra A ∧ puncturedClass A x₂ ∈ threeCurveSubalgebra A ∧
      puncturedClass A x₃ ∈ threeCurveSubalgebra A ∧
      puncturedClass A otherResolution ∈ threeCurveSubalgebra A := by
  have h : ∀ {x}, x ∈ ({puncturedClass A x₁, puncturedClass A x₂, puncturedClass A x₃} :
      Set (SkeinAlgebra puncturedOrientation R A)) → x ∈ threeCurveSubalgebra A :=
    fun hx => Algebra.subset_adjoin hx
  have h₁ := h (x := puncturedClass A x₁) (by simp)
  have h₂ := h (x := puncturedClass A x₂) (by simp)
  have h₃ := h (x := puncturedClass A x₃) (by simp)
  refine ⟨h₁, h₂, h₃, ?_⟩
  have e : puncturedClass A otherResolution =
      (A : R) • (puncturedClass A x₁ * puncturedClass A x₂) -
        ((A : R) * A) • puncturedClass A x₃ := by
    rw [x₁_mul_x₂, ← otherResolution, smul_add, smul_smul, smul_smul, Units.mul_inv, one_smul]
    abel
  rw [e]
  exact sub_mem (Subalgebra.smul_mem _ (mul_mem h₁ h₂) _) (Subalgebra.smul_mem _ h₃ _)

/-- A quarter turn preserves the subalgebra of the three standard curves. -/
lemma rotate_mem {h : IsCoprime p q} (hm : slopeClass A h ∈ threeCurveSubalgebra A) {p' q' : ℤ}
    (h' : IsCoprime p' q') (hp : p' = -q) (hq : q' = p) :
    slopeClass A h' ∈ threeCurveSubalgebra A := by
  have hd : (0 : ℤ) * 0 - (-1) * 1 = 1 := by norm_num
  obtain ⟨h₁, h₂, -, h₄⟩ := puncturedClass_mem_threeCurveSubalgebra (R := R) A
  have hle : threeCurveSubalgebra A ≤ (threeCurveSubalgebra A).comap (puncturedLinear A hd) := by
    have hlin := fun {p q p' q' : ℤ} (h : IsCoprime p q) (h' : IsCoprime p' q') =>
      puncturedLinear_slopeClass A hd h h'
    have c₁ : IsCoprime (-1 : ℤ) (-0) := isCoprime_one_left.neg_neg
    have c₃ : IsCoprime (-1 : ℤ) (-(-1)) := isCoprime_one_left.neg_neg
    refine Algebra.adjoin_le fun z hz => ?_
    rcases hz with rfl | rfl | rfl <;> rw [SetLike.mem_coe, Subalgebra.mem_comap]
    · rw [puncturedClass_x₁, hlin _ (isCoprime_one_right (x := (0 : ℤ))) (by ring) (by ring),
        ← puncturedClass_x₂]
      exact h₂
    · rw [puncturedClass_x₂, hlin _ c₁ (by ring) (by ring), slopeClass_neg A isCoprime_one_left c₁,
        ← puncturedClass_x₁]
      exact h₁
    · rw [puncturedClass_x₃, hlin _ c₃ (by ring) (by ring), slopeClass_neg A isCoprime_one_left c₃,
        ← puncturedClass_otherResolution]
      exact h₄
  have hm' := hle hm
  rwa [Subalgebra.mem_comap, puncturedLinear_slopeClass A hd h h' (by rw [hp]; ring)
    (by rw [hq]; ring)] at hm'

lemma slopeClass_mem_of_pos (n : ℕ) : ∀ {p q : ℤ} (h : IsCoprime p q), 0 ≤ p → 0 ≤ q →
    p + q = n → slopeClass A h ∈ threeCurveSubalgebra A := by
  induction n using Nat.strongRecOn with
  | ind n ih => ?_
  intro p q h hp hq hn
  obtain ⟨h₁, h₂, h₃, h₄⟩ := puncturedClass_mem_threeCurveSubalgebra (R := R) A
  rw [puncturedClass_x₁] at h₁
  rw [puncturedClass_x₂] at h₂
  rw [puncturedClass_x₃] at h₃
  rw [puncturedClass_otherResolution] at h₄
  rcases hp.eq_or_lt with rfl | hp'
  · have hq1 : q = 1 := by
      have := Int.isUnit_iff.1 (isCoprime_zero_left.1 h)
      omega
    subst hq1
    exact h₂
  rcases hq.eq_or_lt with rfl | hq'
  · have hp1 : p = 1 := by
      have := Int.isUnit_iff.1 (isCoprime_zero_right.1 h)
      omega
    subst hp1
    exact h₁
  by_cases h11 : p = 1 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := h11
    exact h₃
  obtain ⟨u, v, huv⟩ := id h
  -- the representative of `v` modulo `p` in `(0, p]`
  set a := (v - 1) % p + 1 with ha_def
  set k := (v - 1) / p
  have ha : v = a + p * k := by
    have := Int.emod_add_mul_ediv (v - 1) p
    simp only [a, k]
    linarith
  have ha0 : 0 < a := by have := Int.emod_nonneg (v - 1) hp'.ne'; omega
  have hap : a ≤ p := by have := Int.emod_lt_of_pos (v - 1) hp'; omega
  set c := -(u + q * k) with hc_def
  have hdet : a * q - c * p = 1 := by rw [hc_def]; linear_combination huv - q * ha
  have hc0 : 0 ≤ c := by
    by_contra hc
    nlinarith [mul_pos ha0 hq', show c ≤ -1 by omega]
  have hcq : c < q := by
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_right hap hq'.le, show q ≤ c by omega]
  have hv : IsCoprime a c := ⟨q, -p, by linear_combination hdet⟩
  have hw : IsCoprime (p - a) (q - c) := ⟨-c, a, by linear_combination hdet⟩
  have hsub : IsCoprime (a - (p - a)) (c - (q - c)) := ⟨q - c, -(p - a),
    by linear_combination hdet⟩
  have hsum : IsCoprime (a + (p - a)) (c + (q - c)) := ⟨-c, a, by linear_combination hdet⟩
  have small : |a - (p - a)| + |c - (q - c)| < n := by
    have h1 : |a - (p - a)| ≤ p := abs_le.2 ⟨by omega, by omega⟩
    have h2 : |c - (q - c)| ≤ q := abs_le.2 ⟨by omega, by omega⟩
    rcases lt_or_eq_of_le h2 with h2 | h2
    · omega
    rcases lt_or_eq_of_le h1 with h1 | h1
    · omega
    have hc' : c = 0 := by rcases abs_choice (c - (q - c)) with e | e <;> omega
    have ha' : a = p := by rcases abs_choice (a - (p - a)) with e | e <;> omega
    rw [ha', hc', zero_mul, sub_zero] at hdet
    have hpq : p = 1 := by
      refine Int.eq_one_of_mul_eq_one_right hp (b := q) ?_
      linarith
    exact absurd ⟨hpq, by subst hpq; linarith⟩ h11
  have mv : slopeClass A hv ∈ threeCurveSubalgebra A :=
    ih (a + c).toNat (by omega) hv ha0.le hc0 (by omega)
  have mw : slopeClass A hw ∈ threeCurveSubalgebra A :=
    ih (p - a + (q - c)).toNat (by omega) hw (by omega) (by omega) (by omega)
  have mixed : ∀ {x y : ℤ} (h : IsCoprime x y), |x| + |y| < n →
      slopeClass A h ∈ threeCurveSubalgebra A := fun {x y} h hlt => by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy] at hlt
      exact ih (x + y).toNat (by omega) h hx hy (by omega)
    · rw [abs_of_nonneg hx, abs_of_nonpos hy] at hlt
      have m := ih (-y + x).toNat (by omega) h.symm.neg_left (by omega) hx (by omega)
      rw [← slopeClass_neg A h h.neg_neg]
      exact rotate_mem A m h.neg_neg (by ring) (by ring)
    · rw [abs_of_nonpos hx, abs_of_nonneg hy] at hlt
      have m := ih (y + -x).toNat (by omega) h.symm.neg_right hy (by omega) (by omega)
      exact rotate_mem A m h (by ring) (by ring)
    · rw [abs_of_nonpos hx, abs_of_nonpos hy] at hlt
      rw [← slopeClass_neg A h h.neg_neg]
      exact ih (-x + -y).toNat (by omega) h.neg_neg (by omega) (by omega) (by omega)
  have e := slopeClass_mul_slopeClass A (by linear_combination hdet) hv hw hsum hsub
  have e' : slopeClass A hsum = (↑A⁻¹ : R) •
      (slopeClass A hv * slopeClass A hw - (↑A⁻¹ : R) • slopeClass A hsub) := by
    rw [e, add_sub_cancel_right, smul_smul, Units.inv_mul, one_smul]
  rw [slopeClass_congr A h hsum (by ring) (by ring), e']
  exact Subalgebra.smul_mem _ (sub_mem (mul_mem mv mw)
    (Subalgebra.smul_mem _ (mixed hsub small) _)) _

/-- The peripheral loop commutes with the three standard curves, hence with all slopes. -/
theorem boundaryLoop_commute_puncturedClass (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
    (h : ∀ s t, boundaryLoop s ≠ γ t) :
    Commute (puncturedClass A boundaryLoop) (puncturedClass A γ) := by
  show _ * _ = _ * _
  rw [SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk]
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (FramedLink.stack_comm_of_disjoint _ _ ?_)
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  obtain ⟨i, s, rfl⟩ := FramedLink.mem_image.1 hx
  obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hy
  exact h s t e.symm

lemma boundaryLoop_ne (t : ℝ) :
    ∀ u, boundaryLoop t ≠ x₁ u ∧ boundaryLoop t ≠ x₂ u ∧ boundaryLoop t ≠ x₃ u := by
  have hb : (boundaryLoop t : Torus) =
      angleMap 1 (π + Real.cos (2 * π * t), π + Real.sin (2 * π * t)) := by
    show loopAroundPuncture t = _
    simp [loopAroundPuncture, angleMap]
  have hπ := Real.pi_gt_three
  have hc := abs_le.1 (Real.abs_cos_le_one (2 * π * t))
  have hs := abs_le.1 (Real.abs_sin_le_one (2 * π * t))
  have h1 := Real.sin_sq_add_cos_sq (2 * π * t)
  intro u
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    replace h := congrArg Subtype.val h <;>
    first
      | rw [hb, coe_x₁, angleMap_eq_iff_angle] at h
      | rw [hb, coe_x₂, angleMap_eq_iff_angle] at h
      | rw [hb, coe_x₃, angleMap_eq_iff_angle] at h
  · exact angle_ne_zero_of_lt (a := π + Real.sin (2 * π * t))
      (abs_lt.2 ⟨by linarith, by linarith⟩) (by intro e; linarith) (by simpa using h.2)
  · exact angle_ne_zero_of_lt (a := π + Real.cos (2 * π * t))
      (abs_lt.2 ⟨by linarith, by linarith⟩) (by intro e; linarith) (by simpa using h.1)
  · refine angle_ne_pi_of_abs_lt (a := Real.sin (2 * π * t) - Real.cos (2 * π * t))
      (abs_lt.2 ⟨by linarith, by linarith⟩) ?_
    have e := congrArg₂ (fun x y : Real.Angle => y - x) h.1 h.2
    simpa [Real.Angle.coe_add, Real.Angle.coe_sub] using e

/-- Every slope class is a polynomial in the three standard curves. -/
theorem slopeClass_mem_threeCurveSubalgebra (h : IsCoprime p q) :
    slopeClass A h ∈ threeCurveSubalgebra A := by
  have pos : ∀ {x y : ℤ} (h : IsCoprime x y), 0 ≤ x → 0 ≤ y →
      slopeClass A h ∈ threeCurveSubalgebra A := fun h hx hy =>
    slopeClass_mem_of_pos A _ h hx hy (Int.toNat_of_nonneg (by omega)).symm
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
  · exact pos h hp hq
  · rw [← slopeClass_neg A h h.neg_neg]
    exact rotate_mem A (pos h.symm.neg_left (by omega) hp) h.neg_neg (by ring) (by ring)
  · exact rotate_mem A (pos h.symm.neg_right hq (by omega)) h (by ring) (by ring)
  · rw [← slopeClass_neg A h h.neg_neg]
    exact pos h.neg_neg (by omega) (by omega)

/-- The peripheral loop commutes with the subalgebra of the three standard curves. -/
theorem boundaryLoop_commute_of_mem {x : SkeinAlgebra puncturedOrientation R A}
    (hx : x ∈ threeCurveSubalgebra A) : Commute (puncturedClass A boundaryLoop) x := by
  refine Algebra.adjoin_induction (fun z hz => ?_) (fun r => Algebra.commute_algebraMap_right r _)
    (fun _ _ _ _ => Commute.add_right) (fun _ _ _ _ => Commute.mul_right) hx
  rcases hz with rfl | rfl | rfl
  · exact boundaryLoop_commute_puncturedClass A _ fun s t => (boundaryLoop_ne s t).1
  · exact boundaryLoop_commute_puncturedClass A _ fun s t => (boundaryLoop_ne s t).2.1
  · exact boundaryLoop_commute_puncturedClass A _ fun s t => (boundaryLoop_ne s t).2.2

/-- The peripheral loop is a polynomial in the three standard curves. -/
theorem boundaryLoop_mem_threeCurveSubalgebra :
    puncturedClass A boundaryLoop ∈ threeCurveSubalgebra A := by
  obtain ⟨h₁, h₂, h₃, -⟩ := puncturedClass_mem_threeCurveSubalgebra (R := R) A
  have e := longRelation (R := R) A
  rw [eq_comm, neg_eq_iff_eq_neg, ← eq_sub_iff_add_eq] at e
  rw [e]
  exact sub_mem (neg_mem (sub_mem (sub_mem (add_mem (add_mem
    (Subalgebra.smul_mem _ (pow_mem h₁ _) _) (Subalgebra.smul_mem _ (pow_mem h₂ _) _))
    (Subalgebra.smul_mem _ (pow_mem h₃ _) _))
    (Subalgebra.smul_mem _ (mul_mem (mul_mem h₁ h₂) h₃) _))
    (Subalgebra.smul_mem _ (one_mem _) _))) (Subalgebra.smul_mem _ (one_mem _) _)

/-- The peripheral loop commutes with every slope class. -/
theorem boundaryLoop_commute_slopeClass (h : IsCoprime p q) :
    Commute (puncturedClass A boundaryLoop) (slopeClass A h) :=
  boundaryLoop_commute_of_mem A (slopeClass_mem_threeCurveSubalgebra A h)

end Canon.Skein.Torus
