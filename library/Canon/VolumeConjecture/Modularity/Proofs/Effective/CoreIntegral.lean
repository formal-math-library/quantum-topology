/-
The integral near the saddle from the certificates of a core.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneForm
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneLevels

/-!
# The integral near a certified saddle

A core certificate and a test of the decay on its ball bound the integral over the image
`G = x₀ + B {|w|² ≤ R}` of the ball from below, as the levels over a region ask for it.  Integer
tests place `G` between the ellipsoid of a plane certificate and its inner region.

## Main definitions

* `PlaneData.saddleTest`: the test that the saddle lies in the boxes of a plane.
* `CoreCertificate.regionTest`: the test of the two inclusions.

## Main results

* `PlaneData.fits_point`, `CoreCertificate.le_re_setIntegral_core`
* `CoreCertificate.core_subset_planeEllipsoid`, `CoreCertificate.planeEllipsoid_subset_innerSet`
-/

noncomputable section

open MeasureTheory Finset Matrix VolumeConjecture.Expansion
open VolumeConjecture.Expansion.DilogData (schurPos)
open scoped Real

/-- The gradient of the potential vanishes at a checked saddle in every direction. -/
theorem VolumeConjecture.Expansion.SaddleData.lineDeriv_eq_zero {n : ℕ} {S : SaddleData n}
    {D : DilogData n} {u : ℂ} (hu : S.root.IsRoot u) (hS : S.check D = true) (q : Fin n → ℂ) :
    D.lineDeriv (S.point u) q = 0 := by
  have hz : complexPoint (fun k => (S.point u k).re) (fun k => (S.point u k).im) = S.point u :=
    funext fun k => by simp [complexPoint_apply, Complex.re_add_im]
  rw [← hz, D.lineDeriv_eq_sum]
  simp [SaddleData.gradient_eq_zero hu hS]

namespace VolumeConjecture.ModularityAux

variable {n : ℕ}

/-- The test that the saddle of the data lies in the boxes of the plane. -/
def PlaneData.saddleTest (P : PlaneData n) (S : SaddleData n) : Bool :=
  decide (∀ k : Fin n, (P.saddleRe.range k).1 ≤
      S.shift k * 2 ^ (argPrecision + 1) + (S.root.fracBall (S.expFrac k)).argInterval.1 ∧
    S.shift k * 2 ^ (argPrecision + 1) + (S.root.fracBall (S.expFrac k)).argInterval.2 ≤
      (P.saddleRe.range k).2 ∧ S.checkIm k (P.saddleIm.range k) = true)

/-- The saddle lies in the boxes. -/
theorem PlaneData.fits_point {P : PlaneData n} {S : SaddleData n} {D : DilogData n} {u : ℂ}
    (hu : S.root.IsRoot u) (hS : S.check D = true) (h : P.saddleTest S = true) :
    P.Fits (fun k => (S.point u k).re) fun k => (S.point u k).im := by
  have h := of_decide_eq_true h
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨a, b⟩ := SaddleData.re_point_mem hu hS k
    obtain ⟨h1, h2, -⟩ := h k
    rw [div_le_iff₀ (by positivity)] at a
    rw [le_div_iff₀ (by positivity)] at b
    rw [show (2 : ℝ) ^ 17 = 2 ^ (argPrecision + 1) from rfl]
    exact ⟨((Int.cast_le (R := ℝ)).2 h1).trans a, b.trans ((Int.cast_le (R := ℝ)).2 h2)⟩
  · obtain ⟨a, b⟩ := SaddleData.im_point_mem hu (h k).2.2
    rw [div_le_iff₀ (by positivity)] at a
    rw [le_div_iff₀ (by positivity)] at b
    exact ⟨a, b⟩

namespace CoreCertificate

variable {D : DilogData n} {C : CoreCertificate n D.numTerms} {S : SaddleData n} {P : PlaneData n}
  {F : PlaneForm n D.numTerms} {u : ℂ}

/-- **The integral near the saddle**, as the levels over a region ask for it. -/
theorem le_re_setIntegral_core (hn : 0 < n) (hu : S.root.IsRoot u) (hS : S.check D = true)
    (hC : C.check S P = true) (hF : F.check C S P = true) (h32 : 32 ≤ C.level)
    (hB : (Matrix.of C.basis).det ≠ 0) {K : ℚ}
    (hK : K ≤ |(Matrix.of C.basis).det| * (1 - C.lossUpper S P)) {N : ℕ} (hN : C.level ≤ N) :
    (K : ℝ) * √(2 * π / N) ^ n ≤
      (∫ x in planeEllipsoid (fun k => (S.point u k).re) C.basisMatrix C.radiusSq,
        Complex.exp (D.exponent N (complexPoint x ((fun k => (S.point u k).im) +
            P.slantMatrix *ᵥ (x - fun k => (S.point u k).re))) -
          D.exponent N (complexPoint (fun k => (S.point u k).re) fun k => (S.point u k).im))).re :=
    by
  set x₀ : Fin n → ℝ := fun k => (S.point u k).re
  set v : Fin n → ℝ := fun k => (S.point u k).im
  have hz : complexPoint x₀ v = S.point u :=
    funext fun k => by simp [x₀, v, complexPoint_apply, Complex.re_add_im]
  have hcrit : ∀ q, D.lineDeriv (complexPoint x₀ v) q = 0 := fun q => by
    rw [hz]; exact SaddleData.lineDeriv_eq_zero hu hS q
  have hdet : C.basisMatrix.det ≠ 0 := by rw [det_basisMatrix]; exact_mod_cast hB
  have h := le_re_setIntegral_plane D hn (0 : Fin n → ℝ) hdet (A := P.slantMatrix)
    (N₀ := (C.level : ℝ)) (by exact_mod_cast h32) (C.toBudget S P)
    (hz.symm ▸ CoreCertificate.holds hu hS hC) hcrit
    (fun w hw => PlaneForm.potential_le hu hS hC hF hz hcrit hw)
    (N := N) (Nat.cast_le.2 hN)
  simp only [Pi.zero_apply, sub_zero, add_zero] at h
  refine (mul_le_mul_of_nonneg_right (le_abs_det_mul hu hS hC hK) (by positivity)).trans ?_
  simpa [toBudget] using h

/-- An entry of the norm of a plane certificate. -/
def normRat (Q : PlaneCertificate n) (i k : Fin n) : ℚ :=
  ((((Q.norm.getD i []).getD k (0, 0)).1 : ℚ) - ((Q.norm.getD i []).getD k (0, 0)).2) / 2 ^ 6

variable (C) in
/-- The form that is positive when the ellipsoid of the plane certificate lies in the image of the
ball. -/
def ellipsoidEntry (Q : PlaneCertificate n) (a b : Fin n) : ℚ :=
  C.radiusSq * ∑ i, (∑ k, normRat Q i k * C.basis k a) * (∑ k, normRat Q i k * C.basis k b) -
    if a = b then ((Q.radius : ℚ) / 2 ^ 10) ^ 2 else 0

/-- Room for a displacement whose square is at most `q` between the box `J`, in units of `2⁻¹⁷`,
and the side `I`, in units of `1/256`. -/
def roomTest (I : ℕ × ℕ) (J : ℤ × ℤ) (q : ℚ) : Bool :=
  decide ((I.1 : ℚ) ≤ J.1 / 512 ∧ 65536 * q ≤ (J.1 / 512 - I.1) ^ 2 ∧
    (J.2 : ℚ) / 512 ≤ I.2 ∧ 65536 * q ≤ ((I.2 : ℚ) - J.2 / 512) ^ 2)

variable (C) in
/-- The test of the inclusions. -/
def regionTest (D' : DilogData n) (Q : PlaneCertificate n) : Bool :=
  decide (0 < Q.radius ∧ 0 ≤ C.radiusSq) &&
    schurPos n (fun a b => ⌊C.ellipsoidEntry Q a b * 2 ^ 40⌋ - if a = b then (n : ℤ) else 0) &&
    decide (∀ i : Fin n, roomTest (Q.innerRegion.getD i (0, 0)) (Q.plane.saddleRe.range i)
      (C.radiusSq * ∑ a, C.basis i a ^ 2) = true) &&
    decide (∀ j : Fin D'.numTerms, roomTest ((Q.innerArgRegion D').getD j (0, 0))
      ((D'.term j).atN * 2 ^ 17 + lowerForm (D'.term j).coeff Q.plane.saddleRe,
        (D'.term j).atN * 2 ^ 17 + upperForm (D'.term j).coeff Q.plane.saddleRe)
      (C.radiusSq * ∑ a, (∑ i, ((D'.term j).coeff i : ℚ) * C.basis i a) ^ 2) = true)

theorem mem_side_of_roomTest {I : ℕ × ℕ} {J : ℤ × ℤ} {q : ℚ} (h : roomTest I J q = true)
    {c d : ℝ} (h1 : (J.1 : ℝ) ≤ c * 2 ^ 17) (h2 : c * 2 ^ 17 ≤ J.2) (hd : d ^ 2 ≤ q) :
    (I.1 : ℝ) ≤ (c + d) * 256 ∧ (c + d) * 256 ≤ I.2 := by
  obtain ⟨a1, a2, b1, b2⟩ := of_decide_eq_true h
  have a1' := (Rat.cast_le (K := ℝ)).2 a1
  have a2' := (Rat.cast_le (K := ℝ)).2 a2
  have b1' := (Rat.cast_le (K := ℝ)).2 b1
  have b2' := (Rat.cast_le (K := ℝ)).2 b2
  push_cast at a1' a2' b1' b2'
  have hd' : (d * 256) ^ 2 ≤ 65536 * (q : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 65536)]
  obtain ⟨l, -⟩ := abs_le.1 (abs_le_of_sq_le_sq (hd'.trans a2') (sub_nonneg.2 a1'))
  obtain ⟨-, m⟩ := abs_le.1 (abs_le_of_sq_le_sq (hd'.trans b2') (sub_nonneg.2 b1'))
  constructor <;> linarith

variable {Q : PlaneCertificate n} {x₀ : Fin n → ℝ}

/-- The ellipsoid of the plane certificate lies in the image of the ball. -/
theorem core_subset_planeEllipsoid (hB : (Matrix.of C.basis).det ≠ 0)
    (h : C.regionTest D Q = true) :
    Q.core x₀ ⊆ planeEllipsoid x₀ C.basisMatrix C.radiusSq := fun x hx => by
  simp only [regionTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr, hR⟩, hform⟩, -⟩, -⟩ := h
  have hdet : C.basisMatrix.det ≠ 0 := by rw [det_basisMatrix]; exact_mod_cast hB
  rw [mem_planeEllipsoid_iff hdet]
  set w := C.basisMatrix⁻¹ *ᵥ (x - x₀)
  have hd : x - x₀ = C.basisMatrix *ᵥ w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mulVec]
  have hq := quad_nonneg_of_schurPos_floor (C.ellipsoidEntry Q)
    (fun a b => by simp only [ellipsoidEntry, eq_comm (a := a) (b := b), mul_comm
      (∑ k, normRat Q _ k * C.basis k a)]) hform w
  set c : Fin n → Fin n → ℚ := fun i a => ∑ k, normRat Q i k * C.basis k a
  have hM : ∀ i, (Q.normMatrix *ᵥ (x - x₀)) i = ∑ a, (c i a : ℝ) * w a := fun i => by
    rw [hd, Matrix.mulVec_mulVec]
    simp [c, Matrix.mulVec, dotProduct, Matrix.mul_apply, PlaneCertificate.normMatrix, normRat,
      basisMatrix]
  have hE : ∀ a b, C.ellipsoidEntry Q a b = C.radiusSq * ∑ i, c i a * c i b -
      if a = b then ((Q.radius : ℚ) / 2 ^ 10) ^ 2 else 0 := fun a b => rfl
  have hsq : ∀ i, (∑ a, (c i a : ℝ) * w a) ^ 2 =
      ∑ a, ∑ b, (c i a : ℝ) * c i b * (w a * w b) := fun i => by
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have e : ∑ a, ∑ b, (C.ellipsoidEntry Q a b : ℝ) * (w a * w b) =
      (C.radiusSq : ℝ) * ∑ i, (Q.normMatrix *ᵥ (x - x₀)) i ^ 2 -
        ((Q.radius : ℝ) / 2 ^ 10) ^ 2 * sqSum w := by
    simp only [hM, hsq, hE, sqSum, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, sub_mul, mul_sum,
      sum_mul, sum_sub_distrib]
    congr 1
    · conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
    · simp [apply_ite (Rat.cast : ℚ → ℝ), ← pow_two]
  have hpos : (0 : ℝ) < ((Q.radius : ℝ) / 2 ^ 10) ^ 2 := by
    have : (0 : ℝ) < Q.radius := Nat.cast_pos.2 hr
    positivity
  have hR' : (0 : ℝ) ≤ (C.radiusSq : ℝ) := Rat.cast_nonneg.2 hR
  have := mul_le_mul_of_nonneg_left (show _ ≤ ((Q.radius : ℝ) / 2 ^ 10) ^ 2 from hx) hR'
  refine le_of_mul_le_mul_left ?_ hpos
  nlinarith

/-- The image of the ball lies in the inner region. -/
theorem planeEllipsoid_subset_innerSet {v : Fin n → ℝ} (hP : Q.plane.Fits x₀ v)
    (h : C.regionTest D Q = true) :
    planeEllipsoid x₀ C.basisMatrix C.radiusSq ⊆ Q.innerSet D := by
  simp only [regionTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hco⟩, harg⟩ := h
  rintro _ ⟨w, hw, rfl⟩
  have hcs : ∀ (p : Fin n → ℚ), (∑ a, (p a : ℝ) * w a) ^ 2 ≤
      ((C.radiusSq * ∑ a, p a ^ 2 : ℚ) : ℝ) := fun p => by
    push_cast
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [mul_comm (C.radiusSq : ℝ)]
    exact mul_le_mul_of_nonneg_left hw (sum_nonneg fun a _ => sq_nonneg _)
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have e : (x₀ + C.basisMatrix *ᵥ w) i = x₀ i + ∑ a, (C.basis i a : ℝ) * w a := rfl
    dsimp only
    rw [e]
    exact mem_side_of_roomTest (hco i) (hP.1 i).1 (hP.1 i).2 (hcs _)
  · have e : (D.term j).realArg (x₀ + C.basisMatrix *ᵥ w) = (D.term j).realArg x₀ +
        ∑ a, ((∑ i, ((D.term j).coeff i : ℚ) * C.basis i a : ℚ) : ℝ) * w a := by
      push_cast
      simp only [DilogTerm.realArg, Pi.add_apply, mul_add, sum_add_distrib, sum_mul,
        Matrix.mulVec, dotProduct, basisMatrix, Matrix.of_apply, mul_sum, mul_assoc]
      rw [sum_comm (f := fun a i => _)]
      ring
    dsimp only
    rw [e]
    obtain ⟨l, m⟩ := linearForm_mem (c := (D.term j).coeff) hP.1
    rw [D.sum_coeff_mul] at l m
    refine mem_side_of_roomTest (harg j) ?_ ?_ (hcs _) <;> push_cast <;> linarith

end CoreCertificate

end VolumeConjecture.ModularityAux

end
