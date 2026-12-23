import Canon.Lemmas.Hyperbolic.Rigidity.ParabolicMatrix
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.CuspIndex

/-!
# The representation of a double twist knot with given shapes

The complement of the double twist knot `J(k, l)` is glued from two ideal octahedra.  Their shapes
`s` and `t` satisfy one equation for each band.  Conversely a solution of these equations gives a
representation of the group of the knot.  Its matrices are rational in the shapes: the element round
the first band fixes `∞` and has the eigenvalue `s * t`, the element round the second band fixes
`0`, and the meridian fixes `1`.

## Main definitions and results

* `KashaevVolumeConjecture.DoubleTwist.IsShapePair`: the equations of the two bands.
* `KashaevVolumeConjecture.DoubleTwist.IsShapePair.exists_hom`: the representation.
-/

noncomputable section

open Matrix Hyperbolic
open scoped MatrixGroups

namespace KashaevVolumeConjecture.DoubleTwist

/-- The matrices with the eigenvectors `(1, 0)` and `(p, 1)`. -/
def upperAxis (p : ℂ) : ℂˣ →* SL(2, ℂ) :=
  .mk' (fun μ => ⟨!![(μ : ℂ)⁻¹, (μ - (μ : ℂ)⁻¹) * p; 0, μ], by simp⟩) fun μ ν =>
    Subtype.ext <| by
      refine Eq.trans ?_ (mul_fin_two _ _ _ _ _ _ _ _).symm
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_comm]
      field_simp
      ring

/-- The matrices with the eigenvectors `(0, 1)` and `(1, q)`. -/
def lowerAxis (q : ℂ) : ℂˣ →* SL(2, ℂ) :=
  .mk' (fun μ => ⟨!![(μ : ℂ), 0; (μ - (μ : ℂ)⁻¹) * q, (μ : ℂ)⁻¹], by simp⟩) fun μ ν =>
    Subtype.ext <| by
      refine Eq.trans ?_ (mul_fin_two _ _ _ _ _ _ _ _).symm
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_comm]
      field_simp
      ring

/-- The shapes of the two octahedra of a double twist knot with `k` and `l` half twists in its
bands. -/
structure IsShapePair (k l : ℤ) (s t : ℂ) : Prop where
  /-- The first shape is not zero. -/
  left_ne_zero : s ≠ 0
  /-- The second shape is not zero. -/
  right_ne_zero : t ≠ 0
  /-- The first shape is not `±1`. -/
  left_sq_ne_one : s ^ 2 ≠ 1
  /-- The second shape is not `±1`. -/
  right_sq_ne_one : t ^ 2 ≠ 1
  /-- The element round the first band is not parabolic. -/
  mul_sq_ne_one : (s * t) ^ 2 ≠ 1
  /-- The element round the second band is not parabolic. -/
  ne : s ≠ t
  /-- The equation of the first band. -/
  first : (-(s * t)) ^ k = -((s - 1) * (t - 1)) / ((s + 1) * (t + 1))
  /-- The equation of the second band. -/
  second : s / t = ((s + 1) * (t - 1) / ((s - 1) * (t + 1))) ^ l

/-- The entries of the parabolic matrices that fix `1`. -/
theorem coe_parabolicMatrix_one (c : ℂ) : (parabolicMatrix 1 c).1 = !![1 + c, -c; c, 1 - c] := by
  obtain ⟨h00, h01, h10, h11⟩ := parabolicMatrix_apply 1 c
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h00.trans (by simp), h01.trans (by simp), h10, h11.trans (by simp)]

variable {s t : ℂ} {κ μ : ℂˣ}

/-- The relation of an even first band. -/
theorem relation_even (hs1 : s + 1 ≠ 0) (hs2 : s - 1 ≠ 0) (ht1 : t + 1 ≠ 0) (ht2 : t - 1 ≠ 0)
    (hst : 1 + s * t ≠ 0) (hst' : s - t ≠ 0)
    (hκ : (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1)))
    (hμ : (μ : ℂ)⁻¹ = μ * (-((s + 1) * (t + 1)) / ((s - 1) * (t - 1)))) :
    lowerAxis ((1 - t) / (s - t)) κ * (parabolicMatrix 1 ((s * t - 1) / (s - 1)))⁻¹ *
      upperAxis (s * (1 + t) / (1 + s * t)) μ =
    upperAxis (s * (1 + t) / (1 + s * t)) μ * (parabolicMatrix 1 ((s * t - 1) / (s - 1)))⁻¹ := by
  rw [parabolicMatrix_inv]
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    coe_parabolicMatrix_one]
  show !![(κ : ℂ), 0; (κ - (κ : ℂ)⁻¹) * _, (κ : ℂ)⁻¹] * _ *
    !![(μ : ℂ)⁻¹, (μ - (μ : ℂ)⁻¹) * _; 0, μ] = !![(μ : ℂ)⁻¹, (μ - (μ : ℂ)⁻¹) * _; 0, μ] * _
  rw [hμ, hκ, mul_fin_two, mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- The relation of an odd first band. -/
theorem relation_odd {l : ℂˣ} (hs : s ≠ 0) (ht : t ≠ 0) (hs1 : s + 1 ≠ 0) (hs2 : s - 1 ≠ 0)
    (ht1 : t + 1 ≠ 0) (ht2 : t - 1 ≠ 0) (hst : 1 + s * t ≠ 0) (hst' : s - t ≠ 0)
    (hl : (l : ℂ) = s * t)
    (hκ : (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1)))
    (hμ : (μ : ℂ)⁻¹ = μ * (s * t * ((s + 1) * (t + 1)) / ((s - 1) * (t - 1)))) :
    lowerAxis ((1 - t) / (s - t)) κ * (parabolicMatrix 1 ((s * t - 1) / (s - 1)))⁻¹ *
      upperAxis (s * (1 + t) / (1 + s * t)) (μ * l) =
    upperAxis (s * (1 + t) / (1 + s * t)) μ * parabolicMatrix 1 ((s * t - 1) / (s - 1)) := by
  rw [parabolicMatrix_inv]
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    coe_parabolicMatrix_one, coe_parabolicMatrix_one]
  show !![(κ : ℂ), 0; (κ - (κ : ℂ)⁻¹) * _, (κ : ℂ)⁻¹] * _ *
    !![((μ : ℂ) * l)⁻¹, (μ * l - ((μ : ℂ) * l)⁻¹) * _; 0, μ * l] =
      !![(μ : ℂ)⁻¹, (μ - (μ : ℂ)⁻¹) * _; 0, μ] * _
  rw [mul_inv, hμ, hκ, hl, mul_fin_two, mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- The relation of the second band. -/
theorem relation_second {l : ℂˣ} (hs : s ≠ 0) (ht : t ≠ 0) (hs2 : s - 1 ≠ 0)
    (hst : 1 + s * t ≠ 0) (hst' : s - t ≠ 0) (hl : (l : ℂ) = s * t)
    (hμ : (μ : ℂ)⁻¹ = μ * (t / s)) :
    upperAxis (s * (1 + t) / (1 + s * t)) l * lowerAxis ((1 - t) / (s - t)) μ *
      parabolicMatrix 1 ((s * t - 1) / (s - 1)) =
    parabolicMatrix 1 ((s * t - 1) / (s - 1)) * lowerAxis ((1 - t) / (s - t)) μ := by
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    coe_parabolicMatrix_one]
  show !![(l : ℂ)⁻¹, (l - (l : ℂ)⁻¹) * _; 0, l] *
    !![(μ : ℂ), 0; (μ - (μ : ℂ)⁻¹) * _, (μ : ℂ)⁻¹] * _ =
      _ * !![(μ : ℂ), 0; (μ - (μ : ℂ)⁻¹) * _, (μ : ℂ)⁻¹]
  rw [hμ, hl, mul_fin_two, mul_fin_two, mul_fin_two]
  have hst2 : 1 + t * s ≠ 0 := by rwa [mul_comm t]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

section Hom

open Published3

variable {G : Type} [Group G] {a b : G} {k m r n : ℤ}

/-- Matrices of the meridian and of the elements round the bands that satisfy the relations of the
bands give a representation. -/
theorem exists_hom (hab : IsTwoBridgePair (doubleTwistWord k ^ n) a b) {X V W : SL(2, ℂ)}
    (h₁ : FreeGroup.lift ![V⁻¹ * X, X] (doubleTwistWord k) = W)
    (h₂ : V * W ^ (-n) * X = X * W ^ (-n)) :
    ∃ f : G →* SL(2, ℂ), f b = X ∧ f (b * a⁻¹) = V ∧
      f (FreeGroup.lift ![a, b] (doubleTwistWord k)) = W := by
  obtain ⟨-, -, h⟩ := Links.TwoBridge.isTwoBridgePair_iff_exists_lift.1 hab
  obtain ⟨f, ha, hb⟩ := h SL(2, ℂ) (V⁻¹ * X) X (by
    rw [Published3.TwoBridgeRelation, map_zpow, h₁]
    calc W ^ n * (V⁻¹ * X) = W ^ n * V⁻¹ * (X * W ^ (-n)) * W ^ n := by group
      _ = W ^ n * V⁻¹ * (V * W ^ (-n) * X) * W ^ n := by rw [h₂]
      _ = X * W ^ n := by group)
  have h3 : f.comp (FreeGroup.lift ![a, b]) = FreeGroup.lift ![V⁻¹ * X, X] :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [ha, hb]
  exact ⟨f, hb, by rw [map_mul, map_inv, ha, hb]; group, by rw [← h₁, ← h3, MonoidHom.comp_apply]⟩

/-- The factors in the equations of the shapes are not zero. -/
theorem IsShapePair.factors_ne_zero {l : ℤ} (h : IsShapePair k l s t) :
    s + 1 ≠ 0 ∧ s - 1 ≠ 0 ∧ t + 1 ≠ 0 ∧ t - 1 ≠ 0 ∧ 1 + s * t ≠ 0 ∧ s - t ≠ 0 :=
  ⟨fun e => h.left_sq_ne_one (by linear_combination (s - 1) * e),
    fun e => h.left_sq_ne_one (by linear_combination (s + 1) * e),
    fun e => h.right_sq_ne_one (by linear_combination (t - 1) * e),
    fun e => h.right_sq_ne_one (by linear_combination (t + 1) * e),
    fun e => h.mul_sq_ne_one (by linear_combination (s * t - 1) * e),
    fun e => h.ne (sub_eq_zero.1 e)⟩

/-- **The representation with given shapes.** -/
theorem IsShapePair.exists_hom (h : IsShapePair k (2 * n) s t)
    (hab : IsTwoBridgePair (doubleTwistWord k ^ n) a b) :
    ∃ (f : G →* SL(2, ℂ)) (κ μ : ℂˣ), (μ : ℂ) = s * t ∧
      (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1)) ∧
      f b = parabolicMatrix 1 ((s * t - 1) / (s - 1)) ∧
      f (b * a⁻¹) = upperAxis (s * (1 + t) / (1 + s * t)) μ ∧
      f (FreeGroup.lift ![a, b] (doubleTwistWord k)) = lowerAxis ((1 - t) / (s - t)) κ := by
  obtain ⟨hs1, hs2, ht1, ht2, hst, hst'⟩ := h.factors_ne_zero
  have hs := h.left_ne_zero
  have ht := h.right_ne_zero
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂˣ, (μ : ℂ) = s * t := ⟨.mk0 _ (mul_ne_zero hs ht), rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂˣ, (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1)) :=
    ⟨.mk0 _ (div_ne_zero (neg_ne_zero.2 (mul_ne_zero hs2 ht1)) (mul_ne_zero hs1 ht2)), rfl⟩
  have hinv : ∀ {x : ℂˣ} {y : ℂ}, (x * x * y : ℂ) = 1 → (x : ℂ)⁻¹ = x * y := fun h =>
    inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, h])
  have hκn : ((κ ^ (-n) : ℂˣ) : ℂ)⁻¹ = (κ ^ (-n) : ℂˣ) * (t / s) := hinv (by
    have h1 := h.second
    rw [show (s + 1) * (t - 1) / ((s - 1) * (t + 1)) = -(κ : ℂ)⁻¹ by rw [hκ]; field_simp,
      (even_two_mul n).neg_zpow, inv_zpow', two_mul, neg_add, zpow_add₀ κ.ne_zero] at h1
    rw [Units.val_zpow_eq_zpow_val, ← h1]
    field_simp)
  have hw : FreeGroup.lift ![(upperAxis (s * (1 + t) / (1 + s * t)) μ)⁻¹ *
      parabolicMatrix 1 ((s * t - 1) / (s - 1)), parabolicMatrix 1 ((s * t - 1) / (s - 1))]
      (doubleTwistWord k) = lowerAxis ((1 - t) / (s - t)) κ := by
    obtain ⟨r, rfl | rfl⟩ := k.even_or_odd'
    · have h2 := relation_even (μ := μ ^ r) hs1 hs2 ht1 ht2 hst hst' hκ (hinv (by
        have h1 := h.first
        rw [(even_two_mul r).neg_zpow, two_mul, zpow_add₀ (mul_ne_zero hs ht)] at h1
        rw [Units.val_zpow_eq_zpow_val, hμ, h1]
        field_simp))
      rw [map_zpow, ← eq_mul_inv_iff_mul_eq, ← eq_mul_inv_iff_mul_eq] at h2
      rw [h2, lift_doubleTwistWord_even, (zpow_inv_mul_eq _ _ _).2]
      group
    · have h2 := relation_odd (μ := μ ^ r) hs ht hs1 hs2 ht1 ht2 hst hst'
        hμ hκ (hinv (by
        have h1 := h.first
        rw [(odd_two_mul_add_one r).neg_zpow, two_mul, zpow_add_one₀ (mul_ne_zero hs ht),
          zpow_add₀ (mul_ne_zero hs ht), neg_div, neg_inj, eq_div_iff (mul_ne_zero hs1 ht1)] at h1
        rw [Units.val_zpow_eq_zpow_val, hμ, mul_div_assoc', div_eq_one_iff_eq (mul_ne_zero hs2 ht2)]
        linear_combination h1))
      rw [map_mul, map_zpow, ← eq_mul_inv_iff_mul_eq, ← eq_mul_inv_iff_mul_eq] at h2
      rw [h2, lift_doubleTwistWord_odd, (zpow_inv_mul_eq _ _ _).2]
      group
  obtain ⟨f, hf⟩ := DoubleTwist.exists_hom hab hw (by
    rw [← map_zpow]
    exact relation_second hs ht hs2 hst hst' hμ hκn)
  exact ⟨f, κ, μ, hμ, hκ, hf⟩

end Hom

end KashaevVolumeConjecture.DoubleTwist
