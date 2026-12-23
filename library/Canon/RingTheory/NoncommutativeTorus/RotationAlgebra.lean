import Canon.Lemmas.NoncommutativeTorus.Laurent
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.Completion

/-!
# The rotation algebra

For a real number `θ` put `t = exp (π i θ)`, a complex number of absolute value one.  The Laurent
polynomial model `NoncommutativeTorus.LaurentAlgebra θ` of the noncommutative torus, the complex
algebra on invertible generators `l`, `m` with `l * m = t ^ 2 • (m * l)`, then carries the
involution that makes `l` and `m` unitary.  The rotation algebra `A_θ` is the completion of this
star algebra in its universal C*-norm.

## Main definitions

* `NoncommutativeTorus.LaurentAlgebra.starLinear θ`: the involution, as a conjugate linear map;
  it is the star of the instances `NoncommutativeTorus.LaurentAlgebra.instStarRing` and
  `NoncommutativeTorus.LaurentAlgebra.instStarModule`.
* `NoncommutativeTorus.universalNorm θ`: the universal C*-seminorm of the Laurent algebra, the
  supremum of the operator norms in all representations on Hilbert spaces.
* `NoncommutativeTorus.NormedLaurentAlgebra θ`: the Laurent algebra as a seminormed ring.
* `NoncommutativeTorus.RotationAlgebra θ`: the rotation algebra `A_θ`, with its C*-algebra
  structure `NoncommutativeTorus.RotationAlgebra.instCStarAlgebra`.
* `NoncommutativeTorus.RotationAlgebra.of θ`: the star algebra map from the Laurent algebra to
  `A_θ`.
* `NoncommutativeTorus.RotationAlgebra.l θ`, `NoncommutativeTorus.RotationAlgebra.m θ`: the
  generators of `A_θ`.

The universal property of `A_θ`, and its identification with the norm closure of Rieffel's
operators on `ℓ²(ℤ × ℤ)`, are in `Canon.Lemmas.NoncommutativeTorus.RotationCompletion`.

## Implementation notes

The involution is defined on the basis `e p q = t ^ (-(p * q)) • (l ^ p * m ^ q)` of the Laurent
algebra: it sends `e p q` to `e (-p) (-q)` and conjugates the coefficients.  The Hilbert spaces of
the representations are taken in the lowest universe; representations on Hilbert spaces of any
universe have the same supremum.
-/

namespace NoncommutativeTorus

namespace LaurentAlgebra

/-- The coordinates of `e p q` in the basis of the vectors `e p q`. -/
theorem repr_e (θ : ℂ) (a : ℤ × ℤ) : (basis θ).repr (e θ a.1 a.2) = Finsupp.single a 1 := by
  rw [← basis_apply, Module.Basis.repr_self]

/-- The involution of the Laurent algebra at a real `θ`, as a conjugate linear map: it sends
`∑ c (p, q) • e p q` to `∑ conj (c (p, q)) • e (-p) (-q)`. -/
noncomputable def starLinear (θ : ℝ) :
    LaurentAlgebra (θ : ℂ) →ₛₗ[starRingEnd ℂ] LaurentAlgebra (θ : ℂ) where
  toFun x := ((basis (θ : ℂ)).repr x).sum fun a c => starRingEnd ℂ c • e (θ : ℂ) (-a.1) (-a.2)
  map_add' x y := by
    rw [map_add, Finsupp.sum_add_index']
    · intro a
      rw [map_zero, zero_smul]
    · intro a c d
      rw [map_add, add_smul]
  map_smul' c x := by
    rw [map_smul, Finsupp.sum_smul_index', Finsupp.smul_sum]
    · refine Finsupp.sum_congr fun a _ => ?_
      rw [smul_eq_mul, map_mul, smul_smul]
    · intro a
      rw [map_zero, zero_smul]

/-- The involution sends `e p q` to `e (-p) (-q)`. -/
theorem starLinear_e (θ : ℝ) (p q : ℤ) : starLinear θ (e (θ : ℂ) p q) = e (θ : ℂ) (-p) (-q) := by
  change ((basis (θ : ℂ)).repr (e (θ : ℂ) p q)).sum
    (fun a c => starRingEnd ℂ c • e (θ : ℂ) (-a.1) (-a.2)) = _
  rw [repr_e (θ : ℂ) (p, q), Finsupp.sum_single_index (by rw [map_zero, zero_smul]), map_one,
    one_smul]

/-- The involution reverses the products of the vectors `e p q`. -/
theorem starLinear_e_mul_e (θ : ℝ) (a b : ℤ × ℤ) :
    starLinear θ (e (θ : ℂ) a.1 a.2 * e (θ : ℂ) b.1 b.2) =
      starLinear θ (e (θ : ℂ) b.1 b.2) * starLinear θ (e (θ : ℂ) a.1 a.2) := by
  have hconj : starRingEnd ℂ (parameter (θ : ℂ) ^ (a.1 * b.2 - a.2 * b.1)) =
      parameter (θ : ℂ) ^ (-b.1 * -a.2 - -b.2 * -a.1) := by
    rw [map_zpow₀, ← Complex.inv_eq_conj (norm_parameter_ofReal θ), inv_zpow, ← zpow_neg]
    congr 1
    ring
  rw [e_mul_e, LinearMap.map_smulₛₗ, starLinear_e, starLinear_e, starLinear_e, e_mul_e, hconj,
    neg_add_rev, neg_add_rev, add_comm (-b.1), add_comm (-b.2)]

/-- The involution reverses products. -/
theorem starLinear_mul (θ : ℝ) (x y : LaurentAlgebra (θ : ℂ)) :
    starLinear θ (x * y) = starLinear θ y * starLinear θ x := by
  have h1 : ∀ (a : ℤ × ℤ) (y : LaurentAlgebra (θ : ℂ)),
      starLinear θ (e (θ : ℂ) a.1 a.2 * y) = starLinear θ y * starLinear θ (e (θ : ℂ) a.1 a.2) := by
    intro a y
    have h := (basis (θ : ℂ)).ext
      (f₁ := (starLinear θ).comp (LinearMap.mulLeft ℂ (e (θ : ℂ) a.1 a.2)))
      (f₂ := (LinearMap.mulRight ℂ (starLinear θ (e (θ : ℂ) a.1 a.2))).comp (starLinear θ))
      fun b => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          basis_apply]
        exact starLinear_e_mul_e θ a b
    exact LinearMap.congr_fun h y
  have h2 := (basis (θ : ℂ)).ext
    (f₁ := (starLinear θ).comp (LinearMap.mulRight ℂ y))
    (f₂ := (LinearMap.mulLeft ℂ (starLinear θ y)).comp (starLinear θ))
    fun a => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        basis_apply]
      exact h1 a y
  exact LinearMap.congr_fun h2 x

/-- The involution is an involution. -/
theorem starLinear_starLinear (θ : ℝ) (x : LaurentAlgebra (θ : ℂ)) :
    starLinear θ (starLinear θ x) = x := by
  have h := (basis (θ : ℂ)).ext (f₁ := (starLinear θ).comp (starLinear θ)) (f₂ := LinearMap.id)
    fun a => by
      simp only [LinearMap.comp_apply, basis_apply, starLinear_e, neg_neg, LinearMap.id_apply]
  exact LinearMap.congr_fun h x

/-- The star structure of the Laurent algebra at a real `θ`: the conjugate linear map that
reverses products and sends `l`, `m` to their inverses. -/
noncomputable instance instStarRing (θ : ℝ) : StarRing (LaurentAlgebra (θ : ℂ)) where
  star := starLinear θ
  star_involutive := starLinear_starLinear θ
  star_mul := starLinear_mul θ
  star_add := map_add (starLinear θ)

/-- The star of the Laurent algebra at a real `θ` is conjugate linear. -/
instance instStarModule (θ : ℝ) : StarModule ℂ (LaurentAlgebra (θ : ℂ)) where
  star_smul c x := LinearMap.map_smulₛₗ (starLinear θ) c x

/-- The star of `e p q` is `e (-p) (-q)`. -/
theorem star_e (θ : ℝ) (p q : ℤ) : star (e (θ : ℂ) p q) = e (θ : ℂ) (-p) (-q) :=
  starLinear_e θ p q

end LaurentAlgebra

open LaurentAlgebra

/-- The universal C*-seminorm of the Laurent algebra at a real `θ`: the supremum of the operator
norms `‖π x‖` over all representations `π` of the star algebra on complex Hilbert spaces, that is,
over all star algebra maps from the Laurent algebra to the bounded operators of a Hilbert
space. -/
noncomputable def universalNorm (θ : ℝ) (x : LaurentAlgebra (θ : ℂ)) : ℝ :=
  sSup {r : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (π : LaurentAlgebra (θ : ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)), ‖π x‖ = r}

section Representation

variable {θ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : LaurentAlgebra (θ : ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- A representation on a Hilbert space sends the vectors `e p q` to operators of norm at most
one. -/
theorem norm_map_e_le_one (p q : ℤ) : ‖π (e (θ : ℂ) p q)‖ ≤ 1 := by
  have h : star (π (e (θ : ℂ) p q)) * π (e (θ : ℂ) p q) = 1 := by
    have he := e_mul_e_neg (θ : ℂ) (-p) (-q)
    rw [neg_neg, neg_neg] at he
    rw [← map_star, ← map_mul, star_e, he, map_one]
  have h1 : ‖π (e (θ : ℂ) p q)‖ * ‖π (e (θ : ℂ) p q)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (π (e (θ : ℂ) p q))]

/-- The operator norms of an element of the Laurent algebra in the representations on Hilbert
spaces are bounded by the sum of the absolute values of its coefficients. -/
theorem norm_map_le_sum_norm (x : LaurentAlgebra (θ : ℂ)) :
    ‖π x‖ ≤ ((basis (θ : ℂ)).repr x).sum fun _ c => ‖c‖ := by
  have hx : x = ∑ a ∈ ((basis (θ : ℂ)).repr x).support,
      (basis (θ : ℂ)).repr x a • e (θ : ℂ) a.1 a.2 := by
    conv_lhs => rw [← (basis (θ : ℂ)).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun a _ => by rw [basis_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [map_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_map_e_le_one π a.1 a.2)

end Representation

/-- The universal C*-seminorm dominates the operator norm in every representation on a Hilbert
space of the lowest universe. -/
theorem norm_map_le_universalNorm {θ : ℝ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : LaurentAlgebra (θ : ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))
    (x : LaurentAlgebra (θ : ℂ)) : ‖π x‖ ≤ universalNorm θ x :=
  le_csSup ⟨_, by
    rintro _ ⟨H, _, _, _, ρ, rfl⟩
    exact norm_map_le_sum_norm ρ x⟩ ⟨H, _, _, _, π, rfl⟩

/-- A nonnegative bound for the operator norms of an element in all representations on Hilbert
spaces bounds its universal C*-seminorm. -/
theorem universalNorm_le {θ : ℝ} {x : LaurentAlgebra (θ : ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : LaurentAlgebra (θ : ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)), ‖π x‖ ≤ C) :
    universalNorm θ x ≤ C :=
  Real.sSup_le (by
    rintro _ ⟨H, _, _, _, π, rfl⟩
    exact h H π) hC

/-- The universal C*-seminorm is nonnegative. -/
theorem universalNorm_nonneg (θ : ℝ) (x : LaurentAlgebra (θ : ℂ)) : 0 ≤ universalNorm θ x :=
  Real.sSup_nonneg (by
    rintro _ ⟨H, _, _, _, π, rfl⟩
    exact norm_nonneg _)

/-- The universal C*-seminorm of zero is zero. -/
theorem universalNorm_zero (θ : ℝ) : universalNorm θ 0 = 0 :=
  le_antisymm (universalNorm_le le_rfl fun H _ _ _ π => by rw [map_zero, norm_zero])
    (universalNorm_nonneg θ 0)

/-- The universal C*-seminorm is subadditive. -/
theorem universalNorm_add_le (θ : ℝ) (x y : LaurentAlgebra (θ : ℂ)) :
    universalNorm θ (x + y) ≤ universalNorm θ x + universalNorm θ y :=
  universalNorm_le (add_nonneg (universalNorm_nonneg θ x) (universalNorm_nonneg θ y))
    fun H _ _ _ π => by
      rw [map_add]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_map_le_universalNorm π x) (norm_map_le_universalNorm π y))

/-- The universal C*-seminorm is even. -/
theorem universalNorm_neg (θ : ℝ) (x : LaurentAlgebra (θ : ℂ)) :
    universalNorm θ (-x) = universalNorm θ x := by
  have h : ∀ y : LaurentAlgebra (θ : ℂ), universalNorm θ (-y) ≤ universalNorm θ y := fun y =>
    universalNorm_le (universalNorm_nonneg θ y) fun H _ _ _ π => by
      rw [map_neg, norm_neg]
      exact norm_map_le_universalNorm π y
  exact le_antisymm (h x) (by simpa only [neg_neg] using h (-x))

/-- The universal C*-seminorm is submultiplicative. -/
theorem universalNorm_mul_le (θ : ℝ) (x y : LaurentAlgebra (θ : ℂ)) :
    universalNorm θ (x * y) ≤ universalNorm θ x * universalNorm θ y :=
  universalNorm_le (mul_nonneg (universalNorm_nonneg θ x) (universalNorm_nonneg θ y))
    fun H _ _ _ π => by
      rw [map_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul (norm_map_le_universalNorm π x)
        (norm_map_le_universalNorm π y) (norm_nonneg _) (universalNorm_nonneg θ x))

/-- The universal C*-seminorm of a scalar multiple. -/
theorem universalNorm_smul_le (θ : ℝ) (c : ℂ) (x : LaurentAlgebra (θ : ℂ)) :
    universalNorm θ (c • x) ≤ ‖c‖ * universalNorm θ x :=
  universalNorm_le (mul_nonneg (norm_nonneg c) (universalNorm_nonneg θ x)) fun H _ _ _ π => by
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_map_le_universalNorm π x) (norm_nonneg c)

/-- The involution preserves the universal C*-seminorm. -/
theorem universalNorm_star (θ : ℝ) (x : LaurentAlgebra (θ : ℂ)) :
    universalNorm θ (star x) = universalNorm θ x := by
  have h : ∀ y : LaurentAlgebra (θ : ℂ), universalNorm θ (star y) ≤ universalNorm θ y := fun y =>
    universalNorm_le (universalNorm_nonneg θ y) fun H _ _ _ π => by
      rw [map_star, norm_star]
      exact norm_map_le_universalNorm π y
  exact le_antisymm (h x) (by simpa only [star_star] using h (star x))

/-- The C*-identity of the universal C*-seminorm, as an inequality. -/
theorem universalNorm_mul_self_le (θ : ℝ) (x : LaurentAlgebra (θ : ℂ)) :
    universalNorm θ x * universalNorm θ x ≤ universalNorm θ (star x * x) := by
  have h : universalNorm θ x ≤ √(universalNorm θ (star x * x)) :=
    universalNorm_le (Real.sqrt_nonneg _) fun H _ _ _ π => by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq, ← CStarRing.norm_star_mul_self, ← map_star, ← map_mul]
      exact norm_map_le_universalNorm π (star x * x)
  calc universalNorm θ x * universalNorm θ x
      ≤ √(universalNorm θ (star x * x)) * √(universalNorm θ (star x * x)) :=
        mul_le_mul h h (universalNorm_nonneg θ x) (Real.sqrt_nonneg _)
    _ = universalNorm θ (star x * x) := Real.mul_self_sqrt (universalNorm_nonneg θ _)

/-- The universal C*-seminorm of `-x + x` is zero. -/
theorem universalNorm_neg_add_self (θ : ℝ) (x : LaurentAlgebra (θ : ℂ)) :
    universalNorm θ (-x + x) = 0 := by
  rw [neg_add_cancel, universalNorm_zero]

/-- The universal C*-seminorm of `-x + y` is symmetric in `x` and `y`. -/
theorem universalNorm_neg_add_comm (θ : ℝ) (x y : LaurentAlgebra (θ : ℂ)) :
    universalNorm θ (-x + y) = universalNorm θ (-y + x) := by
  rw [← universalNorm_neg, neg_add, neg_neg, add_comm]

/-- The triangle inequality for the universal C*-seminorm of `-x + y`. -/
theorem universalNorm_neg_add_le (θ : ℝ) (x y z : LaurentAlgebra (θ : ℂ)) :
    universalNorm θ (-x + z) ≤ universalNorm θ (-x + y) + universalNorm θ (-y + z) := by
  have h := universalNorm_add_le θ (-x + y) (-y + z)
  rwa [add_assoc, add_neg_cancel_left] at h

/-- The Laurent algebra at a real `θ`, taken with its universal C*-seminorm. -/
def NormedLaurentAlgebra (θ : ℝ) : Type :=
  LaurentAlgebra (θ : ℂ)

namespace NormedLaurentAlgebra

/-- The ring structure of the Laurent algebra. -/
noncomputable instance instRing (θ : ℝ) : Ring (NormedLaurentAlgebra θ) :=
  LaurentAlgebra.instRing (θ : ℂ)

/-- The complex algebra structure of the Laurent algebra. -/
noncomputable instance instAlgebra (θ : ℝ) : Algebra ℂ (NormedLaurentAlgebra θ) :=
  LaurentAlgebra.instAlgebra (θ : ℂ)

/-- The star structure of the Laurent algebra. -/
noncomputable instance instStarRing (θ : ℝ) : StarRing (NormedLaurentAlgebra θ) :=
  LaurentAlgebra.instStarRing θ

/-- The star of the Laurent algebra is conjugate linear. -/
instance instStarModule (θ : ℝ) : StarModule ℂ (NormedLaurentAlgebra θ) :=
  LaurentAlgebra.instStarModule θ

/-- The Laurent algebra at a real `θ` is a seminormed ring in its universal C*-seminorm. -/
noncomputable instance instSeminormedRing (θ : ℝ) : SeminormedRing (NormedLaurentAlgebra θ) where
  norm := universalNorm θ
  dist x y := universalNorm θ (-x + y)
  dist_self := universalNorm_neg_add_self θ
  dist_comm := universalNorm_neg_add_comm θ
  dist_triangle := universalNorm_neg_add_le θ
  dist_eq _ _ := rfl
  norm_mul_le := universalNorm_mul_le θ

/-- The Laurent algebra at a real `θ` is a seminormed algebra in its universal C*-seminorm. -/
noncomputable instance instNormedAlgebra (θ : ℝ) : NormedAlgebra ℂ (NormedLaurentAlgebra θ) where
  norm_smul_le := universalNorm_smul_le θ

open UniformSpace

variable (θ : ℝ)

/-- The involution of the Laurent algebra is uniformly continuous in the universal
C*-seminorm. -/
theorem uniformContinuous_star :
    UniformContinuous (star : NormedLaurentAlgebra θ → NormedLaurentAlgebra θ) :=
  (AddMonoidHomClass.isometry_of_norm (starAddEquiv : NormedLaurentAlgebra θ ≃+ _)
    (universalNorm_star θ)).uniformContinuous

/-- The star structure of the completion of the Laurent algebra in its universal C*-seminorm: the
extension by continuity of the involution of the Laurent algebra. -/
noncomputable instance instStarRingCompletion : StarRing (Completion (NormedLaurentAlgebra θ)) where
  star := Completion.map star
  star_involutive x := by
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id
    | ih a =>
      rw [Completion.map_coe (uniformContinuous_star θ),
        Completion.map_coe (uniformContinuous_star θ), star_star]
  star_mul x y := by
    induction x, y using Completion.induction_on₂ with
    | hp =>
      have h1 : Continuous fun q : Completion (NormedLaurentAlgebra θ) ×
          Completion (NormedLaurentAlgebra θ) => Completion.map star q.1 :=
        Completion.continuous_map.comp continuous_fst
      have h2 : Continuous fun q : Completion (NormedLaurentAlgebra θ) ×
          Completion (NormedLaurentAlgebra θ) => Completion.map star q.2 :=
        Completion.continuous_map.comp continuous_snd
      exact isClosed_eq (Completion.continuous_map.comp continuous_mul) (h2.mul h1)
    | ih a b =>
      rw [← Completion.coe_mul, Completion.map_coe (uniformContinuous_star θ),
        Completion.map_coe (uniformContinuous_star θ),
        Completion.map_coe (uniformContinuous_star θ), ← Completion.coe_mul, star_mul]
  star_add x y := by
    induction x, y using Completion.induction_on₂ with
    | hp =>
      have h1 : Continuous fun q : Completion (NormedLaurentAlgebra θ) ×
          Completion (NormedLaurentAlgebra θ) => Completion.map star q.1 :=
        Completion.continuous_map.comp continuous_fst
      have h2 : Continuous fun q : Completion (NormedLaurentAlgebra θ) ×
          Completion (NormedLaurentAlgebra θ) => Completion.map star q.2 :=
        Completion.continuous_map.comp continuous_snd
      exact isClosed_eq (Completion.continuous_map.comp continuous_add) (h1.add h2)
    | ih a b =>
      rw [← Completion.coe_add, Completion.map_coe (uniformContinuous_star θ),
        Completion.map_coe (uniformContinuous_star θ),
        Completion.map_coe (uniformContinuous_star θ), ← Completion.coe_add, star_add]

/-- The star of the class of an element of the Laurent algebra is the class of its star. -/
theorem star_coe (a : NormedLaurentAlgebra θ) :
    star (a : Completion (NormedLaurentAlgebra θ)) = ((star a : NormedLaurentAlgebra θ) :
      Completion (NormedLaurentAlgebra θ)) :=
  Completion.map_coe (uniformContinuous_star θ) a

/-- The star of the completion is continuous. -/
theorem continuous_star_completion :
    Continuous (star : Completion (NormedLaurentAlgebra θ) → Completion (NormedLaurentAlgebra θ)) :=
  Completion.continuous_map

/-- The completion of the Laurent algebra in its universal C*-seminorm satisfies the
C*-identity. -/
instance instCStarRingCompletion : CStarRing (Completion (NormedLaurentAlgebra θ)) where
  norm_mul_self_le x := by
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_le (continuous_norm.mul continuous_norm)
        (continuous_norm.comp ((continuous_star_completion θ).mul continuous_id))
    | ih a =>
      rw [star_coe, ← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe]
      exact universalNorm_mul_self_le θ a

/-- The completion of the Laurent algebra in its universal C*-seminorm is a normed complex
algebra. -/
noncomputable instance instNormedAlgebraCompletion :
    NormedAlgebra ℂ (Completion (NormedLaurentAlgebra θ)) where
  norm_smul_le := norm_smul_le

/-- The star of the completion is conjugate linear. -/
instance instStarModuleCompletion : StarModule ℂ (Completion (NormedLaurentAlgebra θ)) where
  star_smul c x := by
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq ((continuous_star_completion θ).comp (continuous_const_smul c))
        ((continuous_star_completion θ).const_smul (star c))
    | ih a =>
      rw [← Completion.coe_smul, star_coe, star_coe, star_smul, Completion.coe_smul]

/-- The completion of the Laurent algebra in its universal C*-seminorm is a C*-algebra. -/
noncomputable instance instCStarAlgebraCompletion :
    CStarAlgebra (Completion (NormedLaurentAlgebra θ)) where

end NormedLaurentAlgebra

/-- The type of the elements of the rotation algebra `A_θ` at a real number `θ`: the completion of
the Laurent algebra in its universal C*-seminorm, in which the elements of seminorm zero are
divided out.  Its C*-algebra structure is `NoncommutativeTorus.RotationAlgebra.instCStarAlgebra`. -/
def RotationAlgebra (θ : ℝ) : Type :=
  UniformSpace.Completion (NormedLaurentAlgebra θ)

namespace RotationAlgebra

open UniformSpace

variable (θ : ℝ)

/-- The rotation algebra `A_θ` at a real number `θ`: the completion of the Laurent algebra on
invertible generators `l`, `m` with `l * m = t ^ 2 • (m * l)`, `t = exp (π i θ)`, in its universal
C*-seminorm, the supremum of the operator norms in all representations of the star algebra on
Hilbert spaces, where the involution is conjugate linear, reverses products and sends `l`, `m` to
their inverses.  The elements of seminorm zero are divided out by the completion, and the
product, the involution and the norm are extended to it by continuity.  It is a C*-algebra
generated by two unitary elements `l`, `m` with `l * m = t ^ 2 • (m * l)`, and two unitary
operators `U`, `V` of a Hilbert space with `U * V = t ^ 2 • (V * U)` are the images of `l`, `m`
under exactly one star algebra map from it.  It is defined for real `θ` only, where `t` has
absolute value one.

See more: frohman-gelca-lofaro-a-polynomial p.6
See more: frohman-gelca-torus p.3 -/
noncomputable instance instCStarAlgebra : CStarAlgebra (RotationAlgebra θ) :=
  inferInstanceAs (CStarAlgebra (Completion (NormedLaurentAlgebra θ)))

/-- The star algebra map from the Laurent algebra at a real `θ` to the rotation algebra `A_θ`:
an element is sent to its class in the completion. -/
noncomputable def of : LaurentAlgebra (θ : ℂ) →⋆ₐ[ℂ] RotationAlgebra θ where
  toFun x := ((show NormedLaurentAlgebra θ from x : NormedLaurentAlgebra θ) :
    Completion (NormedLaurentAlgebra θ))
  map_one' := Completion.coe_one (NormedLaurentAlgebra θ)
  map_mul' := Completion.coe_mul (α := NormedLaurentAlgebra θ)
  map_zero' := Completion.coe_zero (α := NormedLaurentAlgebra θ)
  map_add' := Completion.coe_add (α := NormedLaurentAlgebra θ)
  commutes' c := (Completion.algebraMap_def (NormedLaurentAlgebra θ) ℂ c).symm
  map_star' x := (NormedLaurentAlgebra.star_coe θ x).symm

/-- The generator `l` of the rotation algebra `A_θ`. -/
noncomputable def l : RotationAlgebra θ :=
  of θ (LaurentAlgebra.l θ)

/-- The generator `m` of the rotation algebra `A_θ`. -/
noncomputable def m : RotationAlgebra θ :=
  of θ (LaurentAlgebra.m θ)

end RotationAlgebra

end NoncommutativeTorus
