import Canon.Skein.LensTensor
import Canon.Lemmas.Skein.LensTensor
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the skein module of a lens space as a balanced tensor product

The module `Skein.LensTensor R A a b p q` is the tensor product of the skein modules of two solid
tori over the skein algebra of the torus, for the lens space glued by the matrix `(a p; b q)`.
The tests check, in this order:

* the action from the right on the first solid torus: the curve `(a m + p n, b m + q n)_T` acts
  on the empty link with result `x_{m,n}`, the element given in the source by a recurrence, the
  action is linear, unital and turns products round, as an action from the right must, and it is
  the only such action with these values on the empty link;
* the tensor product: it is balanced, `x_{m,n} ⊗ 1 = 1 ⊗ x_{am+pn, bm+qn}`, and it has the
  universal property of a tensor product over the skein algebra of the torus;
* the comparison with `Skein.LensSkein`, the same module presented by the relations of the
  curves `(m, n)_T` alone;
* values: the core of the first solid torus in the three-sphere and in the projective space, the
  meridian of the first solid torus, and the dimension `p / 2 + 1` of Hoste and Przytycki.
-/

namespace Skein

namespace LensTensor

open QuantumTorus TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ) (a b p q : ℤ)

/-- The gluing is such that the curve `(a m + p n, b m + q n)_T` acts from the right on the
skein module of the first solid torus as the curve `(m, n)_T` acts from the left. -/
theorem rightAction_threaded (hdet : a * q - b * p = -1) (m n : ℤ) (u : SolidTorusSkein R A) :
    lensRightAction R A a b p q u (threaded A detForm (a * m + p * n, b * m + q * n))
      = threaded A detForm (m, n) • u := by
  rw [lensRightAction, torusGluing_threaded]
  have e1 : -q * (a * m + p * n) + p * (b * m + q * n) = m := by linear_combination (-m) * hdet
  have e2 : b * (a * m + p * n) + -a * (b * m + q * n) = n := by linear_combination (-n) * hdet
  rw [e1, e2]

/-- The rule of the source for the action from the right, `1 · (a m + p n, b m + q n)_T =
x_{m,n}`: the curve acts on the empty link of the first solid torus with result the class of the
curve `(m, n)_T`. -/
theorem one_rightAction_threaded (hdet : a * q - b * p = -1) (m n : ℤ) :
    lensRightAction R A a b p q (SolidTorusSkein.mk R A 1)
        (threaded A detForm (a * m + p * n, b * m + q * n))
      = SolidTorusSkein.mk R A (threaded A detForm (m, n)) := by
  rw [rightAction_threaded R A a b p q hdet, ← solidTorusClass_apply, ← solidTorusClass_apply,
    ← solidTorusClass_mul, mul_one]

/-- The elements `x_{m,n}` of the source.  Let `y_{m,n}` be elements of the skein module of the
solid torus with `y_{m,n} = α · y_{m-1,n} - y_{m-2,n}`, where `α = (1, 0)_T`, with
`y_{0,n} = (-A²)ⁿ + (-A⁻²)ⁿ` times the empty link and with `y_{1,n} = (-A⁻²)ⁿ` times the core
`(1, 0)`.  Then `1 · (a m + p n, b m + q n)_T` is `x_{m,n} = A^(-mn) y_{m,n}`. -/
theorem one_rightAction_eq_of_recurrence (hdet : a * q - b * p = -1)
    (y : ℤ → ℤ → SolidTorusSkein R A)
    (hrec : ∀ m n, y m n = threaded A detForm (1, 0) • y (m - 1) n - y (m - 2) n)
    (h0 : ∀ n, y 0 n = ((((-A ^ 2) ^ n : Rˣ) : R) + (((-A⁻¹ ^ 2) ^ n : Rˣ) : R)) •
      SolidTorusSkein.mk R A 1)
    (h1 : ∀ n, y 1 n = (((-A⁻¹ ^ 2) ^ n : Rˣ) : R) •
      SolidTorusSkein.mk R A (threaded A detForm (1, 0)))
    (m n : ℤ) :
    lensRightAction R A a b p q (SolidTorusSkein.mk R A 1)
        (threaded A detForm (a * m + p * n, b * m + q * n))
      = ((A ^ (-(m * n)) : Rˣ) : R) • y m n := by
  have key : y m n = ((A ^ (m * n) : Rˣ) : R) • solidTorusClass R A (threaded A detForm (m, n)) := by
    refine eq_of_three_term (fun x => threaded A detForm (1, 0) • x) (fun m => y m n)
      (fun m => ((A ^ (m * n) : Rˣ) : R) • solidTorusClass R A (threaded A detForm (m, n)))
      (fun m => hrec m n) (fun m => ?_) ?_ ?_ m
    · rw [longitude_smul_weighted_class, add_sub_cancel_right]
    · rw [h0, zero_mul, zpow_zero, Units.val_one, one_smul, solidTorusClass_threaded_zero,
        solidTorusClass_apply]
    · rw [h1, one_mul, solidTorusClass_threaded_one, smul_smul, ← Units.val_mul,
        solidTorusClass_apply]
      congr 2
      rw [← mul_zpow]
      congr 1
      rw [mul_neg, neg_inj]
      group
  rw [one_rightAction_threaded R A a b p q hdet, key, smul_smul, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul, solidTorusClass_apply]

/-- The empty link of the torus acts from the right as the identity. -/
theorem rightAction_one (u : SolidTorusSkein R A) : lensRightAction R A a b p q u 1 = u := by
  rw [lensRightAction, torusGluing_one, one_smul]

/-- The action is from the right: a product `γ γ'` in the skein algebra of the torus acts as
`γ` followed by `γ'`, when the matrix has determinant `-1`. -/
theorem rightAction_mul (hdet : a * q - b * p = -1) (u : SolidTorusSkein R A)
    (γ γ' : symmetricSubalgebra A detForm) :
    lensRightAction R A a b p q u (γ * γ')
      = lensRightAction R A a b p q (lensRightAction R A a b p q u γ) γ' := by
  have h : -q * -a - b * p = -1 := by linear_combination hdet
  rw [lensRightAction, lensRightAction, lensRightAction, torusGluing_mul R A (-q) b p (-a) h,
    mul_smul]

/-- The action from the right is determined by the rule of the source.  Let `ρ u γ` be linear
in `γ`, with `ρ u (γ γ') = ρ (ρ u γ) γ'`, with `ρ 1 1 = 1` for the two empty links, and with
`ρ 1 (a m + p n, b m + q n)_T = x_{m,n}` for all `m` and `n`.  Then `ρ u γ = u · γ`. -/
theorem rightAction_unique (hdet : a * q - b * p = -1)
    (ρ : SolidTorusSkein R A → symmetricSubalgebra A detForm →ₗ[R] SolidTorusSkein R A)
    (hmul : ∀ u γ γ', ρ u (γ * γ') = ρ (ρ u γ) γ')
    (hone : ρ (SolidTorusSkein.mk R A 1) 1 = SolidTorusSkein.mk R A 1)
    (hx : ∀ m n : ℤ,
      ρ (SolidTorusSkein.mk R A 1) (threaded A detForm (a * m + p * n, b * m + q * n))
        = SolidTorusSkein.mk R A (threaded A detForm (m, n)))
    (u : SolidTorusSkein R A) (γ : symmetricSubalgebra A detForm) :
    ρ u γ = lensRightAction R A a b p q u γ := by
  have h1 : ∀ δ, ρ (SolidTorusSkein.mk R A 1) δ
      = lensRightAction R A a b p q (SolidTorusSkein.mk R A 1) δ := by
    have hlin : ρ (SolidTorusSkein.mk R A 1)
        = (LinearMap.toSpanSingleton (symmetricSubalgebra A detForm) (SolidTorusSkein R A)
            (SolidTorusSkein.mk R A 1)).restrictScalars R ∘ₗ torusGluing R A (-q) b p (-a) := by
      apply LinearMap.ext_on (span_threaded_pair R A)
      rintro k (rfl | ⟨z, rfl⟩)
      · rw [hone, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          LinearMap.toSpanSingleton_apply, torusGluing_one, one_smul]
      · have e : z = (a * (-q * z.1 + p * z.2) + p * (b * z.1 + -a * z.2),
            b * (-q * z.1 + p * z.2) + q * (b * z.1 + -a * z.2)) := by
          ext
          · show z.1 = _
            linear_combination z.1 * hdet
          · show z.2 = _
            linear_combination z.2 * hdet
        have h := one_rightAction_threaded R A a b p q hdet (-q * z.1 + p * z.2)
          (b * z.1 + -a * z.2)
        rw [← e] at h
        have h' := hx (-q * z.1 + p * z.2) (b * z.1 + -a * z.2)
        rw [← e] at h'
        rw [h', ← h]
        rfl
    intro δ
    rw [hlin]
    rfl
  obtain ⟨δ', rfl⟩ := solidTorusClass_surjective R A u
  have hm : !![a, p; b, q] * !![-q, p; b, -a] = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two,
      show a * -q + p * b = 1 by linear_combination (-1 : ℤ) * hdet,
      show b * p + q * -a = 1 by linear_combination (-1 : ℤ) * hdet,
      show a * p + p * -a = 0 by ring, show b * -q + q * b = 0 by ring]
  have hu : solidTorusClass R A δ'
      = lensRightAction R A a b p q (SolidTorusSkein.mk R A 1) (torusGluing R A a b p q δ') := by
    rw [lensRightAction, torusGluing_torusGluing R A hm, ← solidTorusClass_apply,
      ← solidTorusClass_mul, mul_one]
  rw [hu, ← h1, ← hmul, h1, rightAction_mul R A a b p q hdet, h1]

/-- The action from the right is additive in the element of the skein algebra of the torus. -/
theorem rightAction_add (u : SolidTorusSkein R A) (γ γ' : symmetricSubalgebra A detForm) :
    lensRightAction R A a b p q u (γ + γ')
      = lensRightAction R A a b p q u γ + lensRightAction R A a b p q u γ' := by
  rw [lensRightAction, lensRightAction, lensRightAction, map_add, add_smul]

/-- The action from the right is additive in the element of the skein module. -/
theorem add_rightAction (u u' : SolidTorusSkein R A) (γ : symmetricSubalgebra A detForm) :
    lensRightAction R A a b p q (u + u') γ
      = lensRightAction R A a b p q u γ + lensRightAction R A a b p q u' γ := by
  rw [lensRightAction, lensRightAction, lensRightAction, smul_add]

/-- A scalar may be moved out of the action from the right. -/
theorem rightAction_smul (c : R) (u : SolidTorusSkein R A) (γ : symmetricSubalgebra A detForm) :
    lensRightAction R A a b p q u (c • γ) = c • lensRightAction R A a b p q u γ := by
  rw [lensRightAction, lensRightAction, map_smul, smul_assoc]

/-- The tensor product is balanced: `(u · γ) ⊗ v = u ⊗ (γ · v)` for every element `γ` of the
skein algebra of the torus. -/
theorem mk_rightAction_tmul (u v : SolidTorusSkein R A) (γ : symmetricSubalgebra A detForm) :
    mk R A a b p q (lensRightAction R A a b p q u γ ⊗ₜ[R] v)
      = mk R A a b p q (u ⊗ₜ[R] (γ • v)) :=
  (Submodule.Quotient.eq (lensBalancing R A a b p q)).mpr (Submodule.subset_span ⟨γ, u, v, rfl⟩)

/-- A curve `(m, n)_T` pushed into the first solid torus is the curve `(a m + p n, b m + q n)_T`
pushed into the second: `((m, n)_T · u) ⊗ v = u ⊗ ((a m + p n, b m + q n)_T · v)`. -/
theorem mk_threaded_smul_tmul (hdet : a * q - b * p = -1) (m n : ℤ) (u v : SolidTorusSkein R A) :
    mk R A a b p q ((threaded A detForm (m, n) • u) ⊗ₜ[R] v)
      = mk R A a b p q (u ⊗ₜ[R] (threaded A detForm (a * m + p * n, b * m + q * n) • v)) := by
  rw [← rightAction_threaded R A a b p q hdet, mk_rightAction_tmul]

/-- The identification of the source: `x_{m,n} ⊗ 1 = 1 ⊗ x_{am+pn, bm+qn}`. -/
theorem mk_threaded_tmul_one (hdet : a * q - b * p = -1) (m n : ℤ) :
    mk R A a b p q (SolidTorusSkein.mk R A (threaded A detForm (m, n)) ⊗ₜ[R]
        SolidTorusSkein.mk R A 1)
      = mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (a * m + p * n, b * m + q * n))) := by
  have h := mk_threaded_smul_tmul R A a b p q hdet m n (SolidTorusSkein.mk R A 1)
    (SolidTorusSkein.mk R A 1)
  rwa [← solidTorusClass_apply, ← solidTorusClass_mul, ← solidTorusClass_mul, mul_one, mul_one]
    at h

/-- Every element of the balanced tensor product is the class of a tensor. -/
theorem mk_surjective : Function.Surjective (mk R A a b p q) :=
  Submodule.Quotient.mk_surjective (lensBalancing R A a b p q)

/-- The universal property of the tensor product over the skein algebra of the torus: a bilinear
map `β` on the two solid torus modules with `β (u · γ) v = β u (γ · v)` for all `γ` factors
through exactly one linear map on the balanced tensor product. -/
theorem existsUnique_lift {N : Type*} [AddCommGroup N] [Module R N]
    (β : SolidTorusSkein R A →ₗ[R] SolidTorusSkein R A →ₗ[R] N)
    (hβ : ∀ (γ : symmetricSubalgebra A detForm) (u v : SolidTorusSkein R A),
      β (lensRightAction R A a b p q u γ) v = β u (γ • v)) :
    ∃! f : LensTensor R A a b p q →ₗ[R] N, ∀ u v, f (mk R A a b p q (u ⊗ₜ[R] v)) = β u v := by
  have hle : lensBalancing R A a b p q ≤ LinearMap.ker (TensorProduct.lift β) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨γ, u, v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, hβ, sub_self]
  let F : LensTensor R A a b p q →ₗ[R] N := (lensBalancing R A a b p q).liftQ _ hle
  have hF : ∀ t, F (mk R A a b p q t) = TensorProduct.lift β t := fun t => rfl
  refine ⟨F, fun u v => by rw [hF, TensorProduct.lift.tmul], ?_⟩
  intro f hf
  apply LinearMap.ext
  intro w
  obtain ⟨t, rfl⟩ := mk_surjective R A a b p q w
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul u v => rw [hf, hF, TensorProduct.lift.tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The relations `(u · γ) ⊗ v = u ⊗ (γ · v)` over the whole skein algebra of the torus span
the same submodule as the relations `((m, n)_T · u) ⊗ v = u ⊗ ((a m + p n, b m + q n)_T · v)`
of the curves, which present `Skein.LensSkein`. -/
theorem lensBalancing_eq_lensRelations (hdet : a * q - b * p = -1) :
    lensBalancing R A a b p q = lensRelations R A a b p q := by
  have e1 : -q * a + p * b = 1 := by linear_combination (-1 : ℤ) * hdet
  have e2 : b * p + -a * q = 1 := by linear_combination (-1 : ℤ) * hdet
  have h : !![-q, p; b, -a] * !![a, p; b, q] = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, e1, e2, show -q * p + p * q = 0 by ring,
      show b * a + -a * b = 0 by ring]
  exact span_torusGluing_balanced R A h

/-- The balanced tensor product is the module `Skein.LensSkein` of the same lens space: there is
a linear isomorphism between them under which the classes of each tensor correspond. -/
theorem exists_linearEquiv_lensSkein (hdet : a * q - b * p = -1) :
    ∃ e : LensTensor R A a b p q ≃ₗ[R] LensSkein R A a b p q,
      ∀ t, e (mk R A a b p q t) = LensSkein.mk R A a b p q t :=
  ⟨Submodule.quotEquivOfEq _ _ (lensBalancing_eq_lensRelations R A a b p q hdet), fun _ => rfl⟩

/-- The curve `(p, q)_T` of the second solid torus is a meridian of the first one, where it
bounds a disc: `1 ⊗ x_{p,q} = -(A² + A⁻²) (1 ⊗ 1)`. -/
theorem mk_one_tmul_meridian (hdet : a * q - b * p = -1) :
    mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (p, q)))
      = (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A 1) := by
  have h := mk_threaded_tmul_one R A a b p q hdet 0 1
  have hm := solidTorusClass_mul_meridian R A 1
  rw [one_mul, solidTorusClass_apply, solidTorusClass_apply] at hm
  rw [mul_zero, mul_zero, mul_one, mul_one, zero_add, zero_add, hm,
    ← TensorProduct.smul_tmul', map_smul] at h
  exact h.symm

/-- In the three-sphere, glued from two solid tori by exchanging meridian and longitude, the
core of the first solid torus is an unknot: `α ⊗ 1 = -(A² + A⁻²) (1 ⊗ 1)`.  In the tensor
product over the ground ring alone these two tensors are independent. -/
theorem mk_longitude_tmul_one_sphere :
    mk R A 0 1 1 0 (SolidTorusSkein.mk R A (threaded A detForm (1, 0)) ⊗ₜ[R]
        SolidTorusSkein.mk R A 1)
      = (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        mk R A 0 1 1 0 (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A 1) := by
  have h := mk_threaded_tmul_one R A 0 1 1 0 (by norm_num) 1 0
  have hm := solidTorusClass_mul_meridian R A 1
  rw [one_mul, solidTorusClass_apply, solidTorusClass_apply] at hm
  rw [zero_mul, mul_zero, add_zero, one_mul, mul_zero, add_zero, hm, TensorProduct.tmul_smul,
    map_smul] at h
  exact h

/-- The tensor product over the ground ring alone is not the balanced one: over a nontrivial
ring the tensor `α ⊗ 1 + (A² + A⁻²) (1 ⊗ 1)` is not zero, but its class in the balanced tensor
product of the three-sphere is zero. -/
theorem exists_ne_zero_mk_eq_zero [Nontrivial R] :
    ∃ t : SolidTorusSkein R A ⊗[R] SolidTorusSkein R A, t ≠ 0 ∧ mk R A 0 1 1 0 t = 0 := by
  refine ⟨SolidTorusSkein.mk R A (threaded A detForm (1, 0)) ⊗ₜ[R] SolidTorusSkein.mk R A 1
    - (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
      (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A 1), ?_, ?_⟩
  · exact sub_ne_zero.mpr (longitude_tmul_ne_smul R A _)
  · rw [map_sub, map_smul, mk_longitude_tmul_one_sphere, sub_self]

/-- In the projective space `L(2, 1)`, glued by the matrix `(1 2; 1 1)`, the core of the first
solid torus is the curve `(1, 1)_T` of the second, its core with one twist:
`α ⊗ 1 = -A⁻³ (1 ⊗ α)`. -/
theorem mk_longitude_tmul_one_projective :
    mk R A 1 1 2 1 (SolidTorusSkein.mk R A (threaded A detForm (1, 0)) ⊗ₜ[R]
        SolidTorusSkein.mk R A 1)
      = (-(((A⁻¹ : Rˣ) : R) ^ 3)) •
        mk R A 1 1 2 1 (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
          SolidTorusSkein.mk R A (threaded A detForm (1, 0))) := by
  have h := mk_threaded_tmul_one R A 1 1 2 1 (by norm_num) 1 0
  have ht := solidTorusClass_mul_twist R A 1
  rw [one_mul, one_mul, solidTorusClass_apply, solidTorusClass_apply] at ht
  rw [mul_one, mul_zero, add_zero, mul_zero, add_zero, ht, TensorProduct.tmul_smul, map_smul]
    at h
  exact h

/-- Theorem 5 of the source over any commutative ring: for a matrix `(a p; b q)` of determinant
`-1` with `p > 0`, the classes `1 ⊗ αᵏ` with `k ≤ p / 2` span the balanced tensor product. -/
theorem span_one_tmul_pow (n : ℕ) (hn : 0 < n) (hdet : a * q - b * n = -1) :
    Submodule.span R (Set.range fun k : Fin (n / 2 + 1) =>
      mk R A a b n q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (1, 0) ^ (k : ℕ)))) = ⊤ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_lensSkein R A a b n q hdet
  apply Submodule.map_injective_of_injective e.injective
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr e.surjective, ← lens_span_corePow R A a b q n hn hdet]
  congr 2
  funext k
  exact he _

/-- In the projective space `L(2, 1)` the classes `1 ⊗ 1` of the empty link and `1 ⊗ α` of the
core of the second solid torus are linearly independent, over a field in which `2 ≠ 0` and
`A⁴ ≠ 1`: the balancing relations do not collapse the module. -/
theorem linearIndependent_projective {F : Type*} [Field F] (A : Fˣ) (h2 : (2 : F) ≠ 0)
    (hA : (A : F) ^ 4 ≠ 1) :
    LinearIndependent F
      ![mk F A 1 1 2 1 (SolidTorusSkein.mk F A 1 ⊗ₜ[F] SolidTorusSkein.mk F A 1),
        mk F A 1 1 2 1 (SolidTorusSkein.mk F A 1 ⊗ₜ[F]
          SolidTorusSkein.mk F A (threaded A detForm (1, 0)))] := by
  obtain ⟨e, he⟩ := exists_linearEquiv_lensSkein F A 1 1 2 1 (by norm_num)
  refine LinearIndependent.of_comp e.toLinearMap ?_
  convert projective_linearIndependent_corePow A h2 hA using 1
  funext i
  fin_cases i
  · simp [he, LensSkein.corePow]
  · simp [he, LensSkein.corePow]

/-- The theorem of Hoste and Przytycki for a generic parameter: over a field in which `2 ≠ 0`
and `A ^ (4 m) ≠ 1` for `1 ≤ m ≤ p`, the balanced tensor product for a matrix `(a p; b q)` of
determinant `-1` with `p > 0` has dimension `p / 2 + 1`. -/
theorem finrank_eq {F : Type*} [Field F] (A : Fˣ) (a b q : ℤ) (n : ℕ) (hn : 0 < n)
    (hdet : a * q - b * n = -1) (h2 : (2 : F) ≠ 0)
    (hA : ∀ m : ℕ, 0 < m → m ≤ n → (A : F) ^ (4 * m) ≠ 1) :
    Module.finrank F (LensTensor F A a b n q) = n / 2 + 1 := by
  obtain ⟨e, -⟩ := exists_linearEquiv_lensSkein F A a b n q hdet
  rw [e.finrank_eq]
  exact finrank_lensSkein A a b q n hn hdet h2 hA

/-- The three-sphere, glued by the matrix `(0 1; 1 0)`: over the rationals at `A = 2` the
balanced tensor product has dimension one, the skein module of the three-sphere being spanned by
the empty link. -/
theorem finrank_sphere :
    Module.finrank ℚ (LensTensor ℚ (Units.mk0 2 two_ne_zero) 0 1 1 0) = 1 :=
  finrank_eq (Units.mk0 (2 : ℚ) two_ne_zero) 0 1 0 1 (by norm_num) (by norm_num) two_ne_zero
    fun m hm _ => (one_lt_pow₀ (by norm_num) (by omega)).ne'

/-- The projective space `L(2, 1)`, glued by the matrix `(1 2; 1 1)`: over the rationals at
`A = 2` the balanced tensor product has dimension two.  So it is not the module of the
three-sphere, and not the tensor product over the ground ring, whose dimension is infinite. -/
theorem finrank_projective :
    Module.finrank ℚ (LensTensor ℚ (Units.mk0 2 two_ne_zero) 1 1 2 1) = 2 :=
  finrank_eq (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 1 2 (by norm_num) (by norm_num) two_ne_zero
    fun m hm _ => (one_lt_pow₀ (by norm_num) (by omega)).ne'

/-- The lens space `L(5, 2)`, glued by the matrix `(2 5; 1 2)`: over the rationals at `A = 2`
the balanced tensor product has dimension three. -/
theorem finrank_five_two :
    Module.finrank ℚ (LensTensor ℚ (Units.mk0 2 two_ne_zero) 2 1 5 2) = 3 :=
  finrank_eq (Units.mk0 (2 : ℚ) two_ne_zero) 2 1 2 5 (by norm_num) (by norm_num) two_ne_zero
    fun m hm _ => (one_lt_pow₀ (by norm_num) (by omega)).ne'

/-- Over the complex numbers, for a non-zero number `t` that is not a root of unity, the
balanced tensor product of the lens space `L(p, q)` has dimension `p / 2 + 1`. -/
theorem finrank_complex (t : ℂˣ) (ht : ∀ m : ℕ, 0 < m → (t : ℂ) ^ m ≠ 1) (a b q : ℤ) (p : ℕ)
    (hp : 0 < p) (hdet : a * q - b * p = -1) :
    Module.finrank ℂ (LensTensor ℂ t a b p q) = p / 2 + 1 :=
  finrank_eq t a b q p hp hdet two_ne_zero fun m hm _ => ht (4 * m) (by omega)

end LensTensor

end Skein
