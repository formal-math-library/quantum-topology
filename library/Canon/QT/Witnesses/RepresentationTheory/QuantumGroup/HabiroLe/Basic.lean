import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic.Sanity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section

open TensorProduct
open scoped Matrix

namespace QT.Witnesses.RepresentationTheory.QuantumGroup.HabiroLe.Basic

open _root_.QuantumGroup _root_.QuantumGroup.DrinfeldJimbo

variable {k : Type*} [Field k]

local notation "𝕧" => ratParam k

section Relations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

theorem K_mul_K (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo k A P C) = K (μ + ν) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_add (k := k) (A := A) (P := P) (C := C) μ ν)
  rw [map_mul] at h
  exact h

theorem K_zero_eq_one : (K 0 : DrinfeldJimbo k A P C) = 1 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_zero (k := k) (A := A) (P := P) (C := C))
  rw [map_one] at h
  exact h

theorem K_mul_K_neg (μ : ι → ℤ) : (K μ * K (-μ) : DrinfeldJimbo k A P C) = 1 := by
  rw [K_mul_K, add_neg_cancel, K_zero_eq_one]

theorem K_neg_mul_K (μ : ι → ℤ) : (K (-μ) * K μ : DrinfeldJimbo k A P C) = 1 := by
  rw [K_mul_K, neg_add_cancel, K_zero_eq_one]

theorem K_mul_K_comm (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo k A P C) = K ν * K μ := by
  rw [K_mul_K, K_mul_K, add_comm]

theorem K_mul_E (μ : ι → ℤ) (i : ι) : (K μ * E i : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (E i * K μ) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_E (k := k) (A := A) (P := P) (C := C) μ i)
  simp only [map_mul, map_smul] at h
  exact h

theorem K_mul_F (μ : ι → ℤ) (i : ι) : (K μ * F i : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (F i * K μ) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_F (k := k) (A := A) (P := P) (C := C) μ i)
  simp only [map_mul, map_smul] at h
  exact h

theorem E_mul_F_sub (i j : ι) : (E i * F j - F j * E i : DrinfeldJimbo k A P C) =
    if i = j then
      ((↑(𝕧 ^ (A i i / 2)) : RatFunc k) - ↑(𝕧 ^ (-(A i i / 2))))⁻¹ • (K (C i) - K (-C i))
    else 0 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.E_F (k := k) (A := A) (P := P) (C := C) i j)
  simpa only [map_sub, map_mul, map_smul, map_zero, apply_ite] using h

/-- Generator extensionality for algebra maps out of the presented algebra. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra (RatFunc k) B]
    {f g : DrinfeldJimbo k A P C →ₐ[RatFunc k] B} (hE : ∀ i, f (E i) = g (E i))
    (hF : ∀ i, f (F i) = g (F i)) (hK : ∀ μ, f (K μ) = g (K μ)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  cases x with
  | E i => exact hE i
  | F i => exact hF i
  | K μ => exact hK μ

theorem val_zpow_mul_val_zpow_neg (n : ℤ) :
    (↑(𝕧 ^ n) : RatFunc k) * ↑(𝕧 ^ (-n)) = 1 := by
  rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

theorem val_zpow_neg_mul_val_zpow (n : ℤ) :
    (↑(𝕧 ^ (-n)) : RatFunc k) * ↑(𝕧 ^ n) = 1 := by
  rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

/-- `[E_i, F_i] = (K_{α_i} - K_{α_i}⁻¹)/(v_i - v_i⁻¹)`, with the scalar written out. -/
theorem E_mul_F_sub_F_mul_E (i : ι) : (E i * F i - F i * E i : DrinfeldJimbo k A P C) =
    ((↑(𝕧 ^ (A i i / 2)) : RatFunc k) - ↑(𝕧 ^ (-(A i i / 2))))⁻¹ • (K (C i) - K (-C i)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.E_F (k := k) (A := A) (P := P) (C := C) i i)
  simpa only [map_sub, map_mul, map_smul, if_true] using h

theorem E_mul_F_sub_of_ne (i j : ι) (h : i ≠ j) :
    (E i * F j - F j * E i : DrinfeldJimbo k A P C) = 0 := by
  have h' := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.E_F (k := k) (A := A) (P := P) (C := C) i j)
  simpa only [map_sub, map_mul, map_zero, if_neg h] using h'

theorem neg_smul_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (r : R) (a b : M) :
    -(r • (a - b)) = r • (b - a) := by
  rw [← smul_neg, neg_sub]

theorem smul_sub_eq_neg_smul_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (r : R)
    (a b : M) : r • (a - b) = (-r) • (b - a) := by
  rw [neg_smul, ← smul_neg, neg_sub]

theorem neg_neg_mul {R : Type*} [Ring R] (a b : R) : -(-a * b) = a * b := by
  rw [neg_mul, neg_neg]

theorem neg_mul_neg_assoc {R : Type*} [Ring R] (a b c : R) : -(a * -(b * c)) = a * b * c := by
  rw [mul_neg, neg_neg, mul_assoc]

theorem F_mul_E_sub_E_mul_F (i : ι) : (F i * E i - E i * F i : DrinfeldJimbo k A P C) =
    ((↑(𝕧 ^ (A i i / 2)) : RatFunc k) - ↑(𝕧 ^ (-(A i i / 2))))⁻¹ • (K (-C i) - K (C i)) :=
  (neg_sub _ _).symm.trans ((congrArg Neg.neg (E_mul_F_sub_F_mul_E i)).trans
    (neg_smul_sub _ _ _))

theorem F_mul_E_sub_of_ne (i j : ι) (h : i ≠ j) :
    (F i * E j - E j * F i : DrinfeldJimbo k A P C) = 0 :=
  (neg_sub _ _).symm.trans ((congrArg Neg.neg (E_mul_F_sub_of_ne j i h.symm)).trans neg_zero)

theorem K_neg_mul_E (μ : ι → ℤ) (i : ι) : (K (-μ) * E i : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (E i * K (-μ)) := by
  rw [K_mul_E, Matrix.neg_vecMul, Pi.neg_apply]

theorem K_neg_mul_F (μ : ι → ℤ) (i : ι) : (K (-μ) * F i : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (F i * K (-μ)) := by
  rw [K_mul_F, Matrix.neg_vecMul, Pi.neg_apply, neg_neg]

theorem E_mul_K_neg (μ : ι → ℤ) (i : ι) : (E i * K (-μ) : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (K (-μ) * E i) := by
  rw [K_neg_mul_E, smul_smul, val_zpow_mul_val_zpow_neg, one_smul]

theorem F_mul_K_neg (μ : ι → ℤ) (i : ι) : (F i * K (-μ) : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (K (-μ) * F i) := by
  rw [K_neg_mul_F, smul_smul, val_zpow_neg_mul_val_zpow, one_smul]

theorem mul_neg_eq_neg_mul_mul {R : Type*} [Ring R] (a b c : R) : a * -(b * c) = -(a * b * c) := by
  rw [mul_neg, mul_assoc]

theorem neg_smul_mul_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (r : R) (a b c : S) :
    -(r • (a * (b * c))) = r • (-(a * b) * c) := by
  rw [neg_mul, mul_assoc, smul_neg]

theorem neg_mul_neg_sub_neg_mul_neg {R : Type*} [Ring R] (a b : R) :
    -a * -b - -b * -a = a * b - b * a := by
  rw [neg_mul_neg, neg_mul_neg]

/-- `K_μ (-F_i K_ν) = v^{-(μ,α_i)} (-F_i K_ν) K_μ`. -/
theorem K_mul_neg_F_mul_K (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(F i * K ν) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (-(F i * K ν) * K μ) := by
  have h1 : (K μ * F i : DrinfeldJimbo k A P C) * K ν =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (F i * (K ν * K μ)) := by
    rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_K_comm]
  exact (mul_neg_eq_neg_mul_mul _ _ _).trans ((congrArg Neg.neg h1).trans
    (neg_smul_mul_eq _ _ _ _))

/-- `K_μ (-K_ν E_i) = v^{(μ,α_i)} (-K_ν E_i) K_μ`. -/
theorem K_mul_neg_K_mul_E (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(K ν * E i) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (-(K ν * E i) * K μ) := by
  have h1 : (K μ * K ν : DrinfeldJimbo k A P C) * E i =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (K ν * (E i * K μ)) := by
    rw [K_mul_K_comm, mul_assoc, K_mul_E, mul_smul_comm]
  exact (mul_neg_eq_neg_mul_mul _ _ _).trans ((congrArg Neg.neg h1).trans
    (neg_smul_mul_eq _ _ _ _))

theorem F_mul_K_mul_K_neg_mul_E (ν : ι → ℤ) (i : ι) :
    (F i * K ν : DrinfeldJimbo k A P C) * (K (-ν) * E i) = F i * E i := by
  rw [← mul_assoc, mul_assoc (F i), K_mul_K_neg, mul_one]

theorem K_neg_mul_E_mul_F_mul_K (ν : ι → ℤ) (i : ι) :
    (K (-ν) * E i : DrinfeldJimbo k A P C) * (F i * K ν) = E i * F i := by
  rw [K_mul_E, smul_mul_assoc, mul_assoc, ← mul_assoc (K (-ν)), K_mul_F, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc, K_neg_mul_K, mul_one, val_zpow_mul_val_zpow_neg,
    one_smul]

/-- The `[E, F]` check for `ϕ`: `(-F K_ν)(-K_ν⁻¹ E) - (-K_ν⁻¹ E)(-F K_ν) = -[E, F]`. -/
theorem mirror_E_F_aux (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * -(K (-ν) * E i) - -(K (-ν) * E i) * -(F i * K ν) : DrinfeldJimbo k A P C) =
      -(E i * F i - F i * E i) :=
  (neg_mul_neg_sub_neg_mul_neg _ _).trans (by
    rw [F_mul_K_mul_K_neg_mul_E, K_neg_mul_E_mul_F_mul_K]
    exact (neg_sub _ _).symm)

theorem K_neg_mul_smul_one_mul_K (ν : ι → ℤ) (c : RatFunc k) :
    (K (-ν) * (c • (1 : DrinfeldJimbo k A P C)) * K ν) = c • 1 := by
  rw [mul_smul_comm, smul_mul_assoc, mul_one, K_neg_mul_K]

theorem K_neg_mul_K_mul_K (ν μ : ι → ℤ) : (K (-ν) * K μ * K ν : DrinfeldJimbo k A P C) = K μ := by
  rw [K_mul_K_comm, mul_assoc, K_neg_mul_K, mul_one]

theorem conj_mul (ν : ι → ℤ) (a b : DrinfeldJimbo k A P C) :
    K (-ν) * a * K ν * (K (-ν) * b * K ν) = K (-ν) * (a * b) * K ν := by
  simp only [mul_assoc]
  rw [← mul_assoc (K ν), K_mul_K_neg, one_mul]

theorem conj_add (ν : ι → ℤ) (a b : DrinfeldJimbo k A P C) :
    K (-ν) * a * K ν + K (-ν) * b * K ν = K (-ν) * (a + b) * K ν := by
  rw [mul_add, add_mul]

theorem K_mul_conj_mul_K_neg (ν : ι → ℤ) (x : DrinfeldJimbo k A P C) :
    K ν * (K (-ν) * x * K ν) * K (-ν) = x := by
  rw [← mul_assoc, ← mul_assoc, K_mul_K_neg, one_mul, mul_assoc, K_mul_K_neg, mul_one]

end Relations

section Chevalley

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

variable (k A P C) in
/-- The generator table of `ω`: `E_i ↦ F_i`, `F_i ↦ E_i`, `K_μ ↦ K_{-μ}`. -/
def chevalleyGen : Generator ι ι → DrinfeldJimbo k A P C
  | .E i => F i
  | .F i => E i
  | .K μ => K (-μ)

variable (k A P C) in
/-- `ω` as an algebra endomorphism of `U`: the table respects every relation, the quantum
Serre relation in the `E_i` going to the one in the `F_i` and conversely. -/
def chevalleyHom : DrinfeldJimbo k A P C →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (chevalleyGen k A P C), by
    intro x y h
    cases h with
    | K_zero => simp only [map_one, FreeAlgebra.lift_ι_apply, chevalleyGen, neg_zero, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, chevalleyGen]
      rw [K_mul_K, neg_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, chevalleyGen]
      exact K_neg_mul_F μ i
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, chevalleyGen]
      exact K_neg_mul_E μ i
    | E_F i j =>
      by_cases hij : i = j
      · subst hij
        simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, chevalleyGen,
          neg_neg]
        exact F_mul_E_sub_E_mul_F i
      · simp only [if_neg hij, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply, chevalleyGen]
        exact F_mul_E_sub_of_ne i j hij
    | serre_E i j h =>
      have h1 := RingQuot.mkAlgHom_rel (RatFunc k)
        (Rel.serre_F (k := k) (A := A) (P := P) (C := C) i j h)
      simpa only [serre, map_sum, map_smul, map_mul, map_pow, map_zero, FreeAlgebra.lift_ι_apply,
        chevalleyGen] using h1
    | serre_F i j h =>
      have h1 := RingQuot.mkAlgHom_rel (RatFunc k)
        (Rel.serre_E (k := k) (A := A) (P := P) (C := C) i j h)
      simpa only [serre, map_sum, map_smul, map_mul, map_pow, map_zero, FreeAlgebra.lift_ι_apply,
        chevalleyGen] using h1⟩

theorem chevalleyHom_E (i : ι) : chevalleyHom k A P C (E i) = F i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem chevalleyHom_F (i : ι) : chevalleyHom k A P C (F i) = E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem chevalleyHom_K (μ : ι → ℤ) : chevalleyHom k A P C (K μ) = K (-μ) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem chevalleyHom_comp :
    (chevalleyHom k A P C).comp (chevalleyHom k A P C) = AlgHom.id (RatFunc k) _ := by
  apply algHom_ext
  · intro i
    simp [chevalleyHom_E, chevalleyHom_F]
  · intro i
    simp [chevalleyHom_E, chevalleyHom_F]
  · intro μ
    simp [chevalleyHom_K]

variable (k A P C) in
/-- The Chevalley involution `ω` of `U_q(𝔤)` for every Cartan datum `(A, P, C)`: the algebra
automorphism `E_i ↦ F_i`, `F_i ↦ E_i`, `K_μ ↦ K_{-μ}`, its own inverse.
Inhabits `QuantumGroup.DrinfeldJimbo.ChevalleyInvolution`.
Catalogue: qt-def-chevalley-cartan-involution-of-a-quantum-group. -/
def chevalley : ChevalleyInvolution k A P C where
  toAlgEquiv := AlgEquiv.ofAlgHom (chevalleyHom k A P C) (chevalleyHom k A P C)
    chevalleyHom_comp chevalleyHom_comp
  map_E := chevalleyHom_E
  map_F := chevalleyHom_F
  map_K := chevalleyHom_K

end Chevalley

/-- `ω` on `U_q(B₂)` (Gram matrix `gramB2 = [[4, -2], [-2, 2]]`, torus on the root lattice):
a rank-two Chevalley involution, where the quantum Serre relations are not vacuous. -/
def chevalleyB2 : ChevalleyInvolution ℚ gramB2 gramB2 1 := chevalley ℚ gramB2 gramB2 1

/-- `ω` on `U_q(sl₂)` (Gram matrix `(2)`). -/
def chevalleySl2 : ChevalleyInvolution ℚ gramSl2 gramSl2 1 := chevalley ℚ gramSl2 gramSl2 1

/-- In the `B₂` model, `ω(E_i) = F_i` (the table of Habiro–Lê §3.2). -/
theorem chevalleyB2_E (i : Fin 2) : chevalleyB2.toAlgEquiv (E i) = F i := chevalleyB2.map_E i

/-- The source's first fact about `ω`, in the `B₂` model: `ω² = id`. -/
theorem chevalleyB2_involutive (x : UqRoot ℚ gramB2) :
    chevalleyB2.toAlgEquiv (chevalleyB2.toAlgEquiv x) = x :=
  ChevalleyInvolution.involutive chevalleyB2 x

section BarScalar

variable (k) in
/-- `v⁻¹` is transcendental over `k`, like `v`. -/
theorem transcendental_X_inv : Transcendental k ((RatFunc.X : RatFunc k)⁻¹) :=
  fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

variable (k) in
/-- The ring endomorphism `v ↦ v⁻¹` of `k(v)`: the unique extension to the fraction field of the
(injective, by transcendence) evaluation `k[v] → k(v)`, `p ↦ p(v⁻¹)`. -/
def barScalarHom : RatFunc k →+* RatFunc k :=
  IsFractionRing.lift (A := Polynomial k) (K := RatFunc k)
    (g := (Polynomial.aeval ((RatFunc.X : RatFunc k)⁻¹)).toRingHom)
    (transcendental_iff_injective.mp (transcendental_X_inv k))

theorem barScalarHom_algebraMap (p : Polynomial k) :
    barScalarHom k (algebraMap (Polynomial k) (RatFunc k) p) =
      Polynomial.aeval ((RatFunc.X : RatFunc k)⁻¹) p := by
  unfold barScalarHom
  exact IsFractionRing.lift_algebraMap _ _

theorem barScalarHom_X : barScalarHom k (RatFunc.X : RatFunc k) = RatFunc.X⁻¹ := by
  have h := barScalarHom_algebraMap (k := k) Polynomial.X
  rwa [RatFunc.algebraMap_X, Polynomial.aeval_X] at h

theorem barScalarHom_C (c : k) : barScalarHom k (RatFunc.C c) = RatFunc.C c := by
  have h : barScalarHom k (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c)) =
      RatFunc.C c := by
    rw [barScalarHom_algebraMap, Polynomial.aeval_C, RatFunc.algebraMap_eq_C]
  rwa [RatFunc.algebraMap_C] at h

theorem barScalarHom_comp :
    (barScalarHom k).comp (barScalarHom k) = RingHom.id (RatFunc k) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
  apply Polynomial.ringHom_ext
  · intro a
    simp [RatFunc.algebraMap_C, barScalarHom_C]
  · simp [RatFunc.algebraMap_X, barScalarHom_X]

theorem barScalarHom_barScalarHom (c : RatFunc k) :
    barScalarHom k (barScalarHom k c) = c :=
  RingHom.congr_fun (barScalarHom_comp (k := k)) c

variable (k) in
/-- The bar involution of the scalars, `v ↦ v⁻¹` fixing `k`, as a ring automorphism of `k(v)`
(its own inverse). -/
def barScalar : RatFunc k ≃+* RatFunc k where
  toFun := barScalarHom k
  invFun := barScalarHom k
  left_inv := barScalarHom_barScalarHom
  right_inv := barScalarHom_barScalarHom
  map_mul' := map_mul (barScalarHom k)
  map_add' := map_add (barScalarHom k)

theorem barScalar_apply (c : RatFunc k) : barScalar k c = barScalarHom k c := rfl

theorem barScalar_X : barScalar k (RatFunc.X : RatFunc k) = RatFunc.X⁻¹ := barScalarHom_X

theorem barScalar_C (c : k) : barScalar k (RatFunc.C c) = RatFunc.C c := barScalarHom_C c

theorem barScalar_barScalar (c : RatFunc k) : barScalar k (barScalar k c) = c :=
  barScalarHom_barScalarHom c

theorem barScalar_ratParam_zpow (n : ℤ) :
    barScalar k (↑(𝕧 ^ n) : RatFunc k) = ↑(𝕧 ^ (-n)) := by
  simp only [Units.val_zpow_eq_zpow_val, ratParam, Units.val_mk0, map_zpow₀, barScalar_X,
    inv_zpow']

theorem barScalar_sub_inv (d : ℤ) :
    barScalar k (((↑(𝕧 ^ d) : RatFunc k) - ↑(𝕧 ^ (-d)))⁻¹) =
      -((↑(𝕧 ^ d) : RatFunc k) - ↑(𝕧 ^ (-d)))⁻¹ := by
  rw [map_inv₀, map_sub, barScalar_ratParam_zpow, barScalar_ratParam_zpow, neg_neg, ← inv_neg,
    neg_sub]

end BarScalar

section Twist

/-- A copy of the `k(v)`-algebra `U` whose scalar action is twisted by the bar involution:
`c • x = barScalar k c • x`. A `k(v)`-algebra map `U → Twist k U` is a `barScalar`-semilinear
ring map `U → U`. Elements are moved across with `Twist.ofU` / `Twist.val`, so that every goal
is stated at one type. -/
def Twist (k U : Type*) : Type _ := U

instance {U : Type*} [Ring U] : Ring (Twist k U) := inferInstanceAs (Ring U)

instance {U : Type*} [Ring U] [Algebra (RatFunc k) U] : Algebra (RatFunc k) (Twist k U) :=
  RingHom.toAlgebra' (S := Twist k U) ((algebraMap (RatFunc k) U).comp (barScalar k).toRingHom)
    fun c x => Algebra.commutes (R := RatFunc k) (A := U) (barScalar k c) x

namespace Twist

variable {U : Type*} [Ring U] [Algebra (RatFunc k) U]

/-- The underlying element of `U`. -/
def val (x : Twist k U) : U := x

/-- An element of `U`, read in `Twist k U`. -/
def ofU (x : U) : Twist k U := x

theorem val_ofU (x : U) : (ofU (k := k) x).val = x := rfl

theorem ext_val {x y : Twist k U} (h : x.val = y.val) : x = y := h

theorem val_mul (x y : Twist k U) : (x * y).val = x.val * y.val := rfl

theorem val_add (x y : Twist k U) : (x + y).val = x.val + y.val := rfl

theorem val_neg (x : Twist k U) : (-x).val = -x.val := rfl

theorem val_sub (x y : Twist k U) : (x - y).val = x.val - y.val := rfl

theorem val_one : (1 : Twist k U).val = 1 := rfl

theorem val_smul (c : RatFunc k) (x : Twist k U) : (c • x).val = barScalar k c • x.val := by
  show algebraMap (RatFunc k) U (barScalar k c) * x.val = _
  exact (Algebra.smul_def _ _).symm

end Twist

end Twist

section Bar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

theorem barScalar_ratParam_zpow_neg (n : ℤ) :
    barScalar k (↑(𝕧 ^ (-n)) : RatFunc k) = ↑(𝕧 ^ n) := by
  rw [barScalar_ratParam_zpow, neg_neg]

variable (k A P C) in
/-- The generator table of `ῑ`: `E_i ↦ E_i`, `F_i ↦ F_i`, `K_μ ↦ K_{-μ}`, read in `Twist k U`. -/
def barGen : Generator ι ι → Twist k (DrinfeldJimbo k A P C)
  | .E i => Twist.ofU (E i)
  | .F i => Twist.ofU (F i)
  | .K μ => Twist.ofU (K (-μ))

variable (k A P C) [Subsingleton ι] in
/-- `ῑ` as a `k(v)`-algebra map `U → Twist k U`, i.e. a `v ↦ v⁻¹`-semilinear ring map `U → U`;
at rank one the quantum Serre relations are vacuous. -/
def barAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k] Twist k (DrinfeldJimbo k A P C) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (barGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, barGen, neg_zero]
      apply Twist.ext_val
      rw [Twist.val_ofU, Twist.val_one, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, barGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_ofU]
      rw [K_mul_K, neg_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, barGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (K_neg_mul_E μ i).trans (congrArg (fun r : RatFunc k => r • (E i * K (-μ)))
        (barScalar_ratParam_zpow ((μ ᵥ* P) i)).symm)
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, barGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (K_neg_mul_F μ i).trans (congrArg (fun r : RatFunc k => r • (F i * K (-μ)))
        (barScalar_ratParam_zpow_neg ((μ ᵥ* P) i)).symm)
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, barGen, neg_neg]
      apply Twist.ext_val
      simp only [Twist.val_sub, Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (E_mul_F_sub_F_mul_E i).trans ((smul_sub_eq_neg_smul_sub _ _ _).trans
        (congrArg (fun r : RatFunc k => r • (K (-C i) - K (C i)))
          (barScalar_sub_inv (k := k) (A i i / 2)).symm))
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

variable [Subsingleton ι]

theorem barAlg_E (i : ι) : (barAlg k A P C (E i)).val = E i :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem barAlg_F (i : ι) : (barAlg k A P C (F i)).val = F i :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem barAlg_K (μ : ι → ℤ) : (barAlg k A P C (K μ)).val = K (-μ) :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem barAlg_one : (barAlg k A P C 1).val = 1 := congrArg Twist.val (map_one _)

theorem barAlg_mul (x y : DrinfeldJimbo k A P C) :
    (barAlg k A P C (x * y)).val = (barAlg k A P C x).val * (barAlg k A P C y).val :=
  congrArg Twist.val (map_mul _ _ _)

theorem barAlg_add (x y : DrinfeldJimbo k A P C) :
    (barAlg k A P C (x + y)).val = (barAlg k A P C x).val + (barAlg k A P C y).val :=
  congrArg Twist.val (map_add _ _ _)

theorem barAlg_smul (c : RatFunc k) (x : DrinfeldJimbo k A P C) :
    (barAlg k A P C (c • x)).val = barScalar k c • (barAlg k A P C x).val :=
  (congrArg Twist.val (map_smul (barAlg k A P C) c x)).trans (Twist.val_smul _ _)

theorem barAlg_barAlg (x : DrinfeldJimbo k A P C) :
    (barAlg k A P C (barAlg k A P C x).val).val = x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) (Rel k A P C) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, barAlg_smul, barAlg_one, barAlg_smul,
      barAlg_one, barScalar_barScalar]
  | grade1 g =>
    cases g with
    | E i =>
      show (barAlg k A P C (barAlg k A P C (E i)).val).val = E i
      rw [barAlg_E, barAlg_E]
    | F i =>
      show (barAlg k A P C (barAlg k A P C (F i)).val).val = F i
      rw [barAlg_F, barAlg_F]
    | K μ =>
      show (barAlg k A P C (barAlg k A P C (K μ)).val).val = K μ
      rw [barAlg_K, barAlg_K, neg_neg]
  | mul a b ha hb => rw [map_mul, barAlg_mul, barAlg_mul, ha, hb]
  | add a b ha hb => rw [map_add, barAlg_add, barAlg_add, ha, hb]

end Bar

section CartanAnti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

variable (k A P C) in
/-- The generator table of `τ`, read in `Uᵐᵒᵖ`: `E_i ↦ E_i`, `F_i ↦ F_i`, `K_μ ↦ K_{-μ}`. -/
def tauGen : Generator ι ι → (DrinfeldJimbo k A P C)ᵐᵒᵖ
  | .E i => MulOpposite.op (E i)
  | .F i => MulOpposite.op (F i)
  | .K μ => MulOpposite.op (K (-μ))

variable (k A P C) [Subsingleton ι] in
/-- `τ` as an algebra map `U → Uᵐᵒᵖ` (an anti-homomorphism of `U`); rank one. -/
def tauAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k] (DrinfeldJimbo k A P C)ᵐᵒᵖ :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (tauGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, tauGen, neg_zero, K_zero_eq_one,
        MulOpposite.op_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, tauGen]
      rw [← MulOpposite.op_mul, K_mul_K, neg_add, add_comm]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, tauGen]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      congr 1
      exact E_mul_K_neg μ i
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, tauGen]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      congr 1
      exact F_mul_K_neg μ i
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, tauGen, neg_neg]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_sub,
        ← MulOpposite.op_smul]
      congr 1
      exact F_mul_E_sub_E_mul_F i
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

variable [Subsingleton ι]

theorem tauAlg_E (i : ι) : tauAlg k A P C (E i) = MulOpposite.op (E i) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem tauAlg_F (i : ι) : tauAlg k A P C (F i) = MulOpposite.op (F i) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem tauAlg_K (μ : ι → ℤ) : tauAlg k A P C (K μ) = MulOpposite.op (K (-μ)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

variable (k A P C) in
/-- The inverse of `τ`: `op x ↦ (τ x).unop`, an algebra map `Uᵐᵒᵖ → U`. -/
def tauInv : (DrinfeldJimbo k A P C)ᵐᵒᵖ →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
  ((AlgEquiv.opOp (RatFunc k) (DrinfeldJimbo k A P C)).symm.toAlgHom.comp
    (AlgHom.op (tauAlg k A P C)))

theorem tauInv_comp_tauAlg : (tauInv k A P C).comp (tauAlg k A P C) = AlgHom.id (RatFunc k) _ := by
  apply algHom_ext
  · intro i
    show (tauAlg k A P C (tauAlg k A P C (E i)).unop).unop = E i
    rw [tauAlg_E, MulOpposite.unop_op, tauAlg_E, MulOpposite.unop_op]
  · intro i
    show (tauAlg k A P C (tauAlg k A P C (F i)).unop).unop = F i
    rw [tauAlg_F, MulOpposite.unop_op, tauAlg_F, MulOpposite.unop_op]
  · intro μ
    show (tauAlg k A P C (tauAlg k A P C (K μ)).unop).unop = K μ
    rw [tauAlg_K, MulOpposite.unop_op, tauAlg_K, MulOpposite.unop_op, neg_neg]

theorem tauAlg_comp_tauInv : (tauAlg k A P C).comp (tauInv k A P C) = AlgHom.id (RatFunc k) _ := by
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective y
  have h := DFunLike.congr_fun (tauInv_comp_tauAlg (k := k) (A := A) (P := P) (C := C)) x
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at h ⊢
  exact MulOpposite.unop_injective h

variable (k A P C) in
/-- The anti-automorphism `τ` of `U_q(𝔤)` at rank one: `k(v)`-linear, `E_i ↦ E_i`, `F_i ↦ F_i`,
`K_μ ↦ K_{-μ}`, reversing products (an algebra isomorphism `U ≃ Uᵐᵒᵖ`).
Inhabits `QuantumGroup.DrinfeldJimbo.CartanAntiAutomorphism`.
Catalogue: qt-def-cartan-anti-automorphism-of-a-quantum-group. -/
def cartanAnti : CartanAntiAutomorphism k A P C where
  toAlgEquiv := AlgEquiv.ofAlgHom (tauAlg k A P C) (tauInv k A P C) tauAlg_comp_tauInv
    tauInv_comp_tauAlg
  map_E := tauAlg_E
  map_F := tauAlg_F
  map_K := tauAlg_K

end CartanAnti

/-- `τ` on `U_q(sl₂)`: the anti-automorphism `E ↦ E`, `F ↦ F`, `K ↦ K⁻¹` (Jantzen's `τ`). -/
def cartanAntiSl2 : CartanAntiAutomorphism ℚ gramSl2 gramSl2 1 := cartanAnti ℚ gramSl2 gramSl2 1

/-- The source's first fact about `τ`, in the `sl₂` model: `τ(E F) = F E`. -/
theorem cartanAntiSl2_unop_map_E_mul_F :
    MulOpposite.unop (cartanAntiSl2.toAlgEquiv (E 0 * F 0)) = F 0 * E 0 :=
  CartanAntiAutomorphism.unop_map_E_mul_F cartanAntiSl2 0 0

section Mirror

variable {A P C : Matrix (Fin 1) (Fin 1) ℤ}

variable (k A P C) in
/-- The generator table of `ϕ`: `E_i ↦ -F_i K_{α_i}`, `F_i ↦ -K_{α_i}⁻¹ E_i`, `K_μ ↦ K_μ`, read
in `Twist k U`. -/
def mirrorGen : Generator (Fin 1) (Fin 1) → Twist k (DrinfeldJimbo k A P C)
  | .E i => Twist.ofU (-(F i * K (C i)))
  | .F i => Twist.ofU (-(K (-C i) * E i))
  | .K μ => Twist.ofU (K μ)

variable (k A P C) in
/-- `ϕ` as a `k(v)`-algebra map `U → Twist k U`, i.e. a `v ↦ v⁻¹`-semilinear ring map `U → U`. -/
def mirrorAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k] Twist k (DrinfeldJimbo k A P C) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (mirrorGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, mirrorGen]
      apply Twist.ext_val
      rw [Twist.val_ofU, Twist.val_one, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, mirrorGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_ofU]
      exact K_mul_K μ ν
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, mirrorGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (K_mul_neg_F_mul_K μ (C i) i).trans
        (congrArg (fun r : RatFunc k => r • (-(F i * K (C i)) * K μ))
          (barScalar_ratParam_zpow ((μ ᵥ* P) i)).symm)
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, mirrorGen]
      apply Twist.ext_val
      simp only [Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (K_mul_neg_K_mul_E μ (-C i) i).trans
        (congrArg (fun r : RatFunc k => r • (-(K (-C i) * E i) * K μ))
          (barScalar_ratParam_zpow_neg ((μ ᵥ* P) i)).symm)
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, mirrorGen]
      apply Twist.ext_val
      simp only [Twist.val_sub, Twist.val_mul, Twist.val_smul, Twist.val_ofU]
      exact (mirror_E_F_aux (C i) i).trans ((congrArg Neg.neg (E_mul_F_sub_F_mul_E i)).trans
        ((neg_smul _ _).symm.trans (congrArg (fun r : RatFunc k => r • (K (C i) - K (-C i)))
          (barScalar_sub_inv (k := k) (A i i / 2)).symm)))
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

theorem mirrorAlg_E (i : Fin 1) : (mirrorAlg k A P C (E i)).val = -(F i * K (C i)) :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem mirrorAlg_F (i : Fin 1) : (mirrorAlg k A P C (F i)).val = -(K (-C i) * E i) :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem mirrorAlg_K (μ : Fin 1 → ℤ) : (mirrorAlg k A P C (K μ)).val = K μ :=
  congrArg Twist.val
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem mirrorAlg_one : (mirrorAlg k A P C 1).val = 1 := congrArg Twist.val (map_one _)

theorem mirrorAlg_mul (x y : DrinfeldJimbo k A P C) :
    (mirrorAlg k A P C (x * y)).val = (mirrorAlg k A P C x).val * (mirrorAlg k A P C y).val :=
  congrArg Twist.val (map_mul _ _ _)

theorem mirrorAlg_add (x y : DrinfeldJimbo k A P C) :
    (mirrorAlg k A P C (x + y)).val = (mirrorAlg k A P C x).val + (mirrorAlg k A P C y).val :=
  congrArg Twist.val (map_add _ _ _)

theorem mirrorAlg_neg (x : DrinfeldJimbo k A P C) :
    (mirrorAlg k A P C (-x)).val = -(mirrorAlg k A P C x).val :=
  congrArg Twist.val (map_neg _ _)

theorem mirrorAlg_smul (c : RatFunc k) (x : DrinfeldJimbo k A P C) :
    (mirrorAlg k A P C (c • x)).val = barScalar k c • (mirrorAlg k A P C x).val :=
  (congrArg Twist.val (map_smul (mirrorAlg k A P C) c x)).trans (Twist.val_smul _ _)

/-- Habiro–Lê (57) at rank one: `ϕ² = Ad(K_{-α})`, `ϕ²(x) = K_{-α} x K_α`. -/
theorem mirrorAlg_mirrorAlg (x : DrinfeldJimbo k A P C) :
    (mirrorAlg k A P C (mirrorAlg k A P C x).val).val = K (-C 0) * x * K (C 0) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) (Rel k A P C) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mirrorAlg_smul, mirrorAlg_one,
      mirrorAlg_smul, mirrorAlg_one, barScalar_barScalar]
    exact (K_neg_mul_smul_one_mul_K _ _).symm
  | grade1 g =>
    cases g with
    | E i =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      show (mirrorAlg k A P C (mirrorAlg k A P C (E 0)).val).val = K (-C 0) * E 0 * K (C 0)
      rw [mirrorAlg_E, mirrorAlg_neg, mirrorAlg_mul, mirrorAlg_F, mirrorAlg_K]
      exact neg_neg_mul _ _
    | F i =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      show (mirrorAlg k A P C (mirrorAlg k A P C (F 0)).val).val = K (-C 0) * F 0 * K (C 0)
      rw [mirrorAlg_F, mirrorAlg_neg, mirrorAlg_mul, mirrorAlg_K, mirrorAlg_E]
      exact neg_mul_neg_assoc _ _ _
    | K μ =>
      show (mirrorAlg k A P C (mirrorAlg k A P C (K μ)).val).val = K (-C 0) * K μ * K (C 0)
      rw [mirrorAlg_K, mirrorAlg_K]
      exact (K_neg_mul_K_mul_K _ _).symm
  | mul a b ha hb =>
    rw [map_mul, mirrorAlg_mul, mirrorAlg_mul, ha, hb]
    exact conj_mul _ _ _
  | add a b ha hb =>
    rw [map_add, mirrorAlg_add, mirrorAlg_add, ha, hb]
    exact conj_add _ _ _

variable (k A P C) in
/-- The mirror automorphism `ϕ` of `U_q(sl₂)` (rank one, any Gram matrix and torus data on
`Fin 1`): the ring automorphism `E ↦ -F K_α`, `F ↦ -K_α⁻¹ E`, `K_μ ↦ K_μ`, semilinear over
`v ↦ v⁻¹`; its inverse is `x ↦ K_α ϕ(x) K_α⁻¹`, since `ϕ² = Ad(K_{-α})` (Habiro–Lê (57)).
Inhabits `QuantumGroup.DrinfeldJimbo.MirrorAutomorphism`.
Catalogue: qt-def-the-mirror-automorphism. -/
def mirror : MirrorAutomorphism k A P C where
  toFun x := (mirrorAlg k A P C x).val
  invFun x := K (C 0) * (mirrorAlg k A P C x).val * K (-C 0)
  left_inv x := by
    show K (C 0) * (mirrorAlg k A P C (mirrorAlg k A P C x).val).val * K (-C 0) = x
    rw [mirrorAlg_mirrorAlg]
    exact K_mul_conj_mul_K_neg _ _
  right_inv x := by
    show (mirrorAlg k A P C (K (C 0) * (mirrorAlg k A P C x).val * K (-C 0))).val = x
    rw [mirrorAlg_mul, mirrorAlg_mul, mirrorAlg_K, mirrorAlg_K, mirrorAlg_mirrorAlg]
    exact K_mul_conj_mul_K_neg _ _
  map_mul' := mirrorAlg_mul
  map_add' := mirrorAlg_add
  scalarMap := barScalar k
  scalarMap_C := barScalar_C
  scalarMap_X := barScalar_X
  map_smul' := mirrorAlg_smul
  map_E := mirrorAlg_E
  map_F := mirrorAlg_F
  map_K := mirrorAlg_K

end Mirror

/-- `ϕ` on `U_q(sl₂)`: `E ↦ -F K`, `F ↦ -K⁻¹ E`, `K ↦ K`, `v ↦ v⁻¹` (Habiro–Lê §3.2). -/
def mirrorSl2 : MirrorAutomorphism ℚ gramSl2 gramSl2 1 := mirror ℚ gramSl2 gramSl2 1

/-- The source's first fact about `ϕ`, in the `sl₂` model: `ϕ(E K⁻¹) = -F`. -/
theorem mirrorSl2_map_E_mul_K_neg :
    mirrorSl2.toRingEquiv (E 0 * K (-(1 : Matrix (Fin 1) (Fin 1) ℤ) 0)) = -F 0 :=
  MirrorAutomorphism.map_E_mul_K_neg mirrorSl2 0

section Hopf

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

variable (k A P C) in
/-- The counit `ε`: `E_i, F_i ↦ 0`, `K_μ ↦ 1`, for every Cartan datum. -/
def counitAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k] RatFunc k :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (fun g =>
    match g with
    | Generator.E _ => 0
    | Generator.F _ => 0
    | Generator.K _ => 1), by
      intro a b h
      induction h with
      | _ => simp [serre, map_sum, map_smul, map_mul, map_pow, apply_ite]⟩

theorem counitAlg_E (i : ι) : counitAlg k A P C (E i) = 0 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem counitAlg_F (i : ι) : counitAlg k A P C (F i) = 0 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem counitAlg_K (μ : ι → ℤ) : counitAlg k A P C (K μ) = 1 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

variable (k A P C) in
/-- The generator table of `Δ`: `E_i ↦ E_i ⊗ 1 + K_{α_i} ⊗ E_i`,
`F_i ↦ F_i ⊗ K_{α_i}⁻¹ + 1 ⊗ F_i`, `K_μ ↦ K_μ ⊗ K_μ`. -/
def comulGen : Generator ι ι → DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C
  | .E i => E i ⊗ₜ 1 + K (C i) ⊗ₜ E i
  | .F i => F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i
  | .K μ => K μ ⊗ₜ K μ

theorem comul_K_E (μ : ι → ℤ) (i : ι) :
    ((K μ ⊗ₜ K μ) * (E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • ((E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) * (K μ ⊗ₜ K μ)) := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, K_mul_E,
    smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, K_mul_K_comm μ (C i)]

theorem comul_K_F (μ : ι → ℤ) (i : ι) :
    ((K μ ⊗ₜ K μ) * (F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) •
      ((F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) * (K μ ⊗ₜ K μ)) := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, K_mul_F,
    smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, K_mul_K_comm μ (-C i)]

/-- The cross terms of `[Δ E_i, Δ F_i]` cancel: `K_α F ⊗ E K_α⁻¹ = F K_α ⊗ K_α⁻¹ E`. -/
theorem comul_cross (i : ι) :
    ((K (C i) * F i) ⊗ₜ (E i * K (-C i)) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
    (F i * K (C i)) ⊗ₜ (K (-C i) * E i) := by
  rw [K_mul_F, E_mul_K_neg, TensorProduct.smul_tmul_smul, val_zpow_neg_mul_val_zpow, one_smul]

theorem comul_E_F (i : ι) :
    ((E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) * (F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) -
      (F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) * (E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
    ((↑(𝕧 ^ (A i i / 2)) : RatFunc k) - ↑(𝕧 ^ (-(A i i / 2))))⁻¹ •
      (K (C i) ⊗ₜ K (C i) - K (-C i) ⊗ₜ K (-C i)) := by
  have h : ((E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) * (F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) -
      (F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i) * (E i ⊗ₜ 1 + K (C i) ⊗ₜ E i) :
      DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) =
      (E i * F i - F i * E i) ⊗ₜ K (-C i) + K (C i) ⊗ₜ (E i * F i - F i * E i) := by
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, comul_cross]
    abel
  rw [h, E_mul_F_sub_F_mul_E]
  simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, smul_sub]
  abel

variable [Subsingleton ι]

variable (k A P C) in
/-- `Δ` as an algebra map `U → U ⊗ U`; at rank one the quantum Serre relations are vacuous. -/
def comulAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k]
    DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (comulGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, comulGen, K_zero_eq_one,
        Algebra.TensorProduct.one_def]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGen, Algebra.TensorProduct.tmul_mul_tmul,
        K_mul_K]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen]
      exact comul_K_E μ i
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen]
      exact comul_K_F μ i
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGen]
      exact comul_E_F i
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

theorem comulAlg_E (i : ι) : comulAlg k A P C (E i) = E i ⊗ₜ 1 + K (C i) ⊗ₜ E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem comulAlg_F (i : ι) : comulAlg k A P C (F i) = F i ⊗ₜ K (-C i) + 1 ⊗ₜ F i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem comulAlg_K (μ : ι → ℤ) : comulAlg k A P C (K μ) = K μ ⊗ₜ K μ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem neg_mul_eq_smul_mul_neg {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (r : R)
    (x c d : S) (h : x * c = r • (d * x)) : -x * c = r • (d * -x) := by
  rw [neg_mul, h, mul_neg, smul_neg]

/-- `S` respects `K_μ E_i = v^{(μ,α_i)} E_i K_μ`, read in `U` with products reversed
(stated for any `ν` in place of `α_i`). -/
theorem antipode_K_E_aux (μ ν : ι → ℤ) (i : ι) :
    (-(K (-ν) * E i) * K (-μ) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (K (-μ) * -(K (-ν) * E i)) := by
  apply neg_mul_eq_smul_mul_neg
  rw [mul_assoc, E_mul_K_neg, mul_smul_comm, ← mul_assoc, K_mul_K_comm (-ν) (-μ), mul_assoc]

/-- `S` respects `K_μ F_i = v^{-(μ,α_i)} F_i K_μ`, read in `U` with products reversed. -/
theorem antipode_K_F_aux (μ ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * K (-μ) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (K (-μ) * -(F i * K ν)) := by
  apply neg_mul_eq_smul_mul_neg
  rw [← mul_assoc (K (-μ)), K_neg_mul_F, smul_mul_assoc, smul_smul, val_zpow_neg_mul_val_zpow,
    one_smul, mul_assoc, mul_assoc, K_mul_K_comm ν (-μ)]

theorem antipode_E_F_aux (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * -(K (-ν) * E i) - -(K (-ν) * E i) * -(F i * K ν) :
      DrinfeldJimbo k A P C) = F i * E i - E i * F i :=
  (neg_mul_neg_sub_neg_mul_neg _ _).trans (by
    rw [F_mul_K_mul_K_neg_mul_E, K_neg_mul_E_mul_F_mul_K])

variable (k A P C) in
/-- The generator table of `S`, read in `Uᵐᵒᵖ`: `E_i ↦ -K_{α_i}⁻¹ E_i`, `F_i ↦ -F_i K_{α_i}`,
`K_μ ↦ K_{-μ}`. -/
def antipodeGen : Generator ι ι → (DrinfeldJimbo k A P C)ᵐᵒᵖ
  | .E i => MulOpposite.op (-(K (-C i) * E i))
  | .F i => MulOpposite.op (-(F i * K (C i)))
  | .K μ => MulOpposite.op (K (-μ))

variable (k A P C) in
/-- `S` as an algebra map `U → Uᵐᵒᵖ` (an anti-homomorphism of `U`); rank one. -/
def antipodeAlg : DrinfeldJimbo k A P C →ₐ[RatFunc k] (DrinfeldJimbo k A P C)ᵐᵒᵖ :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (antipodeGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, antipodeGen, neg_zero, K_zero_eq_one,
        MulOpposite.op_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, antipodeGen]
      rw [← MulOpposite.op_mul, K_mul_K, neg_add, add_comm]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      exact congrArg MulOpposite.op (antipode_K_E_aux μ (C i) i)
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]
      exact congrArg MulOpposite.op (antipode_K_F_aux μ (C i) i)
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, antipodeGen,
        neg_neg]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_sub,
        ← MulOpposite.op_smul]
      exact congrArg MulOpposite.op ((antipode_E_F_aux (C i) i).trans (F_mul_E_sub_E_mul_F i))
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

variable (k A P C) in
/-- The antipode `S : U → U`, `k(v)`-linear and anti-multiplicative. -/
def antipodeLin : DrinfeldJimbo k A P C →ₗ[RatFunc k] DrinfeldJimbo k A P C where
  toFun x := (antipodeAlg k A P C x).unop
  map_add' x y := by rw [map_add, MulOpposite.unop_add]
  map_smul' c x := by rw [map_smul, MulOpposite.unop_smul, RingHom.id_apply]

theorem antipodeLin_mul (x y : DrinfeldJimbo k A P C) :
    antipodeLin k A P C (x * y) = antipodeLin k A P C y * antipodeLin k A P C x :=
  congrArg MulOpposite.unop (map_mul (antipodeAlg k A P C) x y)

theorem antipodeLin_one : antipodeLin k A P C 1 = 1 :=
  congrArg MulOpposite.unop (map_one (antipodeAlg k A P C))

theorem antipodeLin_E (i : ι) : antipodeLin k A P C (E i) = -(K (-C i) * E i) :=
  congrArg MulOpposite.unop
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem antipodeLin_F (i : ι) : antipodeLin k A P C (F i) = -(F i * K (C i)) :=
  congrArg MulOpposite.unop
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem antipodeLin_K (μ : ι → ℤ) : antipodeLin k A P C (K μ) = K (-μ) :=
  congrArg MulOpposite.unop
    ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _))

theorem coassoc_algHom :
    (Algebra.TensorProduct.assoc (RatFunc k) (RatFunc k) (RatFunc k) (DrinfeldJimbo k A P C)
        (DrinfeldJimbo k A P C) (DrinfeldJimbo k A P C)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulAlg k A P C) (AlgHom.id _ _)).comp (comulAlg k A P C)) =
    (Algebra.TensorProduct.map (AlgHom.id _ _) (comulAlg k A P C)).comp (comulAlg k A P C) := by
  apply algHom_ext
  · intro i
    simp only [AlgHom.comp_apply, comulAlg_E, map_add, Algebra.TensorProduct.map_tmul,
      comulAlg_K, AlgHom.id_apply, map_one, AlgHom.coe_coe,
      Algebra.TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.one_def]
    abel
  · intro i
    simp only [AlgHom.comp_apply, comulAlg_F, map_add, Algebra.TensorProduct.map_tmul,
      comulAlg_K, AlgHom.id_apply, map_one, AlgHom.coe_coe,
      Algebra.TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.one_def]
    abel
  · intro μ
    simp only [AlgHom.comp_apply, comulAlg_K, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgHom.coe_coe, Algebra.TensorProduct.assoc_tmul]
    rfl

theorem rTensor_counit_algHom :
    (Algebra.TensorProduct.map (counitAlg k A P C) (AlgHom.id _ _)).comp (comulAlg k A P C) =
      Algebra.TensorProduct.includeRight := by
  apply algHom_ext
  · intro i
    simp [comulAlg_E, counitAlg_E, counitAlg_K]
  · intro i
    simp [comulAlg_F, counitAlg_F]
  · intro μ
    simp [comulAlg_K, counitAlg_K]

theorem lTensor_counit_algHom :
    (Algebra.TensorProduct.map (AlgHom.id _ _) (counitAlg k A P C)).comp (comulAlg k A P C) =
      Algebra.TensorProduct.includeLeft := by
  apply algHom_ext
  · intro i
    simp [comulAlg_E, counitAlg_E]
  · intro i
    simp [comulAlg_F, counitAlg_F, counitAlg_K]
  · intro μ
    simp [comulAlg_K, counitAlg_K]

/-- `m ∘ (S ⊗ id)` on a product with a pure tensor: `(S ⊗ id)(t (c ⊗ d)) ↦ S(c) m(S ⊗ id)(t) d`. -/
theorem mul'_rTensor_mul_tmul (t : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C)
    (c d : DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (t * (c ⊗ₜ d))) =
      antipodeLin k A P C c *
        LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ t) * d := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_mul]
    simp only [mul_assoc]
  | add t u ht hu => simp only [add_mul, mul_add, map_add, ht, hu]

theorem mul'_rTensor_mul_of_eq (t u : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C)
    (r : RatFunc k)
    (ht : LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ t) = algebraMap _ _ r) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (t * u)) =
      r • LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    rw [mul'_rTensor_mul_tmul, ht, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  | add u w hu hw => simp only [mul_add, map_add, smul_add, hu, hw]

/-- `m ∘ (id ⊗ S)` on a product with a pure tensor: `(a ⊗ b) u ↦ a m(id ⊗ S)(u) S(b)`. -/
theorem mul'_lTensor_tmul_mul (a b : DrinfeldJimbo k A P C)
    (u : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ ((a ⊗ₜ b) * u)) =
      a * LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ u) *
        antipodeLin k A P C b := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_mul]
    simp only [mul_assoc]
  | add u w hu hw => simp only [add_mul, mul_add, map_add, hu, hw]

theorem mul'_lTensor_mul_of_eq (t u : DrinfeldJimbo k A P C ⊗[RatFunc k] DrinfeldJimbo k A P C)
    (r : RatFunc k)
    (hu : LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ u) = algebraMap _ _ r) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ (t * u)) =
      r • LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [mul'_lTensor_tmul_mul, hu, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  | add t w ht hw => simp only [add_mul, map_add, smul_add, ht, hw]

theorem antipode_E_left (ν : ι → ℤ) (i : ι) :
    (-(K (-ν) * E i) * 1 + K (-ν) * E i : DrinfeldJimbo k A P C) = 0 := by
  rw [mul_one, neg_add_cancel]

theorem neg_mul_mul_add_one_mul {R : Type*} [Ring R] (f a b : R) (h : a * b = 1) :
    -(f * a) * b + 1 * f = 0 := by
  rw [neg_mul, mul_assoc, h, mul_one, one_mul, neg_add_cancel]

theorem mul_one_add_mul_neg {R : Type*} [Ring R] (e a b : R) (h : a * b = 1) :
    e * 1 + a * -(b * e) = 0 := by
  rw [mul_one, mul_neg, ← mul_assoc, h, one_mul, add_neg_cancel]

theorem antipode_F_left (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * K (-ν) + 1 * F i : DrinfeldJimbo k A P C) = 0 :=
  neg_mul_mul_add_one_mul _ _ _ (K_mul_K_neg ν)

theorem antipode_E_right (ν : ι → ℤ) (i : ι) :
    (E i * 1 + K ν * -(K (-ν) * E i) : DrinfeldJimbo k A P C) = 0 :=
  mul_one_add_mul_neg _ _ _ (K_mul_K_neg ν)

theorem antipode_F_right (ν : ι → ℤ) (i : ι) :
    (F i * K (-(-ν)) + 1 * -(F i * K ν) : DrinfeldJimbo k A P C) = 0 := by
  rw [neg_neg, one_mul, add_neg_cancel]

theorem mul_antipode_rTensor_apply (x : DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (comulAlg k A P C x)) =
      algebraMap _ _ (counitAlg k A P C x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) (Rel k A P C) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, antipodeLin_one]
  | grade1 g =>
    cases g with
    | E i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (comulAlg k A P C (E i)))
        = algebraMap _ _ (counitAlg k A P C (E i))
      rw [comulAlg_E, counitAlg_E, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_E, antipodeLin_K,
        map_zero]
      exact antipode_E_left (C i) i
    | F i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (comulAlg k A P C (F i)))
        = algebraMap _ _ (counitAlg k A P C (F i))
      rw [comulAlg_F, counitAlg_F, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_F, antipodeLin_one,
        map_zero]
      exact antipode_F_left (C i) i
    | K μ =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).rTensor _ (comulAlg k A P C (K μ)))
        = algebraMap _ _ (counitAlg k A P C (K μ))
      rw [comulAlg_K, counitAlg_K, LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipodeLin_K,
        K_neg_mul_K, map_one]
  | mul a b ha hb =>
    rw [map_mul, map_mul (comulAlg k A P C), mul'_rTensor_mul_of_eq _ _ _ ha, hb,
      map_mul (counitAlg k A P C), map_mul, Algebra.smul_def]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb, map_add]

theorem mul_antipode_lTensor_apply (x : DrinfeldJimbo k A P C) :
    LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ (comulAlg k A P C x)) =
      algebraMap _ _ (counitAlg k A P C x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc k) (Rel k A P C) x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, antipodeLin_one]
  | grade1 g =>
    cases g with
    | E i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ (comulAlg k A P C (E i)))
        = algebraMap _ _ (counitAlg k A P C (E i))
      rw [comulAlg_E, counitAlg_E, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_E, antipodeLin_one,
        map_zero]
      exact antipode_E_right (C i) i
    | F i =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ (comulAlg k A P C (F i)))
        = algebraMap _ _ (counitAlg k A P C (F i))
      rw [comulAlg_F, counitAlg_F, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, antipodeLin_F, antipodeLin_K,
        map_zero]
      exact antipode_F_right (C i) i
    | K μ =>
      show LinearMap.mul' (RatFunc k) _ ((antipodeLin k A P C).lTensor _ (comulAlg k A P C (K μ)))
        = algebraMap _ _ (counitAlg k A P C (K μ))
      rw [comulAlg_K, counitAlg_K, LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodeLin_K,
        K_mul_K_neg, map_one]
  | mul a b ha hb =>
    rw [map_mul, map_mul (comulAlg k A P C), mul'_lTensor_mul_of_eq _ _ _ hb, ha,
      map_mul (counitAlg k A P C), map_mul, Algebra.smul_def]
    exact Algebra.commutes _ _
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb, map_add]

variable (k A P C) in
/-- The Hopf structure of `U_q(𝔤)` at rank one (any Gram matrix and torus data on a one-point
index type): `Δ(K_μ) = K_μ ⊗ K_μ`, `Δ(E) = E ⊗ 1 + K_α ⊗ E`, `Δ(F) = F ⊗ K_α⁻¹ + 1 ⊗ F`,
`ε(E, F, K_μ) = 0, 0, 1`, `S(E) = -K_α⁻¹ E`, `S(F) = -F K_α`, `S(K_μ) = K_{-μ}`.
Inhabits `QuantumGroup.DrinfeldJimbo.HopfStructure`. -/
def hopfRankOne : HopfStructure k A P C where
  comul := comulAlg k A P C
  counit := counitAlg k A P C
  antipode := antipodeLin k A P C
  coassoc := LinearMap.ext fun x => DFunLike.congr_fun coassoc_algHom x
  rTensor_counit := LinearMap.ext fun x => DFunLike.congr_fun rTensor_counit_algHom x
  lTensor_counit := LinearMap.ext fun x => DFunLike.congr_fun lTensor_counit_algHom x
  mul_antipode_rTensor := LinearMap.ext mul_antipode_rTensor_apply
  mul_antipode_lTensor := LinearMap.ext mul_antipode_lTensor_apply
  comul_K := comulAlg_K
  comul_E := comulAlg_E
  comul_F := comulAlg_F
  counit_K := counitAlg_K
  counit_E := counitAlg_E
  counit_F := counitAlg_F

end Hopf

/-- The Hopf algebra `U_q(sl₂)` of Habiro–Lê §3.1.4 (Gram matrix `(2)`, torus on the root
lattice, `K = K_α`, `K E K⁻¹ = v² E`): `Δ(E) = E ⊗ 1 + K ⊗ E`, `Δ(F) = F ⊗ K⁻¹ + 1 ⊗ F`,
`S(E) = -K⁻¹ E`, `S(F) = -F K`, `ε(E) = ε(F) = 0`, `ε(K) = 1`. -/
def hopfSl2 : HopfStructure ℚ gramSl2 gramSl2 1 := hopfRankOne ℚ gramSl2 gramSl2 1

/-- The source's antipode on `U_q(sl₂)`: `S(E) = -K⁻¹ E`, `S(F) = -F K`. -/
theorem hopfSl2_antipode_E_F :
    hopfSl2.antipode (E 0) = -(K (-(1 : Matrix (Fin 1) (Fin 1) ℤ) 0) * E 0) ∧
      hopfSl2.antipode (F 0) = -(F 0 * K ((1 : Matrix (Fin 1) (Fin 1) ℤ) 0)) :=
  ⟨antipodeLin_E 0, antipodeLin_F 0⟩

end QT.Witnesses.RepresentationTheory.QuantumGroup.HabiroLe.Basic
