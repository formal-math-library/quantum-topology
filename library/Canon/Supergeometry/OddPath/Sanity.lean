/-
Tests for the odd line and its isometries.
-/
import Canon.Supergeometry.OddPath
import Canon.Supergeometry.OddPath.Operations
import Canon.Lemmas.Supergeometry.OddLine
import Canon.Lemmas.Supergeometry.OddPathPoint
import Canon.Lemmas.Supergeometry.SuperDomain
import Canon.Lemmas.Supergeometry.TangentPath
import Mathlib.Algebra.DualNumber
import Canon.Supergeometry.EuclideanFieldTheory.SheafMap.Sanity
import Canon.Lemmas.Supergeometry.OddExtensionTensor
import Canon.Lemmas.Supergeometry.OddExtensionPower

/-!
# Tests for `A[θ]`, `OddIsometry` and `OddPath`

The rules of the odd variable and the universal property of `A[θ]`; the isometries of the odd line
form the semidirect product of the translations by the reflections; over the point they are `±1` and
over the superpoint there are translations, which do not commute with the reflection; substitutions;
a map `S × ℝ^{0|1} → X` pulls functions back by a derivation rule; constant and tangent families;
the maps to the line form `ℝ^{1|1}`.
-/

noncomputable section

section Tests

open TopologicalSpace Set
open scoped Manifold ContDiff

universe u

namespace SuperCommAlgebra.OddSanity

variable {A : SuperCommAlgebra.{u}}

/-- The variable `θ`. -/
def theta (A : SuperCommAlgebra.{u}) : A.adjoinOdd := ThetaPair.mk 0 1

/-- A constant. -/
def incl (a : A) : A.adjoinOdd := ThetaPair.mk a 0

/-- `θ` is odd. -/
theorem parity_theta : A.OddExtension.parity (theta A) = -theta A := by
  refine ThetaPair.ext ?_ ?_
  · change A.parity 0 = -0
    simp
  · change -A.parity 1 = -1
    simp

/-- `θ² = 0`. -/
theorem theta_mul_theta : (theta A : A.OddExtension) * theta A = 0 := by
  refine ThetaPair.ext ?_ ?_
  · change (0 : A) * 0 = 0
    simp
  · change 1 * 0 + A.parity 0 * 1 = (0 : A)
    simp

/-- Every element is `a + θ b`. -/
theorem eq_const_add_theta_mul (x : A.OddExtension) :
    x = incl x.const + theta A * incl x.coeff := by
  refine ThetaPair.ext ?_ ?_
  · change x.const = x.const + 0 * x.coeff
    simp
  · change x.coeff = 0 + (1 * x.coeff + A.parity 0 * 0)
    simp

/-- The two coefficients of an element `a + θ b` are determined by it. -/
theorem incl_add_theta_mul_inj {a b a' b' : A}
    (h : incl a + theta A * incl b = incl a' + theta A * incl b') : a = a' ∧ b = b' := by
  have ha := congrArg ThetaPair.const h
  have hb := congrArg ThetaPair.coeff h
  change a + 0 * b = a' + 0 * b' at ha
  change 0 + (1 * b + A.parity 0 * 0) = 0 + (1 * b' + A.parity 0 * 0) at hb
  constructor
  · simpa using ha
  · simpa using hb

/-- Over an algebra of even elements `A[θ]` is Mathlib's algebra of dual numbers over it. -/
theorem exists_algEquiv_dualNumber (hA : ∀ a : A, A.parity a = a) :
    ∃ e : A.OddExtension ≃ₐ[ℝ] DualNumber A, e (theta A) = DualNumber.eps ∧
      ∀ a, e (incl a) = TrivSqZeroExt.inl a :=
  ⟨AlgEquiv.ofBijective
    { toFun := fun x => TrivSqZeroExt.inl x.const + TrivSqZeroExt.inr x.coeff
      map_one' := by ext <;> simp <;> rfl
      map_mul' := fun x y => by
        ext
        · change x.const * y.const + 0 = (x.const + 0) * (y.const + 0)
          simp
        · change 0 + (x.coeff * y.const + A.parity x.const * y.coeff) =
            (x.const + 0) * (0 + y.coeff) + (0 + x.coeff) * (y.const + 0)
          simp [hA, add_comm]
      map_zero' := by ext <;> simp <;> rfl
      map_add' := fun x y => by
        ext
        · change x.const + y.const + 0 = x.const + 0 + (y.const + 0)
          simp
        · change 0 + (x.coeff + y.coeff) = 0 + x.coeff + (0 + y.coeff)
          simp
      commutes' := fun r => by
        ext
        · change algebraMap ℝ A r + 0 = algebraMap ℝ A r
          simp
        · change (0 : A) + 0 = 0
          simp }
    ⟨fun x y h => ThetaPair.ext
      (by simpa using congrArg TrivSqZeroExt.fst h) (by simpa using congrArg TrivSqZeroExt.snd h),
    fun z => ⟨ThetaPair.mk z.fst z.snd, by ext <;> simp⟩⟩,
    by ext <;> simp [theta],
    fun a => by ext <;> simp [incl]⟩

/-- An element passes `θ` at the cost of the parity. -/
theorem incl_mul_theta (a : A) :
    (incl a : A.OddExtension) * theta A = theta A * incl (A.parity a) := by
  refine ThetaPair.ext ?_ ?_
  · change a * 0 = 0 * A.parity a
    simp
  · change 0 * 0 + A.parity a * 1 = 1 * A.parity a + A.parity 0 * 0
    simp

/-- The inclusion of constants is a multiplicative map. -/
theorem incl_mul (a b : A) : incl (a * b) = incl a * incl b := by
  refine ThetaPair.ext rfl ?_
  change (0 : A) = 0 * b + A.parity a * 0
  simp

/-- An odd element of `A` anticommutes with `θ`. -/
theorem theta_anticomm {a : A} (ha : A.parity a = -a) :
    incl a * theta A = -(theta A * incl a) := by
  rw [incl_mul_theta, ha]
  refine ThetaPair.ext ?_ ?_
  · change 0 * -a = -(0 * a)
    simp
  · change 1 * -a + A.parity 0 * 0 = -(1 * a + A.parity 0 * 0)
    simp

/-- `A[θ]` is the free supercommutative algebra over `A` on one odd element: a homomorphism to an
algebra `B` is the same as one from `A` with the image of `θ`, an odd element of `B`. -/
theorem existsUnique_hom {B : SuperCommAlgebra.{u}} (f : Hom A B) (b : B) (hb : B.parity b = -b) :
    ∃! g : Hom A.OddExtension B, (∀ a, g (incl a) = f a) ∧ g (theta A) = b := by
  have hbb : b * b = 0 :=
    (OddIsometry.ofParts 1 b (map_one _) (one_mul 1) hb).translation_mul_self
  have hf : ∀ a, f a * b = b * f (A.parity a) := fun a => by
    rw [B.odd_comm b _ hb, f.map_parity, B.parity_parity]
  refine ⟨⟨{ toFun := fun x => f x.const + b * f x.coeff
             map_one' := ?_
             map_mul' := fun x y => ?_
             map_zero' := ?_
             map_add' := fun x y => ?_
             commutes' := fun r => ?_ }, fun x => ?_⟩, ⟨fun a => ?_, ?_⟩, fun g hg => ?_⟩
  · change f 1 + b * f 0 = 1
    rw [map_one, map_zero, mul_zero, add_zero]
  · change f (x.const * y.const) + b * f (x.coeff * y.const + A.parity x.const * y.coeff) =
      (f x.const + b * f x.coeff) * (f y.const + b * f y.coeff)
    have h : b * f x.coeff * (b * f y.coeff) = 0 := by
      rw [mul_assoc, ← mul_assoc (f x.coeff), hf, mul_assoc, ← mul_assoc, hbb, zero_mul]
    rw [add_mul, mul_add, mul_add, h, add_zero, ← mul_assoc (f x.const), hf]
    simp only [map_add, map_mul, mul_add, mul_assoc]
    abel
  · change f 0 + b * f 0 = 0
    rw [map_zero, mul_zero, add_zero]
  · change f (x.const + y.const) + b * f (x.coeff + y.coeff) =
      f x.const + b * f x.coeff + (f y.const + b * f y.coeff)
    rw [map_add, map_add, mul_add, add_add_add_comm]
  · change f (algebraMap ℝ A r) + b * f 0 = _
    rw [map_zero, mul_zero, add_zero]
    exact f.toAlgHom.commutes r
  · change f (A.parity x.const) + b * f (-A.parity x.coeff) = B.parity (f x.const + b * f x.coeff)
    rw [map_neg, f.map_parity, f.map_parity, map_add, map_mul, hb, neg_mul, mul_neg]
  · change f a + b * f 0 = f a
    rw [map_zero, mul_zero, add_zero]
  · change f 0 + b * f 1 = b
    rw [map_zero, map_one, mul_one, zero_add]
  · refine Hom.ext (funext fun x => ?_)
    change g x = f x.const + b * f x.coeff
    conv_lhs => rw [eq_const_add_theta_mul x]
    rw [map_add, map_mul, hg.1, hg.1, hg.2]

/-- `adjoinOdd` is the superalgebra `OddExtension`: the same elements `a + θ b`, sums, products and
parity. -/
theorem exists_algEquiv_adjoinOdd : ∃ e : A.OddExtension ≃ₐ[ℝ] A.adjoinOdd,
    (∀ x, e (A.OddExtension.parity x) = A.adjoinOdd.parity (e x)) ∧
      ∀ a b, e (ThetaPair.mk a b) = incl a + theta A * incl b :=
  ⟨.refl, fun _ => rfl, fun a b => by
    refine ThetaPair.ext ?_ ?_
    · change a = a + 0 * b
      simp
    · change b = 0 + (1 * b + A.parity 0 * 0)
      simp⟩

/-- One odd variable is adjoined: over an algebra of even elements the product of two odd elements
of `A[θ]` is zero. -/
theorem odd_mul_odd_eq_zero : ∀ A : SuperCommAlgebra.{0}, (∀ a : A, A.parity a = a) →
    ∀ x y : A.adjoinOdd, A.adjoinOdd.parity x = -x → A.adjoinOdd.parity y = -y → x * y = 0 := by
  intro A hA x y hx hy
  have h : ∀ z : A.adjoinOdd, A.adjoinOdd.parity z = -z → ThetaPair.const z = 0 := fun z hz => by
    have e : A.parity (ThetaPair.const z) = -ThetaPair.const z := congrArg ThetaPair.const hz
    rw [hA, ← add_eq_zero_iff_eq_neg, ← two_smul ℝ] at e
    exact (smul_eq_zero.1 e).resolve_left two_ne_zero
  refine ThetaPair.ext ?_ ?_
  · change ThetaPair.const x * ThetaPair.const y = 0
    rw [h x hx, zero_mul]
  · change ThetaPair.coeff x * ThetaPair.const y +
      A.parity (ThetaPair.const x) * ThetaPair.coeff y = 0
    rw [h x hx, h y hy, map_zero, mul_zero, zero_mul, add_zero]

open Supermanifold in
/-- **Functions on `ℝ^{p|q} × ℝ^{0|1}`.** If `A` is the algebra `C^∞ ⊗ Λ[θ₁, …, θ_q]` of an open set
of `ℝ^p`, then `A[θ]` is `C^∞ ⊗ Λ[θ₁, …, θ_{q+1}]`, with `θ` as the last generator. -/
theorem exists_ringEquiv_grassmannFunctions {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
    (φ : A ≃+* grassmannFunctions p q V)
    (hφ : ∀ a, (φ (A.parity a)).1 = grassmannParity (φ a).1) :
    ∃ (e : A.OddExtension ≃+* grassmannFunctions p (q + 1) V)
      (L : (Fin q → ℝ) →ₗ[ℝ] Fin (q + 1) → ℝ), (∀ v, L v = Fin.snoc (α := fun _ => ℝ) v 0) ∧
      (∀ x, (e (A.OddExtension.parity x)).1 = grassmannParity (e x).1) ∧
      ∀ a b v, (e (incl a + theta A * incl b)).1 v = ExteriorAlgebra.map L ((φ a).1 v) +
        ExteriorAlgebra.ι ℝ (Pi.single (Fin.last q) 1) * ExteriorAlgebra.map L ((φ b).1 v) := by
  refine ⟨.ofBijective _ (bijective_adjoinOddHom φ hφ), LinearMap.pi
    (Fin.snoc (α := fun _ => (Fin q → ℝ) →ₗ[ℝ] ℝ) (fun i => LinearMap.proj i) 0), fun v =>
      funext fun i => ?_, fun x => funext fun v => ?_, fun a b v => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  · refine Eq.trans ?_ (involute_exteriorJoin _ _).symm
    refine congrArg (exteriorJoin q) (Prod.ext (congrFun (hφ x.const) v) ?_)
    exact (congrArg (fun c => c.1 v) (map_neg φ _)).trans
      (congrArg Neg.neg (congrFun (hφ x.coeff) v))
  · have h : incl a + theta A * incl b = ThetaPair.mk a b := ThetaPair.ext
      (show a + 0 * b = a by simp) (show 0 + (1 * b + A.parity 0 * 0) = b by simp)
    rw [h]
    rfl

/-- Two odd variables, adjoined one after the other, anticommute, and their product is not zero:
`A[θ₁][θ₂]` is `A ⊗ Λ[θ₁, θ₂]`. -/
theorem theta_mul_theta_two [Nontrivial A] :
    incl (theta A) * theta A.adjoinOdd = -(theta A.adjoinOdd * incl (theta A)) ∧
      incl (theta A) * theta A.adjoinOdd ≠ 0 := by
  refine ⟨theta_anticomm parity_theta, fun h => one_ne_zero (α := A) ?_⟩
  have h₁ : 0 * 0 + A.adjoinOdd.parity (theta A) * 1 = 0 := congrArg ThetaPair.coeff h
  rw [mul_zero, zero_add, mul_one, parity_theta, neg_eq_zero] at h₁
  exact congrArg ThetaPair.coeff h₁

/-- An isometry sends `θ` to `ε θ + η`. -/
theorem substitute_theta (g : OddIsometry A) :
    g.substitute (theta A) = theta A * incl g.sign + incl g.translation := by
  refine ThetaPair.ext ?_ ?_
  · change 0 + g.translation * 1 = 0 * g.sign + g.translation
    simp
  · change g.sign * 1 = 1 * g.sign + A.parity 0 * 0 + 0
    simp

/-- An isometry fixes the constants. -/
theorem substitute_incl (g : OddIsometry A) (a : A) : g.substitute (incl a) = incl a := by
  refine ThetaPair.ext ?_ ?_
  · change a + g.translation * 0 = a
    simp
  · change g.sign * 0 = 0
    simp

/-- Two substitutions in succession are the substitution by the product, on `θ` and so on every
element `a + θ b`. -/
theorem substitute_product_theta (g h : OddIsometry A) :
    g.substitute (h.substitute (theta A)) = (h * g).substitute (theta A) := by
  refine ThetaPair.ext ?_ ?_
  · change 0 + h.translation * 1 + g.translation * (h.sign * 1) =
      0 + (h.translation + h.sign * g.translation) * 1
    rw [mul_one, mul_one, zero_add, zero_add, mul_one,
      A.even_comm _ g.translation h.parity_sign]
  · change g.sign * (h.sign * 1) = h.sign * g.sign * 1
    rw [mul_one, mul_one, A.even_comm _ g.sign h.parity_sign]

/-- The semidirect rule: reflections multiply, and the translation of the right factor is
reflected by the left one. -/
theorem product_rule (g h : OddIsometry A) :
    (g * h).sign = g.sign * h.sign ∧
      (g * h).translation = g.translation + g.sign * h.translation :=
  ⟨rfl, rfl⟩

/-- The identity is `θ ↦ θ`, and the inverse of `θ ↦ s θ + t` is `θ ↦ s θ - s t`. -/
theorem identity_inverse (g : OddIsometry A) :
    (1 : OddIsometry A).substitute (theta A) = theta A ∧
      g⁻¹.sign = g.sign ∧ g⁻¹.translation = -(g.sign * g.translation) ∧
      g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  have h := mul_inv_cancel g
  have hs : g⁻¹.sign = g.sign := by
    have h1 : g.sign * g⁻¹.sign = 1 := congrArg OddIsometry.sign h
    calc g⁻¹.sign = g.sign * g.sign * g⁻¹.sign := by rw [g.sign_mul_sign, one_mul]
      _ = g.sign := by rw [mul_assoc, h1, mul_one]
  refine ⟨OddIsometry.substitute_one _, hs, ?_, h, inv_mul_cancel g⟩
  have h2 : g.translation + g.sign * g⁻¹.translation = 0 := congrArg OddIsometry.translation h
  calc g⁻¹.translation = g.sign * (g.sign * g⁻¹.translation) := by
        rw [← mul_assoc, g.sign_mul_sign, one_mul]
    _ = -(g.sign * g.translation) := by rw [eq_neg_of_add_eq_zero_right h2, mul_neg]

/-- The reflection part is an even square root of one, for every algebra. -/
theorem sign_sq : ∀ (B : SuperCommAlgebra.{0}) (g : OddIsometry B),
    g.sign * g.sign = 1 ∧ B.parity g.sign = g.sign :=
  fun _ g => ⟨g.sign_mul_sign, g.parity_sign⟩

/-- The translation part is odd, for every algebra. -/
theorem translation_odd : ∀ (B : SuperCommAlgebra.{0}) (g : OddIsometry B),
    B.parity g.translation = -g.translation :=
  fun _ g => g.parity_translation

/-- Every substitution `θ ↦ s θ + t`, with `s` an even square root of one and `t` odd, is an isometry,
and exactly one. -/
theorem existsUnique_parts : ∀ (B : SuperCommAlgebra.{0}) (s t : B), B.parity s = s → s * s = 1 →
    B.parity t = -t → ∃! g : OddIsometry B, g.sign = s ∧ g.translation = t :=
  fun _ s t hs hss ht =>
    ⟨.ofParts s t hs hss ht, ⟨rfl, rfl⟩, fun _ h => OddIsometry.ext h.1 h.2⟩

/-- The reflection `θ ↦ -θ`. -/
def reflection (A : SuperCommAlgebra.{u}) : OddIsometry A :=
  OddIsometry.ofParts (-1) 0 (by simp) (by simp) (by simp)

/-- A reflection conjugates a translation to the opposite one. -/
theorem reflection_conj (g : OddIsometry A) (hg : g.sign = 1) :
    (reflection A * g * reflection A).sign = 1 ∧
      (reflection A * g * reflection A).translation = -g.translation := by
  constructor
  · change (-1 : A) * g.sign * -1 = 1
    simp [hg]
  · change 0 + (-1 : A) * g.translation + (-1 : A) * g.sign * 0 = -g.translation
    simp

/-- The reflection negates `θ`, and composed with itself it is the identity. -/
theorem reflection_spec : (reflection A).substitute (theta A) = -theta A ∧
    reflection A * reflection A = 1 := by
  refine ⟨ThetaPair.ext ?_ ?_, OddIsometry.ext ?_ ?_⟩
  · change 0 + 0 * 1 = -(0 : A)
    simp
  · change -1 * 1 = -(1 : A)
    simp
  · change (-1 : A) * -1 = 1
    simp
  · change 0 + (-1 : A) * 0 = 0
    simp

/-- An isometry transported along a homomorphism has the transported parts. -/
theorem map_parts {B : SuperCommAlgebra.{u}} (f : Hom A B) (g : OddIsometry A) :
    (g.map f).sign = f g.sign ∧ (g.map f).translation = f g.translation :=
  ⟨rfl, rfl⟩

/-- Over a commutative field of constants `Iso(ℝ^{0|1})` is `{±1}`. -/
theorem eq_refl_or_reflection (B : SuperCommAlgebra.{u}) (e : B ≃ₐ[ℝ] ℝ)
    (g : OddIsometry B) : g = 1 ∨ g = reflection B := by
  have heven : ∀ b : B, B.parity b = b := fun b => by
    have h : b = algebraMap ℝ B (e b) := by
      apply e.injective
      simp
    rw [h, AlgEquiv.commutes]
  have ht : g.translation = 0 := by
    have h := (heven g.translation).symm.trans g.parity_translation
    have h2 : (2 : ℝ) • g.translation = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hs : e g.sign * e g.sign = 1 := by rw [← map_mul, g.sign_mul_sign, map_one]
  rcases mul_self_eq_one_iff.mp hs with h | h
  · exact Or.inl (OddIsometry.ext (e.injective (by rw [h]; exact (map_one e).symm)) ht)
  · exact Or.inr (OddIsometry.ext (e.injective (by rw [h]; simp [reflection])) ht)

end SuperCommAlgebra.OddSanity

namespace Supermanifold.OddPathSanity

open SuperCommAlgebra

/-- Over the superpoint there are translations `θ ↦ θ + η` other than the identity. -/
theorem exists_translation :
    ∃ g : OddIsometry (oddPoint.functions ⊤), g.sign = 1 ∧ g.translation ≠ 0 := by
  refine ⟨OddIsometry.ofParts 1 (oddCoord ⊤) (by simp) (one_mul 1) (parity_oddCoord ⊤), rfl,
    fun h => ?_⟩
  have hz := congrFun (congrArg Subtype.val h) ⟨0, ⟨⟨0, trivial⟩, trivial, rfl⟩⟩
  have hb : ExteriorAlgebra.ι ℝ (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) ≠ 0 := by
    rw [ne_eq, ExteriorAlgebra.ι_eq_zero_iff]
    simp
  exact hb hz

/-- Over the superpoint the group is not commutative: it is no direct product. -/
theorem not_commutative :
    ∃ g h : OddIsometry (oddPoint.functions ⊤), g * h ≠ h * g := by
  obtain ⟨g, hs, ht⟩ := exists_translation
  refine ⟨OddSanity.reflection _, g, fun h => ht ?_⟩
  have e : 0 + (-1 : oddPoint.functions ⊤) * g.translation =
      g.translation + g.sign * 0 := congrArg OddIsometry.translation h
  have h2 : (2 : ℝ) • g.translation = 0 := by
    rw [two_smul]
    rw [zero_add, neg_one_mul, mul_zero, add_zero] at e
    exact neg_eq_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]
  {S : Supermanifold.{u}}

/-- There is a family over the superpoint of maps from the odd line to the real line. -/
theorem nonempty_oddPath : Nonempty (OddPath 𝓘(ℝ) ℝ (superDomain 0 1 ⊤)) :=
  ⟨OddPath.const 𝓘(ℝ) _ 0⟩

/-- The pullback of functions is unital. -/
theorem onGlobal_one (P : OddPath I X S) : P.onGlobal 1 = 1 := by
  refine Eq.trans ?_
    (map_one (S.restrict (map_top (Opens.comap P.toContinuousMap)).ge).adjoinOdd.toAlgHom)
  exact congrArg (S.restrict _).adjoinOdd.toAlgHom (map_one (P.pullback ⊤))

/-- The pullback of functions is multiplicative. -/
theorem onGlobal_mul (P : OddPath I X S) (f g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    P.onGlobal (f * g) = P.onGlobal f * P.onGlobal g := by
  refine Eq.trans ?_
    (map_mul (S.restrict (map_top (Opens.comap P.toContinuousMap)).ge).adjoinOdd.toAlgHom _ _)
  refine congrArg (S.restrict _).adjoinOdd.toAlgHom ?_
  exact map_mul (P.pullback ⊤)
    ⟨fun x => f x.1, f.contMDiff.comp contMDiff_subtype_val⟩
    ⟨fun x => g x.1, g.contMDiff.comp contMDiff_subtype_val⟩

/-- `f` pulls back to an even `f₀` and an odd `f₁` in `f₀ + θ f₁`. -/
theorem onGlobal_parity (P : OddPath I X S) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (S.functions ⊤).parity (P.onGlobal f).const = (P.onGlobal f).const ∧
      (S.functions ⊤).parity (P.onGlobal f).coeff = -(P.onGlobal f).coeff := by
  have h : (S.functions ⊤).adjoinOdd.parity (P.onGlobal f) = P.onGlobal f :=
    ((S.restrict (map_top (Opens.comap P.toContinuousMap)).ge).adjoinOdd.map_parity _).symm.trans
      (congrArg _ (P.parity_pullback ⊤ _))
  exact ⟨congrArg ThetaPair.const h, neg_eq_iff_eq_neg.mp (congrArg ThetaPair.coeff h)⟩

/-- Over the superpoint `f` pulls back to an odd coefficient of `θ`. -/
theorem coeff_odd_oddPoint :
    ∀ (P : OddPath 𝓘(ℝ) ℝ oddPoint) (f : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯),
      (oddPoint.functions ⊤).parity (P.onGlobal f).coeff = -(P.onGlobal f).coeff :=
  fun P f => (onGlobal_parity P f).2

/-- The coefficient of `θ` obeys the Leibniz rule. -/
theorem onGlobal_leibniz (P : OddPath I X S) (f g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (P.onGlobal (f * g)).coeff = (P.onGlobal f).coeff * (P.onGlobal g).const +
      (P.onGlobal f).const * (P.onGlobal g).coeff := by
  rw [onGlobal_mul]
  refine (ThetaPair.mul_coeff _ _).trans ?_
  rw [(onGlobal_parity P f).1]

/-- The map of reduced spaces is the reduced part of the pullback: at every point the body of the
constant part of `P^* f` is `f` at the image of the point. -/
theorem body_onGlobal (P : OddPath I X S) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) {x₀ p : S.space}
    (hp : p ∈ S.chartDomain x₀) :
    ExteriorAlgebra.algebraMapInv (S.chartEval x₀ hp (Opens.mem_top p) (P.onGlobal f).const) =
      f (P.toContinuousMap p) :=
  P.algebraMapInv_pointHom hp f

/-- The constant map pulls a function back to its value. -/
theorem onGlobal_const (x₀ : X) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (OddPath.const I S x₀).onGlobal f = algebraMap ℝ _ (f x₀) := by
  refine Eq.trans ?_ (AlgHom.commutes (S.restrict (map_top
    (Opens.comap (OddPath.const I S x₀).toContinuousMap)).ge).adjoinOdd.toAlgHom (f x₀))
  refine congrArg (S.restrict _).adjoinOdd.toAlgHom ?_
  exact congrArg (algebraMap ℝ _) (dif_pos (trivial : x₀ ∈ (⊤ : Opens X)))

/-- Along the tangent family at `x` the coordinate pulls back to `x + θ η`. -/
theorem onGlobal_tangent_id (x : ℝ) :
    ((OddPath.tangent x).onGlobal ⟨fun t : ℝ => t, contMDiff_id⟩).const =
        algebraMap ℝ _ x ∧
      ((OddPath.tangent x).onGlobal ⟨fun t : ℝ => t, contMDiff_id⟩).coeff = oddCoord ⊤ := by
  refine ⟨?_, ?_⟩
  · exact (congrArg (oddPoint.restrict _).toAlgHom (congrArg (algebraMap ℝ (oddPoint.functions _))
      (dif_pos (trivial : x ∈ (⊤ : Opens ℝ))))).trans ((oddPoint.restrict _).toAlgHom.commutes x)
  · have e : extendZero (V := (⊤ : Opens ℝ)) (fun t => t.1) = id := funext fun t => by
      simp [extendZero, valueAt]
    change (oddPoint.restrict _).toAlgHom (deriv (extendZero (fun t => t.1)) x • oddCoord _) = _
    rw [e, deriv_id, one_smul]
    rfl

/-- A change of coordinate `θ ↦ ε θ + η` changes `f₀ + θ f₁` to `(f₀ + η f₁) + θ ε f₁`. -/
theorem onGlobal_reparam (P : OddPath I X S) (g : OddIsometry (S.functions ⊤))
    (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    ((P.reparam g).onGlobal f).const =
        (P.onGlobal f).const + g.translation * (P.onGlobal f).coeff ∧
      ((P.reparam g).onGlobal f).coeff = g.sign * (P.onGlobal f).coeff := by
  have hr : ∀ a : S.functions ⊤, S.restrict (map_top (Opens.comap P.toContinuousMap)).ge
      (S.restrict le_top a) = a := fun a => by rw [S.restrict_restrict, S.restrict_refl]
  refine ⟨?_, ?_⟩
  · exact (map_add (S.restrict _).toAlgHom _ _).trans
      (congrArg₂ (· + ·) rfl ((map_mul (S.restrict _).toAlgHom _ _).trans
        (congrArg₂ (· * ·) (hr _) rfl)))
  · exact (map_mul (S.restrict _).toAlgHom _ _).trans (congrArg₂ (· * ·) (hr _) rfl)

/-- Composing with a map of manifolds pulls functions back first along it. -/
theorem onGlobal_push (P : OddPath J Y S) (g : C^∞⟮J, Y; I, X⟯) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (P.push g).onGlobal f = P.onGlobal (f.comp g) :=
  rfl

/-- Base change pulls both coefficients back. -/
theorem onGlobal_comp {T : Supermanifold.{u}} (P : OddPath I X S) (φ : Supermanifold.Hom T S)
    (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    ((P.comp φ).onGlobal f).const = φ.onGlobal (P.onGlobal f).const ∧
      ((P.comp φ).onGlobal f).coeff = φ.onGlobal (P.onGlobal f).coeff := by
  have hn : ∀ a, φ.onGlobal (S.restrict (map_top (Opens.comap P.toContinuousMap)).ge a) =
      T.restrict (map_top (Opens.comap (P.comp φ).toContinuousMap)).ge
        (φ.pullback (Opens.comap P.toContinuousMap ⊤) a) := fun a => by
    change T.restrict _ (φ.pullback ⊤ (S.restrict _ a)) = _
    rw [φ.pullback_restrict, T.restrict_restrict]
    rfl
  exact ⟨(hn _).symm, (hn _).symm⟩

end Supermanifold.OddPathSanity

namespace Supplements.OddLineTests

open SuperCommAlgebra SuperCommAlgebra.OddSanity Supermanifold Supermanifold.OddPathSanity

/-- **The odd variable is free**: `A[θ]` has a homomorphism from `A` and an odd element such that a
homomorphism from `A[θ]` to `B` is one from `A` together with an odd element of `B`. -/
theorem exists_free : ∀ A : SuperCommAlgebra.{0}, ∃ (i : A.Hom A.adjoinOdd) (t : A.adjoinOdd),
    A.adjoinOdd.parity t = -t ∧ ∀ (B : SuperCommAlgebra.{0}) (f : A.Hom B) (b : B),
      B.parity b = -b → ∃! g : A.adjoinOdd.Hom B, (∀ a, g (i a) = f a) ∧ g t = b := fun A =>
  ⟨⟨⟨⟨⟨⟨incl, rfl⟩, incl_mul⟩, rfl, fun _ _ => ThetaPair.ext rfl (add_zero 0).symm⟩, fun _ => rfl⟩,
    fun _ => ThetaPair.ext rfl (neg_eq_zero.2 (map_zero A.parity)).symm⟩, OddSanity.theta A,
      parity_theta, fun _ => existsUnique_hom⟩

open scoped TensorProduct in
/-- **`A[θ]` is the graded tensor product of `A` with the exterior algebra on one generator**, which
the isomorphism sends to `θ`.  The degrees in `ℤ/2` are added. -/
theorem exists_algEquiv_gradedTensorProduct (A : SuperCommAlgebra.{u}) :
    ∃ e : OddVariable.part A ᵍ⊗[ℝ] OddVariable.linePart ≃ₐ[ℝ] A.OddExtension,
      (∀ a, e (a ᵍ⊗ₜ[ℝ] 1) = ThetaPair.mk a 0) ∧
      e (1 ᵍ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ 1) = ThetaPair.mk 0 1 ∧
      ∀ (i j : ZMod 2) (a : A) (b : OddVariable.Line), a ∈ OddVariable.part A i →
        b ∈ OddVariable.linePart j →
          A.OddExtension.parity (e (a ᵍ⊗ₜ[ℝ] b)) = (-1 : ℤˣ) ^ (i + j) • e (a ᵍ⊗ₜ[ℝ] b) :=
  OddVariable.exists_algEquiv_gradedTensorProduct A

open scoped TensorProduct in
/-- **Adjoining `q` odd variables one by one gives `A ⊗ Λ[θ₁, …, θ_q]`**, the graded tensor product
of `A` with the exterior algebra of `ℝ^q`. -/
theorem exists_algEquiv_gradedTensorProduct_power (A : SuperCommAlgebra.{u}) (q : ℕ) :
    ∃ e : OddVariable.part A ᵍ⊗[ℝ] OddVariable.formPart q ≃ₐ[ℝ] OddVariable.power A q,
      (∀ a, e (a ᵍ⊗ₜ[ℝ] 1) = OddVariable.constants A q a) ∧
      (∀ i, e (1 ᵍ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ (Pi.single i 1)) = OddVariable.generator A q i) ∧
      ∀ (i j : ZMod 2) (a : A) (b : ExteriorAlgebra ℝ (Fin q → ℝ)), a ∈ OddVariable.part A i →
        b ∈ OddVariable.formPart q j → (OddVariable.power A q).parity (e (a ᵍ⊗ₜ[ℝ] b)) =
          (-1 : ℤˣ) ^ (i + j) • e (a ᵍ⊗ₜ[ℝ] b) :=
  OddVariable.exists_algEquiv_gradedTensorProduct_power A q

/-- **The maps from the odd line to the line form `ℝ^{1|1}`**: over `S` they are the pairs of an
even and an odd function, which give the pullback of the coordinate. -/
theorem existsUnique_onGlobal {S : Supermanifold.{0}} (a b : S.functions ⊤)
    (ha : (S.functions ⊤).parity a = a) (hb : (S.functions ⊤).parity b = -b) :
    ∃! P : OddPath 𝓘(ℝ) ℝ S, P.onGlobal ⟨id, contMDiff_id⟩ = ThetaPair.mk a b :=
  (SheafMapTests.bijective_ofOddPath.existsUnique_iff (p := fun u : SheafMap 𝓘(ℝ) ℝ (oddLine S) =>
    u.toGlobal.pullback lineCoord = ThetaPair.mk a b)).1 <|
  SheafMapTests.existsUnique_pullback_coord (S := oddLine S) _ <|
    ThetaPair.ext ha (neg_eq_iff_eq_neg.2 hb)

/-- **The maps from the odd line to the line have the line as their reduced manifold**: over the
ordinary point such a map is a point of the line. -/
theorem bijective_point : Function.Bijective fun P : OddPath 𝓘(ℝ) ℝ (superDomain 0 0 ⊤) =>
    P.toContinuousMap ⟨0, trivial⟩ := by
  refine ⟨fun P Q hPQ => ?_, fun x => ⟨OddPath.const 𝓘(ℝ) _ x, rfl⟩⟩
  have h (P : OddPath 𝓘(ℝ) ℝ pointSupermanifold) : P.onGlobal ⟨id, contMDiff_id⟩ =
      ThetaPair.mk (algebraMap ℝ _ (P.toContinuousMap basePoint)) 0 := by
    have hb := body_onGlobal P ⟨id, contMDiff_id⟩ (pointSupermanifold.mem_chartDomain basePoint)
    have hc := (onGlobal_parity P ⟨id, contMDiff_id⟩).2
    have : IsAddTorsionFree (pointSupermanifold.functions ⊤) := .of_isTorsionFree ℝ _
    generalize P.onGlobal ⟨id, contMDiff_id⟩ = z at hb hc ⊢
    rw [eq_algebraMap_pointValue z.const, AlgHom.commutes, AlgHom.commutes] at hb
    rw [eq_algebraMap_pointValue z.coeff, AlgEquiv.commutes, self_eq_neg] at hc
    exact ThetaPair.ext ((eq_algebraMap_pointValue _).trans (congrArg _ hb))
      ((eq_algebraMap_pointValue _).trans hc)
  refine (existsUnique_onGlobal (S := pointSupermanifold) _ 0 (AlgEquiv.commutes _ _)
    (by simp)).unique (h P) ((h Q).trans ?_)
  exact congrArg (fun x => ThetaPair.mk (algebraMap ℝ _ x) 0) hPQ.symm

/-- Over the superpoint there are tangent vectors: two maps from the odd line that agree on the
points. -/
theorem exists_ne : ∃ P Q : OddPath 𝓘(ℝ) ℝ (superDomain 0 1 ⊤),
    P.toContinuousMap = Q.toContinuousMap ∧ P ≠ Q := by
  refine ⟨OddPath.tangent 0, OddPath.const 𝓘(ℝ) _ 0, rfl, fun h => ?_⟩
  have e : oddCoord ⊤ = 0 := (onGlobal_tangent_id 0).2.symm.trans
    (h ▸ congrArg ThetaPair.coeff (onGlobal_const 0 _))
  have hz := congrFun (congrArg Subtype.val e) ⟨0, ⟨⟨0, trivial⟩, trivial, rfl⟩⟩
  exact one_ne_zero (congrFun ((ExteriorAlgebra.ι_eq_zero_iff _).mp hz) 0)

end Supplements.OddLineTests

end Tests

end
