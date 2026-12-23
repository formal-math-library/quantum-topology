import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Canon.Lemmas.Hadic.FunctionMonoid
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for Sweedler powers and exponents

* The `n`-th power multiplies out the iterated coproduct, in this order of the factors; the
  powers with `n = 0, 1, 2` are `h ↦ ε h • 1`, the identity and the product after the coproduct.
* In a monoid algebra the Sweedler powers of the basis are the powers in the monoid, and the
  exponent is the exponent of the monoid; a primitive element is multiplied by `n`.
* In the functions on a finite monoid the `n`-th power is composition with `x ↦ x ^ n`, and the
  exponent is again that of the monoid.
* The exponent of a representation is the order of the representation in the convolution monoid;
  that of the regular representation is the exponent of the bialgebra, which every other divides.
  For a group algebra it is the exponent of the image of the group in `GL(V)`, and for a
  character its order.
* In Sweedler's Hopf algebra, which is not cocommutative, the second power depends on the order
  of the factors, and in characteristic zero no positive power is trivial: the exponent is `0`.
-/

namespace Hopf.SweedlerPowerSanity

open Coalgebra TensorProduct WithConv

section General

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The power `0` is the unit of convolution. -/
theorem sweedlerPower_zero (h : A) :
    sweedlerPower R A 0 h = counit (R := R) h • (1 : A) := by
  simp [sweedlerPower, Algebra.algebraMap_eq_smul_one]

/-- The first power is the identity. -/
theorem sweedlerPower_one (h : A) : sweedlerPower R A 1 h = h := by
  simp [sweedlerPower]

/-- The second power is the product after the coproduct: `h ↦ ∑ h₁ h₂`. -/
theorem sweedlerPower_two (h : A) :
    sweedlerPower R A 2 h = LinearMap.mul' R A (comul h) := by
  simp [sweedlerPower, pow_two]

/-- The defining recursion `h^[n + 1] = ∑ (h₁)^[n] h₂`. -/
theorem sweedlerPower_succ (n : ℕ) (h : A) :
    sweedlerPower R A (n + 1) h =
      ∑ i ∈ (ℛ R h).index, sweedlerPower R A n ((ℛ R h).left i) * (ℛ R h).right i := by
  simp only [sweedlerPower, pow_succ]
  exact (ℛ R h).convMul_apply _ _

/-- The recursion from the other side, `h^[n + 1] = ∑ h₁ (h₂)^[n]`. -/
theorem sweedlerPower_succ' (n : ℕ) (h : A) :
    sweedlerPower R A (n + 1) h =
      ∑ i ∈ (ℛ R h).index, (ℛ R h).left i * sweedlerPower R A n ((ℛ R h).right i) := by
  simp only [sweedlerPower, pow_succ']
  exact (ℛ R h).convMul_apply _ _

/-- The recursion, written without a choice of representatives. -/
theorem sweedlerPower_succ_apply (n : ℕ) (h : A) :
    sweedlerPower R A (n + 1) h =
      LinearMap.mul' R A (TensorProduct.map (sweedlerPower R A n) LinearMap.id (comul h)) := by
  simp only [sweedlerPower, pow_succ]
  exact LinearMap.convMul_apply _ _ _

/-- The Sweedler powers of a group-like element are its powers. -/
theorem sweedlerPower_groupLike {g : A} (hg : IsGroupLikeElem R g) (n : ℕ) :
    sweedlerPower R A n g = g ^ n := by
  induction n with
  | zero => rw [sweedlerPower_zero, hg.counit_eq_one, one_smul, pow_zero]
  | succ n ih =>
    rw [sweedlerPower_succ_apply, hg.comul_eq_tmul_self]
    simp [ih, pow_succ]

/-- A primitive element is multiplied by `n`. -/
theorem sweedlerPower_primitive {x : A} (hc : comul (R := R) x = x ⊗ₜ 1 + 1 ⊗ₜ x)
    (he : counit (R := R) x = 0) (n : ℕ) : sweedlerPower R A n x = n • x := by
  induction n with
  | zero => simp [sweedlerPower_zero, he]
  | succ n ih =>
    have h1 : sweedlerPower R A n 1 = 1 := by
      simpa using sweedlerPower_groupLike (R := R) (g := (1 : A)) .one n
    rw [sweedlerPower_succ_apply, hc]
    simp [ih, h1, add_mul]

/-- The exponent is bounded by every positive `n` with trivial power map. -/
theorem exponent_le {n : ℕ} (hn : 0 < n)
    (h : ∀ x : A, sweedlerPower R A n x = counit (R := R) x • (1 : A)) :
    exponent R A ≤ n :=
  Nat.sInf_le ⟨hn, h⟩

/-- If some positive power map is trivial, then the exponent is positive and its power map is
trivial. -/
theorem exponent_spec {n : ℕ} (hn : 0 < n)
    (h : ∀ x : A, sweedlerPower R A n x = counit (R := R) x • (1 : A)) :
    0 < exponent R A ∧
      ∀ x : A, sweedlerPower R A (exponent R A) x = counit (R := R) x • (1 : A) :=
  Nat.sInf_mem (s := {n : ℕ | 0 < n ∧
    ∀ h : A, sweedlerPower R A n h = counit (R := R) h • (1 : A)}) ⟨n, hn, h⟩

/-- The exponent `0` says that no positive power map is trivial. -/
theorem exponent_eq_zero_iff :
    exponent R A = 0 ↔
      ∀ n, 0 < n → ¬ ∀ x : A, sweedlerPower R A n x = counit (R := R) x • (1 : A) := by
  constructor
  · intro h0 n hn h
    exact (exponent_spec hn h).1.ne' h0
  · intro h
    exact Nat.sInf_eq_zero.mpr (.inr (Set.eq_empty_of_forall_notMem fun n hn => h n hn.1 hn.2))

/-- The exponent is the order of the identity map in the convolution monoid, the order of the
canonical element `t` of `A ⊗ A*` in the finite-dimensional case. -/
theorem exponent_eq_orderOf :
    exponent R A = orderOf (toConv (LinearMap.id (R := R) (M := A))) := by
  have hiff : ∀ n, (∀ h : A, sweedlerPower R A n h = counit (R := R) h • (1 : A)) ↔
      toConv (LinearMap.id (R := R) (M := A)) ^ n = 1 := fun n => by
    constructor
    · intro h
      refine WithConv.ext (LinearMap.ext fun a => ?_)
      exact (h a).trans (Algebra.algebraMap_eq_smul_one _).symm
    · intro h a
      rw [sweedlerPower, h]
      exact Algebra.algebraMap_eq_smul_one _
  rcases Nat.eq_zero_or_pos (orderOf (toConv (LinearMap.id (R := R) (M := A)))) with h0 | hpos
  · rw [h0, exponent_eq_zero_iff]
    intro n hn h
    exact (orderOf_eq_zero_iff'.mp h0) n hn ((hiff n).mp h)
  · have hs := (hiff _).mpr (pow_orderOf_eq_one _)
    refine le_antisymm (exponent_le hpos hs) ?_
    obtain ⟨h1, h2⟩ := exponent_spec hpos hs
    exact Nat.le_of_dvd h1 (orderOf_dvd_of_pow_eq_one ((hiff _).mp h2))

/-- A positive power map is trivial exactly when the exponent divides it. -/
theorem exponent_dvd_iff (n : ℕ) :
    exponent R A ∣ n ↔ ∀ h : A, sweedlerPower R A n h = counit (R := R) h • (1 : A) := by
  rw [exponent_eq_orderOf, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h a
    rw [sweedlerPower, h]
    exact Algebra.algebraMap_eq_smul_one _
  · intro h
    exact WithConv.ext (LinearMap.ext fun a =>
      (h a).trans (Algebra.algebraMap_eq_smul_one _).symm)

end General

/-- Value: the ground field, the group algebra of the trivial group, has exponent `1`. -/
theorem exponent_field : exponent ℚ ℚ = 1 := by
  have h : ∀ x : ℚ, sweedlerPower ℚ ℚ 1 x = counit (R := ℚ) x • (1 : ℚ) := fun x => by
    rw [sweedlerPower_one]
    simp
  exact le_antisymm (exponent_le one_pos h) (exponent_spec one_pos h).1

section MonoidAlgebra

open MonoidAlgebra

variable {R G : Type*} [CommSemiring R] [Monoid G]

/-- In a monoid algebra the `n`-th power sends `g` to `g ^ n`. -/
theorem sweedlerPower_single (n : ℕ) (g : G) (c : R) :
    sweedlerPower R (MonoidAlgebra R G) n (single g c) = single (g ^ n) c := by
  induction n generalizing g c with
  | zero => simp [sweedlerPower_zero, MonoidAlgebra.one_def]
  | succ n ih =>
    rw [sweedlerPower_succ_apply]
    simp [ih, pow_succ, MonoidAlgebra.single_mul_single]

/-- A power map of a monoid algebra over a nontrivial semiring is trivial exactly when the
monoid has that exponent. -/
theorem monoidAlgebra_trivialPower_iff [Nontrivial R] (n : ℕ) :
    (∀ h : MonoidAlgebra R G, sweedlerPower R (MonoidAlgebra R G) n h =
        counit (R := R) h • (1 : MonoidAlgebra R G)) ↔ ∀ g : G, g ^ n = 1 := by
  refine ⟨fun h g => ?_, fun h x => ?_⟩
  · have := h (single g 1)
    rw [sweedlerPower_single] at this
    simp [MonoidAlgebra.one_def] at this
    exact (MonoidAlgebra.single_left_inj one_ne_zero).mp this
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb, add_smul]
    | single g c => simp [sweedlerPower_single, h g, MonoidAlgebra.one_def]

/-- The exponent of a group or monoid algebra is the exponent of the group or monoid. -/
theorem exponent_monoidAlgebra [Nontrivial R] :
    exponent R (MonoidAlgebra R G) = Monoid.exponent G := by
  rcases Nat.eq_zero_or_pos (Monoid.exponent G) with h0 | hpos
  · rw [h0, exponent_eq_zero_iff]
    intro n hn h
    exact (Monoid.exponent_eq_zero_iff.mp h0) ⟨n, hn, (monoidAlgebra_trivialPower_iff n).mp h⟩
  · have hs := (monoidAlgebra_trivialPower_iff (R := R) (Monoid.exponent G)).mpr
      Monoid.pow_exponent_eq_one
    refine le_antisymm (exponent_le hpos hs) ?_
    obtain ⟨h1, h2⟩ := exponent_spec hpos hs
    exact Monoid.exponent_min' _ h1 ((monoidAlgebra_trivialPower_iff _).mp h2)

/-- Value: the group algebra of the cyclic group of order four has exponent `4`. -/
theorem exponent_cyclic_four :
    exponent ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 4))) = 4 := by
  rw [exponent_monoidAlgebra, IsCyclic.exponent_eq_card, Nat.card_congr Multiplicative.toAdd]
  simp

/-- Value: the group algebra of the integers has exponent `0`, that is, infinity. -/
theorem exponent_laurent : exponent ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) = 0 := by
  rw [exponent_monoidAlgebra]
  exact IsCyclic.exponent_eq_zero_of_infinite

end MonoidAlgebra

section Functions

open Hadic

attribute [local instance] Hadic.FunctionMonoid.bialgebra

variable {R G : Type*} [CommRing R] [Monoid G] [Fintype G] [DecidableEq G]

/-- On the functions on a finite monoid the `n`-th power is composition with `x ↦ x ^ n`. -/
theorem sweedlerPower_function (n : ℕ) (f : G → R) (x : G) :
    sweedlerPower R (G → R) n f x = f (x ^ n) := by
  induction n generalizing f x with
  | zero =>
    rw [sweedlerPower_zero, pow_zero]
    change f 1 * (1 : R) = f 1
    rw [mul_one]
  | succ n ih =>
    rw [sweedlerPower_succ_apply, pow_succ]
    rw [← Hadic.FunctionMonoid.lift_eval_comul f (x ^ n) x]
    change LinearMap.mul' R (G → R) (TensorProduct.map (sweedlerPower R (G → R) n) LinearMap.id
      (Hadic.FunctionMonoid.comul R G f)) x = _
    generalize Hadic.FunctionMonoid.comul R G f = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [ih]
    | add s t hs ht => simp [hs, ht]

/-- A power map of the functions on a finite monoid is the trivial one exactly when the monoid
has that exponent. -/
theorem function_trivialPower_iff [Nontrivial R] (n : ℕ) :
    (∀ f : G → R, sweedlerPower R (G → R) n f = sweedlerPower R (G → R) 0 f) ↔
      ∀ x : G, x ^ n = 1 := by
  constructor
  · intro h x
    by_contra hx
    have := congrFun (h (Pi.single 1 1)) x
    rw [sweedlerPower_function, sweedlerPower_function, Pi.single_eq_of_ne hx, pow_zero,
      Pi.single_eq_same] at this
    exact one_ne_zero this.symm
  · intro h f
    funext x
    rw [sweedlerPower_function, sweedlerPower_function, h x, pow_zero]

/-- The exponent of the functions on a finite monoid is the exponent of the monoid. -/
theorem exponent_function [Nontrivial R] : exponent R (G → R) = Monoid.exponent G := by
  have hiff : ∀ n, (∀ x : G, x ^ n = 1) → ∀ f : G → R,
      sweedlerPower R (G → R) n f = sweedlerPower R (G → R) 0 f := fun n =>
    (function_trivialPower_iff n).mpr
  rcases Nat.eq_zero_or_pos (Monoid.exponent G) with h0 | hpos
  · rw [h0, exponent_eq_zero_iff]
    intro n hn h
    exact (Monoid.exponent_eq_zero_iff.mp h0) ⟨n, hn, (function_trivialPower_iff n).mp
      fun f => (h f).trans (sweedlerPower_zero f).symm⟩
  · have hs := fun f : G → R =>
      (hiff _ Monoid.pow_exponent_eq_one f).trans (sweedlerPower_zero f)
    refine le_antisymm (exponent_le hpos hs) ?_
    obtain ⟨h1, h2⟩ := exponent_spec hpos hs
    exact Monoid.exponent_min' _ h1
      ((function_trivialPower_iff _).mp fun f => (h2 f).trans (sweedlerPower_zero f).symm)

end Functions

section Module

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] (ρ : A →ₐ[R] Module.End R V)

/-- The convolution powers of a representation are its composites with the Sweedler powers. -/
theorem toConv_pow_apply (n : ℕ) (h : A) :
    (toConv ρ.toLinearMap ^ n).ofConv h = ρ (sweedlerPower R A n h) := by
  induction n generalizing h with
  | zero => simp [sweedlerPower_zero, Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    rw [sweedlerPower_succ, map_sum, pow_succ]
    exact ((ℛ R h).convMul_apply _ _).trans
      (Finset.sum_congr rfl fun i _ => by rw [map_mul, ih]; rfl)

/-- A convolution power of a representation is the unit exactly when the Sweedler powers of that
index act by the counit. -/
theorem toConv_pow_eq_one_iff (n : ℕ) :
    toConv ρ.toLinearMap ^ n = 1 ↔
      ∀ (h : A) (v : V), ρ (sweedlerPower R A n h) v = counit (R := R) h • v := by
  constructor
  · intro h a v
    rw [← toConv_pow_apply, h]
    exact LinearMap.congr_fun
      (Algebra.algebraMap_eq_smul_one (A := Module.End R V) (counit (R := R) a)) v
  · intro h
    refine WithConv.ext (LinearMap.ext fun a => LinearMap.ext fun v => ?_)
    rw [toConv_pow_apply, h]
    exact (LinearMap.congr_fun
      (Algebra.algebraMap_eq_smul_one (A := Module.End R V) (counit (R := R) a)) v).symm

/-- The exponent of a representation is bounded by every positive `n` whose powers act by the
counit. -/
theorem moduleExponent_le {n : ℕ} (hn : 0 < n)
    (h : ∀ (x : A) (v : V), ρ (sweedlerPower R A n x) v = counit (R := R) x • v) :
    moduleExponent ρ ≤ n :=
  Nat.sInf_le ⟨hn, h⟩

/-- If the powers of some positive index act by the counit, then the exponent is positive and its
powers do. -/
theorem moduleExponent_spec {n : ℕ} (hn : 0 < n)
    (h : ∀ (x : A) (v : V), ρ (sweedlerPower R A n x) v = counit (R := R) x • v) :
    0 < moduleExponent ρ ∧ ∀ (x : A) (v : V),
      ρ (sweedlerPower R A (moduleExponent ρ) x) v = counit (R := R) x • v :=
  Nat.sInf_mem (s := {n : ℕ | 0 < n ∧
    ∀ (h : A) (v : V), ρ (sweedlerPower R A n h) v = counit (R := R) h • v}) ⟨n, hn, h⟩

/-- The exponent of a representation is its order in the convolution monoid, which is the order
of `t = ∑ bᵢ ⊗ bᵢ*` on `V ⊗ A*` for a finite-dimensional `A`. -/
theorem moduleExponent_eq_orderOf :
    moduleExponent ρ = orderOf (toConv ρ.toLinearMap) := by
  rcases Nat.eq_zero_or_pos (orderOf (toConv ρ.toLinearMap)) with h0 | hpos
  · rw [h0]
    exact Nat.sInf_eq_zero.mpr (.inr (Set.eq_empty_of_forall_notMem fun n hn =>
      (orderOf_eq_zero_iff'.mp h0) n hn.1 ((toConv_pow_eq_one_iff ρ n).mpr hn.2)))
  · have hs := (toConv_pow_eq_one_iff ρ _).mp (pow_orderOf_eq_one _)
    refine le_antisymm (moduleExponent_le ρ hpos hs) ?_
    obtain ⟨h1, h2⟩ := moduleExponent_spec ρ hpos hs
    exact Nat.le_of_dvd h1 (orderOf_dvd_of_pow_eq_one ((toConv_pow_eq_one_iff ρ _).mpr h2))

/-- The powers of index `n` act by the counit exactly when the exponent divides `n`. -/
theorem moduleExponent_dvd_iff (n : ℕ) :
    moduleExponent ρ ∣ n ↔
      ∀ (h : A) (v : V), ρ (sweedlerPower R A n h) v = counit (R := R) h • v := by
  rw [moduleExponent_eq_orderOf, orderOf_dvd_iff_pow_eq_one, toConv_pow_eq_one_iff]

/-- The exponent of the regular representation is the exponent of the bialgebra. -/
theorem moduleExponent_regular : moduleExponent (Algebra.lmul R A) = exponent R A :=
  Nat.dvd_right_iff_eq.mp fun n => by
    rw [moduleExponent_dvd_iff, exponent_dvd_iff]
    exact ⟨fun h a => by simpa using h a 1, fun h a v => by simp [h a]⟩

/-- The exponent of every representation divides the exponent of the bialgebra. -/
theorem moduleExponent_dvd_exponent : moduleExponent ρ ∣ exponent R A :=
  (moduleExponent_dvd_iff ρ _).mpr fun h v => by
    rw [(exponent_dvd_iff _).mp dvd_rfl h, map_smul, map_one]
    rfl

/-- Isomorphic representations have the same exponent. -/
theorem moduleExponent_congr {W : Type*} [AddCommMonoid W] [Module R W]
    (σ : A →ₐ[R] Module.End R W) (e : V ≃ₗ[R] W) (he : ∀ a v, e (ρ a v) = σ a (e v)) :
    moduleExponent ρ = moduleExponent σ :=
  Nat.dvd_right_iff_eq.mp fun n => by
    rw [moduleExponent_dvd_iff, moduleExponent_dvd_iff]
    constructor
    · intro h a w
      rw [← e.apply_symm_apply w, ← he, h, map_smul]
    · intro h a v
      exact e.injective (by rw [he, h, map_smul])

/-- Value: the zero module has exponent `1`. -/
theorem moduleExponent_subsingleton [Subsingleton V] : moduleExponent ρ = 1 :=
  Nat.dvd_one.mp ((moduleExponent_dvd_iff ρ 1).mpr fun _ _ => Subsingleton.elim _ _)

/-- The exponent of a one-dimensional module is the order of its character under convolution. -/
theorem moduleExponent_lmul_comp (χ : A →ₐ[R] R) :
    moduleExponent ((Algebra.lmul R R).comp χ) = orderOf (toConv χ.toLinearMap) := by
  have hpow : ∀ n (h : A),
      (toConv χ.toLinearMap ^ n).ofConv h = χ (sweedlerPower R A n h) := by
    intro n
    induction n with
    | zero => simp [sweedlerPower_zero]
    | succ n ih =>
      intro h
      rw [sweedlerPower_succ, map_sum, pow_succ]
      exact ((ℛ R h).convMul_apply _ _).trans
        (Finset.sum_congr rfl fun i _ => by rw [map_mul, ih]; rfl)
  refine Nat.dvd_right_iff_eq.mp fun n => ?_
  rw [moduleExponent_dvd_iff, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    refine WithConv.ext (LinearMap.ext fun a => ?_)
    rw [hpow]
    simpa using h a 1
  · intro h a v
    have h1 := hpow n a
    rw [h] at h1
    simp only [AlgHom.comp_apply]
    rw [← h1]
    simp

/-- Value: the trivial module has exponent `1`. -/
theorem moduleExponent_trivial : moduleExponent ((Algebra.lmul R R).comp (Bialgebra.counitAlgHom R A)) = 1 :=
  Nat.dvd_one.mp ((moduleExponent_dvd_iff _ 1).mpr fun h v => by
    simp [sweedlerPower_one])

end Module

section GroupModule

open MonoidAlgebra

variable {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
  (ρ : MonoidAlgebra R G →ₐ[R] Module.End R V)

/-- On a representation of a group algebra the powers of index `n` act by the counit exactly
when every element of the group has an `n`-th power acting as the identity. -/
theorem groupModule_dvd_iff (n : ℕ) :
    moduleExponent ρ ∣ n ↔ ∀ g : G, ρ (single (g ^ n) 1) = 1 := by
  rw [moduleExponent_dvd_iff]
  refine ⟨fun h g => LinearMap.ext fun v => ?_, fun h x v => ?_⟩
  · simpa [sweedlerPower_single] using h (single g 1) v
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb, add_smul]
    | single g c =>
      rw [sweedlerPower_single, show single (g ^ n) c = c • single (g ^ n) (1 : R) by simp,
        map_smul, h g]
      simp

/-- The exponent of a representation of a group algebra is the exponent of the image of the
group among the invertible endomorphisms. -/
theorem moduleExponent_eq_exponent_range :
    moduleExponent ρ =
      Monoid.exponent ((ρ.toMonoidHom.comp (MonoidAlgebra.of R G)).toHomUnits.range) :=
  Nat.dvd_right_iff_eq.mp fun n => by
    rw [groupModule_dvd_iff, Monoid.exponent_dvd_iff_forall_pow_eq_one]
    constructor
    · rintro h ⟨u, g, rfl⟩
      refine Subtype.ext (Units.ext ?_)
      change (ρ (single g 1)) ^ n = 1
      rw [← map_pow, MonoidAlgebra.single_pow, one_pow]
      exact h g
    · intro h g
      have h1 : (ρ (single g 1)) ^ n = 1 :=
        congrArg (fun x : (ρ.toMonoidHom.comp (MonoidAlgebra.of R G)).toHomUnits.range =>
          (((x : (Module.End R V)ˣ) : Module.End R V))) (h ⟨_, g, rfl⟩)
      rwa [← map_pow, MonoidAlgebra.single_pow, one_pow] at h1

end GroupModule

section CyclicModule

open MonoidAlgebra

/-- Example: the group algebra of the cyclic group of order four has a character sending the
generator to `-1`. -/
theorem exists_sign_four :
    ∃ χ : MonoidAlgebra ℚ (Multiplicative (ZMod 4)) →ₐ[ℚ] ℚ,
      χ (single (Multiplicative.ofAdd 1) 1) = -1 := by
  refine ⟨MonoidAlgebra.lift ℚ ℚ (Multiplicative (ZMod 4))
    { toFun := fun g => (-1) ^ g.toAdd.val
      map_one' := by simp
      map_mul' := fun a b => by
        rw [toAdd_mul, ZMod.val_add, ← pow_add, neg_one_pow_congr]
        grind }, ?_⟩
  simp [show (1 : ZMod 4).val = 1 from rfl]

/-- Value and non-example: the module of such a character has exponent `2`, although the group
algebra has exponent `4`. -/
theorem moduleExponent_sign_four :
    ∀ χ : MonoidAlgebra ℚ (Multiplicative (ZMod 4)) →ₐ[ℚ] ℚ,
      χ (single (Multiplicative.ofAdd 1) 1) = -1 →
        moduleExponent ((Algebra.lmul ℚ ℚ).comp χ) = 2 := by
  intro χ hχ
  have hj : ∀ j : ℕ, χ (single (Multiplicative.ofAdd (1 : ZMod 4) ^ j) 1) = (-1) ^ j := fun j => by
    have h1 := map_pow χ (single (Multiplicative.ofAdd (1 : ZMod 4)) (1 : ℚ)) j
    rwa [MonoidAlgebra.single_pow, one_pow, hχ] at h1
  have hdvd : ∀ n, moduleExponent ((Algebra.lmul ℚ ℚ).comp χ) ∣ n ↔ (-1 : ℚ) ^ n = 1 := fun n => by
    rw [groupModule_dvd_iff]
    constructor
    · intro h
      have h1 := LinearMap.congr_fun (h (Multiplicative.ofAdd 1)) (1 : ℚ)
      rw [AlgHom.comp_apply, hj] at h1
      simpa using h1
    · intro h g
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, Multiplicative.ofAdd (1 : ZMod 4) ^ m = g :=
        ⟨g.toAdd.val, Multiplicative.toAdd.injective (by simp)⟩
      rw [← pow_mul, AlgHom.comp_apply, hj, mul_comm, pow_mul, h, one_pow, map_one]
  rcases (Nat.dvd_prime Nat.prime_two).mp ((hdvd 2).mpr neg_one_sq) with h | h
  · have := (hdvd 1).mp (dvd_of_eq h)
    norm_num at this
  · exact h

/-- Value: the character of the integers sending the generator to `2` has exponent `0`, that is,
infinity. -/
theorem moduleExponent_two :
    moduleExponent ((Algebra.lmul ℚ ℚ).comp (MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ)
      ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))))) = 0 := by
  refine Nat.dvd_right_iff_eq.mp fun n => ?_
  rw [groupModule_dvd_iff, zero_dvd_iff]
  constructor
  · intro h
    have h1 := LinearMap.congr_fun (h (Multiplicative.ofAdd (1 : ℤ))) (1 : ℚ)
    simp [zpow_natCast] at h1
    by_contra hn
    exact absurd h1 (one_lt_pow₀ one_lt_two hn).ne'
  · rintro rfl g
    rw [pow_zero, ← MonoidAlgebra.one_def, map_one]

end CyclicModule

section Sweedler

variable {R : Type*} [CommRing R]

/-- In Sweedler's algebra, with `Δ x = x ⊗ g + 1 ⊗ x`, the second power of `x` is `x - g x`;
the factors taken in the other order would give `x + g x`. -/
theorem sweedlerPower_two_x :
    sweedlerPower R (Sweedler R) 2 Sweedler.x = Sweedler.x - Sweedler.gx := by
  rw [sweedlerPower_two, Sweedler.comul_x]
  ext <;> simp

/-- The coordinate sum of the Sweedler powers of `x`. -/
theorem sweedlerPower_x (n : ℕ) :
    sweedlerPower R (Sweedler R) (n + 2) Sweedler.x =
      sweedlerPower R (Sweedler R) n Sweedler.x + (Sweedler.x - Sweedler.gx) := by
  have hg : ∀ m, sweedlerPower R (Sweedler R) m Sweedler.g = Sweedler.g ^ m :=
    sweedlerPower_groupLike Sweedler.isGroupLikeElem_g
  have h1 : ∀ m, sweedlerPower R (Sweedler R) m 1 = 1 := fun m => by
    simpa using sweedlerPower_groupLike (R := R) (g := (1 : Sweedler R)) .one m
  have step : ∀ m, sweedlerPower R (Sweedler R) (m + 1) Sweedler.x =
      sweedlerPower R (Sweedler R) m Sweedler.x * Sweedler.g + Sweedler.x := by
    intro m
    rw [sweedlerPower_succ_apply, Sweedler.comul_x]
    simp [h1 m]
  rw [step, step, add_mul, mul_assoc, Sweedler.g_mul_g, mul_one, Sweedler.x_mul_g, add_assoc]
  congr 1
  abel

/-- In characteristic zero no positive Sweedler power of Sweedler's algebra is trivial: its
exponent is `0`, that is, infinity. -/
theorem exponent_sweedler : exponent ℚ (Sweedler ℚ) = 0 := by
  rw [exponent_eq_zero_iff]
  intro n hn h
  have hx : ∀ m, (sweedlerPower ℚ (Sweedler ℚ) m Sweedler.x).coeffX = ((m + 1) / 2 : ℕ) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp [sweedlerPower_zero]
    | one => simp [sweedlerPower_one]
    | more m ih _ =>
      rw [sweedlerPower_x, show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega]
      simp [ih]
  have := hx n
  rw [h] at this
  simp at this
  have : (n + 1) / 2 = 0 := by exact_mod_cast this.symm
  omega

end Sweedler

end Hopf.SweedlerPowerSanity
