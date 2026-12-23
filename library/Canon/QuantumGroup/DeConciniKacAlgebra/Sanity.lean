/-
Tests for the De Concini–Kac quantum algebra at a root of unity.
-/
import Canon.QuantumGroup.DeConciniKacAlgebra
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.DCK.BraidBound
import Canon.Lemmas.QuantumGroup.DCK.PresentedInjective
import Canon.Lemmas.QuantumGroup.RootLatticeGenerators
import Canon.Lemmas.QuantumGroup.SerreLadder
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Tests for the De Concini–Kac quantum algebra

* The generators `E_i`, `F_i`, `K_i`, `K_i⁻¹` satisfy the defining relations, they generate the
  algebra, and every family of elements of an algebra that satisfies the relations is the image
  of the generators under exactly one algebra map: the algebra is the one presented by these
  generators and relations.
* The monomials in the `K_i` with integer exponents are linearly independent.
* The quantum Serre relations written out for `a_ij = 0`, `-1`, `-2`, and what pins them: `E_i`
  and `E_j` commute only if `a_ij = 0`; for `a_ij = -1` the coefficient `ζ_i + ζ_i⁻¹` of the
  middle term is the only one for which the relation holds; for `a_ij ≤ -2` no relation of
  exponent two holds; no power of `E_i` or `F_i` vanishes.
* Quantum `sl₂`, and the types `A₂` and `B₂`, the latter for the exponents `ζ_i = ζ ^ d_i`.
* At a primitive cube root of unity the cube of the generator `E` of quantum `sl₂` is central
  and not zero, while `E` itself is not central; this holds in particular over the cyclotomic
  field `ℚ(ζ)`, the field of the source for `p = 3`.  In type `A₂` the cubes of `E_0` and `E_1`
  are central as well, through the quantum Serre relation `E_0² E_1 + E_0 E_1 E_0 + E_1 E_0² = 0`.
* Over the rational numbers at `ζ = 2` the relations of quantum `sl₂` with their values.
* In finite type, at a root of unity of suitable odd order, the algebra is the specialisation at
  `v = ζ` of the integral form of De Concini and Kac, generator by generator.
-/

namespace QuantumGroup.DeConciniKacAlgebraSanity

open DeConciniKacAlgebra

/-! ### The generators and the relations -/

section General

variable {I : Type*} (C : CartanDatum I) (k : Type*) [Field k] (ζ : kˣ)

/-- `K_i K_i⁻¹ = K_i⁻¹ K_i = 1`. -/
theorem K_mul_Kinv (i : I) : K C k ζ i * Kinv C k ζ i = 1 ∧ Kinv C k ζ i * K C k ζ i = 1 :=
  ⟨Uq.K_mul_K_neg _, Uq.K_neg_mul_K _⟩

/-- The `K_i` commute with one another. -/
theorem K_mul_K_comm (i j : I) : K C k ζ i * K C k ζ j = K C k ζ j * K C k ζ i :=
  Uq.K_comm _ _

/-- `K_i E_j K_i⁻¹ = ζ_i ^ a_ij E_j`, with `ζ_i = ζ ^ d_i`. -/
theorem K_conj_E (i j : I) :
    K C k ζ i * E C k ζ j * Kinv C k ζ i = (((ζ ^ C.d i) ^ C.cartan i j : kˣ) : k) • E C k ζ j :=
  Uq.K_single_mul_E_mul_K_neg i j

/-- `K_i F_j K_i⁻¹ = ζ_i ^ (-a_ij) F_j`, with `ζ_i = ζ ^ d_i`. -/
theorem K_conj_F (i j : I) :
    K C k ζ i * F C k ζ j * Kinv C k ζ i =
      (((ζ ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) • F C k ζ j :=
  Uq.K_single_mul_F_mul_K_neg i j

/-- `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (ζ_i - ζ_i⁻¹)`, with `ζ_i = ζ ^ d_i`. -/
theorem E_mul_F_sub (i : I) :
    E C k ζ i * F C k ζ i - F C k ζ i * E C k ζ i =
      (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k))⁻¹ • (K C k ζ i - Kinv C k ζ i) :=
  Uq.E_mul_F_sub i

/-- `E_i` and `F_j` commute for `i ≠ j`. -/
theorem E_mul_F_comm {i j : I} (hij : i ≠ j) : E C k ζ i * F C k ζ j = F C k ζ j * E C k ζ i :=
  Uq.E_mul_F_comm hij

/-- The quantum Serre relations between `E_i` and `E_j` and between `F_i` and `F_j`, for
`i ≠ j`, with the quantum binomial coefficients at `ζ_i = ζ ^ d_i`. -/
theorem serre {i j : I} (hij : i ≠ j) :
    qSerre k (ζ ^ C.d i) (C.serreExp i j) (E C k ζ i) (E C k ζ j) = 0 ∧
      qSerre k (ζ ^ C.d i) (C.serreExp i j) (F C k ζ i) (F C k ζ j) = 0 :=
  ⟨Uq.qSerre_E hij, Uq.qSerre_F hij⟩

/-- The quantum Serre relations for `a_ij = 0`: `E_i E_j = E_j E_i` and `F_i F_j = F_j F_i`. -/
theorem serre_of_cartan_eq_zero {i j : I} (hij : i ≠ j) (h : C.cartan i j = 0) :
    E C k ζ i * E C k ζ j = E C k ζ j * E C k ζ i ∧
      F C k ζ i * F C k ζ j = F C k ζ j * F C k ζ i :=
  ⟨(Uq.commute_E_of_cartan_eq_zero hij h).eq, (Uq.commute_F_of_cartan_eq_zero hij h).eq⟩

/-- The quantum Serre relation between the `E`s for `a_ij = -1`, written out:
`E_i² E_j - (ζ_i + ζ_i⁻¹) E_i E_j E_i + E_j E_i² = 0`, with `ζ_i = ζ ^ d_i`. -/
theorem E_serre_of_cartan_eq_neg_one {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) :
    E C k ζ i ^ 2 * E C k ζ j -
        (((ζ ^ C.d i : kˣ) : k) + (((ζ ^ C.d i)⁻¹ : kˣ) : k)) •
          (E C k ζ i * E C k ζ j * E C k ζ i) +
      E C k ζ j * E C k ζ i ^ 2 = 0 :=
  Uq.E_serre_two hij h

/-- The quantum Serre relation between the `F`s for `a_ij = -1`, written out:
`F_i² F_j - (ζ_i + ζ_i⁻¹) F_i F_j F_i + F_j F_i² = 0`, with `ζ_i = ζ ^ d_i`. -/
theorem F_serre_of_cartan_eq_neg_one {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) :
    F C k ζ i ^ 2 * F C k ζ j -
        (((ζ ^ C.d i : kˣ) : k) + (((ζ ^ C.d i)⁻¹ : kˣ) : k)) •
          (F C k ζ i * F C k ζ j * F C k ζ i) +
      F C k ζ j * F C k ζ i ^ 2 = 0 :=
  Uq.F_serre_two hij h

/-- The quantum Serre relation between the `E`s for `a_ij = -2`, written out:
`E_i³ E_j - [3] E_i² E_j E_i + [3] E_i E_j E_i² - E_j E_i³ = 0`, where `[3] = ζ_i² + 1 + ζ_i⁻²`
and `ζ_i = ζ ^ d_i`. -/
theorem E_serre_of_cartan_eq_neg_two {i j : I} (hij : i ≠ j) (h : C.cartan i j = -2) :
    E C k ζ i ^ 3 * E C k ζ j -
        ((((ζ ^ C.d i) ^ 2 : kˣ) : k) + 1 + ((((ζ ^ C.d i) ^ 2)⁻¹ : kˣ) : k)) •
          (E C k ζ i ^ 2 * E C k ζ j * E C k ζ i) +
        ((((ζ ^ C.d i) ^ 2 : kˣ) : k) + 1 + ((((ζ ^ C.d i) ^ 2)⁻¹ : kˣ) : k)) •
          (E C k ζ i * E C k ζ j * E C k ζ i ^ 2) -
      E C k ζ j * E C k ζ i ^ 3 = 0 :=
  Uq.E_serre_three hij h

/-- Two generators `E_i`, `E_j` with `i ≠ j` commute exactly when `a_ij = 0`, and so do `F_i`
and `F_j`: no relation makes the positive part commutative. -/
theorem E_mul_E_comm_iff {i j : I} (hij : i ≠ j) :
    (E C k ζ i * E C k ζ j = E C k ζ j * E C k ζ i ↔ C.cartan i j = 0) ∧
      (F C k ζ i * F C k ζ j = F C k ζ j * F C k ζ i ↔ C.cartan i j = 0) :=
  ⟨⟨fun h => by_contra fun h0 => Uq.E_mul_E_ne_of_cartan_ne_zero _ hij h0 h,
      fun h => (Uq.commute_E_of_cartan_eq_zero hij h).eq⟩,
    ⟨fun h => by_contra fun h0 => Uq.F_mul_F_ne_of_cartan_ne_zero _ hij h0 h,
      fun h => (Uq.commute_F_of_cartan_eq_zero hij h).eq⟩⟩

/-- For `a_ij = -1` the coefficient of the middle term of the quantum Serre relation is pinned:
`E_i² E_j - c E_i E_j E_i + E_j E_i² = 0` holds exactly for `c = ζ_i + ζ_i⁻¹`, where
`ζ_i = ζ ^ d_i`. -/
theorem E_serre_coefficient_iff {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) (c : k) :
    E C k ζ i ^ 2 * E C k ζ j - c • (E C k ζ i * E C k ζ j * E C k ζ i) +
        E C k ζ j * E C k ζ i ^ 2 = 0 ↔
      c = ((ζ ^ C.d i : kˣ) : k) + (((ζ ^ C.d i)⁻¹ : kˣ) : k) :=
  ⟨fun hc => Uq.eq_of_E_serre_two _ hij h hc, fun hc => hc ▸ Uq.E_serre_two hij h⟩

/-- For `a_ij = -1` the coefficient of the middle term of the quantum Serre relation between the
`F`s is pinned as well: `F_i² F_j - c F_i F_j F_i + F_j F_i² = 0` exactly for
`c = ζ_i + ζ_i⁻¹`. -/
theorem F_serre_coefficient_iff {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) (c : k) :
    F C k ζ i ^ 2 * F C k ζ j - c • (F C k ζ i * F C k ζ j * F C k ζ i) +
        F C k ζ j * F C k ζ i ^ 2 = 0 ↔
      c = ((ζ ^ C.d i : kˣ) : k) + (((ζ ^ C.d i)⁻¹ : kˣ) : k) :=
  ⟨fun hc => Uq.eq_of_F_serre_two _ hij h hc, fun hc => hc ▸ Uq.F_serre_two hij h⟩

/-- For `a_ij ≤ -2` the exponent `1 - a_ij` of the quantum Serre relation is at least three, and
no relation of exponent two holds: `E_i² E_j - c E_i E_j E_i + E_j E_i²` is not zero, whatever
the coefficient `c`. -/
theorem E_serre_exponent_two_ne_zero {i j : I} (hij : i ≠ j) (h : C.cartan i j ≤ -2) (c : k) :
    E C k ζ i ^ 2 * E C k ζ j - c • (E C k ζ i * E C k ζ j * E C k ζ i) +
      E C k ζ j * E C k ζ i ^ 2 ≠ 0 :=
  Uq.E_serre_two_ne_zero _ hij h c

/-- No power of a generator `E_i` or `F_i` vanishes, at any `ζ`, roots of unity included: the
algebra has no divided powers. -/
theorem E_pow_ne_zero (i : I) (n : ℕ) : E C k ζ i ^ n ≠ 0 ∧ F C k ζ i ^ n ≠ 0 :=
  ⟨Uq.pow_E_ne_zero _ i n, Uq.pow_F_ne_zero _ i n⟩

/-- The monomials in the `K_i` with integer exponents are linearly independent, at roots of unity
too: no power of `K_i` is a scalar. -/
theorem exists_linearIndependent_K :
    ∃ κ : Multiplicative (I →₀ ℤ) →* DeConciniKacAlgebra C k ζ,
      (∀ i, κ (.ofAdd (Finsupp.single i 1)) = K C k ζ i ∧
        κ (.ofAdd (Finsupp.single i (-1))) = Kinv C k ζ i) ∧
      LinearIndependent k κ :=
  ⟨{ toFun := fun μ => Uq.K k _ (RootDatum.rootLattice C) μ.toAdd
     map_one' := Uq.K_zero
     map_mul' := fun μ ν => (Uq.K_mul_K μ.toAdd ν.toAdd).symm },
    fun i => ⟨rfl, congrArg (Uq.K k _ _) (Finsupp.single_neg i 1)⟩,
    Uq.linearIndependent_K k ζ (RootDatum.rootLattice C)⟩

/-- The `E_i`, `F_i`, `K_i`, `K_i⁻¹` generate the De Concini–Kac quantum algebra. -/
theorem adjoin_generators_eq_top :
    Algebra.adjoin k (Set.range (E C k ζ) ∪ Set.range (F C k ζ) ∪ Set.range (K C k ζ) ∪
      Set.range (Kinv C k ζ)) = ⊤ :=
  Uq.adjoin_rootLattice_generators

/-- The universal property of the presentation: elements `e_i`, `f_i` and pairwise commuting
units `κ_i` of a `k`-algebra that satisfy the defining relations, with `κ_i` for `K_i` and its
inverse for `K_i⁻¹`, are the images of the generators under exactly one algebra map. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra k B] (e f : I → B) (κ : I → Bˣ)
    (hκ : ∀ i j, κ i * κ j = κ j * κ i)
    (hκe : ∀ i j, (κ i : B) * e j * (((κ i)⁻¹ : Bˣ) : B) =
      (((ζ ^ C.d i) ^ C.cartan i j : kˣ) : k) • e j)
    (hκf : ∀ i j, (κ i : B) * f j * (((κ i)⁻¹ : Bˣ) : B) =
      (((ζ ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) • f j)
    (hef : ∀ i, e i * f i - f i * e i =
      (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k))⁻¹ •
        ((κ i : B) - (((κ i)⁻¹ : Bˣ) : B)))
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j, i ≠ j → qSerre k (ζ ^ C.d i) (C.serreExp i j) (e i) (e j) = 0)
    (hsf : ∀ i j, i ≠ j → qSerre k (ζ ^ C.d i) (C.serreExp i j) (f i) (f j) = 0) :
    ∃! φ : DeConciniKacAlgebra C k ζ →ₐ[k] B,
      (∀ i, φ (E C k ζ i) = e i) ∧ (∀ i, φ (F C k ζ i) = f i) ∧ ∀ i, φ (K C k ζ i) = κ i := by
  refine ⟨Uq.liftRootLattice e f κ hκ hκe hκf hef hef' hse hsf,
    ⟨fun i => Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i,
      fun i => Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i,
      fun i => Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i⟩, fun ψ hψ => ?_⟩
  refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [Uq.liftRootLattice_E]
    exact hψ.1 i
  · rw [Uq.liftRootLattice_F]
    exact hψ.2.1 i
  · rw [Uq.liftRootLattice_K_single]
    exact hψ.2.2 i

end General

/-! ### Quantum `sl₂` and type `B₂` -/

section Examples

variable (k : Type*) [Field k] (ζ : kˣ)

/-- Quantum `sl₂`: `K E K⁻¹ = ζ² E` and `K F K⁻¹ = ζ⁻² F`. -/
theorem slTwo_relations :
    K (CartanDatum.typeA 1) k ζ 0 * E (CartanDatum.typeA 1) k ζ 0 *
        Kinv (CartanDatum.typeA 1) k ζ 0 = ((ζ ^ 2 : kˣ) : k) • E (CartanDatum.typeA 1) k ζ 0 ∧
      K (CartanDatum.typeA 1) k ζ 0 * F (CartanDatum.typeA 1) k ζ 0 *
        Kinv (CartanDatum.typeA 1) k ζ 0 =
          (((ζ ^ 2)⁻¹ : kˣ) : k) • F (CartanDatum.typeA 1) k ζ 0 :=
  ⟨Uq.slTwo_K_mul_E_mul_K_neg ζ, Uq.slTwo_K_mul_F_mul_K_neg ζ⟩

/-- Quantum `sl₂`: `E F - F E = (K - K⁻¹) / (ζ - ζ⁻¹)`. -/
theorem slTwo_E_mul_F_sub :
    E (CartanDatum.typeA 1) k ζ 0 * F (CartanDatum.typeA 1) k ζ 0 -
        F (CartanDatum.typeA 1) k ζ 0 * E (CartanDatum.typeA 1) k ζ 0 =
      ((ζ : k) - ((ζ⁻¹ : kˣ) : k))⁻¹ •
        (K (CartanDatum.typeA 1) k ζ 0 - Kinv (CartanDatum.typeA 1) k ζ 0) :=
  Uq.slTwo_E_mul_F_sub ζ

/-- Type `B₂`, with symmetrizers `(1, 2)`: the long simple root has `ζ_1 = ζ²`, so that
`K_1 E_1 K_1⁻¹ = ζ⁴ E_1`, while `K_0 E_1 K_0⁻¹ = ζ⁻² E_1` and `K_1 E_0 K_1⁻¹ = ζ⁻² E_0`. -/
theorem typeB2_K_conj_E :
    K CartanDatum.typeB2 k ζ 1 * E CartanDatum.typeB2 k ζ 1 * Kinv CartanDatum.typeB2 k ζ 1 =
        ((ζ ^ 4 : kˣ) : k) • E CartanDatum.typeB2 k ζ 1 ∧
      K CartanDatum.typeB2 k ζ 0 * E CartanDatum.typeB2 k ζ 1 * Kinv CartanDatum.typeB2 k ζ 0 =
        (((ζ ^ 2)⁻¹ : kˣ) : k) • E CartanDatum.typeB2 k ζ 1 ∧
      K CartanDatum.typeB2 k ζ 1 * E CartanDatum.typeB2 k ζ 0 * Kinv CartanDatum.typeB2 k ζ 1 =
        (((ζ ^ 2)⁻¹ : kˣ) : k) • E CartanDatum.typeB2 k ζ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [K_conj_E, show CartanDatum.typeB2.d 1 = 2 from rfl,
      show CartanDatum.typeB2.cartan 1 1 = 2 from by decide, zpow_ofNat, ← pow_mul]
  · rw [K_conj_E, show CartanDatum.typeB2.d 0 = 1 from rfl,
      show CartanDatum.typeB2.cartan 0 1 = -2 from by decide, pow_one, zpow_neg, zpow_ofNat]
  · rw [K_conj_E, show CartanDatum.typeB2.d 1 = 2 from rfl,
      show CartanDatum.typeB2.cartan 1 0 = -1 from by decide, zpow_neg, zpow_one]

/-- Type `A₂`, the quantum group of `sl₃`: the quantum Serre relation between `E_0` and `E_1` is
`E_0² E_1 - (ζ + ζ⁻¹) E_0 E_1 E_0 + E_1 E_0² = 0`. -/
theorem typeA2_serre :
    E (CartanDatum.typeA 2) k ζ 0 ^ 2 * E (CartanDatum.typeA 2) k ζ 1 -
        ((ζ : k) + ((ζ⁻¹ : kˣ) : k)) • (E (CartanDatum.typeA 2) k ζ 0 *
          E (CartanDatum.typeA 2) k ζ 1 * E (CartanDatum.typeA 2) k ζ 0) +
      E (CartanDatum.typeA 2) k ζ 1 * E (CartanDatum.typeA 2) k ζ 0 ^ 2 = 0 := by
  have h := E_serre_of_cartan_eq_neg_one (CartanDatum.typeA 2) k ζ (i := 0) (j := 1)
    (by decide) (by decide)
  rwa [show (CartanDatum.typeA 2).d 0 = 1 from rfl, pow_one] at h

/-- Type `A₂`: the quantum Serre relation between `E_1` and `E_0` is
`E_1² E_0 - (ζ + ζ⁻¹) E_1 E_0 E_1 + E_0 E_1² = 0`. -/
theorem typeA2_serre_symm :
    E (CartanDatum.typeA 2) k ζ 1 ^ 2 * E (CartanDatum.typeA 2) k ζ 0 -
        ((ζ : k) + ((ζ⁻¹ : kˣ) : k)) • (E (CartanDatum.typeA 2) k ζ 1 *
          E (CartanDatum.typeA 2) k ζ 0 * E (CartanDatum.typeA 2) k ζ 1) +
      E (CartanDatum.typeA 2) k ζ 0 * E (CartanDatum.typeA 2) k ζ 1 ^ 2 = 0 := by
  have h := E_serre_of_cartan_eq_neg_one (CartanDatum.typeA 2) k ζ (i := 1) (j := 0)
    (by decide) (by decide)
  rwa [show (CartanDatum.typeA 2).d 1 = 1 from rfl, pow_one] at h

/-- Type `A₂`: the generators `E_0` and `E_1` do not commute, and a relation
`E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0² = 0` holds exactly for `c = ζ + ζ⁻¹`. -/
theorem typeA2_serre_coefficient_iff (c : k) :
    E (CartanDatum.typeA 2) k ζ 0 * E (CartanDatum.typeA 2) k ζ 1 ≠
        E (CartanDatum.typeA 2) k ζ 1 * E (CartanDatum.typeA 2) k ζ 0 ∧
      (E (CartanDatum.typeA 2) k ζ 0 ^ 2 * E (CartanDatum.typeA 2) k ζ 1 -
          c • (E (CartanDatum.typeA 2) k ζ 0 * E (CartanDatum.typeA 2) k ζ 1 *
            E (CartanDatum.typeA 2) k ζ 0) +
        E (CartanDatum.typeA 2) k ζ 1 * E (CartanDatum.typeA 2) k ζ 0 ^ 2 = 0 ↔
      c = (ζ : k) + ((ζ⁻¹ : kˣ) : k)) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := ((E_mul_E_comm_iff (CartanDatum.typeA 2) k ζ (i := 0) (j := 1) (by decide)).1).mp h
    revert this
    decide
  · have h := E_serre_coefficient_iff (CartanDatum.typeA 2) k ζ (i := 0) (j := 1) (by decide)
      (by decide) c
    rwa [show (CartanDatum.typeA 2).d 0 = 1 from rfl, pow_one] at h

/-- Type `B₂`, with symmetrizers `(1, 2)`.  For the long simple root `ζ_1 = ζ²`, and the quantum
Serre relation has exponent two with the coefficient at `ζ²`:
`E_1² E_0 - c E_1 E_0 E_1 + E_0 E_1² = 0` holds exactly for `c = ζ² + ζ⁻²`. -/
theorem typeB2_serre_long_iff (c : k) :
    E CartanDatum.typeB2 k ζ 1 ^ 2 * E CartanDatum.typeB2 k ζ 0 -
        c • (E CartanDatum.typeB2 k ζ 1 * E CartanDatum.typeB2 k ζ 0 *
          E CartanDatum.typeB2 k ζ 1) +
      E CartanDatum.typeB2 k ζ 0 * E CartanDatum.typeB2 k ζ 1 ^ 2 = 0 ↔
    c = ((ζ ^ 2 : kˣ) : k) + (((ζ ^ 2)⁻¹ : kˣ) : k) :=
  E_serre_coefficient_iff CartanDatum.typeB2 k ζ (i := 1) (j := 0) (by decide) (by decide) c

/-- Type `B₂`.  For the short simple root `ζ_0 = ζ` and `a_01 = -2`: the quantum Serre relation
has exponent three,
`E_0³ E_1 - (ζ² + 1 + ζ⁻²) E_0² E_1 E_0 + (ζ² + 1 + ζ⁻²) E_0 E_1 E_0² - E_1 E_0³ = 0`. -/
theorem typeB2_serre_short :
    E CartanDatum.typeB2 k ζ 0 ^ 3 * E CartanDatum.typeB2 k ζ 1 -
        (((ζ ^ 2 : kˣ) : k) + 1 + (((ζ ^ 2)⁻¹ : kˣ) : k)) •
          (E CartanDatum.typeB2 k ζ 0 ^ 2 * E CartanDatum.typeB2 k ζ 1 *
            E CartanDatum.typeB2 k ζ 0) +
        (((ζ ^ 2 : kˣ) : k) + 1 + (((ζ ^ 2)⁻¹ : kˣ) : k)) •
          (E CartanDatum.typeB2 k ζ 0 * E CartanDatum.typeB2 k ζ 1 *
            E CartanDatum.typeB2 k ζ 0 ^ 2) -
      E CartanDatum.typeB2 k ζ 1 * E CartanDatum.typeB2 k ζ 0 ^ 3 = 0 := by
  have h := E_serre_of_cartan_eq_neg_two CartanDatum.typeB2 k ζ (i := 0) (j := 1) (by decide)
    (by decide)
  rwa [show CartanDatum.typeB2.d 0 = 1 from rfl, pow_one] at h

/-- Type `B₂`.  For the short simple root no relation
`E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0² = 0` of exponent two holds, whatever the coefficient `c`:
the exponent three of the quantum Serre relation is needed. -/
theorem typeB2_serre_short_exponent_two_ne_zero (c : k) :
    E CartanDatum.typeB2 k ζ 0 ^ 2 * E CartanDatum.typeB2 k ζ 1 -
        c • (E CartanDatum.typeB2 k ζ 0 * E CartanDatum.typeB2 k ζ 1 *
          E CartanDatum.typeB2 k ζ 0) +
      E CartanDatum.typeB2 k ζ 1 * E CartanDatum.typeB2 k ζ 0 ^ 2 ≠ 0 :=
  E_serre_exponent_two_ne_zero CartanDatum.typeB2 k ζ (i := 0) (j := 1) (by decide)
    (by decide) c

end Examples

/-! ### Quantum `sl₂` at a primitive cube root of unity -/

section CubeRoot

variable (k : Type*) [Field k] (ζ : kˣ)

/-- At a primitive cube root of unity `ζ` the cube of the generator `E` of quantum `sl₂` is
central in the De Concini–Kac quantum algebra. -/
theorem E_pow_three_central (hζ : IsPrimitiveRoot ζ 3)
    (x : DeConciniKacAlgebra (CartanDatum.typeA 1) k ζ) :
    E (CartanDatum.typeA 1) k ζ 0 ^ 3 * x = x * E (CartanDatum.typeA 1) k ζ 0 ^ 3 :=
  Uq.slTwo_E_pow_three_mul hζ x

/-- At a primitive cube root of unity `ζ` the cube of the generator `E` of quantum `sl₂` is not
zero in the De Concini–Kac quantum algebra, which has no divided powers: `E ^ 3` acts as the
identity on a cyclic module of dimension three. -/
theorem E_pow_three_ne_zero (hζ : IsPrimitiveRoot ζ 3) : E (CartanDatum.typeA 1) k ζ 0 ^ 3 ≠ 0 :=
  Uq.slTwo_E_pow_three_ne_zero hζ

/-- At a primitive cube root of unity `ζ` the generator `E` of quantum `sl₂` is not central:
`K E ≠ E K`. -/
theorem K_mul_E_ne (hζ : IsPrimitiveRoot ζ 3) :
    K (CartanDatum.typeA 1) k ζ 0 * E (CartanDatum.typeA 1) k ζ 0 ≠
      E (CartanDatum.typeA 1) k ζ 0 * K (CartanDatum.typeA 1) k ζ 0 :=
  Uq.slTwo_K_mul_E_ne ζ (Uq.val_sub_val_inv_ne_zero_of_isPrimitiveRoot_three hζ)

/-- Type `A₂` at a primitive cube root of unity `ζ`, where `ζ + ζ⁻¹ = -1`: the quantum Serre
relation is `E_0² E_1 + E_0 E_1 E_0 + E_1 E_0² = 0`. -/
theorem typeA2_serre_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ 3) :
    E (CartanDatum.typeA 2) k ζ 0 ^ 2 * E (CartanDatum.typeA 2) k ζ 1 +
        E (CartanDatum.typeA 2) k ζ 0 * E (CartanDatum.typeA 2) k ζ 1 *
          E (CartanDatum.typeA 2) k ζ 0 +
      E (CartanDatum.typeA 2) k ζ 1 * E (CartanDatum.typeA 2) k ζ 0 ^ 2 = 0 :=
  Uq.E_serre_two_of_isPrimitiveRoot (i := 0) (j := 1) (by decide) (by decide) (by
    rw [show (CartanDatum.typeA 2).d 0 = 1 from rfl, pow_one]
    exact hζ)

/-- Type `A₂` at a primitive cube root of unity `ζ`: the cubes of the generators `E_0` and `E_1`
are central in the De Concini–Kac quantum algebra, and they are not zero. -/
theorem typeA2_E_pow_three_central (hζ : IsPrimitiveRoot ζ 3) (i : Fin 2) :
    (∀ x : DeConciniKacAlgebra (CartanDatum.typeA 2) k ζ,
        E (CartanDatum.typeA 2) k ζ i ^ 3 * x = x * E (CartanDatum.typeA 2) k ζ i ^ 3) ∧
      E (CartanDatum.typeA 2) k ζ i ^ 3 ≠ 0 := by
  refine ⟨fun x => Uq.E_pow_three_mul_comm hζ ?_ (fun j hj => Or.inr ?_) x,
    (E_pow_ne_zero _ k ζ i 3).1⟩
  · rw [show (CartanDatum.typeA 2).d i = 1 from rfl]
    norm_num
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | decide

/-- The field of the source for `p = 3`, the third cyclotomic field `ℚ(ζ)`, has a primitive cube
root of unity `ζ`, and `3` is prime to the entry `2` of the Cartan matrix of `sl₂`; in the
De Concini–Kac quantum algebra of `sl₂` at `ζ` the cube of `E` is central and not zero, and `E`
is not central. -/
theorem exists_cyclotomicField_E_pow_three :
    ∃ ζ : (CyclotomicField 3 ℚ)ˣ, IsPrimitiveRoot ζ 3 ∧
      (∀ x : DeConciniKacAlgebra (CartanDatum.typeA 1) (CyclotomicField 3 ℚ) ζ,
        E (CartanDatum.typeA 1) (CyclotomicField 3 ℚ) ζ 0 ^ 3 * x =
          x * E (CartanDatum.typeA 1) (CyclotomicField 3 ℚ) ζ 0 ^ 3) ∧
      E (CartanDatum.typeA 1) (CyclotomicField 3 ℚ) ζ 0 ^ 3 ≠ 0 ∧
      K (CartanDatum.typeA 1) (CyclotomicField 3 ℚ) ζ 0 *
          E (CartanDatum.typeA 1) (CyclotomicField 3 ℚ) ζ 0 ≠
        E (CartanDatum.typeA 1) (CyclotomicField 3 ℚ) ζ 0 *
          K (CartanDatum.typeA 1) (CyclotomicField 3 ℚ) ζ 0 := by
  obtain ⟨r, hr⟩ := (CyclotomicField.isCyclotomicExtension 3 ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton 3) (by norm_num)
  have hu : IsPrimitiveRoot (hr.isUnit (by norm_num)).unit 3 :=
    IsPrimitiveRoot.coe_units_iff.mp (by rw [IsUnit.unit_spec]; exact hr)
  exact ⟨_, hu, E_pow_three_central _ _ hu, E_pow_three_ne_zero _ _ hu, K_mul_E_ne _ _ hu⟩

end CubeRoot

/-! ### Quantum `sl₂` over the rational numbers at `ζ = 2` -/

section Rat

/-- Over the rational numbers at `ζ = 2`, in quantum `sl₂`: `K E K⁻¹ = 4 E`. -/
theorem rat_K_conj_E :
    K (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0 *
        E (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0 *
        Kinv (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0 =
      (4 : ℚ) • E (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0 := by
  rw [(slTwo_relations ℚ _).1]
  norm_num

/-- Over the rational numbers at `ζ = 2`, in quantum `sl₂`: `E F - F E = (2 / 3) (K - K⁻¹)`. -/
theorem rat_E_mul_F_sub :
    E (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0 *
        F (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0 -
      F (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0 *
        E (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0 =
      (2 / 3 : ℚ) • (K (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0 -
        Kinv (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0) := by
  rw [slTwo_E_mul_F_sub ℚ _]
  norm_num

/-- Over the rational numbers at `ζ = 2` the generator `E` of quantum `sl₂` is not zero. -/
theorem rat_E_ne_zero : E (CartanDatum.typeA 1) ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 0 ≠ 0 :=
  Uq.slTwo_E_ne_zero _ (by norm_num)

end Rat

/-! ### The specialised form -/

section Specialisation

/-- **The two constructions agree.** In finite type, at a primitive root of unity `ζ` of odd order
`l > 3` prime to the `d_i`, the presented algebra is the specialisation at `v = ζ` of the
De Concini–Kac form, with the same generators. -/
theorem exists_algEquiv_deConciniKacSpecialization {I : Type*} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} (hC : C.IsFiniteType) {k : Type*} [Field k] {ζ : kˣ} {l : ℕ} (hl : 3 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) :
    ∃ e : DeConciniKacAlgebra C k ζ ≃ₐ[k] Uq.deConciniKacSpecialization k C ζ, ∀ i,
      e (E C k ζ i) = Uq.deConciniKacSpecialization.E k C ζ i ∧
      e (F C k ζ i) = Uq.deConciniKacSpecialization.F k C ζ i ∧
      e (K C k ζ i) = Uq.deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) ∧
      e (Kinv C k ζ i) = Uq.deConciniKacSpecialization.K k C ζ (-Finsupp.single i 1) := by
  have hg := Uq.isGoodValue_of_isPrimitiveRoot hC (by omega) hodd hd hζ
  exact ⟨AlgEquiv.ofBijective (Uq.specHom hg) (Uq.specHom_bijective hC hg fun i =>
    (Uq.exists_braidEnd hC (by omega) hodd hd hζ (by omega) i).imp fun _ h => h.1),
    fun i => ⟨Uq.specHom_E hg i, Uq.specHom_F hg i, Uq.specHom_K hg _, Uq.specHom_K hg _⟩⟩

end Specialisation

end QuantumGroup.DeConciniKacAlgebraSanity
