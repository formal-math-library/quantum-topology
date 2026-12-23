/-
Tests for the braiding of a matrix module of a quantum group.
-/
import Canon.QuantumInvariant.RMatrixBraiding
import Canon.QuantumGroup.RMatrixBraiding.Sanity
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.QuantumInvariant.WeightProj
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice
import Canon.Lemmas.QuantumInvariant.Sl2Braiding
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.QuantumInvariant.Sl3Braiding
import Canon.Lemmas.QuantumInvariant.Sl2MixedBraiding
import Canon.Lemmas.QuantumInvariant.B2SpinBraiding
import Canon.Lemmas.QuantumGroup.RationalParameter
import Canon.Lemmas.QuantumInvariant.TrivialBraiding
import Canon.Lemmas.QuantumInvariant.Sl2SumBraiding
import Canon.Lemmas.QuantumInvariant.TensorGeneration
import Canon.Lemmas.QuantumInvariant.BraidingHighestWeight
import Canon.Lemmas.QuantumInvariant.BraidingTwoModules
import Canon.Lemmas.QuantumInvariant.BraidingWord
import Canon.Lemmas.QuantumInvariant.BraidingYangBaxter
import Canon.Lemmas.QuantumInvariant.Sl3Module
import Canon.QuantumGroup.WeightBraiding.Sanity
import Canon.QuantumInvariant.WeightForm.Sanity
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `QuantumGroup.braiding`

The braiding `braiding C s ρ ρ' w` goes from `V ⊗ W` to `W ⊗ V`, for the module `V` of `ρ` and the
module `W` of `ρ'`.  The tests with two different modules come first, then the braiding of a
module with itself.

* Rank zero: for a Cartan datum on an empty index set the braiding of any two modules is the flip
  `x ⊗ y ↦ y ⊗ x`; over `ℚ`, for modules of dimensions two and three, `e₀ ⊗ e₂ ↦ e₂ ⊗ e₀`.
* The trivial module of any Cartan datum: when the parameter is not a root of unity, the
  braiding of a module that is the sum of its weight spaces with a sum of copies of the trivial
  module is the flip, on either side and along every reduced word of the longest element; so is
  the braiding of two sums of copies of the trivial module, of any two dimensions.
* A braiding is an isomorphism: when the parameter is not a root of unity and the module is the
  sum of its weight spaces, `braiding C s ρ ρ w` is an invertible matrix, for every reduced word
  `w` of the longest element.
* The defaults: for a word that is not a reduced word of the longest element the value of
  `braiding` is the zero matrix; unless both modules are direct sums of their weight spaces (as
  a module is not at a root of unity in rank at least one, or when the weight spaces do not
  span), the value is the zero matrix, along every word; for instance for the trivial module at
  the parameter `1` and any second module.  If some `v i` is a root of unity, the value is the
  zero matrix for any two modules.
* Quantum `sl₂`, the module of dimension `2`, the longest word `[0]`: the four values of the
  braiding on the basis `e_a ⊗ e_b` (the R-matrix of the vector representation, with
  `q ^ (1 / 2) = s`), the Hecke relation `(c - s) (c + s⁻³) = 0`, the values at `s = 2` over `ℚ`,
  the value `(μ, ν) = μ ν / 2` scaled by the index `2` of the weight lattice, the braiding along
  `[0]` is a braiding in the sense of `QuantumGroup.IsBraiding`, and along the empty word (which
  is not a longest word) the value is zero.  These are proved for every module with the matrices
  of the generators `E`, `F`, `K_μ` of the module of dimension `2`.
* The same module as it is built, `QuantumInvariant.weylRep s 1`: the four values, the Hecke
  relation and the two properties of a braiding hold for it; the square of the braiding is not
  the identity; and at `s = 2` over `ℚ` the braiding sends `e₀ ⊗ e₁` to
  `(1 / 2) e₁ ⊗ e₀ + (15 / 8) e₀ ⊗ e₁` and `e₁ ⊗ e₀` to `(1 / 2) e₀ ⊗ e₁`, with nothing assumed.
* Rank two: the vector module `QuantumInvariant.vectorRep s` of quantum `sl₃`, of dimension `3`,
  along the reduced word `0, 1, 0` of the longest element, with `v = s ^ 3`: the braiding is
  `e_a ⊗ e_a ↦ s² e_a ⊗ e_a`, `e_a ⊗ e_b ↦ s⁻¹ e_b ⊗ e_a + (s² - s⁻⁴) e_a ⊗ e_b` for `a < b` and
  `e_a ⊗ e_b ↦ s⁻¹ e_b ⊗ e_a` for `a > b`; the values at `s = 2` over `ℚ`; the Hecke relation
  `(c - s²) (c + s⁻⁴) = 0`; it commutes with the action of the generators `E_i`, `F_i` on the
  tensor square.
* Divided powers: the module `QuantumInvariant.weylRep s 2` of dimension `3` of quantum `sl₂`,
  on which `E^(2)` and `F^(2)` do not vanish: the nine values of its braiding on the basis, with
  the term `v⁻¹ (v - v⁻¹) (v² - v⁻²) e_0 ⊗ e_2` of the second divided powers in the image of
  `e_0 ⊗ e_2`; the value at `s = 2` over `ℚ`; the cubic relation
  `(c - s⁴) (c + s⁻⁴) (c - s⁻⁸) = 0`; it commutes with the action of `E` and `F`.
* Two different modules with a braiding that is not the flip: the modules `V`, `W` of dimensions
  `2` and `3` of quantum `sl₂`: the six values of `V ⊗ W → W ⊗ V` on the basis, values at
  `s = 2` over `ℚ` in both orders, the braiding intertwines the actions of `E` and `F` on
  `V ⊗ W` and `W ⊗ V`, and the double braiding satisfies `(c' c - s⁴) (c' c - s⁻⁸) = 0`.
* Naturality on a direct summand: for the module `V₁` of dimension `2` of quantum `sl₂` and the
  sum `W = V₁ ⊕ V₀` with the trivial module, of dimension `3`, the braiding `V₁ ⊗ W → W ⊗ V₁` is
  the braiding of `V₁` with itself on the summand `V₁` of `W` and the flip on the tensors with
  the invariant vector of `V₀`; the values in both orders.
* Two root lengths: the spin module `QuantumInvariant.spinRep s` of type `B₂`, of dimension `4`,
  along the reduced word `0, 1, 0, 1` of the longest element, with `v = s ^ 2`, `v_0 = v` and
  `v_1 = v²`: the sixteen values on the basis; the value at `s = 2` over `ℚ`; the cubic relation
  `(c - s²) (c + s⁻²) (c + s⁻¹⁰) = 0`; it commutes with the action of the generators `E_i`,
  `F_i`.
* Independence of the reduced word: when the parameter is not a root of unity, the braidings of
  a sum of highest weight modules along any two reduced words of the longest element are equal;
  for the vector module of quantum `sl₃` the braiding along `1, 0, 1` is the one along
  `0, 1, 0`.  The same holds for two different modules: the braidings `V ⊗ W → W ⊗ V` of two
  sums of highest weight modules along any two reduced words are equal, and so are those of the
  sum `V ⊕ V` of two copies of the vector module of quantum `sl₃`, of dimension `6`, with `V`.
* Link with `QuantumGroup.IsRMatrixBraiding`, the braiding of two modules given by its
  properties for the opposite coproduct `Δ E = E ⊗ K + 1 ⊗ E`: on the module of dimension `2` of
  quantum `sl₂`, the map whose matrix is `braiding` conjugated by the exchange of the factors
  satisfies that predicate.
* The properties of a braiding, for every Cartan datum and a parameter that is not a root of
  unity: the braiding of two modules that are the sums of their weight spaces is a homomorphism of
  modules `V ⊗ W → W ⊗ V`; on a sum of highest weight modules it is the only matrix with the two
  properties of `QuantumGroup.IsBraiding`, and it satisfies the Yang–Baxter equation.  Over an
  algebraically closed field in which `2 ≠ 0` the value does not depend on the reduced word, for
  any two modules and any parameter.
-/

namespace QuantumGroup
namespace BraidingSanity

open TensorProduct QuantumInvariant

/-! ### The flip -/

section Flip

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι']
  [DecidableEq ι']

/-- The matrix of the flip `V ⊗ W → W ⊗ V`: the identity matrix of `W ⊗ V` with its columns
re-indexed by the exchange sends `x ⊗ y` to `y ⊗ x`. -/
theorem one_submatrix_swap_mulVec (x : ι → K) (y : ι' → K) :
    ((1 : Matrix (ι' × ι) (ι' × ι) K).submatrix id Prod.swap).mulVec (fun p => x p.1 * y p.2) =
      fun p => y p.1 * x p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.one_apply, id, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single p.swap]
  · simp [mul_comm]
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (by rw [h, Prod.swap_swap])
  · intro h
    exact absurd (Finset.mem_univ _) h

end Flip

/-! ### Rank zero -/

section RankZero

variable {I : Type*} [Fintype I] [DecidableEq I] [IsEmpty I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ι' : Type*} [Fintype ι'] [DecidableEq ι']
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
  (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K)

/-- Rank zero: with no simple root every vector is a weight vector, and the weight projection of
the only weight is the identity. -/
theorem weightProj_of_isEmpty (μ : I → ℤ) : weightProj C s ρ μ = 1 := by
  have hW : ∀ ν, weightVectors C s ρ ν = ⊤ := fun ν =>
    Submodule.eq_top_iff'.mpr fun x i => isEmptyElim i
  have hsup : (⨆ ν : {ν : I → ℤ // ν ≠ μ}, weightVectors C s ρ ν) = ⊥ := by
    have : IsEmpty {ν : I → ℤ // ν ≠ μ} := ⟨fun ν => ν.2 (Subsingleton.elim _ _)⟩
    exact iSup_of_empty _
  have hc : IsCompl (weightVectors C s ρ μ)
      (⨆ ν : {ν : I → ℤ // ν ≠ μ}, weightVectors C s ρ ν) := by
    rw [hW, hsup]
    exact isCompl_top_bot
  unfold weightProj
  rw [dif_pos hc]
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLin'_apply, LinearMap.toMatrix'_mulVec,
    Submodule.projection_apply_of_mem_left _ (by rw [hW]; trivial), Matrix.toLin'_one,
    LinearMap.id_apply]

/-- Rank zero: for a Cartan datum on an empty index set there are no generators `E_i`, `F_i`
and only the weight `0`; the braiding of any two modules `V` and `W`, along the empty word, is
the flip `V ⊗ W → W ⊗ V`, `x ⊗ y ↦ y ⊗ x`. -/
theorem braiding_mulVec_of_isEmpty (x : ι → K) (y : ι' → K) :
    (braiding C s ρ ρ' []).mulVec (fun p => x p.1 * y p.2) = fun p => y p.1 * x p.2 := by
  have hR : rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
      (fun i => (s ^ C.index) ^ C.d i)
      (fun i t => ρ' (dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) t))
      (fun i t => ρ' (dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) t))
      (weightProj C s ρ')
      (fun i t => ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) t))
      (fun i t => ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) t))
      (weightProj C s ρ) [] = 1 := by
    have hχ : ∀ μ ν : I → ℤ, C.scaledWeightForm μ ν = 0 := fun μ ν => by
      simp [CartanDatum.scaledWeightForm, dotProduct]
    rw [rMatrixFormula, finsum_eq_single _ ((0, 0) : (I → ℤ) × (I → ℤ))
      fun x hx => absurd (Subsingleton.elim x (0, 0)) hx]
    simp [hχ, weightProj_of_isEmpty, Algebra.TensorProduct.one_def]
  rw [braiding_of_isLongestWord (CartanDatum.isLongestWord_nil_of_isEmpty C), hR, map_one]
  exact one_submatrix_swap_mulVec x y

/-- Rank zero over the rationals, two modules of different dimensions, on two basis vectors:
for modules `V` of dimension two and `W` of dimension three of the quantum group of the empty
Cartan datum the braiding `V ⊗ W → W ⊗ V` is `e₀ ⊗ e₂ ↦ e₂ ⊗ e₀`. -/
theorem braiding_typeA_zero_mulVec
    (ρ : Uq ℚ ((1 : ℚˣ) ^ (CartanDatum.typeA 0).index)
      (RootDatum.rootLattice (CartanDatum.typeA 0)) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
    (ρ' : Uq ℚ ((1 : ℚˣ) ^ (CartanDatum.typeA 0).index)
      (RootDatum.rootLattice (CartanDatum.typeA 0)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ) :
    (braiding (CartanDatum.typeA 0) 1 ρ ρ' []).mulVec (fun p => if p = (0, 2) then 1 else 0) =
      fun p => if p = (2, 0) then 1 else 0 := by
  have h := braiding_mulVec_of_isEmpty (CartanDatum.typeA 0) (1 : ℚˣ) ρ ρ' (Pi.single 0 1)
    (Pi.single 2 1)
  have e1 : (fun p : Fin 2 × Fin 3 => if p = (0, 2) then (1 : ℚ) else 0) =
      fun p => (Pi.single 0 1 : Fin 2 → ℚ) p.1 * (Pi.single 2 1 : Fin 3 → ℚ) p.2 := by
    funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> simp
  have e2 : (fun p : Fin 3 × Fin 2 => if p = (2, 0) then (1 : ℚ) else 0) =
      fun p => (Pi.single 2 1 : Fin 3 → ℚ) p.1 * (Pi.single 0 1 : Fin 2 → ℚ) p.2 := by
    funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> simp
  rw [e1, e2]
  exact h

end RankZero

/-! ### The trivial module -/

section Trivial

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (N N' : ℕ)

/-- When the parameter is not a root of unity, the weight projections of the trivial module are
the identity for the weight zero and zero for the other weights. -/
theorem weightProj_trivialRep (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (μ : I → ℤ) :
    weightProj C s (trivialRep C s N) μ = if μ = 0 then 1 else 0 :=
  QuantumGroup.weightProj_trivialRep C s N hq μ

/-- **The braiding with the trivial module is the flip.**  When the parameter is not a root of
unity and the module `V` is the sum of its weight spaces, the braidings `V ⊗ W → W ⊗ V` and
`W ⊗ V → V ⊗ W` with a sum `W` of `N` copies of the trivial module, along any reduced word of
the longest element, are `x ⊗ y ↦ y ⊗ x` and `y ⊗ x ↦ x ⊗ y`. -/
theorem braiding_trivialRep_right_left_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w) (x : ι → K)
    (y : Fin N → K) :
    (braiding C s ρ (trivialRep C s N) w).mulVec (fun p => x p.1 * y p.2) =
        (fun p => y p.1 * x p.2) ∧
      (braiding C s (trivialRep C s N) ρ w).mulVec (fun p => y p.1 * x p.2) =
        fun p => x p.1 * y p.2 := by
  rw [braiding_trivialRep_right hq hW hw, braiding_trivialRep_left hq hW hw]
  exact ⟨one_submatrix_swap_mulVec x y, one_submatrix_swap_mulVec y x⟩

/-- Two trivial modules of any Cartan datum, of any two dimensions: when the parameter is not a
root of unity, the braiding of a sum of `N` copies of the trivial module with a sum of `N'`
copies, along any reduced word of the longest element, is the flip `x ⊗ y ↦ y ⊗ x`. -/
theorem braiding_trivialRep_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {w : List I}
    (hw : C.IsLongestWord w) (x : Fin N → K) (y : Fin N' → K) :
    (braiding C s (trivialRep C s N) (trivialRep C s N') w).mulVec (fun p => x p.1 * y p.2) =
      fun p => y p.1 * x p.2 :=
  (braiding_trivialRep_right_left_mulVec C s (trivialRep C s N) N' hq
    (iSup_weightVectors_trivialRep C s N) hw x y).1

end Trivial

/-! ### Invertibility -/

section Invertible

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- A braiding is an isomorphism: when the parameter is not a root of unity and the module is
the sum of its weight spaces, the matrix `braiding C s ρ ρ w` is invertible, for every reduced
word `w` of the longest element. -/
theorem isUnit_braiding (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w) :
    IsUnit (braiding C s ρ ρ w) := by
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  obtain ⟨-, R', -, h1, -⟩ := rMatrix_mem_and_exists_inverse (k := K) (B := Matrix ι ι K)
    ⊤ ⊤ ⊤ (fun _ _ _ _ => Subring.mem_top _) (fun _ _ _ _ => Subring.mem_top _)
    (fun _ _ _ _ => Subring.mem_top _)
    (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
    (fun μ ν => (((s ^ C.scaledWeightForm μ ν)⁻¹ : Kˣ) : K))
    (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
    (fun _ _ => Subring.mem_top _) (fun _ _ => Subring.mem_top _)
    (fun μ ν => by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    (fun _ _ => Subring.mem_top _) (fun _ _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    (weightProj_mul_self hq hW)
    (fun μ ν h => weightProj_mul_of_ne hq hW h) (finite_setOf_weightProj_ne_zero hq hW)
    (finsum_weightProj hq hW)
    (fun i => by rw [eDiv, dividedPower_zero, map_one])
    (fun i => by rw [fDiv, dividedPower_zero, map_one])
    (fun i t u => by
      rw [eDiv, eDiv, eDiv, ← map_mul, dividedPower_mul_dividedPower _ _
        (KBinomial.qFactorial_ne_zero (pow_d_pow_ne_one hq i) _), map_smul])
    ⟨N, fun i t ht => (hN i t ht).1⟩
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).1)
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).2) w
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse
    (B := (Matrix.kroneckerAlgEquiv ι ι K R').submatrix Prod.swap id) ?_)
  have hb : braiding C s ρ ρ w = (Matrix.kroneckerAlgEquiv ι ι K
      (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
        (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
        (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w)).submatrix id Prod.swap :=
    braiding_of_isLongestWord hw
  rw [hb]
  have h2 := Matrix.submatrix_mul_equiv (Matrix.kroneckerAlgEquiv ι ι K
    (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
      (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
      (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w))
    (Matrix.kroneckerAlgEquiv ι ι K R') id (Equiv.prodComm ι ι) id
  rw [Equiv.coe_prodComm] at h2
  rw [h2, ← map_mul, h1, map_one, Matrix.submatrix_id_id]

end Invertible

/-! ### The default -/

section DefaultGeneral

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ι' : Type*} [Fintype ι'] [DecidableEq ι']
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
  (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K)

/-- When the weight spaces do not span the module, every weight projection is zero. -/
theorem weightProj_eq_zero_of_iSup_ne_top (h : ⨆ μ, weightVectors C s ρ μ ≠ ⊤) (μ : I → ℤ) :
    weightProj C s ρ μ = 0 := by
  unfold weightProj
  rw [dif_neg]
  intro hc
  apply h
  rw [eq_top_iff, ← hc.sup_eq_top]
  exact sup_le (le_iSup (fun μ => weightVectors C s ρ μ) μ)
    (iSup_le fun ν => le_iSup (fun μ => weightVectors C s ρ μ) ν.1)

/-- When `v` is a root of unity (and the rank is not zero), every weight projection is zero:
each weight space is also the weight space of another weight. -/
theorem weightProj_eq_zero_of_pow_eq_one [Nonempty I] {N : ℕ} (hN : N ≠ 0)
    (h : (s ^ C.index) ^ N = 1) (μ : I → ℤ) : weightProj C s ρ μ = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hW : weightVectors C s ρ (μ + Pi.single i (N : ℤ)) = weightVectors C s ρ μ := by
    ext x
    simp only [mem_weightVectors]
    refine forall_congr' fun j => ?_
    have e : (s ^ C.index) ^ ((C.d j : ℤ) * (μ + Pi.single i (N : ℤ) : I → ℤ) j) =
        (s ^ C.index) ^ ((C.d j : ℤ) * μ j) := by
      rw [Pi.add_apply, mul_add, zpow_add]
      by_cases hji : j = i
      · subst hji
        have h1 : (s ^ C.index) ^ ((C.d j : ℤ) * (N : ℤ)) = 1 := by
          rw [mul_comm, zpow_mul, zpow_natCast, zpow_natCast, h, one_pow]
        rw [Pi.single_eq_same, h1, mul_one]
      · rw [Pi.single_eq_of_ne hji, mul_zero, zpow_zero, mul_one]
    rw [e]
  have hne : μ + Pi.single i (N : ℤ) ≠ μ := fun h => by
    have := congrFun h i
    simp at this
    exact hN this
  by_cases hbot : weightVectors C s ρ μ = ⊥
  · refine matrix_ext_of_mulVec fun x => ?_
    have hx := weightProj_mulVec_mem (C := C) (s := s) (ρ := ρ) μ x
    rw [hbot, Submodule.mem_bot] at hx
    rw [hx, Matrix.zero_mulVec]
  · unfold weightProj
    rw [dif_neg]
    intro hc
    apply hbot
    have hle : weightVectors C s ρ (μ + Pi.single i (N : ℤ)) ≤
        ⨆ ν : {ν : I → ℤ // ν ≠ μ}, weightVectors C s ρ ν :=
      le_iSup (fun ν : {ν : I → ℤ // ν ≠ μ} => weightVectors C s ρ ν) ⟨_, hne⟩
    rw [hW] at hle
    exact eq_bot_iff.mpr fun x hx => hc.disjoint.le_bot ⟨hx, hle hx⟩

/-- Unless the module is the direct sum of its weight spaces, every weight projection is zero:
either the parameter `v` is not a root of unity, the weight spaces are then independent and do
not span; or `v` is a root of unity and, in rank at least one, each weight space belongs to
several weights; or the rank is zero and the only weight space does not span. -/
theorem weightProj_eq_zero_of_not_directSum
    (h : ¬ (iSupIndep (weightVectors C s ρ) ∧ ⨆ μ, weightVectors C s ρ μ = ⊤)) (μ : I → ℤ) :
    weightProj C s ρ μ = 0 := by
  by_cases hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1
  · exact weightProj_eq_zero_of_iSup_ne_top C s ρ
      (fun hW => h ⟨iSupIndep_weightVectors hq, hW⟩) μ
  · obtain ⟨N, hN, hN1⟩ : ∃ N : ℕ, N ≠ 0 ∧ (s ^ C.index) ^ N = 1 := by
      by_contra hcon
      exact hq fun n hn h1 => hcon ⟨n, hn, h1⟩
    by_cases hI : Nonempty I
    · exact weightProj_eq_zero_of_pow_eq_one C s ρ hN hN1 μ
    · have : IsEmpty I := not_nonempty_iff.mp hI
      refine weightProj_eq_zero_of_iSup_ne_top C s ρ (fun hW => h ⟨?_, hW⟩) μ
      intro ν
      have hemp : IsEmpty {κ : I → ℤ // κ ≠ ν} := ⟨fun κ => κ.2 (Subsingleton.elim _ _)⟩
      rw [iSup_subtype', iSup_of_empty]
      exact disjoint_bot_right

/-- **The default of `braiding`.**  Unless both modules are direct sums of their weight spaces,
the value of `braiding` is the zero matrix, along every word. -/
theorem braiding_eq_zero_of_not_directSum
    (h : ¬ (iSupIndep (weightVectors C s ρ) ∧ ⨆ μ, weightVectors C s ρ μ = ⊤) ∨
      ¬ (iSupIndep (weightVectors C s ρ') ∧ ⨆ μ, weightVectors C s ρ' μ = ⊤)) (w : List I) :
    braiding C s ρ ρ' w = 0 := by
  by_cases hw : C.IsLongestWord w
  · rw [braiding_of_isLongestWord hw, rMatrixFormula]
    rcases h with h | h
    · simp [weightProj_eq_zero_of_not_directSum C s ρ h]
    · simp [weightProj_eq_zero_of_not_directSum C s ρ' h]
  · exact braiding_of_not_isLongestWord hw

/-- **The default of `braiding` in the word.**  For a word that is not a reduced word of the
longest element of the Weyl group the value of `braiding` is the zero matrix, for any two
modules. -/
theorem braiding_eq_zero_of_not_isLongestWord {w : List I} (hw : ¬ C.IsLongestWord w) :
    braiding C s ρ ρ' w = 0 :=
  braiding_of_not_isLongestWord hw

/-- **The default of `braiding` at a root of unity.**  If some `v i = v ^ d i`, where `v = s ^ D`,
is a root of unity, the value of `braiding` is the zero matrix for any two modules, along every
word: all the weight projections are zero. -/
theorem braiding_eq_zero_of_pow_eq_one (i : I) {N : ℕ} (hN : N ≠ 0)
    (h : ((s ^ C.index) ^ C.d i) ^ N = 1) (w : List I) : braiding C s ρ ρ' w = 0 := by
  have : Nonempty I := ⟨i⟩
  have hv : (s ^ C.index) ^ (C.d i * N) = 1 := by rw [pow_mul, h]
  by_cases hw : C.IsLongestWord w
  · rw [braiding_of_isLongestWord hw, rMatrixFormula]
    simp [weightProj_eq_zero_of_pow_eq_one C s ρ (mul_ne_zero (C.d_pos i).ne' hN) hv]
  · exact braiding_of_not_isLongestWord hw

end DefaultGeneral

section Default

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (C : CartanDatum I)
  {K : Type*} [Field K] (N : ℕ) {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- The default outside the sources' domain: at the parameter `1`, a root of unity, every vector
of the trivial module has every weight, so the module is not the direct sum of its weight spaces;
all its weight projections are then zero and the value of `braiding` on the trivial module and
any other module is the zero matrix, which is not a braiding. -/
theorem braiding_trivialRep_one
    (ρ' : Uq K ((1 : Kˣ) ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K) (w : List I) :
    braiding C (1 : Kˣ) (trivialRep C 1 (N + 1)) ρ' w = 0 := by
  have hW : ∀ μ, weightVectors C (1 : Kˣ) (trivialRep C 1 (N + 1)) μ = ⊤ := fun μ =>
    Submodule.eq_top_iff'.mpr fun x i => by simp [trivialRep_K]
  have hP : ∀ μ, weightProj C (1 : Kˣ) (trivialRep C 1 (N + 1)) μ = 0 := by
    intro μ
    unfold weightProj
    rw [dif_neg]
    intro hc
    obtain ⟨i⟩ := ‹Nonempty I›
    have hne : μ + Pi.single i 1 ≠ μ := fun h => by
      have := congrFun h i
      simp at this
    have hsup : (⨆ ν : {ν : I → ℤ // ν ≠ μ},
        weightVectors C (1 : Kˣ) (trivialRep C 1 (N + 1)) ν) = ⊤ :=
      eq_top_iff.mpr (le_iSup_of_le ⟨μ + Pi.single i 1, hne⟩ (hW _).ge)
    rw [hW, hsup] at hc
    have hbot : (⊤ : Submodule K (Fin (N + 1) → K)) = ⊥ := by
      have := hc.disjoint.eq_bot
      rwa [inf_idem] at this
    have h1 : (fun _ : Fin (N + 1) => (1 : K)) ∈ (⊥ : Submodule K (Fin (N + 1) → K)) := by
      rw [← hbot]
      trivial
    rw [Submodule.mem_bot] at h1
    exact one_ne_zero (congrFun h1 0)
  by_cases hw : C.IsLongestWord w
  · rw [braiding_of_isLongestWord hw, rMatrixFormula]
    simp [hP]
  · exact braiding_of_not_isLongestWord hw

end Default

/-! ### Quantum `sl₂`, the module of dimension `2` -/

section Sl2

open CartanDatum
open scoped Kronecker

variable {K : Type*} [Field K] (s : Kˣ)
  (ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) K)

/-- Quantum `sl₂`, the module of dimension `2` (`E e₁ = e₀`, `F e₀ = e₁`, `K_μ e₀ = v ^ (μ 0) e₀`,
`K_μ e₁ = v ^ (-μ 0) e₁`, with `v = s ^ 2` not a root of unity), along the longest word `[0]`:
the braiding is `e₀ ⊗ e₀ ↦ s e₀ ⊗ e₀`, `e₁ ⊗ e₁ ↦ s e₁ ⊗ e₁`, `e₁ ⊗ e₀ ↦ s⁻¹ e₀ ⊗ e₁` and
`e₀ ⊗ e₁ ↦ s⁻¹ e₁ ⊗ e₀ + (s - s⁻³) e₀ ⊗ e₁`, the R-matrix of the vector representation with
`q ^ (1 / 2) = s`. -/
theorem braiding_typeA_one_mulVec_basis
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s ρ ρ [0]).mulVec (Pi.single (0, 0) 1) = (s : K) • Pi.single (0, 0) 1 ∧
    (braiding (typeA 1) s ρ ρ [0]).mulVec (Pi.single (1, 1) 1) = (s : K) • Pi.single (1, 1) 1 ∧
    (braiding (typeA 1) s ρ ρ [0]).mulVec (Pi.single (1, 0) 1) =
      ((s⁻¹ : Kˣ) : K) • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s ρ ρ [0]).mulVec (Pi.single (0, 1) 1) =
      ((s⁻¹ : Kˣ) : K) • Pi.single (1, 0) 1 +
        ((s : K) - ((s ^ (-3 : ℤ) : Kˣ) : K)) • Pi.single (0, 1) 1 := by
  have hs : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_typeA_one_singleton hE hF hK hq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Pi.single_apply, Prod.ext_iff] <;> field_simp

/-- The Hecke relation of the braiding of the module of dimension `2` of quantum `sl₂`: its
eigenvalues are `s` on the symmetric square and `-s⁻³` on the exterior square, that is
`(c - s) (c + s⁻³) = 0`. -/
theorem braiding_typeA_one_hecke
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s ρ ρ [0] - (s : K) • 1) *
      (braiding (typeA 1) s ρ ρ [0] + ((s ^ (-3 : ℤ) : Kˣ) : K) • 1) = 0 := by
  have hs : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_typeA_one_singleton hE hF hK hq]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      Prod.ext_iff] <;> field_simp <;> ring

/-- A value over the rationals at `s = 2`, so `v = 4`: the braiding of the module of dimension
`2` of quantum `sl₂` sends `e₀ ⊗ e₁` to `(1 / 2) e₁ ⊗ e₀ + (15 / 8) e₀ ⊗ e₁`. -/
theorem braiding_typeA_one_two
    (ρ : Uq ℚ ((Units.mk0 (2 : ℚ) two_ne_zero) ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
    (hE : ρ (Uq.E ℚ ((Units.mk0 (2 : ℚ) two_ne_zero) ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F ℚ ((Units.mk0 (2 : ℚ) two_ne_zero) ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K ℚ ((Units.mk0 (2 : ℚ) two_ne_zero) ^ (typeA 1).index)
        (RootDatum.rootLattice (typeA 1)) μ) =
        !![(((Units.mk0 (2 : ℚ) two_ne_zero) ^ (2 * μ 0) : ℚˣ) : ℚ), 0;
          0, (((Units.mk0 (2 : ℚ) two_ne_zero) ^ (-(2 * μ 0)) : ℚˣ) : ℚ)]) :
    (braiding (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) ρ ρ [0]).mulVec (Pi.single (0, 1) 1) =
      (1 / 2 : ℚ) • Pi.single (1, 0) 1 + (15 / 8 : ℚ) • Pi.single (0, 1) 1 := by
  have hq : ∀ n : ℕ, n ≠ 0 → ((Units.mk0 (2 : ℚ) two_ne_zero) ^ (typeA 1).index) ^ n ≠ 1 := by
    intro n hn h
    rw [index_typeA_one] at h
    have h2 := congrArg (fun u : ℚˣ => (u : ℚ)) h
    simp only [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Units.val_one] at h2
    have h3 : ((2 : ℚ) ^ (2 : ℤ)) ^ n = 4 ^ n := by norm_num
    rw [h3] at h2
    have h4 : (1 : ℚ) < 4 ^ n := one_lt_pow₀ (by norm_num) hn
    linarith
  have h := (braiding_typeA_one_mulVec_basis _ ρ hE hF hK hq).2.2.2
  rw [h]
  norm_num [zpow_neg]

/-- For type `A₁` the integer numerator of the form on weights is the product of the
coordinates. -/
theorem scaledWeightForm_typeA_one (κ ν : Fin 1 → ℤ) :
    (typeA 1).scaledWeightForm κ ν = κ 0 * ν 0 := by
  have hc : (typeA 1).cartan = !![2] := by decide
  have hd : ∀ i, ((typeA 1).d i : ℤ) = 1 := fun i => rfl
  simp [CartanDatum.scaledWeightForm, hc, hd, Matrix.adjugate_fin_one, dotProduct, Matrix.mulVec]

/-- The braiding of the module of dimension `2` of quantum `sl₂` along the longest word `[0]`
has the two properties that characterise the braiding (`QuantumGroup.IsBraiding`): it commutes
with `E`, `F` and the `K_μ` acting through the coproduct, and it sends `z ⊗ y` to
`s ^ (κ 0 * ν 0) • y ⊗ z` when `z` has weight `κ` and `y` is singular of weight `ν`. -/
theorem isBraiding_braiding_typeA_one
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    IsBraiding (typeA 1) s ρ (braiding (typeA 1) s ρ ρ [0]) := by
  have hs : (s : K) ≠ 0 := s.ne_zero
  have hroot : ∀ k : ℤ, k ≠ 0 → (s ^ (2 : ℤ)) ^ k ≠ 1 := by
    intro k hk h
    have h2 : (s ^ (typeA 1).index) ^ k.natAbs = 1 := by
      rw [index_typeA_one]
      rcases Int.natAbs_eq k with e | e
      · rw [← zpow_natCast, ← e]
        exact h
      · rw [e, zpow_neg, inv_eq_one, zpow_natCast] at h
        exact h
    exact hq _ (Int.natAbs_ne_zero.mpr hk) h2
  rw [braiding_typeA_one_singleton hE hF hK hq]
  refine ⟨fun i => ?_, fun i => ?_, fun γ => ?_, ?_⟩
  · rw [Subsingleton.elim i 0, tensorE, hE, hK]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.one_apply, Prod.ext_iff, Matrix.kroneckerMap_apply] <;> field_simp <;> ring
  · rw [Subsingleton.elim i 0, tensorF, hF, hK]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.one_apply, Prod.ext_iff, Matrix.kroneckerMap_apply] <;> field_simp <;> ring
  · rw [tensorK, hK]
    have hu : ((s ^ (-(2 * γ 0)) : Kˣ) : K) = ((s ^ (2 * γ 0) : Kˣ) : K)⁻¹ := by
      rw [zpow_neg, Units.val_inv_eq_inv_val]
    have hu0 : ((s ^ (2 * γ 0) : Kˣ) : K) ≠ 0 := Units.ne_zero _
    rw [hu]
    generalize ((s ^ (2 * γ 0) : Kˣ) : K) = u at hu0
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Prod.ext_iff, Matrix.kroneckerMap_apply] <;> field_simp
  · intro κ ν z y hz hy hy'
    have hd : ((typeA 1).d 0 : ℤ) = 1 := rfl
    have hy1 : y 1 = 0 := by
      have := congrFun (hy' 0) 0
      rw [hE] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have key : ∀ (m : ℤ) (x : Fin 2 → K), IsWeightVector (typeA 1) s ρ (fun _ => m) x →
        (x 0 = 0 ∨ m = 1) ∧ (x 1 = 0 ∨ m = -1) := by
      intro m x hx
      have h0 := congrFun (hx 0) 0
      have h1 := congrFun (hx 0) 1
      rw [hK, index_typeA_one, hd] at h0 h1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finsupp.single_eq_same, mul_one, zero_mul, add_zero, zero_add,
        Pi.smul_apply, smul_eq_mul, one_mul] at h0 h1
      constructor
      · by_cases hx0 : x 0 = 0
        · exact Or.inl hx0
        · right
          have h3 : s ^ (2 : ℤ) = (s ^ (2 : ℤ)) ^ m := Units.ext (mul_right_cancel₀ hx0 h0)
          by_contra hm
          refine hroot (m - 1) (sub_ne_zero.mpr hm) ?_
          rw [zpow_sub, zpow_one, ← h3, mul_inv_cancel]
      · by_cases hx1 : x 1 = 0
        · exact Or.inl hx1
        · right
          have h3 : s ^ (-(2 : ℤ)) = (s ^ (2 : ℤ)) ^ m := Units.ext (mul_right_cancel₀ hx1 h1)
          by_contra hm
          refine hroot (m + 1) (fun h => hm (by omega)) ?_
          rw [zpow_add, zpow_one, ← h3, ← zpow_add]
          simp
    have eκ : κ = fun _ => κ 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have eν : ν = fun _ => ν 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [eκ] at hz
    rw [eν] at hy
    obtain ⟨hz0, hz1⟩ := key (κ 0) z hz
    obtain ⟨hy0, -⟩ := key (ν 0) y hy
    rw [scaledWeightForm_typeA_one]
    funext ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · rcases hy0 with h | h
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Prod.ext_iff, h]
      · rcases hz0 with h' | h'
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
            Prod.ext_iff, h']
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
            Prod.ext_iff, h, h']
          ring
    · rcases hy0 with h | h
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Prod.ext_iff, hy1, h]
      · rcases hz1 with h' | h'
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
            Prod.ext_iff, hy1, h']
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
            Prod.ext_iff, hy1, h, h']
          ring
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Prod.ext_iff, hy1]
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Prod.ext_iff, hy1]

/-- A word that is not a reduced word of the longest element gives no braiding: in type `A₁` the
empty word is shorter than the reduced word `[0]`, and the value of `braiding` along it is the
zero matrix, for every module. -/
theorem braiding_typeA_one_nil : braiding (typeA 1) s ρ ρ [] = 0 := by
  refine braiding_of_not_isLongestWord fun h => ?_
  have h1 := h.2 [0] (isReducedWord_singleton _ 0)
  simp at h1

end Sl2

/-! ### Quantum `sl₂`: the module of dimension `2` as it is built -/

section Sl2Built

open CartanDatum

variable {K : Type*} [Field K] (s : Kˣ)

/-- The module of dimension `2` of quantum `sl₂` exists and its braiding is computed: for the
module `QuantumInvariant.weylRep s 1`, built from the presentation of the quantum group, the
braiding along the longest word `[0]` is `e₀ ⊗ e₀ ↦ s e₀ ⊗ e₀`, `e₁ ⊗ e₁ ↦ s e₁ ⊗ e₁`,
`e₁ ⊗ e₀ ↦ s⁻¹ e₀ ⊗ e₁` and `e₀ ⊗ e₁ ↦ s⁻¹ e₁ ⊗ e₀ + (s - s⁻³) e₀ ⊗ e₁`, when `v = s ^ 2` is not
a root of unity. -/
theorem braiding_weylRep_one_mulVec_basis (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 1 hs) [0]).mulVec (Pi.single (0, 0) 1) =
      (s : K) • Pi.single (0, 0) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 1 hs) [0]).mulVec (Pi.single (1, 1) 1) =
      (s : K) • Pi.single (1, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 1 hs) [0]).mulVec (Pi.single (1, 0) 1) =
      ((s⁻¹ : Kˣ) : K) • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 1 hs) [0]).mulVec (Pi.single (0, 1) 1) =
      ((s⁻¹ : Kˣ) : K) • Pi.single (1, 0) 1 +
        ((s : K) - ((s ^ (-3 : ℤ) : Kˣ) : K)) • Pi.single (0, 1) 1 :=
  braiding_typeA_one_mulVec_basis s _ (weylRep_one_E s hs 0) (weylRep_one_F s hs 0)
    (weylRep_one_K s hs) hq

/-- The value over the rationals at `s = 2`, with nothing assumed: the braiding of the module
`QuantumInvariant.weylRep 2 1` of quantum `sl₂` sends `e₀ ⊗ e₁` to
`(1 / 2) e₁ ⊗ e₀ + (15 / 8) e₀ ⊗ e₁` and `e₁ ⊗ e₀` to `(1 / 2) e₀ ⊗ e₁`: the two are not
exchanged by the flip. -/
theorem braiding_weylRep_one_two :
    (braiding (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero)
        (weylRep (Units.mk0 (2 : ℚ) two_ne_zero) 1 (by norm_num))
        (weylRep (Units.mk0 (2 : ℚ) two_ne_zero) 1 (by norm_num)) [0]).mulVec
          (Pi.single (0, 1) 1) =
      (1 / 2 : ℚ) • Pi.single (1, 0) 1 + (15 / 8 : ℚ) • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero)
        (weylRep (Units.mk0 (2 : ℚ) two_ne_zero) 1 (by norm_num))
        (weylRep (Units.mk0 (2 : ℚ) two_ne_zero) 1 (by norm_num)) [0]).mulVec
          (Pi.single (1, 0) 1) =
      (1 / 2 : ℚ) • Pi.single (0, 1) 1 := by
  have hs : ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 4 ≠ 1 := by norm_num
  have hq : ∀ n : ℕ, n ≠ 0 → ((Units.mk0 (2 : ℚ) two_ne_zero) ^ (typeA 1).index) ^ n ≠ 1 := by
    intro n hn h
    rw [index_typeA_one] at h
    have h2 := congrArg (fun u : ℚˣ => (u : ℚ)) h
    simp only [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Units.val_one] at h2
    have h3 : ((2 : ℚ) ^ (2 : ℤ)) ^ n = 4 ^ n := by norm_num
    rw [h3] at h2
    have h4 : (1 : ℚ) < 4 ^ n := one_lt_pow₀ (by norm_num) hn
    linarith
  obtain ⟨-, -, h10, h01⟩ := braiding_weylRep_one_mulVec_basis (Units.mk0 (2 : ℚ) two_ne_zero) hs hq
  refine ⟨?_, ?_⟩
  · rw [h01]
    norm_num [zpow_neg]
  · rw [h10]
    norm_num

/-- The braiding of the built module of dimension `2` of quantum `sl₂` along the longest word
is a braiding in the sense of `QuantumGroup.IsBraiding`: it commutes with the action of the
quantum group on the tensor square and has the prescribed values on the tensors of a weight
vector and a singular weight vector. -/
theorem isBraiding_braiding_weylRep_one (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    IsBraiding (typeA 1) s (weylRep s 1 hs)
      (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 1 hs) [0]) :=
  isBraiding_braiding_typeA_one s _ (weylRep_one_E s hs 0) (weylRep_one_F s hs 0)
    (weylRep_one_K s hs) hq

/-- The Hecke relation `(c - s) (c + s⁻³) = 0` for the braiding `c` of the built module of
dimension `2` of quantum `sl₂`. -/
theorem braiding_weylRep_one_hecke (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 1 hs) [0] - (s : K) • 1) *
      (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 1 hs) [0] +
        ((s ^ (-3 : ℤ) : Kˣ) : K) • 1) = 0 :=
  braiding_typeA_one_hecke s _ (weylRep_one_E s hs 0) (weylRep_one_F s hs 0)
    (weylRep_one_K s hs) hq

/-- The braiding is not a symmetry: for the built module of dimension `2` of quantum `sl₂` the
square of the braiding multiplies `e₀ ⊗ e₀` by `s²` and is not the identity, so the braiding is
neither the flip nor its own inverse, the braiding of the opposite crossing. -/
theorem braiding_weylRep_one_mul_self_ne_one (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 1 hs) [0] *
      braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 1 hs) [0] ≠ 1 := by
  intro h
  have h00 := (braiding_weylRep_one_mulVec_basis s hs hq).1
  have h1 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K =>
    M.mulVec (Pi.single (0, 0) 1) (0, 0)) h
  simp only [← Matrix.mulVec_mulVec, h00, Matrix.mulVec_smul, Matrix.one_mulVec, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] at h1
  exact hs (by rw [show (s : K) ^ 4 = ((s : K) * s) * ((s : K) * s) by ring, h1, mul_one])

end Sl2Built

/-! ### Quantum `sl₃`, the vector module -/

section Sl3

open CartanDatum

variable {K : Type*} [Field K] (s : Kˣ)

/-- **Rank two.**  The braiding of the vector module `QuantumInvariant.vectorRep` of quantum
`sl₃` along the reduced word `0, 1, 0` of the longest element, in the basis `e_a ⊗ e_b` of the
tensor square, when `v = s ^ 3` is not a root of unity: the entry at `p`, `q` is the coefficient
of `e_p` in the image of `e_q`.  The three factors of the product formula are those of the roots
`α₀`, `α₀ + α₁`, `α₁`. -/
theorem braiding_vectorRep (hs : (s : K) ^ 6 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 2).index) ^ n ≠ 1) :
    braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) [0, 1, 0] =
      Matrix.of fun p q : Fin 3 × Fin 3 =>
      if p = q then
        if p.1 = p.2 then (s : K) ^ 2
        else if p.1 < p.2 then (s : K) ^ 2 - ((s : K) ^ 4)⁻¹ else 0
      else if p.1 = q.2 ∧ p.2 = q.1 then (s : K)⁻¹ else 0 := by
  have hχ : (fun μ ν : Fin 2 → ℤ => ((s ^ (typeA 2).scaledWeightForm μ ν : Kˣ) : K)) =
      fun μ ν => ((s ^ (2 * μ 0 * ν 0 + μ 0 * ν 1 + μ 1 * ν 0 + 2 * μ 1 * ν 1) : Kˣ) : K) := by
    funext μ ν
    rw [WeightFormSanity.scaledWeightForm_typeA2]
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_vectorRep_eq s hs hq isLongestWord_typeA_two, hχ, WeightBraiding.rMatrix_nat3]
  simp only [map_smul, map_add, Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.kroneckerMap_apply] <;> field_simp

/-- The values of the braiding of the vector module of quantum `sl₃` on the basis of the tensor
square, along the reduced word `0, 1, 0` of the longest element: `e_a ⊗ e_a ↦ s² e_a ⊗ e_a`;
`e_a ⊗ e_b ↦ s⁻¹ e_b ⊗ e_a + (s² - s⁻⁴) e_a ⊗ e_b` for `a < b`; `e_a ⊗ e_b ↦ s⁻¹ e_b ⊗ e_a` for
`a > b`.  With `v = s ^ 3` this is `v ^ (-1 / 3)` times the R-matrix of the vector
representation, with `v` on the diagonal and `v - v⁻¹` off it. -/
theorem braiding_vectorRep_mulVec_basis (hs : (s : K) ^ 6 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 2).index) ^ n ≠ 1) (a b : Fin 3) :
    (braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) [0, 1, 0]).mulVec (Pi.single (a, b) 1) =
      if a = b then (s : K) ^ 2 • Pi.single (a, b) 1
      else if a < b then
        (s : K)⁻¹ • Pi.single (b, a) 1 + ((s : K) ^ 2 - ((s : K) ^ 4)⁻¹) • Pi.single (a, b) 1
      else (s : K)⁻¹ • Pi.single (b, a) 1 := by
  rw [braiding_vectorRep s hs hq, Matrix.mulVec_single_one]
  funext p
  obtain ⟨c, d⟩ := p
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

/-- A value over the rationals at `s = 2`, so `v = 8`, with nothing assumed: the braiding of the
vector module of quantum `sl₃` sends `e₀ ⊗ e₂` to `(1 / 2) e₂ ⊗ e₀ + (63 / 16) e₀ ⊗ e₂` and
`e₁ ⊗ e₁` to `4 e₁ ⊗ e₁`. -/
theorem braiding_vectorRep_two :
    (braiding (typeA 2) (Units.mk0 (2 : ℚ) two_ne_zero)
        (vectorRep (Units.mk0 (2 : ℚ) two_ne_zero) (by norm_num))
        (vectorRep (Units.mk0 (2 : ℚ) two_ne_zero) (by norm_num)) [0, 1, 0]).mulVec
          (Pi.single (0, 2) 1) =
      (1 / 2 : ℚ) • Pi.single (2, 0) 1 + (63 / 16 : ℚ) • Pi.single (0, 2) 1 ∧
    (braiding (typeA 2) (Units.mk0 (2 : ℚ) two_ne_zero)
        (vectorRep (Units.mk0 (2 : ℚ) two_ne_zero) (by norm_num))
        (vectorRep (Units.mk0 (2 : ℚ) two_ne_zero) (by norm_num)) [0, 1, 0]).mulVec
          (Pi.single (1, 1) 1) =
      (4 : ℚ) • Pi.single (1, 1) 1 := by
  have hq : ∀ n : ℕ, n ≠ 0 → ((Units.mk0 (2 : ℚ) two_ne_zero) ^ (typeA 2).index) ^ n ≠ 1 := by
    intro n hn h
    rw [index_typeA_two] at h
    have h2 := congrArg (fun u : ℚˣ => (u : ℚ)) h
    simp only [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Units.val_one] at h2
    have h3 : ((2 : ℚ) ^ (3 : ℤ)) ^ n = 8 ^ n := by norm_num
    rw [h3] at h2
    have h4 : (1 : ℚ) < 8 ^ n := one_lt_pow₀ (by norm_num) hn
    linarith
  refine ⟨?_, ?_⟩
  · rw [braiding_vectorRep_mulVec_basis _ _ hq, if_neg (by decide), if_pos (by decide)]
    norm_num
  · rw [braiding_vectorRep_mulVec_basis _ _ hq, if_pos rfl]
    norm_num

/-- The Hecke relation of the braiding `c` of the vector module of quantum `sl₃`:
`(c - s²) (c + s⁻⁴) = 0`; the eigenvalues are `s²` on the symmetric square and `-s⁻⁴` on the
exterior square. -/
theorem braiding_vectorRep_hecke (hs : (s : K) ^ 6 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 2).index) ^ n ≠ 1) :
    (braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) [0, 1, 0] - (s : K) ^ 2 • 1) *
      (braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) [0, 1, 0] +
        ((s : K) ^ 4)⁻¹ • 1) = 0 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_vectorRep s hs hq]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.one_apply] <;>
    field_simp <;> ring

/-- The braiding of the vector module of quantum `sl₃` along the reduced word `0, 1, 0`
commutes with the action of the generators `E_i` on the tensor square, through the coproduct
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem braiding_vectorRep_comm_tensorE (hs : (s : K) ^ 6 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 2).index) ^ n ≠ 1) (i : Fin 2) :
    braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) [0, 1, 0] *
        tensorE (typeA 2) s (vectorRep s hs) i =
      tensorE (typeA 2) s (vectorRep s hs) i *
        braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) [0, 1, 0] := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_vectorRep s hs hq, tensorE, vectorRep_E, vectorRep_K_single, index_typeA_two]
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [diagSwap_mul_apply, mul_diagSwap_apply]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.kroneckerMap_apply, Sl3Vector.E, Sl3Vector.K] <;> field_simp <;> ring

/-- The braiding of the vector module of quantum `sl₃` along the reduced word `0, 1, 0`
commutes with the action of the generators `F_i` on the tensor square, through the coproduct
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem braiding_vectorRep_comm_tensorF (hs : (s : K) ^ 6 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 2).index) ^ n ≠ 1) (i : Fin 2) :
    braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) [0, 1, 0] *
        tensorF (typeA 2) s (vectorRep s hs) i =
      tensorF (typeA 2) s (vectorRep s hs) i *
        braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) [0, 1, 0] := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_vectorRep s hs hq, tensorF, vectorRep_F, vectorRep_K_neg_single, index_typeA_two]
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [diagSwap_mul_apply, mul_diagSwap_apply]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.kroneckerMap_apply, Sl3Vector.F, Sl3Vector.Kinv] <;> field_simp <;> ring

end Sl3

/-! ### Quantum `sl₂`, the module of dimension `3`: second divided powers -/

section Sl2Three

open CartanDatum

variable {K : Type*} [Field K] (s : Kˣ)

/-- **Divided powers.**  The braiding of the module `QuantumInvariant.weylRep s 2` of dimension
`3` of quantum `sl₂` with itself, along the longest word `[0]`, on the basis `e_a ⊗ e_b` (weights
`2, 0, -2`), when `v = s ^ 2` is not a root of unity.  Here `E^(2) e_2 = e_0` and
`F^(2) e_0 = e_2` do not vanish: the image of `e_0 ⊗ e_2` has the term
`v⁻¹ (v - v⁻¹) (v² - v⁻²) e_0 ⊗ e_2` of the second divided powers; with the ordinary squares
`E²`, `F²` in their place the coefficient would be `(v + v⁻¹)²` times as large. -/
theorem braiding_weylRep_two_mulVec_basis (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (0, 0) 1) =
        (s : K) ^ 4 • Pi.single (0, 0) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (1, 0) 1) =
        Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (0, 1) 1) =
        Pi.single (1, 0) 1 + ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹) • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (2, 0) 1) =
        ((s : K) ^ 4)⁻¹ • Pi.single (0, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (1, 1) 1) =
        Pi.single (1, 1) 1 +
          (((s : K) ^ 4)⁻¹ * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹) * ((s : K) ^ 2 + ((s : K) ^ 2)⁻¹)) •
            Pi.single (0, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (0, 2) 1) =
        ((s : K) ^ 4)⁻¹ • Pi.single (2, 0) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (1, 1) 1 +
          (((s : K) ^ 2)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹)) •
            Pi.single (0, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (2, 1) 1) =
        Pi.single (1, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (1, 2) 1) =
        Pi.single (2, 1) 1 + ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹) • Pi.single (1, 2) 1 ∧
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0]).mulVec (Pi.single (2, 2) 1) =
        (s : K) ^ 4 • Pi.single (2, 2) 1 :=
  QuantumGroup.braiding_weylRep_two_mulVec_single s hs hq

/-- The value over the rationals at `s = 2`, so `v = 4`, with nothing assumed: the braiding of
the module of dimension `3` of quantum `sl₂` sends `e₀ ⊗ e₂` to
`(1 / 16) e₂ ⊗ e₀ + (15 / 4) e₁ ⊗ e₁ + (3825 / 256) e₀ ⊗ e₂`. -/
theorem braiding_weylRep_two_at_two :
    (braiding (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero)
        (weylRep (Units.mk0 (2 : ℚ) two_ne_zero) 2 (by norm_num))
        (weylRep (Units.mk0 (2 : ℚ) two_ne_zero) 2 (by norm_num)) [0]).mulVec
          (Pi.single (0, 2) 1) =
      (1 / 16 : ℚ) • Pi.single (2, 0) 1 + (15 / 4 : ℚ) • Pi.single (1, 1) 1 +
        (3825 / 256 : ℚ) • Pi.single (0, 2) 1 := by
  have hq := rat_two_zpow_pow_ne_one (D := (typeA 1).index) (by rw [index_typeA_one]; norm_num)
  rw [(QuantumGroup.braiding_weylRep_two_mulVec_single _ _ hq).2.2.2.2.2.1]
  norm_num

/-- The cubic relation of the braiding `c` of the module of dimension `3` of quantum `sl₂`:
`(c - s⁴) (c + s⁻⁴) (c - s⁻⁸) = 0`.  With `v = s ^ 2` the eigenvalues are `v²`, `-v⁻²`, `v⁻⁴`, on
the summands of dimensions `5`, `3`, `1` of the tensor square. -/
theorem braiding_weylRep_two_cubic (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] - (s : K) ^ 4 • 1) *
      (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] + ((s : K) ^ 4)⁻¹ • 1) *
        (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] - ((s : K) ^ 8)⁻¹ • 1) = 0 :=
  QuantumGroup.braiding_weylRep_two_cubic s hs hq

/-- The braiding of the module of dimension `3` of quantum `sl₂` along the longest word commutes
with the action of `E` and of `F` on the tensor square, through the coproduct
`Δ E = E ⊗ 1 + K ⊗ E`, `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem braiding_weylRep_two_comm (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] *
        tensorE (typeA 1) s (weylRep s 2 hs) 0 =
      tensorE (typeA 1) s (weylRep s 2 hs) 0 *
        braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] ∧
    braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] *
        tensorF (typeA 1) s (weylRep s 2 hs) 0 =
      tensorF (typeA 1) s (weylRep s 2 hs) 0 *
        braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 2 hs) [0] :=
  ⟨braiding_weylRep_two_comm_tensorE s hs hq, braiding_weylRep_two_comm_tensorF s hs hq⟩

end Sl2Three

/-! ### Quantum `sl₂`: two different modules -/

section Sl2Mixed

open CartanDatum

open scoped Kronecker

variable {K : Type*} [Field K] (s : Kˣ)

/-- **Two different modules.**  The braiding `V ⊗ W → W ⊗ V` of the module `V` of dimension `2`
of quantum `sl₂` (basis `e_0, e_1`, weights `1, -1`) with the module `W` of dimension `3` (basis
`e_0, e_1, e_2`, weights `2, 0, -2`), along the longest word `[0]`, when `v = s ^ 2` is not a
root of unity.  The lowering operator acts on the first factor and the raising operator on the
second: `e_0 ⊗ e_2 ↦ s⁻² e_2 ⊗ e_0 + (s² - s⁻²) e_1 ⊗ e_1`, while `e_1 ⊗ e_0 ↦ s⁻² e_0 ⊗ e_1`. -/
theorem braiding_weylRep_one_weylRep_two_mulVec_basis (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec
        (Pi.single ((0 : Fin 2), (0 : Fin 3)) 1) =
      (s : K) ^ 2 • Pi.single ((0 : Fin 3), (0 : Fin 2)) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec
        (Pi.single ((0 : Fin 2), (1 : Fin 3)) 1) =
      Pi.single ((1 : Fin 3), (0 : Fin 2)) 1 +
        (((s : K) ^ 2)⁻¹ * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹)) •
          Pi.single ((0 : Fin 3), (1 : Fin 2)) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec
        (Pi.single ((0 : Fin 2), (2 : Fin 3)) 1) =
      ((s : K) ^ 2)⁻¹ • Pi.single ((2 : Fin 3), (0 : Fin 2)) 1 +
        ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single ((1 : Fin 3), (1 : Fin 2)) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec
        (Pi.single ((1 : Fin 2), (0 : Fin 3)) 1) =
      ((s : K) ^ 2)⁻¹ • Pi.single ((0 : Fin 3), (1 : Fin 2)) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec
        (Pi.single ((1 : Fin 2), (1 : Fin 3)) 1) =
      Pi.single ((1 : Fin 3), (1 : Fin 2)) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0]).mulVec
        (Pi.single ((1 : Fin 2), (2 : Fin 3)) 1) =
      (s : K) ^ 2 • Pi.single ((2 : Fin 3), (1 : Fin 2)) 1 :=
  QuantumGroup.braiding_weylRep_one_weylRep_two_mulVec_single s hs hq

/-- The values over the rationals at `s = 2`, with nothing assumed: the braiding `V ⊗ W → W ⊗ V`
of the modules of dimensions `2` and `3` of quantum `sl₂` sends `e₀ ⊗ e₂` to
`(1 / 4) e₂ ⊗ e₀ + (15 / 4) e₁ ⊗ e₁`, and the braiding `W ⊗ V → V ⊗ W` sends `e₁ ⊗ e₁` to
`e₁ ⊗ e₁ + (255 / 64) e₀ ⊗ e₂`. -/
theorem braiding_weylRep_one_weylRep_two_at_two :
    (braiding (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero)
        (weylRep (Units.mk0 (2 : ℚ) two_ne_zero) 1 (by norm_num))
        (weylRep (Units.mk0 (2 : ℚ) two_ne_zero) 2 (by norm_num)) [0]).mulVec
          (Pi.single ((0 : Fin 2), (2 : Fin 3)) 1) =
      (1 / 4 : ℚ) • Pi.single ((2 : Fin 3), (0 : Fin 2)) 1 +
        (15 / 4 : ℚ) • Pi.single ((1 : Fin 3), (1 : Fin 2)) 1 ∧
    (braiding (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero)
        (weylRep (Units.mk0 (2 : ℚ) two_ne_zero) 2 (by norm_num))
        (weylRep (Units.mk0 (2 : ℚ) two_ne_zero) 1 (by norm_num)) [0]).mulVec
          (Pi.single ((1 : Fin 3), (1 : Fin 2)) 1) =
      Pi.single ((1 : Fin 2), (1 : Fin 3)) 1 +
        (255 / 64 : ℚ) • Pi.single ((0 : Fin 2), (2 : Fin 3)) 1 := by
  have hq := rat_two_zpow_pow_ne_one (D := (typeA 1).index) (by rw [index_typeA_one]; norm_num)
  refine ⟨?_, ?_⟩
  · rw [(QuantumGroup.braiding_weylRep_one_weylRep_two_mulVec_single _ _ hq).2.2.1]
    norm_num
  · rw [(QuantumGroup.braiding_weylRep_two_weylRep_one_mulVec_single _ _ hq).2.2.2.1]
    norm_num

/-- The braiding `c : V ⊗ W → W ⊗ V` of the modules of dimensions `2` and `3` of quantum `sl₂`
is a map of modules: it intertwines the actions of `E` and of `F` on `V ⊗ W` and on `W ⊗ V`,
through the coproduct `Δ E = E ⊗ 1 + K ⊗ E`, `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem braiding_weylRep_one_weylRep_two_comm (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] *
        (weylRep s 1 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ⊗ₖ
            (1 : Matrix (Fin 3) (Fin 3) K) +
          weylRep s 1 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              (Finsupp.single 0 1)) ⊗ₖ
            weylRep s 2 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0)) =
      (weylRep s 2 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) K) +
          weylRep s 2 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              (Finsupp.single 0 1)) ⊗ₖ
            weylRep s 1 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0)) *
        braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] ∧
    braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] *
        (weylRep s 1 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ⊗ₖ
            weylRep s 2 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              (-Finsupp.single 0 1)) +
          (1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ
            weylRep s 2 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0)) =
      (weylRep s 2 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ⊗ₖ
            weylRep s 1 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              (-Finsupp.single 0 1)) +
          (1 : Matrix (Fin 3) (Fin 3) K) ⊗ₖ
            weylRep s 1 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0)) *
        braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] :=
  ⟨braiding_weylRep_one_weylRep_two_comm_E s hs hq,
    braiding_weylRep_one_weylRep_two_comm_F s hs hq⟩

/-- The double braiding `V ⊗ W → W ⊗ V → V ⊗ W` of the modules of dimensions `2` and `3` of
quantum `sl₂` satisfies `(c' c - s⁴) (c' c - s⁻⁸) = 0`: its eigenvalues are the quotients
`θ_4 / (θ_2 θ_3)` and `θ_2 / (θ_2 θ_3)` of the twists `θ_(n + 1) = s ^ (n (n + 2))` of the
modules of dimension `n + 1`, on the summands of dimensions `4` and `2` of `V ⊗ W`. -/
theorem braiding_weylRep_two_weylRep_one_mul (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0] *
        braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] - (s : K) ^ 4 • 1) *
      (braiding (typeA 1) s (weylRep s 2 hs) (weylRep s 1 hs) [0] *
        braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 2 hs) [0] - ((s : K) ^ 8)⁻¹ • 1) = 0 :=
  QuantumGroup.braiding_weylRep_two_weylRep_one_mul s hs hq

end Sl2Mixed

/-! ### Quantum `sl₂`: a module and a direct sum -/

section Sl2Sum

open CartanDatum

variable {K : Type*} [Field K] (s : Kˣ)

/-- Two different modules of quantum `sl₂`: the module `V₁` of dimension `2` with the basis `e₀`,
`e₁` and the sum `W = V₁ ⊕ V₀` with the trivial module, of dimension `3`, with the basis `f₀`,
`f₁` of `V₁` and `f₂` of `V₀` (`v = s ^ 2` not a root of unity).  Along the longest word `[0]`
the braiding `V₁ ⊗ W → W ⊗ V₁` is `e₀ ⊗ f₁ ↦ s⁻¹ f₁ ⊗ e₀ + (s - s⁻³) f₀ ⊗ e₁`,
`e₁ ⊗ f₀ ↦ s⁻¹ f₀ ⊗ e₁`, `e₀ ⊗ f₀ ↦ s f₀ ⊗ e₀`, `e₁ ⊗ f₁ ↦ s f₁ ⊗ e₁`, and the flip
`e_a ⊗ f₂ ↦ f₂ ⊗ e_a` on the tensors with the invariant vector. -/
theorem braiding_weylRep_one_twoColourRep_mulVec_basis (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (weylRep s 1 hs) (twoColourRep s hs) [0]).mulVec
        (Pi.single (0, 1) 1) =
      ((s⁻¹ : Kˣ) : K) • Pi.single (1, 0) 1 +
        ((s : K) - ((s ^ (-3 : ℤ) : Kˣ) : K)) • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (twoColourRep s hs) [0]).mulVec
        (Pi.single (1, 0) 1) = ((s⁻¹ : Kˣ) : K) • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (twoColourRep s hs) [0]).mulVec
        (Pi.single (0, 0) 1) = (s : K) • Pi.single (0, 0) 1 ∧
    (braiding (typeA 1) s (weylRep s 1 hs) (twoColourRep s hs) [0]).mulVec
        (Pi.single (1, 1) 1) = (s : K) • Pi.single (1, 1) 1 ∧
    ∀ a : Fin 2, (braiding (typeA 1) s (weylRep s 1 hs) (twoColourRep s hs) [0]).mulVec
        (Pi.single (a, 2) 1) = Pi.single (2, a) 1 := by
  rw [braiding_typeA_one_twoColourRep_singleton s hs (weylRep_one_F s hs 0)
    (weylRep_one_K s hs) hq]
  refine ⟨?_, ?_, ?_, ?_, fun a => ?_⟩
  · funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        Pi.single_apply, Prod.ext_iff, twoColourBasisWeight, sl2BasisWeight]
  · funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        Pi.single_apply, Prod.ext_iff, twoColourBasisWeight, sl2BasisWeight]
  · funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        Pi.single_apply, Prod.ext_iff, twoColourBasisWeight, sl2BasisWeight]
  · funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        Pi.single_apply, Prod.ext_iff, twoColourBasisWeight, sl2BasisWeight]
  · funext p
    obtain ⟨c, b⟩ := p
    fin_cases a <;> fin_cases c <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        Pi.single_apply, Prod.ext_iff, twoColourBasisWeight, sl2BasisWeight]

/-- The braiding in the other order, `W ⊗ V₁ → V₁ ⊗ W` for `W = V₁ ⊕ V₀`:
`f₀ ⊗ e₁ ↦ s⁻¹ e₁ ⊗ f₀ + (s - s⁻³) e₀ ⊗ f₁`, `f₁ ⊗ e₀ ↦ s⁻¹ e₀ ⊗ f₁`, and the flip
`f₂ ⊗ e_a ↦ e_a ⊗ f₂` on the tensors with the invariant vector. -/
theorem braiding_twoColourRep_weylRep_one_mulVec_basis (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s (twoColourRep s hs) (weylRep s 1 hs) [0]).mulVec
        (Pi.single (0, 1) 1) =
      ((s⁻¹ : Kˣ) : K) • Pi.single (1, 0) 1 +
        ((s : K) - ((s ^ (-3 : ℤ) : Kˣ) : K)) • Pi.single (0, 1) 1 ∧
    (braiding (typeA 1) s (twoColourRep s hs) (weylRep s 1 hs) [0]).mulVec
        (Pi.single (1, 0) 1) = ((s⁻¹ : Kˣ) : K) • Pi.single (0, 1) 1 ∧
    ∀ a : Fin 2, (braiding (typeA 1) s (twoColourRep s hs) (weylRep s 1 hs) [0]).mulVec
        (Pi.single (2, a) 1) = Pi.single (a, 2) 1 := by
  rw [braiding_twoColourRep_typeA_one_singleton s hs (weylRep_one_E s hs 0)
    (weylRep_one_K s hs) hq]
  refine ⟨?_, ?_, fun a => ?_⟩
  · funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Pi.single_apply, Prod.ext_iff, twoColourBasisWeight, sl2BasisWeight]
  · funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Pi.single_apply, Prod.ext_iff, twoColourBasisWeight, sl2BasisWeight]
  · funext p
    obtain ⟨c, b⟩ := p
    fin_cases a <;> fin_cases c <;> fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Pi.single_apply, Prod.ext_iff, twoColourBasisWeight, sl2BasisWeight]

/-- The braiding is natural in the second module, seen on the inclusion of `V₁` into
`W = V₁ ⊕ V₀`: on the tensors `e_a ⊗ f_b` with `f_b` in the summand `V₁` the braiding of `V₁`
and `W` is the braiding of `V₁` with itself followed by the inclusion, and its image has no
component along `f₂ ⊗ e`. -/
theorem braiding_weylRep_one_twoColourRep_castSucc (hs : (s : K) ^ 4 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) (a b b' : Fin 2) :
    (∀ a' : Fin 2, braiding (typeA 1) s (weylRep s 1 hs) (twoColourRep s hs) [0]
        (a'.castSucc, b') (a, b.castSucc) =
      braiding (typeA 1) s (weylRep s 1 hs) (weylRep s 1 hs) [0] (a', b') (a, b)) ∧
    braiding (typeA 1) s (weylRep s 1 hs) (twoColourRep s hs) [0] (2, b') (a, b.castSucc) =
      0 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_typeA_one_twoColourRep_singleton s hs (weylRep_one_F s hs 0)
    (weylRep_one_K s hs) hq, braiding_typeA_one_singleton (weylRep_one_E s hs 0)
    (weylRep_one_F s hs 0) (weylRep_one_K s hs) hq]
  refine ⟨fun a' => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp [twoColourBasisWeight, sl2BasisWeight, zpow_neg]
    all_goals field_simp
  · fin_cases a <;> fin_cases b <;> fin_cases b' <;>
      simp [twoColourBasisWeight, sl2BasisWeight]

end Sl2Sum

/-! ### Type `B₂`, the spin module: symmetrizers -/

section B2Spin

open CartanDatum

variable {K : Type*} [Field K] (s : Kˣ)

/-- **Two root lengths.**  The braiding of the spin module `QuantumInvariant.spinRep s` of the
quantum group of type `B₂`, of dimension `4`, with itself, along the reduced word `0, 1, 0, 1` of
the longest element, on the basis `e_a ⊗ e_b` (weights `(1, 0)`, `(-1, 1)`, `(1, -1)`, `(-1, 0)`
in the fundamental weights), when `v = s ^ 2` is not a root of unity.  The simple root `α_0` is
short and `α_1` is long, with parameters `v_0 = v` and `v_1 = v²`: the factor of `α_1` gives the
coefficient `v⁻¹ (v² - v⁻²)` of `e_1 ⊗ e_2` in the image of `e_1 ⊗ e_2`, which would be
`v⁻¹ (v - v⁻¹)` if both parameters were `v`. -/
theorem braiding_spinRep_mulVec_basis (hs : (s : K) ^ 8 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) :
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (0, 0) 1) =
        (s : K) ^ 2 • Pi.single (0, 0) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (0, 1) 1) =
        Pi.single (1, 0) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (0, 1) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (0, 2) 1) =
        Pi.single (2, 0) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (0, 2) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (0, 3) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (3, 0) 1 +
          (((s : K) ^ 2)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹)) • Pi.single (2, 1) 1 +
          (-(((s : K) ^ 6)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹))) • Pi.single (1, 2) 1 +
          (((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) * (1 + ((s : K) ^ 8)⁻¹)) • Pi.single (0, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (1, 0) 1) =
        Pi.single (0, 1) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (1, 1) 1) =
        (s : K) ^ 2 • Pi.single (1, 1) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (1, 2) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (2, 1) 1 +
          (((s : K) ^ 2)⁻¹ * ((s : K) ^ 4 - ((s : K) ^ 4)⁻¹)) • Pi.single (1, 2) 1 +
          (-(((s : K) ^ 6)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹))) • Pi.single (0, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (1, 3) 1) =
        Pi.single (3, 1) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (1, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (2, 0) 1) =
        Pi.single (0, 2) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (2, 1) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (1, 2) 1 +
          (((s : K) ^ 2)⁻¹ * ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹)) • Pi.single (0, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (2, 2) 1) =
        (s : K) ^ 2 • Pi.single (2, 2) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (2, 3) 1) =
        Pi.single (3, 2) 1 +
          ((s : K) ^ 2 - ((s : K) ^ 2)⁻¹) • Pi.single (2, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (3, 0) 1) =
        ((s : K) ^ 2)⁻¹ • Pi.single (0, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (3, 1) 1) =
        Pi.single (1, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (3, 2) 1) =
        Pi.single (2, 3) 1 ∧
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1]).mulVec (Pi.single (3, 3) 1) =
        (s : K) ^ 2 • Pi.single (3, 3) 1 :=
  QuantumGroup.braiding_spinRep_mulVec_single s hs hq

/-- The value over the rationals at `s = 2`, so `v = 4`, with nothing assumed: the braiding of
the spin module of type `B₂` sends `e₁ ⊗ e₂` to
`(1 / 4) e₂ ⊗ e₁ + (255 / 64) e₁ ⊗ e₂ - (15 / 256) e₀ ⊗ e₃`. -/
theorem braiding_spinRep_at_two :
    (braiding typeB2 (Units.mk0 (2 : ℚ) two_ne_zero)
        (spinRep (Units.mk0 (2 : ℚ) two_ne_zero) (by norm_num))
        (spinRep (Units.mk0 (2 : ℚ) two_ne_zero) (by norm_num)) [0, 1, 0, 1]).mulVec
          (Pi.single (1, 2) 1) =
      (1 / 4 : ℚ) • Pi.single (2, 1) 1 + (255 / 64 : ℚ) • Pi.single (1, 2) 1 +
        (-(15 / 256) : ℚ) • Pi.single (0, 3) 1 := by
  have hq := rat_two_zpow_pow_ne_one (D := typeB2.index) (by rw [index_typeB2]; norm_num)
  rw [(QuantumGroup.braiding_spinRep_mulVec_single _ _ hq).2.2.2.2.2.2.1]
  norm_num

/-- The cubic relation of the braiding `c` of the spin module of type `B₂`:
`(c - s²) (c + s⁻²) (c + s⁻¹⁰) = 0`.  With `v = s ^ 2` the eigenvalues are `v`, `-v⁻¹`, `-v⁻⁵`,
on the summands of dimensions `10`, `5`, `1` of the tensor square. -/
theorem braiding_spinRep_cubic (hs : (s : K) ^ 8 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) :
    (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] - (s : K) ^ 2 • 1) *
      (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] + ((s : K) ^ 2)⁻¹ • 1) *
        (braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] + ((s : K) ^ 10)⁻¹ • 1) =
      0 :=
  QuantumGroup.braiding_spinRep_cubic s hs hq

/-- The braiding of the spin module of type `B₂` along the reduced word `0, 1, 0, 1` commutes
with the action of the generators `E_i` and `F_i` on the tensor square, through the coproduct
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem braiding_spinRep_comm (hs : (s : K) ^ 8 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ typeB2.index) ^ n ≠ 1) (i : Fin 2) :
    braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] *
        tensorE typeB2 s (spinRep s hs) i =
      tensorE typeB2 s (spinRep s hs) i *
        braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] ∧
    braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] *
        tensorF typeB2 s (spinRep s hs) i =
      tensorF typeB2 s (spinRep s hs) i *
        braiding typeB2 s (spinRep s hs) (spinRep s hs) [0, 1, 0, 1] :=
  ⟨braiding_spinRep_comm_tensorE s hs hq i, braiding_spinRep_comm_tensorF s hs hq i⟩

end B2Spin

/-! ### Independence of the reduced word -/

section WordIndependence

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- **The braiding does not depend on the reduced word.**  When the parameter is not a root of
unity, the braidings of a sum of highest weight modules along any two reduced words of the
longest element are equal: the product formula does not depend on the longest reduced sequence
along which it is written. -/
theorem braiding_eq_of_isLongestWord (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (col : ι → I → ℤ) (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    braiding C s ρ ρ w = braiding C s ρ ρ w' :=
  IsBraiding.unique C s ρ hq col hρ (isBraiding_braiding C s hq ρ col hρ w hw)
    (isBraiding_braiding C s hq ρ col hρ w' hw')

open CartanDatum in
/-- The other reduced word of the longest element in type `A₂`. -/
theorem isLongestWord_typeA_two_one_zero_one : (typeA 2).IsLongestWord [1, 0, 1] :=
  RankTwo.isLongestWord_of_forall _ _ (RankTwo.isReducedWord_of_forall _ _ (by decide)) (by decide)

open CartanDatum in
/-- Rank two, the two reduced words of the longest element: the braiding of the vector module
of quantum `sl₃` along the word `1, 0, 1`, whose factors are those of the roots `α₁`,
`α₀ + α₁`, `α₀`, is the braiding along the word `0, 1, 0`, when `v = s ^ 3` is not a root of
unity. -/
theorem braiding_vectorRep_one_zero_one (hs : (s : K) ^ 6 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 2).index) ^ n ≠ 1) :
    braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) [1, 0, 1] =
      braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) [0, 1, 0] := by
  refine braiding_eq_of_isLongestWord (typeA 2) s _ hq (fun _ => ![1, 0])
    ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨Pi.single 0 1, ?_, fun b h => absurd rfl h,
      isWeightVector_single_vectorRep s _ 0, isSingular_single_vectorRep s _⟩,
      fun y hy _ t _ => exists_vectorRep_mulVec_eq s _ y hy t⟩⟩
    isLongestWord_typeA_two_one_zero_one isLongestWord_typeA_two
  exact fun h => one_ne_zero (α := K) (by simpa using congrFun h 0)

/-- **The braiding of two modules does not depend on the reduced word.**  When the parameter is
not a root of unity, the braidings `V ⊗ W → W ⊗ V` of two sums of highest weight modules, which
may be different, along any two reduced words of the longest element are equal. -/
theorem braiding_eq_of_isLongestWord_of_isHighestWeightSum {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (col : ι → I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (col' : ι' → I → ℤ)
    (hρ' : IsLinkValue.IsHighestWeightSum C s ρ' col') {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    braiding C s ρ ρ' w = braiding C s ρ ρ' w' :=
  braiding_eq_of_isLongestWord_of_iSup_weightVectors C s ρ ρ' hq
    (hρ.iSup_weightVectors_eq_top hq) col' hρ' hw hw'

open CartanDatum in
/-- Rank two, two different modules and the two reduced words of the longest element: the
braiding of the sum `V ⊕ V` of two copies of the vector module of quantum `sl₃`, a module of
dimension `6` in which the highest weight occurs twice, with `V` along the word `1, 0, 1` is
the braiding along the word `0, 1, 0`, when `v = s ^ 3` is not a root of unity. -/
theorem braiding_sumRep_vectorRep_one_zero_one (hs : (s : K) ^ 6 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 2).index) ^ n ≠ 1) :
    braiding (typeA 2) s (sumRep (typeA 2) s (vectorRep s hs) (vectorRep s hs)) (vectorRep s hs)
        [1, 0, 1] =
      braiding (typeA 2) s (sumRep (typeA 2) s (vectorRep s hs) (vectorRep s hs))
        (vectorRep s hs) [0, 1, 0] := by
  have hV : IsLinkValue.IsHighestWeightSum (typeA 2) s (vectorRep s hs) fun _ => ![1, 0] :=
    ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨Pi.single 0 1,
      fun h => one_ne_zero (α := K) (by simpa using congrFun h 0), fun b h => absurd rfl h,
      isWeightVector_single_vectorRep s _ 0, isSingular_single_vectorRep s _⟩,
      fun y hy _ t _ => exists_vectorRep_mulVec_eq s _ y hy t⟩⟩
  have hW := hV.iSup_weightVectors_eq_top hq
  exact braiding_eq_of_isLongestWord_of_iSup_weightVectors (typeA 2) s _ _ hq
    (iSup_weightVectors_sumRep hW hW) _ hV isLongestWord_typeA_two_one_zero_one
    isLongestWord_typeA_two

end WordIndependence

section RMatrixBraidingLink

open Sl2Braiding

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- Link with the braiding given by its properties, `QuantumGroup.IsRMatrixBraiding`, which is
stated for the opposite coproduct `Δ E = E ⊗ K + 1 ⊗ E` and for modules rather than matrices.
Let `s` be no root of unity and take the matrix of the braiding of the module of dimension `2`
of quantum `sl₂` along the longest word `[0]`, conjugated by the exchange of the factors.  The
linear map with this matrix in the basis `e_i ⊗ e_j` of the tensor square of the two-dimensional
module is the braiding given by the universal R-matrix in the sense of that predicate. -/
theorem isRMatrixBraiding_flip_braiding_weylRep_one (hs4 : (s : k) ^ 4 ≠ 1) :
    IsRMatrixBraiding datum s
      (((basis s hs).tensorProduct (basis s hs)).constr k fun p =>
        ∑ q : Fin 2 × Fin 2,
          braiding (CartanDatum.typeA 1) s (QuantumInvariant.weylRep s 1 hs4)
              (QuantumInvariant.weylRep s 1 hs4) [0] (q.2, q.1) (p.2, p.1) •
            e s hs q.1 ⊗ₜ[k] e s hs q.2) := by
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ (CartanDatum.typeA 1).index) ^ n ≠ 1 := by
    intro n hn
    rw [QuantumInvariant.index_typeA_one]
    intro h
    exact hs (2 * n) (by omega) (by rw [pow_mul]; exact h)
  have h : (((basis s hs).tensorProduct (basis s hs)).constr k fun p =>
      ∑ q : Fin 2 × Fin 2,
        braiding (CartanDatum.typeA 1) s (QuantumInvariant.weylRep s 1 hs4)
            (QuantumInvariant.weylRep s 1 hs4) [0] (q.2, q.1) (p.2, p.1) •
          e s hs q.1 ⊗ₜ[k] e s hs q.2) = braid s hs := by
    unfold braid
    congr 1
    funext p
    rw [braiding_typeA_one_singleton (QuantumInvariant.weylRep_one_E s hs4 0)
      (QuantumInvariant.weylRep_one_F s hs4 0) (QuantumInvariant.weylRep_one_K s hs4) hq]
    obtain ⟨a, b⟩ := p
    have hs0 : (s : k) ≠ 0 := s.ne_zero
    fin_cases a <;> fin_cases b <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [smul_smul]
    congr 1
    field_simp
  rw [h]
  exact RMatrixBraidingSanity.isRMatrixBraiding_braid s hs

end RMatrixBraidingLink

/-! ### The properties of a braiding -/

section GeneralModules

open scoped Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
  (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K)

/-- **The braiding is a homomorphism of modules.**  When the parameter is not a root of unity and
the modules `V` and `W` are the sums of their weight spaces, the braiding `V ⊗ W → W ⊗ V` along a
reduced word of the longest element carries the action of the quantum group on `V ⊗ W` to the one
on `W ⊗ V`, for the coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`,
`Δ K_γ = K_γ ⊗ K_γ`. -/
theorem braiding_mul_tensor_E_F_K (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤) {w : List I}
    (hw : C.IsLongestWord w) :
    (∀ i, braiding C s ρ ρ' w *
        (ρ (Uq.E K _ _ i) ⊗ₖ (1 : Matrix ι' ι' K) +
          ρ (Uq.K K _ _ (Finsupp.single i 1)) ⊗ₖ ρ' (Uq.E K _ _ i)) =
      (ρ' (Uq.E K _ _ i) ⊗ₖ (1 : Matrix ι ι K) +
          ρ' (Uq.K K _ _ (Finsupp.single i 1)) ⊗ₖ ρ (Uq.E K _ _ i)) * braiding C s ρ ρ' w) ∧
    (∀ i, braiding C s ρ ρ' w *
        (ρ (Uq.F K _ _ i) ⊗ₖ ρ' (Uq.K K _ _ (-Finsupp.single i 1)) +
          (1 : Matrix ι ι K) ⊗ₖ ρ' (Uq.F K _ _ i)) =
      (ρ' (Uq.F K _ _ i) ⊗ₖ ρ (Uq.K K _ _ (-Finsupp.single i 1)) +
          (1 : Matrix ι' ι' K) ⊗ₖ ρ (Uq.F K _ _ i)) * braiding C s ρ ρ' w) ∧
    ∀ γ, braiding C s ρ ρ' w * (ρ (Uq.K K _ _ γ) ⊗ₖ ρ' (Uq.K K _ _ γ)) =
      (ρ' (Uq.K K _ _ γ) ⊗ₖ ρ (Uq.K K _ _ γ)) * braiding C s ρ ρ' w := by
  have hbr := isBraiding_braiding_of_iSup_weightVectors hq (iSup_weightVectors_sumRep hW hW') hw
  refine ⟨fun i => ?_, braiding_mul_tensorF hq hW hW' hw, fun γ => ?_⟩
  · ext ⟨a', a⟩ ⟨b, b'⟩
    have h := congrFun (congrFun (hbr.1 i) (Sum.inr a', Sum.inl a)) (Sum.inl b, Sum.inr b')
    simp only [tensorE, Matrix.mul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, sumRep_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      braiding_sumRep_apply hq hW hW' hw] at h
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    exact h
  · ext ⟨a', a⟩ ⟨b, b'⟩
    have h := congrFun (congrFun (hbr.2.2.1 γ) (Sum.inr a', Sum.inl a)) (Sum.inl b, Sum.inr b')
    simp only [tensorK, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fintype.sum_sum_type, sumRep_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, braiding_sumRep_apply hq hW hW' hw] at h
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    exact h

/-- **The braiding is determined by its properties.**  When the parameter is not a root of unity,
the braiding of a sum of highest weight modules is the only matrix that commutes with the quantum
group and sends `x ⊗ y` to `v ^ (μ, ν) • y ⊗ x` for `x` of weight `μ` and `y` singular of weight
`ν`. -/
theorem isBraiding_iff_eq_braiding (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (col : ι → I → ℤ) (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {w : List I}
    (hw : C.IsLongestWord w) (c : Matrix (ι × ι) (ι × ι) K) :
    IsBraiding C s ρ c ↔ c = braiding C s ρ ρ w :=
  ⟨fun hc => hc.unique C s ρ hq col hρ (isBraiding_braiding C s hq ρ col hρ w hw),
    fun hc => hc ▸ isBraiding_braiding C s hq ρ col hρ w hw⟩

/-- **The Yang–Baxter equation.**  When the parameter is not a root of unity, the braiding `c` of
a sum `V` of highest weight modules satisfies
`(c ⊗ 1) (1 ⊗ c) (c ⊗ 1) = (1 ⊗ c) (c ⊗ 1) (1 ⊗ c)` on `V ⊗ V ⊗ V`. -/
theorem braiding_yangBaxter (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (col : ι → I → ℤ) (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) {w : List I}
    (hw : C.IsLongestWord w) {c₁₂ c₂₃ : Matrix ((ι × ι) × ι) ((ι × ι) × ι) K}
    (h₁₂ : c₁₂ = braiding C s ρ ρ w ⊗ₖ (1 : Matrix ι ι K))
    (h₂₃ : c₂₃ = ((1 : Matrix ι ι K) ⊗ₖ braiding C s ρ ρ w).submatrix (Equiv.prodAssoc ι ι ι)
      (Equiv.prodAssoc ι ι ι)) :
    c₁₂ * c₂₃ * c₁₂ = c₂₃ * c₁₂ * c₂₃ := by
  rw [h₁₂, h₂₃]
  exact (isBraiding_braiding C s hq ρ col hρ w hw).cube_yangBaxter hq col hρ

/-- **The reduced word is a harmless choice.**  Over an algebraically closed field in which
`2 ≠ 0` the braidings of any two modules along any two reduced words of the longest element are
equal, at every parameter. -/
theorem braiding_eq_of_isLongestWord_of_isAlgClosed [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    braiding C s ρ ρ' w = braiding C s ρ ρ' w' := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
  · rw [Subsingleton.elim w w']
  by_cases hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1
  · by_cases hW : ⨆ μ, weightVectors C s ρ μ = ⊤
    · by_cases hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤
      · exact QuantumGroup.braiding_eq_of_isLongestWord h2 hq hW hW' hw hw'
      · rw [braiding_eq_zero_of_not_directSum C s ρ ρ' (.inr fun h => hW' h.2),
          braiding_eq_zero_of_not_directSum C s ρ ρ' (.inr fun h => hW' h.2)]
    · rw [braiding_eq_zero_of_not_directSum C s ρ ρ' (.inl fun h => hW h.2),
        braiding_eq_zero_of_not_directSum C s ρ ρ' (.inl fun h => hW h.2)]
  · push Not at hq
    obtain ⟨n, hn, hn1⟩ := hq
    have h : ((s ^ C.index) ^ C.d i) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hn1, one_pow]
    rw [braiding_eq_zero_of_pow_eq_one C s ρ ρ' i hn h,
      braiding_eq_zero_of_pow_eq_one C s ρ ρ' i hn h]

end GeneralModules

end BraidingSanity
end QuantumGroup
