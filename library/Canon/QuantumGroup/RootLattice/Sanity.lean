import Canon.QuantumGroup.RootLattice
import Canon.QuantumGroup.CartanDatum.Sanity
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the root lattice datum

* The simple roots form a basis of the root lattice, and the pairing is the symmetrized Cartan
  matrix extended linearly.
* The pairings with the simple roots are the partial maps of exactly one bilinear form on the
  root lattice; it is symmetric, with `⟨α_i, α_j⟩ = d i * a i j` and `⟨α_i, α_i⟩ = 2 * d i`.
* The form has the properties of a Cartan datum: the square lengths are positive and even,
  distinct simple roots pair to nonpositive integers, and `2 ⟨α_i, α_j⟩ / ⟨α_i, α_i⟩ = a i j`.
* The form depends on the symmetrizers: multiplying them by `n` multiplies the form by `n`; the
  simple roots with symmetrizer `1` have square length `2`, and none is shorter.
* Values in types `A`, `B₂`, `G₂` and affine `A₁`; the short simple roots pair to `2` with
  themselves; the form is positive definite in types `B₂` and `G₂`, and is not in affine `A₁`.
* The root lattice is the universal lattice datum: it maps to every other one, compatibly with
  the pairings; for `𝔰𝔩₂` its image in the weight lattice `ℤ` is `2 ℤ`. It is determined up to a
  unique isomorphism by its simple roots forming a basis.
* The simply connected root datum in Lusztig's sense lives on the same group, with the basis
  vectors as simple coroots; it is the root lattice datum exactly for a symmetric Cartan datum.
* For a root system with a base, the root lattice is Mathlib's `RootPairing.rootSpan ℤ` with the
  invariant form.
-/

namespace QuantumGroup

namespace LatticeDatum

/-- The weight lattice datum of `𝔰𝔩₂`: the lattice is `ℤ`, the simple root is `2` and the pairing
with the simple root is the identity, so that `K_μ E = q ^ μ E K_μ`. -/
def sl2Weight : LatticeDatum (CartanDatum.aType 1) ℤ :=
  LatticeDatum.mk (fun _ => 2) (fun _ => AddMonoidHom.id ℤ) fun i j => by
    fin_cases i
    fin_cases j
    rfl

end LatticeDatum

namespace RootDatum

variable {I : Type*} (C : CartanDatum I)

/-! ### The root lattice -/

/-- The simple roots of the root lattice datum form a basis of the lattice. -/
theorem exists_basis_rootLattice_root :
    ∃ b : Module.Basis I ℤ (I →₀ ℤ), ⇑b = (rootLattice C).root :=
  ⟨Finsupp.basisSingleOne, Finsupp.coe_basisSingleOne⟩

/-- Every element of the root lattice is the combination of the simple roots with its
coefficients. -/
theorem rootLattice_sum_smul_root (γ : I →₀ ℤ) :
    (γ.sum fun i n => n • (rootLattice C).root i) = γ := by
  simp [rootLattice]

/-- On a multiple of a simple root the pairing with the `j`-th simple root is the multiple of
`i · j = d i * a i j`. -/
theorem rootLattice_pairing_single (i j : I) (n : ℤ) :
    (rootLattice C).pairing j (Finsupp.single i n) = n * C.pairing i j := by
  simp [rootLattice, CartanDatum.pairing]

/-- The pairing of the root lattice datum is the symmetrized Cartan matrix extended linearly:
`(γ, α_j) = ∑ i, γ i * (i · j)`. -/
theorem rootLattice_pairing_apply (j : I) (γ : I →₀ ℤ) :
    (rootLattice C).pairing j γ = γ.sum fun i n => n * C.pairing i j := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, hf, hg, Finsupp.sum_add_index'] <;> intros <;> ring
  | single i n => rw [rootLattice_pairing_single, Finsupp.sum_single_index (zero_mul _)]

/-- The simple roots pair by the symmetric integer pairing of the Cartan datum:
`⟨α_i, α_j⟩ = i · j`. -/
theorem rootLattice_pairing_root (i j : I) :
    (rootLattice C).pairing j ((rootLattice C).root i) = C.pairing i j :=
  (rootLattice C).pairing_root i j

/-- The pairing of two simple roots is symmetric: `⟨α_i, α_j⟩ = ⟨α_j, α_i⟩`. -/
theorem rootLattice_pairing_root_comm (i j : I) :
    (rootLattice C).pairing j ((rootLattice C).root i) =
      (rootLattice C).pairing i ((rootLattice C).root j) := by
  rw [rootLattice_pairing_root, rootLattice_pairing_root]
  exact C.symm i j

/-- A simple root has square length `⟨α_i, α_i⟩ = 2 * d i`; it is `2` exactly when the
symmetrizer `d i` is `1`. -/
theorem rootLattice_pairing_root_self (i : I) :
    (rootLattice C).pairing i ((rootLattice C).root i) = 2 * C.d i := by
  rw [rootLattice_pairing_root, CartanDatum.pairing, C.cartan_diag, mul_comm]

/-- The square length of a simple root is `2` exactly when its symmetrizer is `1`. -/
theorem rootLattice_pairing_root_self_eq_two_iff (i : I) :
    (rootLattice C).pairing i ((rootLattice C).root i) = 2 ↔ C.d i = 1 := by
  rw [rootLattice_pairing_root_self]
  constructor
  · intro h
    have h2 : (C.d i : ℤ) = 1 := by linarith
    exact_mod_cast h2
  · intro h
    rw [h]
    rfl

/-- The square length of a simple root is a positive even integer. -/
theorem rootLattice_pairing_root_self_pos (i : I) :
    0 < (rootLattice C).pairing i ((rootLattice C).root i) ∧
      Even ((rootLattice C).pairing i ((rootLattice C).root i)) := by
  rw [rootLattice_pairing_root_self]
  exact ⟨mul_pos two_pos (Int.natCast_pos.mpr (C.d_pos i)), even_two_mul _⟩

/-- Distinct simple roots pair to a nonpositive integer: `⟨α_i, α_j⟩ ≤ 0` for `i ≠ j`. -/
theorem rootLattice_pairing_root_nonpos (i j : I) (h : i ≠ j) :
    (rootLattice C).pairing j ((rootLattice C).root i) ≤ 0 := by
  rw [(rootLattice C).pairing_root]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (C.cartan_nonpos i j h)

/-- The Cartan matrix is recovered from the form: `2 * ⟨α_i, α_j⟩ = ⟨α_i, α_i⟩ * a i j`. -/
theorem rootLattice_two_mul_pairing_root (i j : I) :
    2 * (rootLattice C).pairing j ((rootLattice C).root i) =
      (rootLattice C).pairing i ((rootLattice C).root i) * C.cartan i j := by
  rw [rootLattice_pairing_root_self, (rootLattice C).pairing_root, mul_assoc]

/-- No simple root has square length smaller than `2`; so a simple root whose symmetrizer is `1`
is a shortest one, of square length `2`. -/
theorem two_le_rootLattice_pairing_root_self (i : I) :
    2 ≤ (rootLattice C).pairing i ((rootLattice C).root i) := by
  have h := C.d_pos i
  rw [rootLattice_pairing_root_self]
  omega

/-- The root lattice datum depends on the symmetrizers: for two Cartan data with the same Cartan
matrix whose symmetrizers differ by the factor `n`, the pairings differ by the factor `n`. -/
theorem rootLattice_pairing_eq_mul_of_d_eq_mul {C C' : CartanDatum I} (n : ℕ)
    (hc : C'.cartan = C.cartan) (hd : ∀ i, C'.d i = n * C.d i) (j : I) (γ : I →₀ ℤ) :
    (rootLattice C').pairing j γ = n * (rootLattice C).pairing j γ := by
  rw [rootLattice_pairing_apply, rootLattice_pairing_apply, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [CartanDatum.pairing, CartanDatum.pairing, hc, hd i]
  push_cast
  ring

/-- Type `A₁` with the symmetrizer `2` in place of `1`: the Cartan matrix is the same, but the
simple root has square length `4`, twice that of the form with short roots of square
length `2`. -/
theorem exists_rootLattice_pairing_root_self_eq_four :
    ∃ C' : CartanDatum (Fin 1), C'.cartan = (CartanDatum.aType 1).cartan ∧
      (rootLattice C').pairing 0 ((rootLattice C').root 0) = 4 ∧
      (rootLattice (CartanDatum.aType 1)).pairing 0
        ((rootLattice (CartanDatum.aType 1)).root 0) = 2 := by
  obtain ⟨C', hc, hd⟩ := (CartanDatum.aType 1).exists_d_eq_mul 2 two_pos
  refine ⟨C', hc, ?_, ?_⟩
  · rw [rootLattice_pairing_root_self, hd 0]
    rfl
  · rw [rootLattice_pairing_root_self]
    rfl

/-- The pairings with the simple roots are the partial maps of exactly one bilinear form on the
root lattice: there is a unique bilinear form `B` with `B μ α_j = pairing j μ` for all `j`
and `μ`. -/
theorem existsUnique_bilinForm_rootLattice :
    ∃! B : LinearMap.BilinForm ℤ (I →₀ ℤ),
      ∀ j μ, B μ ((rootLattice C).root j) = (rootLattice C).pairing j μ := by
  refine ⟨(Finsupp.linearCombination ℤ fun j =>
    ((rootLattice C).pairing j).toIntLinearMap).flip, fun j μ => ?_, fun B hB => ?_⟩
  · simp [rootLattice]
  · refine LinearMap.ext fun μ => Finsupp.lhom_ext fun j n => ?_
    have h : (Finsupp.single j n : I →₀ ℤ) = n • (rootLattice C).root j := by
      simp [rootLattice]
    rw [h, map_smul, map_smul, hB]
    simp [rootLattice]

/-- The bilinear form on the root lattice whose partial maps are the pairings with the simple
roots is symmetric, and its values on the simple roots are `⟨α_i, α_j⟩ = d i * a i j`. -/
theorem bilinForm_rootLattice_symm (B : LinearMap.BilinForm ℤ (I →₀ ℤ))
    (hB : ∀ j μ, B μ ((rootLattice C).root j) = (rootLattice C).pairing j μ) :
    (∀ μ ν, B μ ν = B ν μ) ∧
      ∀ i j, B ((rootLattice C).root i) ((rootLattice C).root j) = C.d i * C.cartan i j := by
  have h1 : ∀ i j, B ((rootLattice C).root i) ((rootLattice C).root j) =
      C.d i * C.cartan i j := fun i j => by
    rw [hB, (rootLattice C).pairing_root]
  refine ⟨fun μ ν => ?_, h1⟩
  have h2 : B = LinearMap.flip B := by
    refine LinearMap.ext_basis Finsupp.basisSingleOne Finsupp.basisSingleOne fun i j => ?_
    have hi : (Finsupp.basisSingleOne (R := ℤ) i : I →₀ ℤ) = (rootLattice C).root i := by
      simp [rootLattice]
    have hj : (Finsupp.basisSingleOne (R := ℤ) j : I →₀ ℤ) = (rootLattice C).root j := by
      simp [rootLattice]
    rw [LinearMap.flip_apply, hi, hj, h1, h1]
    exact C.symm i j
  exact (DFunLike.congr_fun (DFunLike.congr_fun h2 μ) ν).trans (LinearMap.flip_apply B ν μ)

/-- The root lattice is the universal root datum: for every root datum `R` of the same Cartan
datum there is exactly one additive map from the root lattice that sends each simple root to
the corresponding element `R.root i`. -/
theorem existsUnique_addMonoidHom_root {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) :
    ∃! φ : (I →₀ ℤ) →+ Λ, ∀ i, φ ((rootLattice C).root i) = R.root i := by
  refine ⟨Finsupp.liftAddHom fun i => zmultiplesHom Λ (R.root i), fun i => by simp [rootLattice],
    fun ψ hψ => ?_⟩
  refine Finsupp.addHom_ext fun i n => ?_
  have h : (Finsupp.single i n : I →₀ ℤ) = n • (rootLattice C).root i := by
    simp [rootLattice]
  rw [h, map_zsmul, map_zsmul, hψ]
  simp [rootLattice]

/-- An additive map from the root lattice that sends simple roots to the elements `R.root i` of a
root datum `R` carries the pairing of `R` back to the pairing of the root lattice. -/
theorem pairing_apply_eq_rootLattice_pairing {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
    (φ : (I →₀ ℤ) →+ Λ) (hφ : ∀ i, φ ((rootLattice C).root i) = R.root i) (j : I)
    (γ : I →₀ ℤ) : R.pairing j (φ γ) = (rootLattice C).pairing j γ := by
  have key : (R.pairing j).comp φ = (rootLattice C).pairing j := by
    refine Finsupp.addHom_ext fun i n => ?_
    have h : (Finsupp.single i n : I →₀ ℤ) = n • (rootLattice C).root i := by
      simp [rootLattice]
    rw [h, map_zsmul, map_zsmul, AddMonoidHom.comp_apply, hφ, R.pairing_root,
      (rootLattice C).pairing_root]
  exact DFunLike.congr_fun key γ

/-- In every root datum the pairing of an integer combination of the elements `root i` with a
simple root is computed in the root lattice. -/
theorem pairing_sum_smul_root {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) (j : I)
    (γ : I →₀ ℤ) :
    R.pairing j (γ.sum fun i n => n • R.root i) = (rootLattice C).pairing j γ := by
  have h := pairing_apply_eq_rootLattice_pairing C R
    (Finsupp.liftAddHom fun i => zmultiplesHom Λ (R.root i)) (fun i => by simp [rootLattice]) j γ
  rw [← h, Finsupp.liftAddHom_apply]
  rfl

/-- The root lattice datum is determined up to a unique isomorphism by its simple roots forming
a basis: for a root datum `R` on a lattice `Λ` in which the elements `R.root i` form a basis,
exactly one isomorphism of groups from the root lattice to `Λ` sends each simple root to
`R.root i` and carries the pairing of `R` to the pairing of the root lattice. So taking the
basis vectors themselves as the simple roots, rather than their negatives or another basis,
changes nothing. -/
theorem existsUnique_addEquiv_root_of_basis {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
    (b : Module.Basis I ℤ Λ) (hb : ∀ i, b i = R.root i) :
    ∃! φ : (I →₀ ℤ) ≃+ Λ, (∀ i, φ ((rootLattice C).root i) = R.root i) ∧
      ∀ (j : I) (γ : I →₀ ℤ), R.pairing j (φ γ) = (rootLattice C).pairing j γ := by
  have h1 : ∀ i, b.repr.symm.toAddEquiv ((rootLattice C).root i) = R.root i := fun i => by
    simp [rootLattice, hb]
  refine ⟨b.repr.symm.toAddEquiv, ⟨h1, fun j γ => ?_⟩, fun ψ hψ => ?_⟩
  · exact pairing_apply_eq_rootLattice_pairing C R (b.repr.symm.toAddEquiv : (I →₀ ℤ) →+ Λ) h1 j γ
  · have h2 := (existsUnique_addMonoidHom_root C R).unique
      (y₁ := (ψ : (I →₀ ℤ) →+ Λ)) (y₂ := (b.repr.symm.toAddEquiv : (I →₀ ℤ) →+ Λ)) hψ.1 h1
    exact AddEquiv.ext fun γ => DFunLike.congr_fun h2 γ

/-! ### Values -/

/-- Type `B₂`, with the short simple root `α₀` and the long simple root `α₁`: the pairings of the
positive roots `α₀ + α₁` and `2 α₀ + α₁` with the simple roots are `(0, 2)` and `(2, 0)`. -/
theorem rootLattice_b2_values :
    (rootLattice CartanDatum.b2).pairing 0 (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 ∧
      (rootLattice CartanDatum.b2).pairing 1 (Finsupp.single 0 1 + Finsupp.single 1 1) = 2 ∧
      (rootLattice CartanDatum.b2).pairing 0 (Finsupp.single 0 2 + Finsupp.single 1 1) = 2 ∧
      (rootLattice CartanDatum.b2).pairing 1 (Finsupp.single 0 2 + Finsupp.single 1 1) = 0 := by
  simp only [map_add, rootLattice_pairing_single]
  decide

/-- Type `G₂`, with the short simple root `α₀` and the long simple root `α₁`: the highest root
`3 α₀ + 2 α₁` pairs to `0` with `α₀` and to `3` with `α₁`, and the simple roots pair to `-3`. -/
theorem rootLattice_g2_values :
    (rootLattice CartanDatum.g2).pairing 0 (Finsupp.single 0 3 + Finsupp.single 1 2) = 0 ∧
      (rootLattice CartanDatum.g2).pairing 1 (Finsupp.single 0 3 + Finsupp.single 1 2) = 3 ∧
      (rootLattice CartanDatum.g2).pairing 1 (Finsupp.single 0 1) = -3 ∧
      (rootLattice CartanDatum.g2).pairing 0 (Finsupp.single 1 1) = -3 := by
  simp only [map_add, rootLattice_pairing_single]
  decide

/-- Affine `A₁`: the null root `α₀ + α₁` pairs to `0` with both simple roots, but it is not zero
in the root lattice, which is free on the simple roots. -/
theorem rootLattice_affA1_null :
    (∀ j, (rootLattice CartanDatum.affA1).pairing j
        (Finsupp.single 0 1 + Finsupp.single 1 1) = 0) ∧
      (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℤ) ≠ 0 := by
  refine ⟨fun j => ?_, fun h => ?_⟩
  · simp only [map_add, rootLattice_pairing_single]
    fin_cases j <;> decide
  · have := DFunLike.congr_fun h 0
    simp at this

/-- The invariant form is normalised so that the short simple roots pair to `2` with themselves:
in types `B₂` and `G₂` the short simple root `α₀` has `(α₀, α₀) = 2`, while the long simple root
`α₁` has `(α₁, α₁) = 4` and `6`. -/
theorem rootLattice_pairing_root_self_values :
    (rootLattice CartanDatum.b2).pairing 0 (Finsupp.single 0 1) = 2 ∧
      (rootLattice CartanDatum.b2).pairing 1 (Finsupp.single 1 1) = 4 ∧
      (rootLattice CartanDatum.g2).pairing 0 (Finsupp.single 0 1) = 2 ∧
      (rootLattice CartanDatum.g2).pairing 1 (Finsupp.single 1 1) = 6 := by
  simp only [rootLattice_pairing_single]
  decide

/-- In type `B₂`, which is of finite type, the form is positive definite: a nonzero element
`μ = x α₀ + y α₁` of the root lattice has `(μ, μ) = ∑ j, μ j * ⟨μ, α_j⟩ = 2 x² - 4 x y + 4 y² > 0`. -/
theorem rootLattice_b2_posDef (μ : Fin 2 →₀ ℤ) (hμ : μ ≠ 0) :
    0 < μ.sum fun j n => n * (rootLattice CartanDatum.b2).pairing j μ := by
  have e00 : CartanDatum.b2.pairing 0 0 = 2 := by decide
  have e01 : CartanDatum.b2.pairing 0 1 = -2 := by decide
  have e10 : CartanDatum.b2.pairing 1 0 = -2 := by decide
  have e11 : CartanDatum.b2.pairing 1 1 = 4 := by decide
  have hne : μ 0 ≠ 0 ∨ μ 1 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hμ (Finsupp.ext fun i => by fin_cases i <;> simp [h.1, h.2])
  rw [Finsupp.sum_fintype _ _ fun i => zero_mul _, Fin.sum_univ_two, rootLattice_pairing_apply,
    rootLattice_pairing_apply, Finsupp.sum_fintype _ _ fun i => zero_mul _,
    Finsupp.sum_fintype _ _ fun i => zero_mul _, Fin.sum_univ_two, Fin.sum_univ_two, e00, e01,
    e10, e11]
  rcases hne with h | h
  · have h2 : 0 < μ 0 ^ 2 := by positivity
    nlinarith [sq_nonneg (μ 0 - 2 * μ 1)]
  · have h2 : 0 < μ 1 ^ 2 := by positivity
    nlinarith [sq_nonneg (μ 0 - μ 1)]

/-- In type `G₂`, which is of finite type, the form is positive definite: a nonzero element
`μ = x α₀ + y α₁` of the root lattice has `(μ, μ) = ∑ j, μ j * ⟨μ, α_j⟩ = 2 x² - 6 x y + 6 y² > 0`.
In affine `A₁` it is not: the null root is not zero and pairs to `0` with itself. -/
theorem rootLattice_g2_posDef (μ : Fin 2 →₀ ℤ) (hμ : μ ≠ 0) :
    0 < μ.sum fun j n => n * (rootLattice CartanDatum.g2).pairing j μ := by
  have e00 : CartanDatum.g2.pairing 0 0 = 2 := by decide
  have e01 : CartanDatum.g2.pairing 0 1 = -3 := by decide
  have e10 : CartanDatum.g2.pairing 1 0 = -3 := by decide
  have e11 : CartanDatum.g2.pairing 1 1 = 6 := by decide
  have hne : μ 0 ≠ 0 ∨ μ 1 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hμ (Finsupp.ext fun i => by fin_cases i <;> simp [h.1, h.2])
  rw [Finsupp.sum_fintype _ _ fun i => zero_mul _, Fin.sum_univ_two, rootLattice_pairing_apply,
    rootLattice_pairing_apply, Finsupp.sum_fintype _ _ fun i => zero_mul _,
    Finsupp.sum_fintype _ _ fun i => zero_mul _, Fin.sum_univ_two, Fin.sum_univ_two, e00, e01,
    e10, e11]
  rcases hne with h | h
  · have h2 : 0 < μ 0 ^ 2 := by positivity
    nlinarith [sq_nonneg (μ 0 - 2 * μ 1), sq_nonneg (μ 1)]
  · have h2 : 0 < μ 1 ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * μ 0 - 3 * μ 1)]

/-- In affine `A₁`, which is not of finite type, the form is not positive definite: the null
root `α₀ + α₁` is not zero and `(δ, δ) = ∑ j, δ j * ⟨δ, α_j⟩ = 0`. -/
theorem rootLattice_affA1_not_posDef :
    ∃ μ : Fin 2 →₀ ℤ, μ ≠ 0 ∧
      (μ.sum fun j n => n * (rootLattice CartanDatum.affA1).pairing j μ) = 0 := by
  refine ⟨Finsupp.single 0 1 + Finsupp.single 1 1, rootLattice_affA1_null.2, ?_⟩
  refine Finset.sum_eq_zero fun j _ => ?_
  beta_reduce
  rw [rootLattice_affA1_null.1 j, mul_zero]

/-- In type `A` the simple roots pair by the Cartan matrix itself. -/
theorem rootLattice_aType_pairing_single (n : ℕ) (i j : Fin n) :
    (rootLattice (CartanDatum.aType n)).pairing j (Finsupp.single i 1) = CartanMatrix.A n i j := by
  rw [rootLattice_pairing_single, one_mul]
  exact one_mul _

/-! ### Comparison with other lattice data -/

/-- The root lattice of a root system, in Mathlib the span `P.rootSpan ℤ` of the roots, is the
root lattice of its Cartan datum.  Let `b` be a base, let `C` have the Cartan matrix
`a i j = 2 (α_i, α_j) / (α_i, α_i)` of the simple roots, and let `(·, ·)` be the invariant form
with `(α_i, α_i) = 2 * d i`.  Exactly one isomorphism of groups carries the simple roots to the
simple roots and the form to the form. -/
theorem existsUnique_addEquiv_rootSpan {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsCrystallographic] (b : P.Base) (C : CartanDatum b.support)
    (hC : ∀ i j, C.cartan i j = b.cartanMatrix j i) (B : P.InvariantForm)
    (hB : ∀ i : b.support, B.form (P.root i) (P.root i) = 2 * C.d i) :
    ∃! φ : (b.support →₀ ℤ) ≃+ P.rootSpan ℤ,
      (∀ i, (φ ((rootLattice C).root i) : M) = P.root i) ∧
        ∀ (j : b.support) (γ : b.support →₀ ℤ),
          B.form (φ γ) (P.root j) = (rootLattice C).pairing j γ := by
  have h1 : ∀ i, (b.toWeightBasisInt.repr.symm.toAddEquiv ((rootLattice C).root i) : M) =
      P.root i := fun i => by
    simp [rootLattice]
  refine ⟨b.toWeightBasisInt.repr.symm.toAddEquiv, ⟨h1, fun j γ => ?_⟩, fun ψ hψ => ?_⟩
  · induction γ using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, map_add, Submodule.coe_add, map_add, LinearMap.add_apply, hf, hg, Int.cast_add]
    | single i n =>
      have h2 : (Finsupp.single i n : b.support →₀ ℤ) = n • (rootLattice C).root i := by
        simp [rootLattice]
      have h3 : B.form (P.root i) (P.root j) = ((rootLattice C).pairing j
          ((rootLattice C).root i) : ℤ) := by
        have h4 := B.two_mul_apply_root_root i j
        rw [hB j] at h4
        have h5 : P.pairing i j = (C.cartan j i : ℤ) := by
          rw [hC]
          exact (b.algebraMap_cartanMatrixIn_apply ℤ i j).symm
        rw [h5] at h4
        refine mul_left_cancel₀ (two_ne_zero (α := R)) ?_
        rw [h4, (rootLattice C).pairing_root, C.symm]
        push_cast
        ring
      rw [h2, map_zsmul, map_zsmul, Submodule.coe_smul, h1, map_zsmul, LinearMap.smul_apply, h3,
        smul_eq_mul, Int.cast_mul, zsmul_eq_mul]
  · refine AddEquiv.ext fun γ => ?_
    induction γ using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | single i n =>
      have h2 : (Finsupp.single i n : b.support →₀ ℤ) = n • (rootLattice C).root i := by
        simp [rootLattice]
      rw [h2, map_zsmul, map_zsmul]
      congr 1
      exact Subtype.ext ((hψ.1 i).trans (h1 i).symm)

/-- For `𝔰𝔩₂` the simple root is twice the fundamental weight: the image of the root lattice in
the weight lattice datum `LatticeDatum.sl2Weight` on `ℤ`, under the map that sends the simple
root to the simple root, is `2 ℤ`.  The fundamental weight `1` is not in it. -/
theorem range_addMonoidHom_sl2Weight (φ : (Fin 1 →₀ ℤ) →+ ℤ)
    (hφ : ∀ i, φ ((rootLattice (CartanDatum.aType 1)).root i) = LatticeDatum.sl2Weight.root i) :
    Set.range φ = {n : ℤ | Even n} := by
  have h1 : ∀ γ : Fin 1 →₀ ℤ, φ γ = 2 * γ 0 := by
    intro γ
    have hγ : γ = γ 0 • (rootLattice (CartanDatum.aType 1)).root 0 := by
      refine Finsupp.ext fun i => ?_
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp [rootLattice]
    rw [hγ, map_zsmul, hφ]
    simp [rootLattice, LatticeDatum.sl2Weight, mul_comm]
  refine Set.ext fun n => ⟨?_, ?_⟩
  · rintro ⟨γ, rfl⟩
    rw [h1]
    exact even_two_mul _
  · rintro ⟨m, rfl⟩
    exact ⟨Finsupp.single 0 m, by rw [h1]; simp [two_mul]⟩

/-- No element of the root lattice of `𝔰𝔩₂` pairs to `1` with the simple root, as the fundamental
weight does: all pairings are even. -/
theorem even_rootLattice_aType_one_pairing (γ : Fin 1 →₀ ℤ) :
    Even ((rootLattice (CartanDatum.aType 1)).pairing 0 γ) := by
  rw [rootLattice_pairing_apply]
  refine Finset.even_sum _ fun i _ => ?_
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have h2 : (CartanDatum.aType 1).pairing 0 0 = 2 := by
    simp [CartanDatum.pairing, CartanDatum.aType, CartanMatrix.A]
  beta_reduce
  rw [h2]
  exact even_two.mul_left _

/-- The simply connected root datum in Lusztig's sense lives on the same group, with the basis
vectors as simple coroots: `root i` is `d i` times the basis vector and the basis vectors pair
by the Cartan matrix.  It is the root lattice datum exactly when the Cartan datum is symmetric;
so it is not in types `B₂` and `G₂`. -/
theorem mk_nsmul_single_eq_rootLattice_iff :
    LatticeDatum.mk (fun i => C.d i • Finsupp.single i (1 : ℤ))
        (fun j => Finsupp.liftAddHom fun i => zmultiplesHom ℤ (C.cartan i j))
        (fun i j => by simp) = rootLattice C ↔ C.IsSymmetric := by
  constructor
  · intro h i
    have h1 := congrArg (fun R => R.root i i) h
    simpa [rootLattice] using h1
  · intro h
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
    · change C.d i • Finsupp.single i (1 : ℤ) = Finsupp.single i 1
      rw [h i, one_smul]
    · change (Finsupp.liftAddHom fun i => zmultiplesHom ℤ (C.cartan i j)) =
        Finsupp.liftAddHom fun i => zmultiplesHom ℤ ((C.d i : ℤ) * C.cartan i j)
      congr 1
      funext i
      rw [h i, Nat.cast_one, one_mul]

end RootDatum

end QuantumGroup
