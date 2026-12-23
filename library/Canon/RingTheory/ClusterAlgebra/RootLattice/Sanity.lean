import Canon.RingTheory.ClusterAlgebra.RootLattice
import Canon.RingTheory.ClusterAlgebra.FiniteType
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# Tests for `CartanMatrix.RankTwo.RootLattice`

The simple roots form a basis in Mathlib's sense, so the lattice is free of rank two and each
element has unique integer coordinates; two root lattices are isomorphic by exactly one map that
matches the simple roots. Examples: the standard lattice `ℤ²` used for the rank two Weyl group,
and the plane `x + y + z = 0` in `ℤ³` with the simple roots of type `A₂`. The integers and `ℤ³`
carry no such structure.
-/

namespace CartanMatrix.RankTwo.RootLattice

open Module

universe u

/-- The simple roots, as a basis of the lattice over `ℤ`. -/
noncomputable def basis (Q : RootLattice.{u}) : Basis (Fin 2) ℤ Q.carrier :=
  Basis.mk Q.linearIndependent (by rw [Q.span_eq_top])

/-- The basis consists of the simple roots. -/
theorem basis_apply (Q : RootLattice.{u}) (i : Fin 2) : Q.basis i = Q.simpleRoot i := by
  simp [basis]

/-- A root lattice is a free abelian group. -/
theorem free (Q : RootLattice.{u}) : Module.Free ℤ Q.carrier :=
  Module.Free.of_basis Q.basis

/-- A root lattice has rank two. -/
theorem finrank_eq_two (Q : RootLattice.{u}) : Module.finrank ℤ Q.carrier = 2 := by
  rw [Module.finrank_eq_card_basis Q.basis, Fintype.card_fin]

/-- Every element of the lattice is an integer combination `d₁ α₁ + d₂ α₂` of the simple
roots. -/
theorem exists_coords (Q : RootLattice.{u}) (v : Q.carrier) :
    ∃ d : Fin 2 → ℤ, v = d 0 • Q.simpleRoot 0 + d 1 • Q.simpleRoot 1 := by
  refine ⟨fun i => Q.basis.repr v i, ?_⟩
  conv_lhs => rw [← Q.basis.sum_repr v]
  rw [Fin.sum_univ_two, basis_apply, basis_apply]

/-- The coordinates of an element in the simple roots are unique. -/
theorem coords_unique (Q : RootLattice.{u}) (d d' : Fin 2 → ℤ)
    (h : d 0 • Q.simpleRoot 0 + d 1 • Q.simpleRoot 1 =
      d' 0 • Q.simpleRoot 0 + d' 1 • Q.simpleRoot 1) : d = d' := by
  have key := Fintype.linearIndependent_iff.mp Q.linearIndependent (fun i => d i - d' i) (by
    rw [Fin.sum_univ_two, sub_smul, sub_smul]
    rw [← sub_eq_zero] at h
    rw [← h]
    abel)
  funext i
  exact sub_eq_zero.mp (key i)

/-- The two simple roots are distinct. -/
theorem simpleRoot_zero_ne_one (Q : RootLattice.{u}) : Q.simpleRoot 0 ≠ Q.simpleRoot 1 :=
  fun h => absurd (Q.linearIndependent.injective h) (by decide)

/-- Two root lattices are isomorphic by exactly one isomorphism carrying simple roots to simple
roots: up to this identification there is one root lattice of rank two. -/
theorem existsUnique_equiv (Q Q' : RootLattice.{u}) :
    ∃! e : Q.carrier ≃ₗ[ℤ] Q'.carrier, ∀ i, e (Q.simpleRoot i) = Q'.simpleRoot i := by
  refine ⟨Q.basis.equiv Q'.basis (Equiv.refl _), fun i => ?_, fun e he => ?_⟩
  · rw [← basis_apply Q i, Basis.equiv_apply, Equiv.refl_apply, basis_apply]
  · apply LinearEquiv.toLinearMap_injective
    refine Q.basis.ext fun i => ?_
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply,
      basis_apply, basis_apply, he]

/-- The standard root lattice `ℤ²`, with the coordinate vectors as simple roots. -/
def standard : RootLattice.{0} where
  carrier := Fin 2 → ℤ
  simpleRoot i := Pi.single i 1
  linearIndependent := by
    have h := (Pi.basisFun ℤ (Fin 2)).linearIndependent
    have e : ⇑(Pi.basisFun ℤ (Fin 2)) = fun i => Pi.single i (1 : ℤ) := by
      funext i; simp
    rwa [e] at h
  span_eq_top := by
    have h := (Pi.basisFun ℤ (Fin 2)).span_eq
    have e : ⇑(Pi.basisFun ℤ (Fin 2)) = fun i => Pi.single i (1 : ℤ) := by
      funext i; simp
    rwa [e] at h

/-- The simple roots of the standard lattice are the simple roots used for the Weyl group of a
rank two Cartan matrix. -/
theorem standard_simpleRoot (i : Fin 2) :
    standard.simpleRoot i = CartanMatrix.RankTwo.simpleRoot i :=
  rfl

/-- In the standard lattice, `d₁ α₁ + d₂ α₂` is the vector `(d₁, d₂)`. -/
theorem standard_coords (d₁ d₂ : ℤ) :
    d₁ • standard.simpleRoot 0 + d₂ • standard.simpleRoot 1 = ![d₁, d₂] := by
  change d₁ • (Pi.single 0 1 : Fin 2 → ℤ) + d₂ • (Pi.single 1 1 : Fin 2 → ℤ) = ![d₁, d₂]
  funext i
  fin_cases i <;> simp

/-- The integer vectors `(x, y, z)` with `x + y + z = 0`. -/
def zeroSum : Submodule ℤ (Fin 3 → ℤ) where
  carrier := {x | x 0 + x 1 + x 2 = 0}
  add_mem' {x y} hx hy := by
    have hx' : x 0 + x 1 + x 2 = 0 := hx
    have hy' : y 0 + y 1 + y 2 = 0 := hy
    show (x + y) 0 + (x + y) 1 + (x + y) 2 = 0
    simp only [Pi.add_apply]
    omega
  zero_mem' := by
    show (0 : Fin 3 → ℤ) 0 + (0 : Fin 3 → ℤ) 1 + (0 : Fin 3 → ℤ) 2 = 0
    simp
  smul_mem' c x hx := by
    have hx' : x 0 + x 1 + x 2 = 0 := hx
    show (c • x) 0 + (c • x) 1 + (c • x) 2 = 0
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, ← mul_add, hx', mul_zero]

/-- The root lattice of type `A₂` in its classical form: the plane `x + y + z = 0` in `ℤ³` with
simple roots `α₁ = (1, -1, 0)` and `α₂ = (0, 1, -1)`. -/
def typeA₂ : RootLattice.{0} where
  carrier := zeroSum
  simpleRoot := ![⟨![1, -1, 0], by show (1 : ℤ) + -1 + 0 = 0; decide⟩,
    ⟨![0, 1, -1], by show (0 : ℤ) + 1 + -1 = 0; decide⟩]
  linearIndependent := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun (congrArg Subtype.val h) 0
    have h2 := congrFun (congrArg Subtype.val h) 2
    simp at h0 h2
    exact ⟨h0, h2⟩
  span_eq_top := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hx' : x 0 + x 1 + x 2 = 0 := hx
    have key : (⟨x, hx⟩ : zeroSum) = x 0 • (⟨![1, -1, 0], by show (1 : ℤ) + -1 + 0 = 0; decide⟩ : zeroSum) +
        (x 0 + x 1) • (⟨![0, 1, -1], by show (0 : ℤ) + 1 + -1 = 0; decide⟩ : zeroSum) := by
      apply Subtype.ext
      funext i
      fin_cases i <;> simp
      omega
    rw [key]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- In the lattice of type `A₂`, the combination `α₁ + α₂` is the vector `(1, 0, -1)`, the
highest root. -/
theorem typeA₂_simpleRoot_add :
    Subtype.val (p := fun x => x ∈ zeroSum) (typeA₂.simpleRoot 0 + typeA₂.simpleRoot 1) =
      ![1, 0, -1] := by
  funext i
  fin_cases i <;> rfl

/-- The integers are not a root lattice of rank two: their rank is one. -/
theorem not_int (Q : RootLattice.{0}) (e : Q.carrier ≃+ ℤ) : False := by
  have h := e.toIntLinearEquiv.finrank_eq
  rw [finrank_eq_two, Module.finrank_self] at h
  exact absurd h (by decide)

/-- The lattice `ℤ³` is not a root lattice of rank two: its rank is three. -/
theorem not_int_cube (Q : RootLattice.{0}) (e : Q.carrier ≃+ (Fin 3 → ℤ)) : False := by
  have h := e.toIntLinearEquiv.finrank_eq
  rw [finrank_eq_two, Module.finrank_fin_fun] at h
  exact absurd h (by decide)

end CartanMatrix.RankTwo.RootLattice
