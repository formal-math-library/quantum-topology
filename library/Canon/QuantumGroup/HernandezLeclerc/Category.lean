import Canon.QuantumGroup.QuantumAffineRepGroup
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The categories of Hernandez and Leclerc

## Main definitions

* `QuantumAffine.bipartiteHeight`: `ξ_i`, which is `0` on `I₀` and `1` elsewhere.
* `QuantumAffine.IsInCategoryC`: the objects of the category `C_ℓ`.
* `QuantumAffine.classGroup`: the span of the classes of the modules with a given property.
* `QuantumAffine.IsRealSimple`, `QuantumAffine.IsPrimeSimple`: real and prime simple modules.
-/

namespace QuantumGroup

namespace QuantumAffine

/-- The numbers `ξ_i` of a bipartition `I = I₀ ⊔ I₁`: `0` on `I₀` and `1` on `I₁`.

See more: hernandez-leclerc-cluster-algebras-quantum p.10
Convention: stated for every set `I₀` of vertices; the source's case is one of the two parts of the bipartition of a connected Dynkin diagram, which are determined up to their order. -/
def bipartiteHeight {I : Type*} [DecidableEq I] (I₀ : Finset I) (i : I) : ℤ :=
  if i ∈ I₀ then 0 else 1

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The finite-dimensional type 1 module `V` is in the category `C_ℓ` of Hernandez and Leclerc:
every composition factor of `V` has a highest ℓ-weight vector with polynomials `π_i` all of whose
roots are among the `q^(-2k - ξ_i)`, `0 ≤ k ≤ ℓ`.  Its highest ℓ-weight is then a monomial in the
`Y_{i,q^(ξ_i + 2k)}`.

See more: hernandez-leclerc-cluster-algebras-quantum p.11
Convention: a composition factor is a simple submodule of a quotient module; `ξ` is any integer function, the source's being `0` and `1` on the two parts of a bipartition of a simply laced diagram. The source's regime is finite type and `q` not a root of unity, where the polynomials of a factor are unique; outside it some tuple is asked to qualify. -/
def IsInCategoryC (ξ : I → ℤ) (ℓ : ℕ) (V : TypeOneModule C q) : Prop :=
  ∀ (N : Submodule (QuantumAffine C q) V) (S : Submodule (QuantumAffine C q) (V ⧸ N)),
    IsSimpleModule (QuantumAffine C q) S →
      ∃ (π : I → Polynomial ℂ) (v : S), IsHighestLWeightVector C q S π v ∧
        ∀ i z, (π i).IsRoot z → ∃ k ≤ ℓ, z = ((q ^ (-(2 * (k : ℤ) + ξ i)) : ℂˣ) : ℂ)

/-- The subgroup of the Grothendieck group spanned by the classes of the modules with the
property `p`.  For `p` the membership in a category closed under subobjects, quotients and
extensions, such as `C_ℓ`, it is the Grothendieck group of that category.

See more: hernandez-leclerc-cluster-algebras-quantum p.11
Convention: the Grothendieck group of a subcategory is read inside that of all finite-dimensional type 1 modules. -/
def classGroup (p : TypeOneModule C q → Prop) : AddSubgroup (RepGroup C q) :=
  AddSubgroup.closure (RepGroup.of C q '' {V | p V})

variable [Fintype I] [DecidableEq I]

/-- A module `S` is a real simple object: it is simple and `S ⊗ S` is simple.

See more: hernandez-leclerc-cluster-algebras-quantum p.8
Convention: the square is asked to exist, so nothing is real for a datum without tensor products, and every square is asked to be simple; the source's case is a simple Lie algebra and `q` not a root of unity. Tensor products of two modules are then unique up to isomorphism. -/
def IsRealSimple (S : TypeOneModule C q) : Prop :=
  IsSimpleModule (QuantumAffine C q) S ∧ (∃ T, IsTensorProduct C q S S T) ∧
    ∀ T, IsTensorProduct C q S S T → IsSimpleModule (QuantumAffine C q) T

/-- The modules with the property `p` are closed under tensor products. -/
def IsTensorClosed (p : TypeOneModule C q → Prop) : Prop :=
  ∀ V W, p V → p W → ∃ T, IsTensorProduct C q V W T ∧ p T

/-- A module `S` is a prime simple object of the monoidal category of the modules with the
property `p`: this category is closed under tensor products, `S` is one of its objects, it is
simple and not trivial, and it is not the tensor product of two objects of the category neither of
which is trivial.

See more: hernandez-leclerc-cluster-algebras-quantum p.8
Convention: primality is relative to the monoidal category, so factors outside it do not count; a category that is not monoidal has no prime objects. The trivial module, which has no such factorisation, is not prime. -/
def IsPrimeSimple (p : TypeOneModule C q → Prop) (S : TypeOneModule C q) : Prop :=
  IsTensorClosed C q p ∧ p S ∧ IsSimpleModule (QuantumAffine C q) S ∧ ¬ IsTrivialModule C q S ∧
    ¬ ∃ V W, p V ∧ p W ∧ ¬ IsTrivialModule C q V ∧ ¬ IsTrivialModule C q W ∧
      IsTensorProduct C q V W S

end QuantumAffine

end QuantumGroup
