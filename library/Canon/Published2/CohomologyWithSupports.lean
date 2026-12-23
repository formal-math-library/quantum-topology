/-
Singular cohomology with supports in a family of closed sets.
-/
import Canon.Lemmas.RelativeCohomology.Basic
import Mathlib.Order.Ideal
import Mathlib.Topology.Sets.Closeds

/-!
# Cohomology with supports

A family of supports on a space `X` is a non-empty collection `Φ` of closed subsets of `X` which
contains every closed subset of a member and the union of any two members; in Mathlib's terms it is
an ideal of the lattice of closed subsets, `Φ : Order.Ideal (Closeds X)`.  The singular cohomology
of `X` with supports in `Φ` is that of the cochains which vanish on the complement of a member of
`Φ`.  For the family of all closed subsets this is singular cohomology, and for the compact subsets
of a Hausdorff space it is the cohomology with compact supports.

## Main definitions

* `Published2.CohomologyWithSupports.cochains R A Φ n`: the cochains with supports in `Φ`.
* `Published2.CohomologyWithSupports.cohomology R A Φ n`: the `R`-module `H_Φ^n(X; A)`.
* `Published2.CohomologyWithSupports.map R A f h n`: the map `H_Ψ^n(Y; A) → H_Φ^n(X; A)` induced by
  a continuous map `f : X → Y`.
* `Published2.CohomologyWithSupports.toCohomology R A Φ n`: the map `H_Φ^n(X; A) → H^n(X; A)`.
-/

universe u v w

open AlgebraicTopology TopologicalSpace

noncomputable section

namespace Published2.CohomologyWithSupports

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The **singular cochains with supports in `Φ`**, for a family of supports `Φ` on `X`: the
singular `n`-cochains of `X` with values in `A` that vanish on every singular simplex of `X ∖ K`,
for some member `K` of `Φ`.

See more: standard textbooks
Convention: a family of supports is an ideal of the lattice of closed subsets of `X`, and a cochain has its support in `K` when it vanishes on all singular simplices of `X ∖ K`. -/
def cochains (Φ : Order.Ideal (Closeds X)) (n : ℕ) : Submodule R (singularCochain X A n) where
  carrier := {φ | ∃ K ∈ Φ, φ ∈ relativeCochains R X A (K : Set X)ᶜ n}
  zero_mem' := Φ.nonempty.elim fun K hK => ⟨K, hK, Submodule.zero_mem _⟩
  add_mem' := fun ⟨K, hK, hφ⟩ ⟨L, hL, hψ⟩ =>
    ⟨K ⊔ L, Order.Ideal.sup_mem hK hL, Submodule.add_mem _
      (relativeCochains_le_of_subset (Set.compl_subset_compl.2 le_sup_left) n hφ)
      (relativeCochains_le_of_subset (Set.compl_subset_compl.2 le_sup_right) n hψ)⟩
  smul_mem' r _ := fun ⟨K, hK, hφ⟩ => ⟨K, hK, Submodule.smul_mem _ r hφ⟩

/-- The singular cocycles with supports in `Φ`. -/
def cocycles (Φ : Order.Ideal (Closeds X)) (n : ℕ) : Submodule R (singularCochain X A n) :=
  cochains R A Φ n ⊓ singularCocyclesB R X A n

/-- The coboundaries of the cochains with supports in `Φ`; in degree `0` only the zero cochain. -/
def coboundaries (Φ : Order.Ideal (Closeds X)) (n : ℕ) : Submodule R (singularCochain X A n) :=
  match n with
  | 0 => ⊥
  | m + 1 => (cochains R A Φ m).map (singularCoboundary R X A m)

/-- The **singular cohomology with supports in `Φ`**, `H_Φ^n(X; A)`, for a family of supports `Φ`
on `X` and a module `A` over a commutative ring `R`: the `n`-cocycles with supports in `Φ` modulo
the coboundaries of the `(n - 1)`-cochains with supports in `Φ`.

See more: standard textbooks -/
abbrev cohomology (Φ : Order.Ideal (Closeds X)) (n : ℕ) : Type (max u v) :=
  cocycles R A Φ n ⧸ (coboundaries R A Φ n).submoduleOf (cocycles R A Φ n)

/-- The pull-back of cochains along a map under which the preimages of the members of `Ψ` are
members of `Φ` takes supports in `Ψ` to supports in `Φ`. -/
theorem singularCochainMap_mem_cochains {Φ : Order.Ideal (Closeds X)} {Ψ : Order.Ideal (Closeds Y)}
    (f : C(X, Y)) (h : ∀ K ∈ Ψ, K.preimage f.continuous ∈ Φ) {n : ℕ} {φ : singularCochain Y A n}
    (hφ : φ ∈ cochains R A Ψ n) : singularCochainMap R A n f φ ∈ cochains R A Φ n := by
  obtain ⟨K, hK, hφ⟩ := hφ
  have hf : Set.MapsTo f (K.preimage f.continuous : Set X)ᶜ (K : Set Y)ᶜ := fun _ hx => hx
  exact ⟨K.preimage f.continuous, h K hK,
    singularCochainMap_mem_relativeCochains_of_mapsTo R A n f hf hφ⟩

/-- The pull-back of cochains takes coboundaries of cochains with supports to such coboundaries. -/
theorem singularCochainMap_mem_coboundaries {Φ : Order.Ideal (Closeds X)}
    {Ψ : Order.Ideal (Closeds Y)} (f : C(X, Y)) (h : ∀ K ∈ Ψ, K.preimage f.continuous ∈ Φ) {n : ℕ}
    {φ : singularCochain Y A n} (hφ : φ ∈ coboundaries R A Ψ n) :
    singularCochainMap R A n f φ ∈ coboundaries R A Φ n := by
  cases n with
  | zero =>
    obtain rfl : φ = 0 := hφ
    exact map_zero (singularCochainMap R A 0 f)
  | succ m =>
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    exact ⟨singularCochainMap R A m f ψ, singularCochainMap_mem_cochains R A f h hψ,
      (singularCochainMap_singularCoboundary R A m f ψ).symm⟩

/-- The coboundaries of cochains with supports are coboundaries. -/
theorem coboundaries_le (Φ : Order.Ideal (Closeds X)) (n : ℕ) :
    coboundaries R A Φ n ≤ singularCoboundariesB R X A n := by
  intro φ hφ
  cases n with
  | zero => exact hφ
  | succ m =>
    obtain ⟨ψ, -, h⟩ := hφ
    exact ⟨ψ, h⟩

/-- The map `f^* : H_Ψ^n(Y; A) → H_Φ^n(X; A)` **induced on cohomology with supports** by a
continuous map `f : X → Y` such that the preimage of every member of `Ψ` is a member of `Φ`: the
class of a cocycle `φ` goes to the class of `σ ↦ φ (f ∘ σ)`.  A homeomorphism of `X`, such as a
deck transformation, that preserves the family `Φ` thus acts on `H_Φ^n(X; A)`.

See more: standard textbooks -/
def map {Φ : Order.Ideal (Closeds X)} {Ψ : Order.Ideal (Closeds Y)} (f : C(X, Y))
    (h : ∀ K ∈ Ψ, K.preimage f.continuous ∈ Φ) (n : ℕ) :
    cohomology R A Ψ n →ₗ[R] cohomology R A Φ n :=
  Submodule.mapQ _ _
    ((singularCochainMap R A n f).restrict fun φ hφ =>
      ⟨singularCochainMap_mem_cochains R A f h hφ.1, (singularCocycleMap R A n f ⟨φ, hφ.2⟩).2⟩)
    fun _ hφ => singularCochainMap_mem_coboundaries R A f h hφ

/-- The map `H_Φ^n(X; A) → H^n(X; A)` that **forgets the supports**: the class of a cocycle with
supports in `Φ` goes to its class in singular cohomology.

See more: standard textbooks -/
def toCohomology (Φ : Order.Ideal (Closeds X)) (n : ℕ) :
    cohomology R A Φ n →ₗ[R] singularCohomologyB R X A n :=
  Submodule.mapQ _ _ (Submodule.inclusion inf_le_right) fun _ hφ => coboundaries_le R A Φ n hφ

end Published2.CohomologyWithSupports
