import Canon.Cluster.ReachableClusters
import Canon.QuantumGroup.HernandezLeclerc.Category

/-!
# Monoidal categorifications by categories of modules of quantum affine algebras

## Main definitions

* `QuantumAffine.IsClassRingIso`: a ring isomorphism from a subring of a field onto the
  Grothendieck ring of a monoidal category of finite-dimensional type 1 modules.
* `QuantumAffine.IsMonoidalCategorification`: such an isomorphism from a cluster algebra under
  which cluster monomials and cluster variables are the classes of the real, and of the real
  prime, simple objects.
-/

namespace QuantumGroup

namespace QuantumAffine

open Cluster SkewSymmetrizableSeed

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
variable {F : Type*} [Field F]

/-- The category of the modules with the property `p` has the trivial module and is closed under
tensor products, and `Φ` is an isomorphism of the ring `A` onto its Grothendieck ring: an
injective additive map onto the span of the classes that takes `1` to the trivial class and a
product to the class of a tensor product.

See more: hernandez-leclerc-cluster-algebras-quantum p.8
See more: hernandez-leclerc-cluster-algebras-quantum p.11
Convention: `p` is any property, read as a full subcategory; the source's case is membership in a category closed under subobjects, quotients and extensions, whose Grothendieck group the span then is. Classes span this group, so multiplicativity is asked on elements that go to classes of modules only. -/
def IsClassRingIso (p : TypeOneModule C q → Prop) {A : Subring F} (Φ : A →+ RepGroup C q) :
    Prop :=
  Function.Injective Φ ∧ Φ.range = classGroup C q p ∧
    (∃ V, IsTrivialModule C q V ∧ p V ∧ Φ 1 = RepGroup.of C q V) ∧
    IsTensorClosed C q p ∧
    ∀ (a b : A) (V W T : TypeOneModule C q), p V → p W → IsTensorProduct C q V W T →
      Φ a = RepGroup.of C q V → Φ b = RepGroup.of C q W → Φ (a * b) = RepGroup.of C q T

variable {m : ℕ} {ex : Finset (Fin m)}

/-- The category of the modules with the property `p` is, through `Φ`, a monoidal categorification
of the cluster algebra with initial seed `S`: `Φ` identifies the cluster algebra with the
Grothendieck ring, the cluster monomials go exactly to the classes of the real simple objects, and
the cluster variables, frozen ones included, exactly to the classes of the real simple objects
that are prime in the category.

See more: hernandez-leclerc-cluster-algebras-quantum p.8
See more: nakajima-quiver-varieties-cluster p.14
Convention: stated for full subcategories of the finite-dimensional type 1 modules, given by any property `p`; the source's is abelian, with `p` closed under subobjects, quotients and extensions. The isomorphism is part of the data. -/
def IsMonoidalCategorification (p : TypeOneModule C q → Prop)
    (S : (Fin m → F) × Matrix (Fin m) ex ℤ) (Φ : clusterSubring S →+ RepGroup C q) : Prop :=
  IsClassRingIso C q p Φ ∧
    Φ '' {a | (a : F) ∈ clusterMonomials S} =
      RepGroup.of C q '' {V | p V ∧ IsRealSimple C q V} ∧
    Φ '' {a | (a : F) ∈ clusterVariables S} =
      RepGroup.of C q '' {V | p V ∧ IsRealSimple C q V ∧ IsPrimeSimple C q p V}

end QuantumAffine

end QuantumGroup
