import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Homomorphisms into a group up to conjugation

The set `Hom(A, G)/G` that classifies flat bundles with structure group `G`.
-/

universe u v

namespace Canon.FiniteGauge

variable {A : Type v} [Group A] {G : Type u} [Group G]

/-- Two homomorphisms into `G` are conjugate when an inner automorphism of `G` carries the first to
the second, that is, they lie in one orbit of the conjugation action of `G` on `Hom(A, G)`.


-/
def IsConjHom (β β' : A →* G) : Prop :=
  ∃ g : G, ∀ a : A, β' a = g * β a * g⁻¹

/-- The set `Hom(A, G)/G` of conjugation orbits of homomorphisms.


-/
def HomConjClasses (A : Type v) [Group A] (G : Type u) [Group G] :=
  Quot (IsConjHom (A := A) (G := G))

/-- The conjugation orbit `[β]` of a homomorphism `β`. -/
def homConjClass (β : A →* G) : HomConjClasses A G :=
  Quot.mk _ β

/-- The stabiliser of a homomorphism under conjugation by `G`: the centraliser of its image.


-/
def imageCentralizer (β : A →* G) : Subgroup G :=
  Subgroup.centralizer (Set.range β)

end Canon.FiniteGauge
