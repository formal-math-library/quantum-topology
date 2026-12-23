/-
The Zariski topology on the set of algebra homomorphisms from a commutative algebra to its field.
-/
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-!
# Zariski topology on `A →ₐ[k] k`

For a commutative algebra `A` over a field `k`, the kernel of an algebra homomorphism `A →ₐ[k] k`
is a maximal ideal.  The Zariski topology on the set of such homomorphisms is pulled back from the
maximal spectrum along `φ ↦ ker φ`.  It is a definition, not an instance.
-/

variable (k : Type*) (A : Type*) [Field k] [CommRing A] [Algebra k A]

/-- The point of the maximal spectrum of `A` determined by an algebra homomorphism `φ : A →ₐ[k] k`:
the maximal ideal `ker φ`. -/
def AlgHom.kerMaximal (φ : A →ₐ[k] k) : MaximalSpectrum A :=
  ⟨RingHom.ker (φ : A →+* k), RingHom.ker_isMaximal_of_surjective (φ : A →+* k) (fun c =>
    ⟨algebraMap k A c, by simp⟩)⟩

/-- The Zariski topology on the set of `k`-algebra homomorphisms `A →ₐ[k] k`: the topology pulled
back from the Zariski topology of the maximal spectrum of `A` along the map `φ ↦ ker φ`.

See more: fkl-unicity p.6 -/
@[reducible] def AlgHom.zariskiTopology : TopologicalSpace (A →ₐ[k] k) :=
  TopologicalSpace.induced (AlgHom.kerMaximal k A) MaximalSpectrum.zariskiTopology
