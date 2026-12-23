/-
The extended mapping class group of a space.
-/
import Canon.Topology.IsotopyClasses

/-!
# Extended mapping class groups

For a topological space `X`, in the applications a surface without boundary, the extended mapping
class group is the group of all self-homeomorphisms modulo isotopy.

## Main definitions

* `Homeomorph.MappingClassGroup X`: all self-homeomorphisms of `X` modulo isotopy.
* `Homeomorph.MappingClassGroup.mk f`: the mapping class of `f`.
-/

namespace Homeomorph

/-- The extended mapping class group `Mod^±(S)` of a surface `S` without boundary: the group of
isotopy classes of all its homeomorphisms, orientation-reversing ones included, that is the quotient
of the self-homeomorphisms by the normal subgroup of those isotopic to the identity.  The same
definition is made for every topological space.

See more: wang-dehn-nielsen-baer p.1
See more: wang-dehn-nielsen-baer p.2
Convention: the notion named Mod^±(S) on both pages, defined there for surfaces S without boundary; it is not Mod(Σ) (orientation preserved, boundary fixed), which the pages define separately. Any space is allowed, as a default outside that domain; the product is composition, right factor first. -/
abbrev MappingClassGroup (X : Type*) [TopologicalSpace X] : Type _ :=
  (⊤ : Subgroup (X ≃ₜ X)) ⧸ isotopicToOne (⊤ : Subgroup (X ≃ₜ X))

variable {X : Type*} [TopologicalSpace X]

/-- The mapping class of a self-homeomorphism in the extended mapping class group `Mod^±(S)`: its
image under the quotient homomorphism.  Orientation-reversing homeomorphisms have classes too.

See more: wang-dehn-nielsen-baer p.1
See more: wang-dehn-nielsen-baer p.2
Convention: the isotopy class in Mod^±(S) of the pages, whose representatives are all homeomorphisms of a surface S without boundary; it is not a class of Mod(Σ). Any space is allowed, as a default outside that domain. -/
def MappingClassGroup.mk (f : X ≃ₜ X) : MappingClassGroup X :=
  QuotientGroup.mk' _ ⟨f, Subgroup.mem_top f⟩

end Homeomorph
