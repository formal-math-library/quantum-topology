import Canon.Surface.MappingClassGroup

/-!
# Isotopies with compact support in an open set

## Main definition

* `Published3.IsCompactlyIsotopicToOne U f`: the homeomorphism `f` is joined to the identity by an
  isotopy with compact support in `U`.
-/

namespace Published3

/-- The homeomorphism `f` of the space `X` onto itself is **isotopic to the identity with compact
support in `U`**: a continuous family of homeomorphisms, `0 ≤ t ≤ 1`, leads from the identity to
`f`, and all of them fix the points outside one compact subset of `U`.

See more: standard notion (Chen, Mann, Structure theorems for actions of homeomorphism groups,
arXiv:1902.05117, Section 1 (after Edwards, Kirby, 1971))
Convention: `U` is any subset of `X`; in the usual definition it is open. -/
def IsCompactlyIsotopicToOne {X : Type*} [TopologicalSpace X] (U : Set X) (f : X ≃ₜ X) : Prop :=
  ∃ K ⊆ U, IsCompact K ∧ Homeomorph.IsotopicThrough (Homeomorph.fixing Kᶜ) 1 f

end Published3
