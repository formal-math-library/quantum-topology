/-
Isotopic Seifert fibrations.
-/
import Canon.Manifold3.SeifertFibred
import Canon.Topology.IsotopyClasses

/-!
# Isotopic Seifert fibrations

Two Seifert fibrations of a 3-manifold `M` can be equivalent by a homeomorphism of `M` that is not
isotopic to the identity: the 3-torus has a fibration for each of its three factors.  They are
isotopic when the homeomorphism can be taken isotopic to the identity.

## Main definitions

* `Published3.Seifert.IsIsotopic S S'`: the Seifert fibrations `S` and `S'` of `M` are isotopic.
-/

namespace Published3.Seifert

open Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The Seifert fibrations `S` and `S'` of the 3-manifold `M` are **isotopic**: some homeomorphism
`h` of `M` that is isotopic to the identity carries every fibre of `S` onto a fibre of `S'`.

See more: boyer-clay-foliations-orders-representations p.7
Convention: isotopies are topological, through homeomorphisms of `M`, which may move the boundary of `M` in itself. -/
def IsIsotopic (S S' : SeifertFibration M) : Prop :=
  ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ 1 h ∧ ∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y)

end Published3.Seifert
