/-
The universal central extension of a surface group read in the punctured surface.
-/
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The extension of a surface group read in the punctured surface

For a point `p` of a space `S` and a point `q` off it, the quotient of `π₁(S ∖ p, q)` by the
commutators with the kernel of its map to `π₁(S, q)`.
-/

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- The loops of `S ∖ p` at `q` that are null-homotopic in `S`: the kernel of
`π₁(S ∖ p, q) → π₁(S, q)`, loops multiplied by concatenation. -/
def punctureKernel (p : S) (q : ({p}ᶜ : Set S)) :
    Subgroup (FundamentalGroup.Concat ({p}ᶜ : Set S) q) :=
  (FundamentalGroup.Concat.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(({p}ᶜ : Set S), S)) rfl).ker

instance punctureKernel_normal (p : S) (q : ({p}ᶜ : Set S)) : (punctureKernel p q).Normal :=
  MonoidHom.normal_ker _

/-- The quotient of `π₁(S ∖ p, q)` by the commutators with the kernel of its map to `π₁(S, q)`:
the universal central extension of the fundamental group of a closed surface, in which the loop
round `p` becomes central.

See more: andersen-asymptotic-faithfulness p.5
Convention: `π₁(S ∖ p)` modulo the commutators with the kernel of its map to `π₁(S)`; the loops that die in `π₁(S)` become the powers of the class of a loop round `p`, the central `ℤ` of the extension. -/
abbrev PuncturedExtension (p : S) (q : ({p}ᶜ : Set S)) : Type _ :=
  FundamentalGroup.Concat ({p}ᶜ : Set S) q ⧸
    ⁅(⊤ : Subgroup (FundamentalGroup.Concat ({p}ᶜ : Set S) q)), punctureKernel p q⁆

/-- The group structure of the extension. -/
instance PuncturedExtension.instGroup (p : S) (q : ({p}ᶜ : Set S)) :
    Group (PuncturedExtension p q) :=
  inferInstance

end Surface
