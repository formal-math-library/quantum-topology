/-
Extension of the structure group of a space with a group action.
-/
import Mathlib.Topology.Algebra.MulAction

/-!
# Extension of the structure group

Let `χ : G → K` be a homomorphism of groups.  A space `X` with an action of `G` determines the space
`(X × K)/G` with an action of `K`.  If `X` is the total space of a principal `G`-bundle over `X/G`,
this is the total space of the principal `K`-bundle over `X/G` that `χ` determines.

## Main definition

* `Published3.StructureGroupExtension χ X`: the space `(X × K)/G`.
-/

namespace Published3

variable {G K : Type*} [Group G] [Group K]

/-- The space `(X × K)/G` of a space `X` with an action of `G` and a homomorphism `χ : G → K`: the
quotient of `X × K` in which the classes of `(g x, k)` and of `(x, k χ(g))` agree, for all `g` in
`G`. The group `K` acts on it by multiplication on the left of the second entry.  For `X = EG` and
`K = O(n)` it is the total space of the principal `O(n)`-bundle over `BG` determined by `χ`.

See more: lurie-classification-tft-cobordism-hypothesis p.47
Original citation: Steenrod, The Topology of Fibre Bundles.
See more: standard notion (Freed, Differential Geometry (lecture notes), (13.43) with Definition 13.34; Druţu
and Kapovich, Geometric Group Theory)
Convention: both groups act from the left; `X` is any space with an action of `G`, which is free in the sources. -/
def StructureGroupExtension (χ : G →* K) (X : Type*) [MulAction G X] : Type _ :=
  Quot fun p q : X × K => ∃ g : G, p.1 = g • q.1 ∧ q.2 = p.2 * χ g

namespace StructureGroupExtension

variable (χ : G →* K) {X : Type*} [MulAction G X]

/-- The class of a pair. -/
def mk (x : X) (k : K) : StructureGroupExtension χ X :=
  Quot.mk _ (x, k)

instance [TopologicalSpace X] [TopologicalSpace K] :
    TopologicalSpace (StructureGroupExtension χ X) :=
  inferInstanceAs (TopologicalSpace (Quot _))

instance : MulAction K (StructureGroupExtension χ X) where
  smul k := Quot.map (fun p => (p.1, k * p.2)) fun _ _ ⟨g, h, h'⟩ =>
    ⟨g, h, by simp [h', mul_assoc]⟩
  one_smul := Quot.ind fun p => congrArg (mk χ p.1) (one_mul p.2)
  mul_smul k l := Quot.ind fun p => congrArg (mk χ p.1) (mul_assoc k l p.2)

end StructureGroupExtension

end Published3
