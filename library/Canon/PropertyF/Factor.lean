import Mathlib.CategoryTheory.Simple
import Canon.BraidRep.HomRep

/-!
# Property F as a factorisation through finite groups

Property F of a linear braided monoidal category, in the form in which the braid group
representations on the morphism spaces `Hom(a, X^{⊗m})` are written as composites `σ ∘ π` with
`π` a homomorphism of the braid group onto a finite group.
-/

namespace PropertyF

open CategoryTheory MonoidalCategory

universe w v u

/-- A `k`-linear braided monoidal category has property F, in the factorised form, if for every
object `X`, every positive integer `m` and every simple object `a` the representation
`BraidRep.homRep k a X m` of the braid group `B_m` on `Hom(a, X^{⊗m})` factors through a finite
group: there are a finite group `G`, a surjective homomorphism `π : B_m → G` and a representation
`σ` of `G` on `Hom(a, X^{⊗m})` with `BraidRep.homRep k a X m = σ ∘ π`.

See more: rowell-stong-wang-classification-mtc p.45
See more: naidu-rowell-finiteness-property p.3
See more: gustafson-rowell-ruan-metaplectic-property-f p.3
See more: rowell-stong-wang-classification-mtc p.45
Convention: the labels are the simple objects `a`, the space of the disk with `m` punctures labelled `X` and boundary labelled `a` is `Hom(a, X^{⊗m})`, and the category need not be modular. -/
def BraidRepsFactorThroughFinite (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  ∀ (X : C) (m : ℕ), 0 < m → ∀ a : C, Simple a →
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (π : Braid.BraidGroup m →* G)
      (σ : Representation k G (a ⟶ BraidRep.tensorPow X m)),
      Function.Surjective π ∧ BraidRep.homRep k a X m = σ.comp π

end PropertyF
