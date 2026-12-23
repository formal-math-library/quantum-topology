/-
Universal gradings of tensor categories.
-/
import Canon.TensorCat.Graded

/-!
# Universal gradings

A grading of a tensor category is universal when it is faithful and every faithful grading is
obtained from it, in exactly one way, by a homomorphism of the grading groups.

## Main definition

* `TensorCat.Grading.IsUniversal γ`: the grading `γ` is a universal grading.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ u₁

namespace Grading

variable {U : Type w} [Group U] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C]

/-- A grading `γ` of a monoidal preadditive category `C` by a group `U` is universal when it is
faithful and, for every faithful grading `δ` of `C` by a group `G`, there is exactly one
homomorphism `π : U →* G` such that every object of degree `u` in `γ` has degree `π u` in `δ`.
The group `U` is then the universal grading group of `C`.

Convention: the groups `G` range over the universe of the objects of `C`; this is no restriction, as a group that grades `C` faithfully has a copy there. The homomorphism `π` is not asked to be surjective, as it is so whenever `δ` is faithful.

See more: egno-tensor-categories p.101; dgno-braided-fusion-i p.7 -/
def IsUniversal (γ : Grading U C) : Prop :=
  γ.IsFaithful ∧ ∀ (G : Type u₁) [Group G] (δ : Grading G C), δ.IsFaithful →
    ∃! π : U →* G, ∀ (u : U) (X : C), γ.component u X → δ.component (π u) X

end Grading

end TensorCat
