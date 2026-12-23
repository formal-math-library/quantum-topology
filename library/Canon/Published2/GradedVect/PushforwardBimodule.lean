import Canon.FusionFieldTheory.GradedVect
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Published2.FiniteTwist
import Canon.Published2.GradedVect.Pushforward

/-!
# The bimodule category of a homomorphism of finite groups

A homomorphism of finite groups `f : H →* K` makes the category `Vec_K` of `K`-graded vector spaces
a bimodule category over `Vec_H` and `Vec_K`.

## Main definitions

* `Published2.GradedVect.pushforwardBimodule k f`: this bimodule category.
-/

namespace Published2.GradedVect

open CategoryTheory TensorCat FusionFieldTheory groupCohomology

universe w v

variable (k : Type w) [Field k] {H K : Type v} [Group H] [Finite H] [Group K] [Finite K]

/-- The pushforward of graded vector spaces, between the finite tensor categories `Vec_H` and
`Vec_K` of finite groups. -/
private noncomputable abbrev functor (f : H →* K) :
    (gradedVect k H).carrier ⥤ (gradedVect k K).carrier :=
  pushforward k f

private instance (f : H →* K) : (functor k f).Monoidal := monoidal k f

private theorem isRightExactLinear (f : H →* K) : IsRightExactLinear k (functor k f) := by
  have h : (functor k f).Additive := VecG.pushforward_additive _
  have : IsSemisimple (gradedVect k H).carrier :=
    inferInstanceAs (IsSemisimple (VecG k (1 : mulCocycles₃ H kˣ)))
  exact ⟨h, VecG.pushforward_linear _,
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩

/-- The category `Vec_K` as a finite bimodule category over `Vec_H` and `Vec_K`, for a homomorphism
`f : H →* K` of finite groups: a graded vector space `V` of `Vec_H` acts on the left as `f_* V ⊗ -`,
and `Vec_K` acts on the right by its tensor product.

See more: dsps-dualizable-tensor-categories p.47
See more: egno-tensor-categories p.49 -/
noncomputable def pushforwardBimodule (f : H →* K) :
    FinBimodCat k (gradedVect k H) (gradedVect k K) :=
  FiniteTwist.graph (functor k f) (isRightExactLinear k f)

end Published2.GradedVect
