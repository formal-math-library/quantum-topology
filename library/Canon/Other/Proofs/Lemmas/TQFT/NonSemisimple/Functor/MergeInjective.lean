import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Maps
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# Merging with pants is injective

A cobordism that some cobordism undoes up to a non-zero scalar, on the vectors of states, induces
an injective map of state spaces. So pants beside an identity merge injectively once some reversed
pants undo them so.

## Main results

* `Canon.IsStatePairing.injective_of_isComposite_smul`
* `Canon.IsStatePairing.injective_merge`
-/

noncomputable section

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

namespace IsStatePairing

variable (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
include hP hZ hU hA

/-- If `K'` after `K` multiplies every vector by `c ≠ 0` then `K` induces an injective map. -/
theorem injective_of_isComposite_smul {A B : DecoratedSurface r} {K : DecoratedCobordism A B}
    {K' : DecoratedCobordism B A} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ {W X Y}, IsComposite W K X → IsComposite X K' Y →
      universalSpace.vector (P A) Y = c • universalSpace.vector (P A) W)
    {f} (hf : IsStateSpaceMap P K f) : Function.Injective f := by
  obtain ⟨g, hg⟩ := exists_isStateSpaceMap hP hZ hU hA K'
  have hgf : g ∘ₗ f = c • LinearMap.id := LinearMap.ext_on_range universalSpace.span_vector
    fun W ↦ by
      obtain ⟨X, hX⟩ := (hf W).1
      obtain ⟨Y, hY⟩ := (hg X).1
      rw [LinearMap.comp_apply, (hf W).2 X hX, (hg X).2 Y hY, h hX hY]
      rfl
  intro v w e
  have := congrArg g e
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hgf] at this
  exact smul_right_injective _ hc this

/-- Pants beside an identity merge injectively, given reversed pants that undo them up to a
non-zero scalar after composition with every state. -/
theorem injective_merge
    (hsplit : ∀ {k l n : ℤ} {B : DecoratedSurface r}
      {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
        (gradingSphere r n)}, Q.IsPants k l →
      ∃ (Q' : DecoratedCobordism (gradingSphere r n)
          ((gradingSphere r k).disjointUnion (gradingSphere r l))) (c : ℂ), c ≠ 0 ∧
        ∀ {W X Y}, IsComposite W (B.identityCylinder.disjointSum Q) X →
          IsComposite X (B.identityCylinder.disjointSum Q') Y →
            universalSpace.vector
                (P (B.disjointUnion ((gradingSphere r k).disjointUnion (gradingSphere r l)))) Y =
              c • universalSpace.vector
                (P (B.disjointUnion ((gradingSphere r k).disjointUnion (gradingSphere r l)))) W)
    {k l n : ℤ} {B : DecoratedSurface r}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} (hQ : Q.IsPants k l) {f}
    (hf : IsStateSpaceMap P (B.identityCylinder.disjointSum Q) f) : Function.Injective f :=
  let ⟨_, _, hc, h⟩ := hsplit (B := B) hQ
  injective_of_isComposite_smul hP hZ hU hA hc h hf

end IsStatePairing

end Canon

end
