import Canon.HigherCat.Adjoints
import Canon.HigherCat.UnderlyingSegal
import Canon.StandardForms.AnySize.OnObjects

/-!
# Right adjoint 1-morphisms, in any universe

In a 2-fold Segal space of any universe a 1-morphism `g` from `b` to `a` is right adjoint to a
1-morphism `f` from `a` to `b` when the two form an adjoint pair in the homotopy 2-category, the
unit and the counit being 2-morphisms that fix the ends.  This is read in the full
sub-(∞,2)-category on `a` and `b`, whose space of objects has no loops.  For small 2-fold Segal
spaces it is `CobordismProgram.IsRightAdjointArrow`.

## Main definitions

* `StandardForms.AnySize.IsRightAdjointArrow X f g`: `g` is right adjoint to `f`, with fixed ends.
* `StandardForms.AnySize.IsRightAdjointHom X f g`: the same for classes of arrows, morphisms of
  the homotopy category of the truncation of `X`.
-/

universe w

open CategoryTheory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace StandardForms.AnySize

noncomputable section

variable (X : NUpleSimplicialSpace.{w} 2)

/-- Two elements of a type, as a family on two indices. -/
def pairFamily {α : Type w} (a b : α) (p : ULift.{w} (Fin 2)) : α :=
  ![a, b] p.down

/-- For arrows `f` from `a` to `b` and `g` from `b` to `a` of the truncation of `X`, the arrow
`g` is right adjoint to `f` with the ends fixed: the two arrows form an adjoint pair in the full
sub-(∞,2)-category on `a` and `b`, with unit from the identity of `a` to `f` followed by `g` and
counit from `g` followed by `f` to the identity of `b`, 2-morphisms that fix the ends, and the two
triangle identities.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: lurie-classification-tft-cobordism-hypothesis p.92
Convention: adjunctions are those of the homotopy 2-category, read by `AdmitsAdjoints.IsAdjointPair` on `onObjects`, where the space of objects has no loops, so that the 2-morphisms fix the ends; defined for every 2-uple simplicial space, the source's being complete 2-fold Segal spaces. -/
def IsRightAdjointArrow {a b : ((truncation 1 1).obj X).Obj}
    (f : (((truncation 1 1).obj X).homSpace a b).Obj)
    (g : (((truncation 1 1).obj X).homSpace b a).Obj) : Prop :=
  AdmitsAdjoints.IsAdjointPair (onObjects X fun p => ofTruncObj X (pairFamily a b p))
    (labelledArrow X (pairFamily a b) ⟨0⟩ ⟨1⟩ f) (labelledArrow X (pairFamily a b) ⟨1⟩ ⟨0⟩ g)

/-- For morphisms `f : a ⟶ b` and `g : b ⟶ a` of the homotopy category of the truncation of
`X`: some arrow in the class of `g` is right adjoint to some arrow in the class of `f`
(`IsRightAdjointArrow`). -/
def IsRightAdjointHom {a b : hoCat ((truncation 1 1).obj X)} (f : a ⟶ b) (g : b ⟶ a) : Prop :=
  ∃ (l : (((truncation 1 1).obj X).homSpace a.as b.as).Obj)
    (r : (((truncation 1 1).obj X).homSpace b.as a.as).Obj),
    hoCat.homMk l = f ∧ hoCat.homMk r = g ∧ IsRightAdjointArrow X l r

end

end StandardForms.AnySize
