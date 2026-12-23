import Canon.Published2.LongHopfLink
import Canon.Published2.RibbonCategory.Encircle.Sanity
import Canon.RibbonDiagram.Basic.Sanity

/-!
# Tests of the long Hopf link
-/

namespace Published2.LongHopfLink

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed ModifiedTrace.Example
open RibbonDiagramB

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Property. The value of the long Hopf link is the endomorphism of the strand given by a loop
around it. -/
theorem eval_diagram (θ : 𝟭 C ≅ 𝟭 C) (V W : C) :
    eval θ (diagram V W) = RibbonCategory.encircle θ (𝟙 W) V := by
  refine (eval_closeRight_eq_rightPartialTrace θ W _).trans ?_
  rw [RibbonCategory.encircle, whiskerLeft_id, Category.id_comp]
  rfl

/-- Property. For a twist, the long Hopf link closes up to the Hopf link: its value is the entry of
the S-matrix. -/
theorem eval_closure_diagram {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (V W : C) :
    eval θ (closure (diagram V W)) = sPairing θ V W :=
  eval_hopf_eq_sPairing hθ V W

end General

/-- Example. In a pointed category, with braiding scalars `b` and twist scalars `t`, a circle of
degree `w` around a strand of degree `x` has the value `b(x, w) b(w, x)` times the scalar
`t(w) b(w, -w)` of a free circle. -/
theorem scalar_eval_diagram {G R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}
    (t : G → Rˣ) (x w : Pointed b) :
    scalar (eval (autOfUnits t) (diagram x w)) =
      b.toFun x.deg w.deg * b.toFun w.deg x.deg * (t w.deg * b.toFun w.deg (-w.deg)) := by
  rw [eval_diagram]
  refine (RibbonCategory.EncircleSanity.scalar_encircle t (𝟙 w) x).trans ?_
  simp

end Published2.LongHopfLink
