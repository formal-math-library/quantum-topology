import Canon.TangleGeneral.Smoothing.Proofs.SmoothMargins

/-!
# Natural choices for the stages of legs

Choosing allowed values is a trivial fibration, so it has a section: smooth allowed values are
chosen at every simplex at once, commuting with the maps of simplices.  So a stage which needs a
rate large enough or a radius small enough is natural with these values.

## Main definitions

* `TangleGeneral.SmoothMargins.choice`: the chosen values of a simplex.

## Main results

* `TangleGeneral.SmoothMargins.choice_map`: they are natural.
* `TangleGeneral.SmoothMargins.allows_choice`, `isSmooth_choice`: they are allowed and smooth.
-/

open CategoryTheory Limits Opposite HigherBord

noncomputable section

namespace TangleGeneral.SmoothMargins

variable {K : SSet.{0}} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] (R : SmoothMargins K X)

/-- **Choosing has a section.** -/
theorem exists_section : ∃ s : K ⟶ R.marked, s ≫ R.proj = 𝟙 K := by
  have := R.rlp_proj (initial.to K) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to R.marked) (initial.to K) R.proj (𝟙 K) :=
    ⟨Limits.initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- A simplex with its chosen values. -/
def chosen : K ⟶ R.marked :=
  R.exists_section.choose

/-- **The chosen values of a simplex.** -/
def choice {L : SimplexCategoryᵒᵖ} (x : K.obj L) : ExtSimplex L.unop.len → X :=
  (R.chosen.app L x).1.2

/-- They are smooth. -/
theorem isSmooth_choice {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    ExtSimplex.IsSmooth (R.choice x) :=
  (R.chosen.app L x).2.1

/-- They are allowed. -/
theorem allows_choice {L : SimplexCategoryᵒᵖ} (x : K.obj L) (s : ExtSimplex L.unop.len) :
    R.Allows x s (R.choice x s) := by
  have e : (R.chosen ≫ R.proj).app L x = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app R.exists_section.choose_spec L) x
  exact Eq.subst (motive := fun y ↦ R.Allows y s (R.choice x s)) e ((R.chosen.app L x).2.2 s)

/-- **They are natural.** -/
theorem choice_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : K.obj L)
    (s : ExtSimplex L'.unop.len) :
    R.choice (K.map f x) s = R.choice x (ExtSimplex.map f.unop.toOrderHom s) := by
  show (R.chosen.app L' (K.map f x)).1.2 s = _
  rw [NatTrans.naturality_apply R.chosen f x]
  rfl

end TangleGeneral.SmoothMargins
