import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Published2.HomotopyPullback.Preserving

/-!
# Tests for functors that preserve homotopy pullback squares

* `preserves_id`, `preserves_whiskeringLeft`: the identity functor, and restriction along a functor.
* `preserves_comp`: composites, when the values of the first functor are diagrams of Kan complexes.
* `not_preserves_support`: the functor that takes every nonempty space to a point does not preserve
  the square of two different points of a discrete space.
-/

namespace Published2.PreservesHomotopyPullbacksSanity

universe u v₁ v₂ v₃ w₁ w₂ w₃

open CategoryTheory Opposite Simplicial HigherCat

variable {J : Type w₁} {K : Type w₂} {L : Type w₃} [Category.{v₁} J] [Category.{v₂} K]
  [Category.{v₃} L]

/-- The identity functor preserves homotopy pullback squares. -/
theorem preserves_id : PreservesHomotopyPullbacks (𝟭 (J ⥤ SSet.{u})) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h ↦ h

/-- Restriction of diagrams along a functor preserves homotopy pullback squares. -/
theorem preserves_whiskeringLeft (G : K ⥤ J) :
    PreservesHomotopyPullbacks ((Functor.whiskeringLeft K J SSet.{u}).obj G) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h k ↦ h (G.obj k)

/-- Composites preserve homotopy pullback squares, when the first functor keeps diagrams of Kan
complexes. -/
theorem preserves_comp {F : (J ⥤ SSet.{u}) ⥤ K ⥤ SSet.{u}} {G : (K ⥤ SSet.{u}) ⥤ L ⥤ SSet.{u}}
    (hF : PreservesHomotopyPullbacks F) (hG : PreservesHomotopyPullbacks G)
    (h : ∀ X : J ⥤ SSet.{u}, (∀ j, SSet.KanComplex (X.obj j)) →
      ∀ k, SSet.KanComplex ((F.obj X).obj k)) : PreservesHomotopyPullbacks (F ⋙ G) :=
  fun W X Y Z a b f g hW hX hY hZ sq ↦ hG _ _ _ _ (h W hW) (h X hX) (h Y hY) (h Z hZ)
    (hF a b f g hW hX hY hZ sq)

/-- The functor on sets that takes every nonempty set to a point. -/
def support : Type ⥤ Type where
  obj A := Trunc A
  map f := ↾Trunc.map f
  map_id A := by
    ext x
    exact Subsingleton.elim _ _
  map_comp f g := by
    ext x
    exact Subsingleton.elim _ _

/-- The empty set over a point. -/
private def noPoint : Empty ⟶ Unit := ↾fun x ↦ x.elim

/-- A point of the set with two elements. -/
private def point (b : Bool) : Unit ⟶ Bool := ↾fun _ ↦ b

private theorem isPullback_points : IsPullback noPoint noPoint (point true) (point false) :=
  (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨by ext x; exact x.elim, fun x ↦ x.elim, fun _ _ e ↦ absurd e Bool.true_eq_false_eq_False⟩

/-- The functor that takes every nonempty space to a point does not preserve homotopy pullback
squares: two different points of a discrete space have an empty homotopy fibre product. -/
theorem not_preserves_support : ¬ PreservesHomotopyPullbacks ((Functor.whiskeringRight
    (Discrete PUnit.{1}) SSet.{0} SSet.{0}).obj
      ((evaluation _ _).obj (op ⦋0⦌) ⋙ support ⋙ SimplicialObject.const Type)) := by
  intro h
  have sq := h ((Functor.const _).map (discrete.map noPoint))
    ((Functor.const _).map (discrete.map noPoint))
    ((Functor.const _).map (discrete.map (point true)))
    ((Functor.const _).map (discrete.map (point false))) (fun _ ↦ discrete_kanComplex _)
    (fun _ ↦ discrete_kanComplex _) (fun _ ↦ discrete_kanComplex _) (fun _ ↦ discrete_kanComplex _)
    (fun _ ↦ (isHomotopyPullback_discrete_iff _ _ _ _).2 isPullback_points) ⟨⟨⟩⟩
  obtain ⟨t, -⟩ := ((Limits.Types.isPullback_iff _ _ _ _).1 ((isHomotopyPullback_discrete_iff
    (support.map noPoint) (support.map noPoint) (support.map (point true))
      (support.map (point false))).1 sq)).2.2 (Trunc.mk ()) (Trunc.mk ())
        (Subsingleton.elim (α := Trunc Bool) _ _)
  exact t.exists_rep.elim fun x _ ↦ x.elim

/-- Not every functor preserves homotopy pullback squares. -/
theorem exists_not_preserves :
    ∃ F : (Discrete PUnit.{1} ⥤ SSet.{0}) ⥤ Discrete PUnit.{1} ⥤ SSet.{0},
      ¬ PreservesHomotopyPullbacks F :=
  ⟨_, not_preserves_support⟩

end Published2.PreservesHomotopyPullbacksSanity
