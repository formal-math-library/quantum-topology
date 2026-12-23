import Canon.Lemmas.DouglasReutter.GraphStateSum
import Canon.Lemmas.DouglasReutter.LineStateSum
import Canon.Published2.DouglasReutter.Representatives

/-!
# Tests for choices of representatives

* A simplicial skeleton gives a choice of representatives, with the same states; so every semistrict
  monoidal 2-category has such a choice.
* Two chosen objects at one edge are not equivalent, and two chosen 1-morphisms at one triangle are
  not isomorphic.
* For the words of graded finite sets, with the lines as representatives, a triangle labelled by a
  line is chosen, and one labelled by the empty word is not.
-/

namespace Published2.DouglasReutter.RepresentativesSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open _root_.DouglasReutter

universe w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The choice of representatives that a simplicial skeleton makes: the same at all edges and at all
triangles. -/
def ofSkeleton (ω : Skeleton M) : Representatives M V where
  obj _ _ _ := ω.obj
  hom _ _ _ _ _ := ω.hom
  isSimple_of_mem h := ω.isSimple_of_mem h
  simple_of_mem _ _ _ h := ω.simple_of_mem h
  existsUnique_obj _ A h := ω.existsUnique_obj A h
  existsUnique_hom f h₁ h₂ h₃ h := ω.existsUnique_hom f h₁ h₂ h₃ h

/-- The states with labels chosen by a skeleton are those with values in it. -/
theorem contains_ofSkeleton (ω : Skeleton M) (Γ : State M K) :
    (ofSkeleton ω).Contains Γ ↔ Γ.IsIn ω :=
  Iff.rfl

/-- Representatives can be chosen in every semistrict monoidal 2-category. -/
theorem nonempty_representatives : Nonempty (Representatives M V) :=
  (nonempty_skeleton_semistrictMonoidal M).map ofSkeleton

/-- Equivalent objects chosen at one edge are equal. -/
theorem eq_of_equivalence (ω : Representatives M V) {x y : V} {hxy : x < y} {A X : B}
    (hA : A ∈ ω.obj x y hxy) (hX : X ∈ ω.obj x y hxy) (e : Nonempty (Bicategory.Equivalence A X)) :
    A = X :=
  (ω.existsUnique_obj hxy A (ω.isSimple_of_mem hA)).unique
    ⟨hA, ⟨Bicategory.Equivalence.id A⟩⟩ ⟨hX, e⟩

/-- Isomorphic 1-morphisms chosen at one triangle are equal. -/
theorem eq_of_iso (ω : Representatives M V) {x y z : V} {hxy : x < y} {hyz : y < z} {A X Y : B}
    (hA : A ∈ ω.obj x y hxy) (hX : X ∈ ω.obj y z hyz) (hY : Y ∈ ω.obj x z (hxy.trans hyz))
    {f g : M.tensorObj A X ⟶ Y} (hf : f ∈ ω.hom x y z hxy hyz A X Y)
    (hg : g ∈ ω.hom x y z hxy hyz A X Y) (e : f ≅ g) : f = g :=
  (ω.existsUnique_hom f hA hX hY (ω.simple_of_mem hA hX hY hf)).unique
    ⟨hf, ⟨Iso.refl f⟩⟩ ⟨hg, ⟨e⟩⟩

section Words

open GradedWords

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] (c : Bichar G k)

/-- The states of lines have chosen labels when the lines are the representatives. -/
theorem contains_lineState (g : K.OrdTriangle → G) :
    (ofSkeleton (lineSkeleton c)).Contains (lineState c K g) :=
  lineState_isIn c g

/-- The state of a triangle with the empty word, which is isomorphic to the line of degree zero. -/
def emptyWordState : State (semistrict c) (⊤ : PreAbstractSimplicialComplex (Fin 3)) where
  obj _ := MonoidalSingleObj.star _
  hom _ := (Word.nil : Word G k)
  isSimple_obj _ := isSimple_deloop _
  simple_hom _ := simple_nil

/-- The state with the empty word has no chosen labels when the lines are the representatives. -/
theorem not_contains_emptyWordState :
    ¬ (ofSkeleton (lineSkeleton c)).Contains (emptyWordState c) := fun h =>
  (h.2 ⟨(0, 1, 2), by decide, by decide, ⟨0, by simp⟩⟩).elim fun _ => List.cons_ne_nil _ _

end Words

end Published2.DouglasReutter.RepresentativesSanity
