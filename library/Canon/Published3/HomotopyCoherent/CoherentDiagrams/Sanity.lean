/-
Tests for the simplicial set of homotopy coherent diagrams.
-/
import Canon.Published3.HomotopyCoherent.CoherentDiagrams
import Canon.Published3.HomotopyCoherent.CoherentFunctor.Sanity

/-!
# Tests for the simplicial set of homotopy coherent diagrams

Its vertices are the diagrams, and an edge gives a map from every object of the first diagram to the
object of the second one.  Over an ordinary category it is the nerve of the functor category.
-/

namespace Published3.CoherentDiagramsSanity

universe v u v' u'

open CategoryTheory SimplicialCategory Simplicial CoherentNerve

section

variable {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A homotopy coherent diagram as a vertex. -/
def vertex (F : CoherentFunctor J C) : (coherentDiagrams J C) _⦋0⦌ :=
  F.restrict (CategoryTheory.Prod.fst J (Fin 1))

/-- The vertices are the homotopy coherent diagrams. -/
theorem bijective_vertex : Function.Bijective (vertex (J := J) (C := C)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun F => CoherentFunctor.restrict F (Prod.sectL J (0 : Fin 1)), fun _ => rfl, fun F => ?_⟩
  have h : CategoryTheory.Prod.fst J (Fin 1) ⋙ Prod.sectL J 0 = 𝟭 (J × Fin 1) :=
    CategoryTheory.Functor.hext (fun p => Prod.ext rfl (Subsingleton.elim _ _)) fun p q f => by
      obtain ⟨p, i⟩ := p
      obtain ⟨q, j⟩ := q
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      rfl
  exact congrArg (CoherentFunctor.restrict F) h

/-- The map that an edge gives at an object of `J`, from its first end to its second. -/
noncomputable def component (α : (coherentDiagrams J C) _⦋1⦌) (j : J) :
    CoherentFunctor.obj ((coherentDiagrams J C).δ 1 α) (j, 0) ⟶
      CoherentFunctor.obj ((coherentDiagrams J C).δ 0 α) (j, 0) :=
  CoherentFunctor.arrow (p := (j, (0 : Fin 2))) (q := (j, (1 : Fin 2))) α
    (𝟙 j, homOfLE (Fin.zero_le 1))

end

/-- In the thickening of `0 < 1` there is no edge from `1` to `0`. -/
theorem source_le_target (α : (coherentDiagrams (Fin 1) (SimplicialThickening (Fin 2))) _⦋1⦌) :
    (CoherentFunctor.obj (SimplicialObject.δ (coherentDiagrams _ _) 1 α) (0, 0)).as ≤
      (CoherentFunctor.obj (SimplicialObject.δ (coherentDiagrams _ _) 0 α) (0, 0)).as :=
  SimplicialThickening.Path.le (component α 0)

/-- Over a category with discrete mapping spaces they form the nerve of the functor category. -/
noncomputable def isoNerve (J : Type u') [Category.{v'} J] (D : Type u) [Category.{v} D] :
    coherentDiagrams J (DiscreteHoms D) ≅ nerve (J ⥤ D) :=
  NatIso.ofComponents
    (fun _ => (CoherentFunctor.equivFunctor.trans Functor.curryingFlipEquiv.symm).toIso) fun θ => by
      ext F
      refine congrArg Functor.curryingFlipEquiv.symm
        (a₂ := (𝟭 J).prod θ.unop.toOrderHom.monotone.functor ⋙ CoherentFunctor.equivFunctor F) ?_
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun p q f =>
        heq_of_eq (CoherentFunctor.restrict_arrow F _ f)

end Published3.CoherentDiagramsSanity
