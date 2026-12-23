import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.GraphGrading
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory

/-!
# Tests for the category of graphs

The category of graphs is the diagrammatic Bott–Samelson category without its shifts.

* Forgetting the shifts, `B_w(n) ↦ w`, is a faithful linear monoidal functor.
* The morphisms that come from `B_x(a) ⟶ B_y(b)` are those of degree `b - a`, and every morphism is
  uniquely a sum of morphisms of different degrees.
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

universe u v w

namespace ComplementaryLemmas.GraphCategory.Sanity

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} {h : Type w} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- A class of combinations of graphs of degree `n` as a morphism of the category of graphs. -/
def ofGraphSpace (x y : List B) (n : ℤ) :
    P.GraphSpace cs x y n →ₗ[k] ((mk x : GraphCategory P cs) ⟶ mk y) :=
  Submodule.mapQ _ _ (Submodule.inclusion (le_iSup (P.graphCombinations x y) n))
    fun _ hc => mem_consequences hc

section Forget

variable [Finite B] {hb : P.IsBalanced} {hd : P.IsDemazureSurjective}

open DiagrammaticBottSamelsonCategory (homMk exists_homMk homMk_eq_homMk_iff homMk_whiskerRight
  whiskerLeft_homMk)

variable (P cs hb hd) in
/-- Forgetting the shifts. -/
def forgetShift : DiagrammaticBottSamelsonCategory P cs hb hd ⥤ GraphCategory P cs where
  obj X := mk X.word
  map {X Y} f := ofGraphSpace X.word Y.word (Y.shift - X.shift) f
  map_id X := rfl
  map_comp f g := by
    obtain ⟨c, hc, rfl⟩ := exists_homMk f
    obtain ⟨d, hd, rfl⟩ := exists_homMk g
    rfl

variable {X Y : DiagrammaticBottSamelsonCategory P cs hb hd}

theorem map_homMk (c : P.LayerAlgebra)
    (hc : c ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)) :
    (forgetShift P cs hb hd).map (homMk X Y c hc) =
      graph ((forgetShift P cs hb hd).obj X) ((forgetShift P cs hb hd).obj Y) c
        (mem_combinations hc) :=
  rfl

/-- Property: the shifted category has no relations that the category of graphs has not. -/
instance : (forgetShift P cs hb hd).Faithful where
  map_injective {X Y} f g e := by
    obtain ⟨c, hc, rfl⟩ := exists_homMk f
    obtain ⟨d, hd, rfl⟩ := exists_homMk g
    rw [map_homMk, map_homMk, graph_eq_graph_iff] at e
    rw [homMk_eq_homMk_iff]
    have := GraphModel.part_mem_relationCombinations (Y.shift - X.shift) e
    rwa [GraphModel.part_of_mem _ (sub_mem hc hd), if_pos rfl] at this

/-- Value: the morphisms that come from `B_x(a) ⟶ B_y(b)` are those of degree `b - a`. -/
theorem range_map : Set.range ((forgetShift P cs hb hd).map : (X ⟶ Y) → _) =
    (homogeneous ((forgetShift P cs hb hd).obj X) ((forgetShift P cs hb hd).obj Y)
      (Y.shift - X.shift) : Set _) := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨c, hc, rfl⟩ := exists_homMk g
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨homMk X Y c hc, rfl⟩

instance : (forgetShift P cs hb hd).Additive where
  map_add {X Y} f g := map_add (ofGraphSpace X.word Y.word (Y.shift - X.shift)) f g

instance : (forgetShift P cs hb hd).Linear k where
  map_smul {X Y} f r := map_smul (ofGraphSpace X.word Y.word (Y.shift - X.shift)) r f

/-- Property: forgetting the shifts keeps tensor products. -/
instance : (forgetShift P cs hb hd).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso X Y := Iso.refl _
      μIso_hom_natural_left {X Y} f Z := by
        obtain ⟨c, hc, rfl⟩ := exists_homMk f
        rw [homMk_whiskerRight, map_homMk, map_homMk, graph_whiskerRight]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right {X Y} Z f := by
        obtain ⟨c, hc, rfl⟩ := exists_homMk f
        rw [whiskerLeft_homMk, map_homMk, map_homMk, whiskerLeft_graph]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity X Y Z := by
        have e : (forgetShift P cs hb hd).map (α_ X Y Z).hom =
            (α_ ((forgetShift P cs hb hd).obj X) ((forgetShift P cs hb hd).obj Y)
              ((forgetShift P cs hb hd).obj Z)).hom := by
          rw [DiagrammaticBottSamelsonCategory.associator_hom, map_homMk, associator_hom]
          rfl
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
          Category.comp_id]
        exact e
      left_unitality X := by
        rw [DiagrammaticBottSamelsonCategory.leftUnitor_hom, map_homMk, leftUnitor_hom]
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality X := by
        rw [DiagrammaticBottSamelsonCategory.rightUnitor_hom, map_homMk, rightUnitor_hom]
        simp only [Iso.refl_hom]
        erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }

end Forget

/-- Property: every morphism is uniquely a sum of morphisms of different degrees. -/
theorem isInternal_homogeneous (X Y : GraphCategory P cs) :
    DirectSum.IsInternal (homogeneous X Y) :=
  GraphModel.isInternal_homogeneous X Y

end ComplementaryLemmas.GraphCategory.Sanity

end
