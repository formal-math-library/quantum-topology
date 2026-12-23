import Canon.CobordismProgram.Realisation
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Published2.DiagramDiagonal

/-!
# Tests for the diagonal of a simplicial diagram of simplicial sets

* The diagonal of a constant simplicial diagram is that diagram, and every diagram is the diagonal
  of its sets of simplices. So both simplicial directions count.
* The diagonal preserves colimits, monomorphisms, products with a simplicial set and objectwise weak
  equivalences.
* At each object it is the realisation of an n-uple simplicial space with `n = 1`.
-/

namespace Published2.DiagramDiagonal.DiagonalSanity

universe w v u

open CategoryTheory HigherCat Limits MonoidalCategory Opposite

variable {D : Type w} [Category.{v} D]

/-! ### The two directions -/

/-- Property.  The diagonal of a constant simplicial diagram is that diagram, naturally. -/
theorem nonempty_const_comp_iso (D : Type w) [Category.{v} D] :
    Nonempty (SimplicialObject.const (D ⥤ SSet.{u}) ⋙ diagonal D ≅ 𝟭 (D ⥤ SSet.{u})) :=
  ⟨NatIso.ofComponents fun _ => NatIso.ofComponents fun _ => NatIso.ofComponents fun _ =>
    Iso.refl _⟩

/-- Property.  A diagram `F` is the diagonal of its sets of simplices, that is of the simplicial
diagram with the discrete simplicial set on the `p`-simplices of `F(d)` in degree `p` at `d`. -/
theorem nonempty_levels_iso (F : D ⥤ SSet.{u}) :
    Nonempty ((diagonal D).obj (Functor.flip F ⋙
      (Functor.whiskeringRight D (Type u) SSet.{u}).obj (Functor.const _)) ≅ F) :=
  ⟨NatIso.ofComponents fun _ => NatIso.ofComponents fun _ => Iso.refl _⟩

/-! ### What the diagonal preserves -/

/-- Property.  The diagonal preserves small colimits. -/
theorem preservesColimitsOfShape (D : Type w) [Category.{v} D] (J : Type u) [SmallCategory J] :
    PreservesColimitsOfShape J (diagonal.{w, v, u} D) :=
  preservesColimitsOfShape_of_evaluation _ J fun d =>
    preservesColimitsOfShape_of_evaluation _ J fun q =>
      inferInstanceAs (PreservesColimitsOfShape J ((evaluation _ (D ⥤ SSet.{u})).obj q ⋙
        (evaluation D SSet.{u}).obj d ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj q))

/-- Property.  The diagonal preserves monomorphisms. -/
theorem mono_map {X Y : SimplicialObject (D ⥤ SSet.{u})} (f : X ⟶ Y) [Mono f] :
    Mono ((diagonal D).map f) :=
  have (d : D) : Mono (((diagonal D).map f).app d) :=
    have (q : SimplexCategoryᵒᵖ) : Mono ((((diagonal D).map f).app d).app q) :=
      inferInstanceAs (Mono (((evaluation _ (D ⥤ SSet.{u})).obj q ⋙
        (evaluation D SSet.{u}).obj d ⋙ (evaluation _ (Type u)).obj q).map f))
    NatTrans.mono_of_mono_app _
  NatTrans.mono_of_mono_app _

/-- Property.  The diagonal preserves products with a simplicial set, taken in each degree and at
each object. -/
theorem nonempty_tensor_iso (X : SimplicialObject (D ⥤ SSet.{u})) (K : SSet.{u}) :
    Nonempty ((diagonal D).obj
        (X ⋙ (Functor.whiskeringRight D SSet.{u} SSet.{u}).obj (tensorRight K)) ≅
      (diagonal D).obj X ⋙ tensorRight K) :=
  ⟨NatIso.ofComponents fun _ => NatIso.ofComponents fun _ => Iso.refl _⟩

/-- Property.  The diagonal of an objectwise weak equivalence is an objectwise weak equivalence. -/
theorem isWeakEquivalence_map {X Y : SimplicialObject (D ⥤ SSet.{u})} (f : X ⟶ Y)
    (hf : ∀ p d, IsWeakEquivalence ((f.app p).app d)) (d : D) :
    IsWeakEquivalence (((diagonal D).map f).app d) :=
  CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map
    (((flipFunctor _ _ _).map f).app d) fun p => hf p d

/-! ### The neighbouring notion -/

/-- Link.  At each object the diagonal is the realisation of the simplicial space at that object,
read as an n-uple simplicial space with `n = 1`. -/
theorem nonempty_realisation_iso (X : SimplicialObject (D ⥤ SSet.{u})) (d : D) :
    Nonempty (((diagonal D).obj X).obj d ≅ (CobordismProgram.realisation 1).obj
      ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ (Functor.flip X).obj d)) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun f => (Category.comp_id _).trans
    ((((X.map f).app d).naturality f).symm.trans (Category.id_comp _).symm)⟩

end Published2.DiagramDiagonal.DiagonalSanity
