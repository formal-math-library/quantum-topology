/-
Tests for the maps of the homotopy fibre product.
-/
import Canon.Published3.SimplicialSet.HomotopyFibreProduct

/-!
# Tests for the maps of the homotopy fibre product
-/

namespace Published3

namespace HomotopyFibreProductSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits HigherCat
open HomotopyFibreProduct (path homotopy ofNerve)

variable {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- A constant path starts and ends at its point. -/
theorem const_pathEnds (Z : SSet.{u}) : pathSpace.const Z ≫ pathEnds Z = lift (𝟙 Z) (𝟙 Z) := by
  rw [pathEnds, comp_lift, pathSpace.const_ev, pathSpace.const_ev]

/-- In the interval a path leads from the vertex `0` to the vertex `1`. -/
theorem exists_pathEnds_interval : ∃ p : Δ[0] ⟶ pathSpace (Δ[1] : SSet.{u}),
    p ≫ pathEnds Δ[1] = lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
  obtain ⟨p, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2
    ((stdSimplex_nonempty_edge_iff.{u} (0 : Fin 2) 1).2 (by decide))
  exact ⟨p, by rw [pathEnds, comp_lift, h₀, h₁]⟩

/-- In the interval no path leads from the vertex `1` to the vertex `0`. -/
theorem not_exists_pathEnds_interval : ¬ ∃ p : Δ[0] ⟶ pathSpace (Δ[1] : SSet.{u}),
    p ≫ pathEnds Δ[1] = lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  rintro ⟨p, hp⟩
  rw [pathEnds, comp_lift] at hp
  have h := (stdSimplex_nonempty_edge_iff.{u} (1 : Fin 2) 0).1
    ((pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨p, by simpa using congrArg (· ≫ fst _ _) hp,
      by simpa using congrArg (· ≫ snd _ _) hp⟩)
  exact absurd h (by decide)

/-- The homotopy fibre product is the pullback of the end point map of the path space along the
product of the two maps. -/
theorem isPullback : IsPullback (path f g)
    (lift (HomotopyFibreProduct.fst f g) (hoPullback.snd f g)) (pathEnds Z) (f ⊗ₘ g) := by
  have h := (IsPullback.of_hasPullback
    (lift (fst X Y ≫ f) (snd X Y ≫ g)) (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))).flip
  rw [lift_fst_comp_snd_comp] at h
  have h' : lift (HomotopyFibreProduct.fst f g) (hoPullback.snd f g) =
      pullback.fst (lift (fst X Y ≫ f) (snd X Y ≫ g))
        (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact lift_fst _ _
    · exact lift_snd _ _
  rw [h']
  exact h

/-- For two identities the projection takes the start of a path. -/
theorem fst_id (Z : SSet.{u}) :
    HomotopyFibreProduct.fst (𝟙 Z) (𝟙 Z) = path (𝟙 Z) (𝟙 Z) ≫ pathSpace.ev Z 0 :=
  (Category.comp_id _).symm.trans (hoPullback.condition₀ (𝟙 Z) (𝟙 Z))

/-- The homotopy, restricted along a map, runs through the paths that the map picks. -/
theorem whiskerRight_homotopy {K : SSet.{u}} (φ : K ⟶ hoPullback f g) :
    φ ▷ Δ[1] ≫ (homotopy f g).h = (β_ _ _).hom ≫ MonoidalClosed.uncurry (φ ≫ path f g) := by
  rw [MonoidalClosed.uncurry_natural_left]
  exact BraidedCategory.braiding_naturality_left_assoc φ Δ[1] _

/-- A map to the homotopy fibre product is a map `a` to `X`, a map `b` to `Y` and a homotopy from
`a ≫ f` to `b ≫ g`. -/
theorem existsUnique_hom {K : SSet.{u}} (a : K ⟶ X) (b : K ⟶ Y)
    (H : SSet.Homotopy (a ≫ f) (b ≫ g)) :
    ∃! φ : K ⟶ hoPullback f g, φ ≫ HomotopyFibreProduct.fst f g = a ∧
      φ ≫ hoPullback.snd f g = b ∧ φ ▷ Δ[1] ≫ (homotopy f g).h = H.h := by
  have hb : ∀ i : Fin 2, pathSpace.incl K i ≫ (β_ Δ[1] K).hom =
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  have h₀ : a ≫ f = MonoidalClosed.curry ((β_ Δ[1] K).hom ≫ H.h) ≫ pathSpace.ev Z 0 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, reassoc_of% hb 0]
    exact H.h₀.symm
  have h₁ : b ≫ g = MonoidalClosed.curry ((β_ Δ[1] K).hom ≫ H.h) ≫ pathSpace.ev Z 1 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, reassoc_of% hb 1]
    exact H.h₁.symm
  refine ⟨hoPullback.mk a b _ h₀ h₁, ⟨hoPullback.mk_fst _ _ _ _ _, hoPullback.mk_snd _ _ _ _ _, ?_⟩,
    fun φ ⟨hf, hg, hp⟩ => hoPullback.hom_ext (hf.trans (hoPullback.mk_fst _ _ _ _ _).symm)
      (hg.trans (hoPullback.mk_snd _ _ _ _ _).symm) ?_⟩
  · rw [whiskerRight_homotopy, path, hoPullback.mk_path, MonoidalClosed.uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  · rw [hoPullback.mk_path]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, ← hp, whiskerRight_homotopy, path,
      SymmetricCategory.symmetry_assoc]

section Nerve

variable {C D E W : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E] [Category.{u} W]
  (F : C ⥤ E) (G : D ⥤ E)

/-- The comparison respects the projections and sends the isomorphisms of the categorical fibre
product to the homotopy that they define between the nerves. -/
theorem ofNerve_comp :
    ofNerve F G ≫ HomotopyFibreProduct.fst _ _ = nerveMap (CategoricalPullback.π₁ F G) ∧
      ofNerve F G ≫ hoPullback.snd _ _ = nerveMap (CategoricalPullback.π₂ F G) ∧
      ofNerve F G ▷ Δ[1] ≫ (homotopy (nerveMap F) (nerveMap G)).h =
        (nerveHomotopy (CatCommSq.iso (CategoricalPullback.π₁ F G)
          (CategoricalPullback.π₂ F G) F G).hom).h := by
  rw [whiskerRight_homotopy, ofNerve, FurtherTheory.RelativeMapping.nerveToHoPullback]
  refine ⟨hoPullback.mk_fst _ _ _ _ _, hoPullback.mk_snd _ _ _ _ _, ?_⟩
  rw [path, hoPullback.mk_path, MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]
  rfl

/-- Over a groupoid the comparison is an isomorphism. -/
theorem isIso_ofNerve [IsGroupoid E] : IsIso (ofNerve F G) :=
  FurtherTheory.RelativeMapping.isIso_nerveToHoPullback F G

/-- Over the category of an arrow `0 ⟶ 1` the comparison is not an isomorphism for the functors
that pick the two objects: there is a path between them, but no isomorphism. -/
theorem not_isIso_ofNerve : ¬ IsIso (ofNerve
    ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2))
    ((Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2))) := by
  intro h
  obtain ⟨φ, -⟩ := (existsUnique_hom
    (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)))
    (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2))) (𝟙 _) (𝟙 _)
    (nerveHomotopy ((Functor.const (Discrete PUnit.{1})).map
      (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)))).exists
  let s : ComposableArrows _ 0 := (φ ≫ inv (ofNerve
    ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2))
    ((Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2)))).app (Opposite.op ⦋0⦌)
      (ComposableArrows.mk₀ ⟨⟨⟩⟩)
  exact absurd (leOfHom (s.obj 0).iso.inv) (show ¬ (1 : Fin 2) ≤ 0 by decide)

end Nerve

end HomotopyFibreProductSanity

end Published3
