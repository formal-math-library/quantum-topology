import Canon.PrTensor.Presentation.Proofs.Model.CollageSpan

/-!
# Points given on pure cells

Cells of a span isomorphic to the pure cells of componentwise points form a point of its collage
as soon as their composites and units are componentwise on pure cells: the laws of the point are
those of the components.

## Main definitions

* `BraidedDualizability.BrTensModel.pointOfPure`: the point.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}
  {S : Fin m → Bool} (X : CollageSpan B S) (π : ∀ a, CollagePoint (B a))

/-- The tuple of the cells of componentwise points. -/
abbrev tuplePoint {i j : P} (h : i ≤ j) : TupleCell B S i j h :=
  fun s ↦ (π s.1).cell i j h

/-- The componentwise composites of points. -/
def tuplePointComp {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    TupleCell.mul h h' (tuplePoint (S := S) π h) (tuplePoint π h') ≅
      tuplePoint π (h.trans h') :=
  Pi.isoMk fun s ↦ (π s.1).compIso h h'

variable (S) in
/-- The componentwise comparison of units with points. -/
def tuplePointUnit (i : P) : TupleCell.unit B S i ≅ tuplePoint π le_rfl :=
  Pi.isoMk fun s ↦ (π s.1).unitIso i

/-- Cells with the pure cells of componentwise points as values, whose composites and units are
componentwise on pure cells, form a point. -/
def pointOfPure (cell : ∀ (i j : P) (h : i ≤ j), X.collage.Cell i j h)
    (e : ∀ {i j : P} (h : i ≤ j), cell i j h ≅ (X.pure i j h).obj (tuplePoint π h))
    (c : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      X.collage.mul h h' (cell i j h) (cell j l h') ≅ cell i l (h.trans h'))
    (u : ∀ i, X.collage.unit i ≅ cell i i le_rfl)
    (hc : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      (c h h').hom ≫ (e (h.trans h')).hom = X.collage.mulHom h h' (e h).hom (e h').hom ≫
        (X.μ h h' _ _).hom ≫ (X.pure i l (h.trans h')).map (tuplePointComp π h h').hom)
    (hu : ∀ i, (u i).hom ≫ (e le_rfl).hom =
      (X.ε i).hom ≫ (X.pure i i le_rfl).map (tuplePointUnit S π i).hom) :
    CollagePoint X.collage where
  cell := cell
  compIso := c
  unitIso := u
  compIso_assoc {i j l p} h h' h'' := by
    refine (cancel_mono (e ((h.trans h').trans h'')).hom).1 ?_
    rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left]
    simp only [Category.assoc]
    rw [hc (h.trans h') h'', hc h (h'.trans h''), Collage.mulHom_comp_assoc, hc h h',
      Collage.mulHom_comp_assoc, hc h' h'', Category.id_comp, Category.id_comp]
    have t : TupleCell.mulHom (h.trans h') h'' (tuplePointComp (S := S) π h h').hom (𝟙 _) ≫
        (tuplePointComp π (h.trans h') h'').hom =
      (TupleCell.assoc h h' h'' _ _ _).hom ≫
        TupleCell.mulHom h (h'.trans h'') (𝟙 _) (tuplePointComp π h' h'').hom ≫
          (tuplePointComp π h (h'.trans h'')).hom := funext fun s ↦ by
      have := (π s.1).compIso_assoc h h' h''
      rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left] at this
      exact this
    have n₁ : ∀ {z₀ z} (f : z₀ ⟶ z),
        X.collage.mulHom (h.trans h') h'' ((X.pure i l (h.trans h')).map f)
            (𝟙 ((X.pure l p h'').obj (tuplePoint π h''))) ≫ (X.μ _ _ _ _).hom =
          (X.μ _ _ _ _).hom ≫ (X.pure _ _ _).map (TupleCell.mulHom (h.trans h') h'' f (𝟙 _)) :=
      fun f ↦ by rw [← X.μ_naturality, CategoryTheory.Functor.map_id]
    have n₂ : ∀ {z₀ z} (f : z₀ ⟶ z),
        X.collage.mulHom h (h'.trans h'') (𝟙 ((X.pure i j h).obj (tuplePoint π h)))
            ((X.pure j p (h'.trans h'')).map f) ≫ (X.μ _ _ _ _).hom =
          (X.μ _ _ _ _).hom ≫ (X.pure _ _ _).map (TupleCell.mulHom h (h'.trans h'') (𝟙 _) f) :=
      fun f ↦ by rw [← X.μ_naturality, CategoryTheory.Functor.map_id]
    have sl : ∀ {a b c d : X.collage.Cell i l (h.trans h')} {a' b' : X.collage.Cell l p h''}
        (f : a ⟶ b) (g : b ⟶ c) (w : c ⟶ d) (v : a' ⟶ b'),
        X.collage.mulHom (h.trans h') h'' (f ≫ g ≫ w) v =
          X.collage.mulHom _ _ f v ≫ X.collage.mulHom _ _ g (𝟙 b') ≫
            X.collage.mulHom _ _ w (𝟙 b') := fun f g w v ↦ by simp [Collage.mulHom_comp]
    have sr : ∀ {a b c d : X.collage.Cell j p (h'.trans h'')} {a' b' : X.collage.Cell i j h}
        (f : a ⟶ b) (g : b ⟶ c) (w : c ⟶ d) (v : a' ⟶ b'),
        X.collage.mulHom h (h'.trans h'') v (f ≫ g ≫ w) =
          X.collage.mulHom _ _ v f ≫ X.collage.mulHom _ _ (𝟙 b') g ≫
            X.collage.mulHom _ _ (𝟙 b') w := fun f g w v ↦ by simp [Collage.mulHom_comp]
    rw [sl, sr]
    simp only [Category.assoc]
    rw [reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp, ← Functor.map_comp, t,
      Functor.map_comp, reassoc_of% X.μ_assoc, ← Collage.assoc_naturality_assoc]
  compIso_lu {i j} h := by
    refine (cancel_mono (e h).hom).1 ?_
    rw [← Collage.mulHom_id_right]
    simp only [Category.assoc]
    rw [hc le_rfl h, Collage.mulHom_comp_assoc, hu, Category.id_comp]
    have t : TupleCell.mulHom le_rfl h (tuplePointUnit S π i).hom (𝟙 _) ≫
        (tuplePointComp π le_rfl h).hom = (TupleCell.lu h (tuplePoint π h)).hom :=
      funext fun s ↦ by
        have := (π s.1).compIso_lu h
        rw [← Collage.mulHom_id_right] at this
        exact this
    have n₁ : X.collage.mulHom le_rfl h ((X.pure i i le_rfl).map (tuplePointUnit S π i).hom)
        (𝟙 ((X.pure i j h).obj (tuplePoint π h))) ≫ (X.μ _ _ _ _).hom =
        (X.μ _ _ _ _).hom ≫ (X.pure i j h).map
          (TupleCell.mulHom le_rfl h (tuplePointUnit S π i).hom (𝟙 _)) := by
      rw [← X.μ_naturality, CategoryTheory.Functor.map_id]
    rw [← Category.comp_id (e h).hom, ← Collage.mulHom_comp_assoc, reassoc_of% n₁,
      ← Functor.map_comp, t, ← Category.id_comp (X.ε i).hom, ← Category.comp_id (e h).hom,
      ← Collage.mulHom_comp_assoc, X.μ_lu, Collage.mulHom_id_left, Collage.lu_naturality]
    simp only [Category.comp_id]
  compIso_ru {i j} h := by
    refine (cancel_mono (e h).hom).1 ?_
    rw [← Collage.mulHom_id_left]
    simp only [Category.assoc]
    rw [hc h le_rfl, Collage.mulHom_comp_assoc, hu, Category.id_comp]
    have t : TupleCell.mulHom h le_rfl (𝟙 _) (tuplePointUnit S π j).hom ≫
        (tuplePointComp π h le_rfl).hom = (TupleCell.ru h (tuplePoint π h)).hom :=
      funext fun s ↦ by
        have := (π s.1).compIso_ru h
        rw [← Collage.mulHom_id_left] at this
        exact this
    have n₁ : X.collage.mulHom h le_rfl (𝟙 ((X.pure i j h).obj (tuplePoint π h)))
        ((X.pure j j le_rfl).map (tuplePointUnit S π j).hom) ≫ (X.μ _ _ _ _).hom =
        (X.μ _ _ _ _).hom ≫ (X.pure i j h).map
          (TupleCell.mulHom h le_rfl (𝟙 _) (tuplePointUnit S π j).hom) := by
      rw [← X.μ_naturality, CategoryTheory.Functor.map_id]
    rw [← Category.comp_id (e h).hom, ← Collage.mulHom_comp_assoc, reassoc_of% n₁,
      ← Functor.map_comp, t, ← Category.id_comp (X.ε j).hom, ← Category.comp_id (e h).hom,
      ← Collage.mulHom_comp_assoc, X.μ_ru, Collage.mulHom_id_right, Collage.ru_naturality]
    simp only [Category.comp_id]

end BraidedDualizability.BrTensModel

end
