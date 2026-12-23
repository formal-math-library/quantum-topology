import Canon.TangleGeneral.Glued.Proofs.SimplexSections

/-!
# Families over a point of the base

When a family of maps `T ⊗ X ⟶ Y` is compatible with maps of `X` and `Y` to `B`, it restricts to
a family between their fibres over a point of `B`, and a trivial fibration over `B` restricts to
a trivial fibration of the fibres.  For maps out of diagrams, `B` is the space of maps out of a
common base of the diagrams and the point a constant map.

## Main definitions

* `TangleGeneral.Glued.fibreFamily`: the family between the fibres.
* `TangleGeneral.Glued.prismMap`: the map of products with the simplices given by a map.

## Main results

* `TangleGeneral.Glued.rlp_fibre`: trivial fibrations over `B` are ones on the fibres.
* `TangleGeneral.Glued.SimplexFamily.pull_base`: families under a base are compatible.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits
open TangleGeneral.Local (Diagram sing singMap prism)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Glued

variable {T X Y B P : SSet.{0}} {q : X ⟶ B} {q' : Y ⟶ B}

/-- A family compatible with maps to `B`, between the fibres over a point of `B`. -/
def fibreFamily (F : T ⊗ X ⟶ Y) (h : F ≫ q' = snd T X ≫ q) (c : P ⟶ B) :
    T ⊗ pullback q c ⟶ pullback q' c :=
  pullback.lift (T ◁ pullback.fst q c ≫ F) (snd T _ ≫ pullback.snd q c) (by
    rw [Category.assoc, h, whiskerLeft_snd_assoc, Category.assoc, pullback.condition])

/-- The maps of a family between fibres. -/
@[reassoc (attr := simp)]
theorem fibreFamily_fst (F : T ⊗ X ⟶ Y) (h : F ≫ q' = snd T X ≫ q) (c : P ⟶ B) :
    fibreFamily F h c ≫ pullback.fst q' c = T ◁ pullback.fst q c ≫ F :=
  pullback.lift_fst _ _ _

/-- **A trivial fibration over `B` is one on the fibres.** -/
theorem rlp_fibre {p : X ⟶ Y} (w : p ≫ q' = q)
    (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p) (c : P ⟶ B) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (pullback.map q c q' c p (𝟙 P) (𝟙 B) (by simp [w]) (by simp)) := by
  have sq : IsPullback (pullback.fst q c)
      (pullback.map q c q' c p (𝟙 P) (𝟙 B) (by simp [w]) (by simp)) p (pullback.fst q' c) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd q' c) (v₂₂ := q') ?_
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback q' c)
    rw [pullback.map, pullback.lift_snd, Category.comp_id, w]
    exact IsPullback.of_hasPullback q c
  exact MorphismProperty.of_isPullback sq hp

variable {N : ℕ} {E G D : SimplexCategory ⥤ Diagram N} {Z : Diagram N}

/-- The map of products with the simplices given by a map of diagrams. -/
def prismMap {A A' : Diagram N} (g : A ⟶ A') : prism A ⟶ prism A' :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ ((Functor.whiskeringLeft _ _ SSet.{0}).map g))

/-- Restriction along it is restriction of mapping spaces. -/
theorem singMap_prismMap {A A' : Diagram N} (g : A ⟶ A') (Z : Diagram N) :
    singMap (prismMap g) Z = mapSpace.precomp g Z :=
  rfl

/-- A family which keeps a common base pulls maps back compatibly with restriction to the base. -/
theorem SimplexFamily.pull_base (f : SimplexFamily T G D) {γ : E ⟶ G} {γ' : E ⟶ D}
    (h : ∀ m s, γ.app m ≫ f.app m s = γ'.app m) :
    f.pull Z ≫ singMap γ Z = snd T _ ≫ singMap γ' Z := by
  ext l x
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (x.2 : D.obj l.unop ⟶ Z)) (h l.unop x.1))

end TangleGeneral.Glued
