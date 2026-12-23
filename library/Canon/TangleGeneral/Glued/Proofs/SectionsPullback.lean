import Canon.TangleGeneral.Local.Proofs.PointedTensor

/-!
# Sections of fibre products

The sections of a fibre product over `T` are the sections of one factor with a
family of points of the other over the same family of points of the base.

## Main definitions

* `TangleGeneral.Glued.sectionSpace π`: the space of sections of `π : W ⟶ T`.

## Main results

* `TangleGeneral.Glued.isPullback_sectionSpace`: the sections of a fibre product.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Glued

variable {T W Y K B : SSet.{0}}

/-- The identity of `T`, as a point of the maps from `T` to itself. -/
abbrev idPoint (T : SSet.{0}) : 𝟙_ SSet.{0} ⟶ (ihom T).obj T :=
  MonoidalClosed.curry (fst T (𝟙_ SSet.{0}))

/-- The sections of a map to `T`: the maps out of `T` over the identity. -/
abbrev sectionSpace (π : W ⟶ T) : SSet.{0} :=
  pullback ((ihom T).map π) (idPoint T)

/-- The family of a section. -/
abbrev sectionSpaceι (π : W ⟶ T) : sectionSpace π ⟶ (ihom T).obj W :=
  pullback.fst _ _

/-- Sections are carried along maps over `T`. -/
def sectionSpaceMap {π : W ⟶ T} {ρ : Y ⟶ T} (a : W ⟶ Y) (ha : a ≫ ρ = π) :
    sectionSpace π ⟶ sectionSpace ρ :=
  pullback.lift (sectionSpaceι π ≫ (ihom T).map a) (pullback.snd _ _) (by
    rw [Category.assoc, ← Functor.map_comp, ha]
    exact pullback.condition)

/-- The family of a carried section. -/
@[reassoc]
theorem sectionSpaceMap_ι {π : W ⟶ T} {ρ : Y ⟶ T} (a : W ⟶ Y) (ha : a ≫ ρ = π) :
    sectionSpaceMap a ha ≫ sectionSpaceι ρ = sectionSpaceι π ≫ (ihom T).map a :=
  pullback.lift_fst _ _ _

/-- **Sections of a fibre product.** If `W` is the fibre product of `Y` and `K` over `B`, a section
of it is a section of `Y` with a family of points of `K` over the same points of `B`. -/
theorem isPullback_sectionSpace {π : W ⟶ T} {ρ : Y ⟶ T} {a : W ⟶ Y} {c : W ⟶ K} {f : Y ⟶ B}
    {κ : K ⟶ B} (sq : IsPullback a c f κ) (ha : a ≫ ρ = π) :
    IsPullback (sectionSpaceMap a ha) (sectionSpaceι π ≫ (ihom T).map c)
      (sectionSpaceι ρ ≫ (ihom T).map f)
      ((ihom T).map κ) := by
  have top : IsPullback (sectionSpaceMap a ha) (sectionSpaceι π) (sectionSpaceι ρ)
      ((ihom T).map a) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := (ihom T).map ρ) ?_
      (sectionSpaceMap_ι a ha) (IsPullback.of_hasPullback _ _).flip
    rw [sectionSpaceMap, pullback.lift_snd, ← Functor.map_comp, ha]
    exact (IsPullback.of_hasPullback _ _).flip
  exact top.paste_vert (sq.map (ihom T))

end TangleGeneral.Glued
