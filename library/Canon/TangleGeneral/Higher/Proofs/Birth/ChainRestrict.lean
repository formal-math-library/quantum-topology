import Canon.TangleGeneral.Higher.Proofs.Birth.Chain

/-!
# Data and deformations on a part

A deformation of data which keeps a part of the simplices, as one whose profiles keep least slopes
in a convex set, deforms the data of that part, and the readings restrict to it.  So one chain
serves every part which its stages keep.

## Main definitions

* `TangleGeneral.Higher.SimplexData.restrict`: the data of the simplices of a part.
* `TangleGeneral.Higher.SimplexData.Stage.restrict`: a deformation which keeps the part.
* `TangleGeneral.Higher.SimplexData.Stage.onInf`: a deformation which keeps a part, on data of
  the common part.
* `TangleGeneral.Higher.SimplexData.Reading.restrict`: a reading on the part.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace TangleGeneral.Higher.SimplexData

variable {X : SSet.{0}} (S : SimplexData X) (A : X.Subcomplex)

/-- The data of the simplices of a part. -/
def restrict : SimplexData (A : SSet.{0}) where
  Data L := {D : S.Data L // S.toSimplex D ∈ A.obj L}
  toSimplex D := ⟨S.toSimplex D.1, D.2⟩
  exists_eq z := ⟨⟨S.choose z.1, (S.toSimplex_choose z.1).symm ▸ z.2⟩,
    Subtype.ext (S.toSimplex_choose z.1)⟩
  comap f D := ⟨S.comap f D.1, (S.toSimplex_comap f D.1).symm ▸ A.map f D.2⟩
  toSimplex_comap f D := Subtype.ext (S.toSimplex_comap f D.1)

variable {S A}

/-- A deformation which keeps the part, on the data of the part. -/
def Stage.restrict (Φ : S.Stage) (h : ∀ (L : SimplexCategoryᵒᵖ)
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    S.toSimplex D ∈ A.obj L → S.toSimplex (Φ.deform w D) ∈ A.obj L) :
    (S.restrict A).Stage where
  deform w D := ⟨Φ.deform w D.1, h _ w D.1 D.2⟩
  congr w _ _ e := Subtype.ext (Φ.congr w (congrArg Subtype.val e))
  natural f w D := Subtype.ext (Φ.natural f w D.1)

section Inf

variable {Y : SSet.{0}} {Z B : Y.Subcomplex} {S₀ : SimplexData (Z : SSet.{0})}

/-- **A deformation which keeps a part, on data of the common part.** -/
def Stage.onInf (Φ : S₀.Stage)
    (h : ∀ (L : SimplexCategoryᵒᵖ) (w : Fin (L.unop.len + 1) → ℝ) (D : S₀.Data L),
      (S₀.toSimplex D).1 ∈ B.obj L → (S₀.toSimplex (Φ.deform w D)).1 ∈ B.obj L)
    (T : SimplexData ((Z ⊓ B : Y.Subcomplex) : SSet.{0})) : T.Stage where
  deform {L} w D :=
    T.choose ⟨(Φ.deformed (⟨(T.toSimplex D).1, (T.toSimplex D).2.1⟩ : (Z : SSet.{0}).obj L) w).1,
      (Φ.deformed _ w).2,
      h L w _ ((congrArg Subtype.val (S₀.toSimplex_choose _)).symm ▸ (T.toSimplex D).2.2)⟩
  congr {L} w _ _ e := congrArg (fun z ↦ T.toSimplex (T.choose z)) <| Subtype.ext <|
    congrArg (fun z ↦ (Φ.deformed (z : (Z : SSet.{0}).obj L) w).1) <|
      Subtype.ext (congrArg Subtype.val e :)
  natural {L L'} f w D := by
    refine (T.toSimplex_choose _).trans (Eq.trans ?_
      (congrArg (((Z ⊓ B : Y.Subcomplex) : SSet.{0}).map f) (T.toSimplex_choose _).symm))
    refine Subtype.ext (Eq.trans ?_ (congrArg Subtype.val (Φ.map_deformed f
      (⟨(T.toSimplex D).1, (T.toSimplex D).2.1⟩ : (Z : SSet.{0}).obj L) w)).symm)
    exact congrArg (fun z ↦ (Φ.deformed (z : (Z : SSet.{0}).obj L') _).1)
      (Subtype.ext (congrArg Subtype.val (T.toSimplex_comap f D) :))

/-- Its values are those of the deformation, on any data of the simplex. -/
theorem Stage.toSimplex_onInf (Φ : S₀.Stage)
    (h : ∀ (L : SimplexCategoryᵒᵖ) (w : Fin (L.unop.len + 1) → ℝ) (D : S₀.Data L),
      (S₀.toSimplex D).1 ∈ B.obj L → (S₀.toSimplex (Φ.deform w D)).1 ∈ B.obj L)
    (T : SimplexData ((Z ⊓ B : Y.Subcomplex) : SSet.{0})) {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ) (D : T.Data L) (D₀ : S₀.Data L)
    (hD : (S₀.toSimplex D₀).1 = (T.toSimplex D).1) :
    (T.toSimplex ((Φ.onInf h T).deform w D)).1 = (S₀.toSimplex (Φ.deform w D₀)).1 :=
  (congrArg Subtype.val (T.toSimplex_choose _)).trans
    (congrArg Subtype.val (Φ.deformed_eq (Subtype.ext hD) w))

end Inf

/-- A reading on the part. -/
def Reading.restrict {R : SSet.{0}} (r : S.Reading R) (A : X.Subcomplex) :
    (S.restrict A).Reading R where
  read D := r.read D.1
  congr e := r.congr (congrArg Subtype.val e)
  natural f D := r.natural f D.1

/-- It is the reading followed by the inclusion. -/
theorem Reading.map_restrict {R : SSet.{0}} (r : S.Reading R) :
    (r.restrict A).map = A.ι ≫ r.map :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine (r.map_toSimplex ((S.restrict A).choose z).1).symm.trans ?_
    exact congrArg (r.map.app L) (congrArg Subtype.val ((S.restrict A).toSimplex_choose z))

end TangleGeneral.Higher.SimplexData
