import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceCriterion

/-!
# Deformations of data and readings

When the simplices of a simplicial set have data, pulled back along maps of vertices, a natural
deformation of the data that depends on the simplices alone is a homotopy of self-maps, and
natural values of the data that depend on the simplices alone are a map out of it.  A map read
back by such values is inverse to them up to homotopy once deformations joined end to end lead
from the identity to it.

## Main definitions

* `TangleGeneral.Higher.SimplexData X`: data of the simplices of `X`.
* `TangleGeneral.Higher.SimplexData.Stage`: a natural deformation of the data.
* `TangleGeneral.Higher.SimplexData.Stage.map`: the self-map at a time.
* `TangleGeneral.Higher.SimplexData.Reading`: natural values of the data.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.mk_map`: the two ends are homotopic.
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherTangle.Bridge (cylinderMap ι₀_cylinderMap ι₁_cylinderMap)

noncomputable section

namespace TangleGeneral.Higher

universe u

/-- Data of the simplices of a simplicial set, pulled back along maps of vertices; a simplex may
have several. -/
structure SimplexData (X : SSet.{0}) where
  /-- The data at a level. -/
  Data : SimplexCategoryᵒᵖ → Type u
  /-- The simplex of data. -/
  toSimplex : ∀ {L}, Data L → X.obj L
  /-- Every simplex has data. -/
  exists_eq : ∀ {L} (z : X.obj L), ∃ D, toSimplex D = z
  /-- The pullback of data. -/
  comap : ∀ {L L'}, (L ⟶ L') → Data L → Data L'
  toSimplex_comap : ∀ {L L'} (f : L ⟶ L') (D : Data L),
    toSimplex (comap f D) = X.map f (toSimplex D)

namespace SimplexData

variable {X : SSet.{0}} (S : SimplexData.{u} X)

/-- Chosen data of a simplex. -/
def choose {L : SimplexCategoryᵒᵖ} (z : X.obj L) : S.Data L :=
  (S.exists_eq z).choose

/-- The chosen data have the simplex. -/
theorem toSimplex_choose {L : SimplexCategoryᵒᵖ} (z : X.obj L) : S.toSimplex (S.choose z) = z :=
  (S.exists_eq z).choose_spec

/-- A deformation of the data by times at the vertices: data of one simplex give one simplex at
each time, and it commutes with the maps of vertices. -/
structure Stage where
  /-- The data at given times. -/
  deform : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L → S.Data L
  congr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → S.toSimplex (deform w D) = S.toSimplex (deform w D')
  natural : ∀ {L L'} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    S.toSimplex (deform (w ∘ f.unop.toOrderHom) (S.comap f D)) =
      X.map f (S.toSimplex (deform w D))

namespace Stage

variable {S} (Φ Ψ : S.Stage)

/-- A simplex, deformed. -/
def deformed {L : SimplexCategoryᵒᵖ} (z : X.obj L) (w : Fin (L.unop.len + 1) → ℝ) : X.obj L :=
  S.toSimplex (Φ.deform w (S.choose z))

/-- It is computed by any data of the simplex. -/
theorem deformed_eq {L : SimplexCategoryᵒᵖ} {z : X.obj L} {D : S.Data L} (h : S.toSimplex D = z)
    (w : Fin (L.unop.len + 1) → ℝ) : Φ.deformed z w = S.toSimplex (Φ.deform w D) :=
  Φ.congr w ((S.toSimplex_choose z).trans h.symm)

/-- Deformed simplices commute with maps of vertices. -/
theorem map_deformed {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : X.obj L)
    (w : Fin (L.unop.len + 1) → ℝ) :
    X.map f (Φ.deformed z w) = Φ.deformed (X.map f z) (w ∘ f.unop.toOrderHom) :=
  (Φ.natural f w _).symm.trans (Φ.deformed_eq
    ((S.toSimplex_comap f _).trans (congrArg (X.map f) (S.toSimplex_choose z))) _).symm

/-- **The self-map at a time.** -/
def map (a : ℝ) : X ⟶ X where
  app _ := ↾fun z ↦ Φ.deformed z fun _ ↦ a
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦ (Φ.map_deformed f z fun _ ↦ a).symm

/-- **The two ends of a deformation are homotopic.** -/
theorem mk_map : HomotopyClass.mk (Φ.map 0) = HomotopyClass.mk (Φ.map 1) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := cylinderMap (fun _ ↦ Φ.deformed) fun f ↦ Φ.map_deformed f
      h₀ := ι₀_cylinderMap _ _ fun _ _ ↦ rfl
      h₁ := ι₁_cylinderMap _ _ fun _ _ ↦ rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- Deformations with the same simplices at two times have the same self-maps there. -/
theorem map_congr {a b : ℝ} (h : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
    S.toSimplex (Φ.deform (fun _ ↦ a) D) = S.toSimplex (Ψ.deform (fun _ ↦ b) D)) :
    Φ.map a = Ψ.map b :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ h L (S.choose z)

/-- A deformation which keeps every simplex at a time is the identity there. -/
theorem map_eq_id {a : ℝ} (h : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
    S.toSimplex (Φ.deform (fun _ ↦ a) D) = S.toSimplex D) : Φ.map a = 𝟙 X :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    (h L (S.choose z)).trans (S.toSimplex_choose z)

end Stage

/-- Values of the data which depend on the simplices alone and commute with maps of vertices. -/
structure Reading (R : SSet.{0}) where
  /-- The value of data. -/
  read : ∀ {L}, S.Data L → R.obj L
  congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → read D = read D'
  natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L), read (S.comap f D) = R.map f (read D)

namespace Reading

variable {S} {R : SSet.{0}} (r : S.Reading R)

/-- **The reading as a map.** -/
def map : X ⟶ R where
  app _ := ↾fun z ↦ r.read (S.choose z)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦
    (r.congr ((S.toSimplex_choose _).trans ((S.toSimplex_comap f _).trans
      (congrArg (X.map f) (S.toSimplex_choose z))).symm)).trans (r.natural f _)

/-- It is computed by any data of the simplex. -/
theorem map_toSimplex {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    r.map.app L (S.toSimplex D) = r.read D :=
  r.congr (S.toSimplex_choose _)

end Reading

end SimplexData

end TangleGeneral.Higher
