/-
Points, pointings and good 2-morphisms over a sub-4-category.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopCalculus
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitCells
import Canon.PrTensor.RigidBrTens

/-!
# Pointed cells of a presented space

Let `A` be presented as `BrTens`, read in a bicategory by a comparison, and let `R` be a
sub-4-category. A point of an object is the point of an object of `R` moved along an equivalence.
A pointing `π : q ⟶ t` of a 1-morphism out of the unit is, in a frame of the point `q`, the
inclusion of the unit object of a 1-morphism `D` of `R` out of the vector spaces, followed by an
identification of `D` with `t`. A 2-morphism between two pointed 1-morphisms is good when in such
identifications it is a 2-morphism of `R`.

For a 1-morphism `f` from an object with point `p` to one with point `q`, a pointing of `f` is one
of `p ≫ f`, and a 2-morphism `M` is good when `p ◁ M` is.

* `BraidedDualizability.RigidField.PointFrame`, `IsPoint`: points.
* `BraidedDualizability.RigidField.Pointing`, `IsValid`: pointings.
* `BraidedDualizability.RigidField.IsGood`: good 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {B : Type u'} [Bicategory.{w, w'} B]
  (C₀ : Comparison P.complete B)

/-- The image of a labelled object. -/
abbrev labelObj (i : (oneLabels P).Bicat C₀) : B :=
  ((oneLabels P).transportData C₀).obj i.val

/-- The image of a labelled 1-morphism. -/
abbrev labelHom {i j : (oneLabels P).Bicat C₀} (f : i ⟶ j) : labelObj P C₀ i ⟶ labelObj P C₀ j :=
  (((oneLabels P).transportData C₀).map i j).obj f

/-- The image of a labelled 2-morphism. -/
abbrev labelCell {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j} (φ : f ⟶ g) :
    labelHom P C₀ f ⟶ labelHom P C₀ g :=
  (((oneLabels P).transportData C₀).map i j).map φ

/-- The label of the point of an object. -/
abbrev pointLabel (i : (oneLabels P).Bicat C₀) : vectObj P C₀ ⟶ i :=
  (⟨algBack (Objects.point i.val.1), trivial⟩ :
    (⊤ : SubBrTens k).One ⟨BrTensCat.vect k, trivial⟩ i.val)

variable (R : SubBrTens k)

/-- A labelled 1-morphism is in a sub-4-category. -/
abbrev IsOneIn {i j : (oneLabels P).Bicat C₀} (f : i ⟶ j) : Prop :=
  R.one ((oneLabels P).label C₀ f).1

/-- A labelled 2-morphism is given by a 2-morphism of a sub-4-category. -/
def IsTwoIn {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j} (φ : f ⟶ g) : Prop :=
  ∃ M, twoMor P C₀ M = φ ∧ R.two M.1

/-- An identification of a point with the point of an object of `R`. -/
structure PointFrame {x : B} (p : labelObj P C₀ (vectObj P C₀) ⟶ x) where
  /-- The object. -/
  obj : (oneLabels P).Bicat C₀
  mem : R.obj obj.val.1
  /-- The equivalence with the pointed object. -/
  equiv : Bicategory.Equivalence (labelObj P C₀ obj) x
  /-- It carries the point of the object to the given one. -/
  iso : labelHom P C₀ (pointLabel P C₀ obj) ≫ equiv.hom ≅ p

/-- A 1-morphism out of the unit is a point over `R`. -/
def IsPoint {x : B} (p : labelObj P C₀ (vectObj P C₀) ⟶ x) : Prop :=
  Nonempty (PointFrame P C₀ R p)

variable {P C₀ R} {x : B} {q t t' : labelObj P C₀ (vectObj P C₀) ⟶ x}

/-- In a frame of a point, a presentation of a 2-morphism out of it by the inclusion of the unit
object of a 1-morphism of `R`. -/
structure Pointing (b : PointFrame P C₀ R q) (π : q ⟶ t) where
  /-- The 1-morphism. -/
  one : vectObj P C₀ ⟶ b.obj
  mem : IsOneIn P C₀ R one
  /-- The inclusion of its unit object. -/
  gen : pointLabel P C₀ b.obj ⟶ one
  hasRightGenerator : HasRightGenerator P gen
  /-- Its identification with the target. -/
  iso : labelHom P C₀ one ≫ b.equiv.hom ≅ t
  eq : b.iso.inv ≫ labelCell P C₀ gen ▷ b.equiv.hom ≫ iso.hom = π

variable (P C₀ R)

/-- A 2-morphism out of a point is a valid pointing over `R`. -/
def IsValid (π : q ⟶ t) : Prop :=
  ∃ b : PointFrame P C₀ R q, Nonempty (Pointing b π)

/-- A 2-morphism between two pointed 1-morphisms is good over `R`. -/
def IsGood (π : q ⟶ t) (σ : q ⟶ t') (μ : t ⟶ t') : Prop :=
  ∃ (b : PointFrame P C₀ R q) (a : Pointing b π) (a' : Pointing b σ) (φ : a.one ⟶ a'.one),
    IsTwoIn P C₀ R φ ∧ a.iso.hom ≫ μ = labelCell P C₀ φ ▷ b.equiv.hom ≫ a'.iso.hom

variable {P C₀ R}

theorem IsValid.isPoint {π : q ⟶ t} (h : IsValid P C₀ R π) : IsPoint P C₀ R q :=
  ⟨h.choose⟩

theorem IsGood.source {π : q ⟶ t} {σ : q ⟶ t'} {μ : t ⟶ t'} (h : IsGood P C₀ R π σ μ) :
    IsValid P C₀ R π :=
  ⟨h.choose, ⟨h.choose_spec.choose⟩⟩

theorem IsGood.target {π : q ⟶ t} {σ : q ⟶ t'} {μ : t ⟶ t'} (h : IsGood P C₀ R π σ μ) :
    IsValid P C₀ R σ :=
  ⟨h.choose, ⟨h.choose_spec.choose_spec.choose⟩⟩

/-- A valid pointing stays valid after an invertible 2-morphism. -/
theorem IsValid.comp_iso {π : q ⟶ t} (h : IsValid P C₀ R π) (e : t ≅ t') :
    IsValid P C₀ R (π ≫ e.hom) := by
  obtain ⟨b, ⟨a⟩⟩ := h
  exact ⟨b, ⟨{ a with iso := a.iso ≪≫ e, eq := by simp [← a.eq] }⟩⟩

/-- A point is validly pointed by its identity. -/
theorem IsPoint.isValid_id (h : IsPoint P C₀ R q)
    (hone : ∀ i : (oneLabels P).Bicat C₀, R.obj i.val.1 → IsOneIn P C₀ R (pointLabel P C₀ i)) :
    IsValid P C₀ R (𝟙 q) := by
  obtain ⟨b⟩ := h
  exact ⟨b, ⟨{ one := pointLabel P C₀ b.obj
               mem := hone b.obj b.mem
               gen := 𝟙 _
               hasRightGenerator := hasRightGenerator_id P _
               iso := b.iso
               eq := by simp }⟩⟩

end BraidedDualizability.RigidField

end
