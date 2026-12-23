import Mathlib.CategoryTheory.Localization.Construction

/-!
# Classes in a homotopy pullback of mapping spaces

Let `F : D ⥤ C` be a functor between categories with weak equivalences. A span over `F` consists
of a map `boundary ⟶ bulk` in `C` and a map `boundary ⟶ F positive`, with `positive` in `D`.
Such spans form a category, with the componentwise weak equivalences. For an object `T` of `D`
the constant span on `T` is `(F T, F T, T)` with identity legs. A morphism, in the localisation of
spans, from `X` to this constant span is a class of a compatible triple of a map
`X.bulk → F T`, a map `X.positive → T` and a homotopy between their restrictions to `X.boundary`.
The set of these classes is used where a homotopy pullback
`Map(bulk, F T) ×ʰ_{Map(boundary, F T)} Map(positive, T)` of mapping spaces is taken up to
homotopy: it is the set of compatible pairs when only isomorphisms are inverted, and the set of
positive components when the leg to the bulk is a weak equivalence.
-/

universe v v' u u'

open CategoryTheory

namespace Canon.StableHomotopy

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A span `bulk ⟵ boundary ⟶ F positive` over a functor `F : D ⥤ C`. -/
structure PositivitySpan (F : D ⥤ C) where
  /-- The object carrying the whole theory. -/
  bulk : C
  /-- The object to which the two sides are restricted. -/
  boundary : C
  /-- The object carrying the positive theory. -/
  positive : D
  /-- The inclusion of the boundary in the bulk. -/
  incl : boundary ⟶ bulk
  /-- The comparison of the boundary with the positive side. -/
  proj : boundary ⟶ F.obj positive

namespace PositivitySpan

variable {F : D ⥤ C}

/-- A map of spans: three maps commuting with the two legs. -/
@[ext]
structure Hom (X Y : PositivitySpan F) where
  /-- The map of bulk objects. -/
  bulk : X.bulk ⟶ Y.bulk
  /-- The map of boundary objects. -/
  boundary : X.boundary ⟶ Y.boundary
  /-- The map of positive objects. -/
  positive : X.positive ⟶ Y.positive
  incl_comm : X.incl ≫ bulk = boundary ≫ Y.incl := by cat_disch
  proj_comm : X.proj ≫ F.map positive = boundary ≫ Y.proj := by cat_disch

attribute [reassoc] Hom.incl_comm Hom.proj_comm

instance : Category (PositivitySpan F) where
  Hom := Hom
  id X := { bulk := 𝟙 _, boundary := 𝟙 _, positive := 𝟙 _ }
  comp f g :=
    { bulk := f.bulk ≫ g.bulk
      boundary := f.boundary ≫ g.boundary
      positive := f.positive ≫ g.positive
      incl_comm := by simp [f.incl_comm_assoc, g.incl_comm]
      proj_comm := by simp [f.proj_comm_assoc, g.proj_comm] }

@[ext]
theorem hom_ext {X Y : PositivitySpan F} {f g : X ⟶ Y} (hb : f.bulk = g.bulk)
    (hc : f.boundary = g.boundary) (hp : f.positive = g.positive) : f = g :=
  Hom.ext hb hc hp

/-- The bulk object, as a functor. -/
@[simps]
def bulkFunctor (F : D ⥤ C) : PositivitySpan F ⥤ C where
  obj X := X.bulk
  map f := Hom.bulk f

/-- The boundary object, as a functor. -/
@[simps]
def boundaryFunctor (F : D ⥤ C) : PositivitySpan F ⥤ C where
  obj X := X.boundary
  map f := Hom.boundary f

/-- The positive object, as a functor. -/
@[simps]
def positiveFunctor (F : D ⥤ C) : PositivitySpan F ⥤ D where
  obj X := X.positive
  map f := Hom.positive f

/-- The constant span `(F T, F T, T)` on an object of `D`. -/
@[simps]
def constant (F : D ⥤ C) (T : D) : PositivitySpan F where
  bulk := F.obj T
  boundary := F.obj T
  positive := T
  incl := 𝟙 _
  proj := 𝟙 _

/-- A map of spans is a weak equivalence when each of its three components is one. -/
def weakEquivalences (F : D ⥤ C) (WC : MorphismProperty C) (WD : MorphismProperty D) :
    MorphismProperty (PositivitySpan F) :=
  fun _ _ f => WC f.bulk ∧ WC f.boundary ∧ WD f.positive

end PositivitySpan

open PositivitySpan

variable {F : D ⥤ C} (WC : MorphismProperty C) (WD : MorphismProperty D)

/-- The components of the homotopy pullback of `Map(X.bulk, F T) → Map(X.boundary, F T)` and
`Map(X.positive, T) → Map(X.boundary, F T)`: maps from `X` to the constant span on `T` after
inverting the componentwise weak equivalences. -/
abbrev HomotopyPullbackClasses (X : PositivitySpan F) (T : D) : Type _ :=
  (weakEquivalences F WC WD).Q.obj X ⟶ (weakEquivalences F WC WD).Q.obj (constant F T)

namespace HomotopyPullbackClasses

variable {WC WD}

/-- The bulk component on the localised categories. -/
noncomputable def bulkLift :
    (weakEquivalences F WC WD).Localization ⥤ WC.Localization :=
  Localization.Construction.lift (bulkFunctor F ⋙ WC.Q)
    fun _ _ f hf => WC.Q_inverts f.bulk hf.1

/-- The positive component on the localised categories. -/
noncomputable def positiveLift :
    (weakEquivalences F WC WD).Localization ⥤ WD.Localization :=
  Localization.Construction.lift (positiveFunctor F ⋙ WD.Q)
    fun _ _ f hf => WD.Q_inverts f.positive hf.2.2

variable {X : PositivitySpan F} {T : D}

/-- The first projection of the homotopy pullback. -/
noncomputable def toBulk (x : HomotopyPullbackClasses WC WD X T) :
    WC.Q.obj X.bulk ⟶ WC.Q.obj (F.obj T) :=
  bulkLift.map x

/-- The second projection of the homotopy pullback. -/
noncomputable def toPositive (x : HomotopyPullbackClasses WC WD X T) :
    WD.Q.obj X.positive ⟶ WD.Q.obj T :=
  positiveLift.map x

/-- A strictly compatible pair of maps gives a class. -/
noncomputable def mk (f : X.bulk ⟶ F.obj T) (g : X.positive ⟶ T) (h : X.incl ≫ f = X.proj ≫ F.map g) :
    HomotopyPullbackClasses WC WD X T :=
  (weakEquivalences F WC WD).Q.map
    ({ bulk := f, boundary := X.incl ≫ f, positive := g,
       incl_comm := by simp [constant]
       proj_comm := h.symm.trans (Category.comp_id _).symm } : X ⟶ constant F T)

/-- Restriction of classes along a map of spans. -/
noncomputable def restrict {Y : PositivitySpan F} (r : Y ⟶ X) (x : HomotopyPullbackClasses WC WD X T) :
    HomotopyPullbackClasses WC WD Y T :=
  (weakEquivalences F WC WD).Q.map r ≫ x

end HomotopyPullbackClasses

end Canon.StableHomotopy
