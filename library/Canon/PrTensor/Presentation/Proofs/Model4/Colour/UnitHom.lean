import Canon.PrTensor.Presentation.Proofs.Model.UnitEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.GridUnitIcon
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.OfPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridPullbackId

/-!
# Morphisms of planes as morphisms of grids on one colour

The identity on the empty colour and the comparisons of copowers turn a morphism of planes into
one of their grids, strictly preserving identities and compatibly with restriction. Taking the
component at the point is fully faithful on icons between morphisms of grids of planes.

## Main definitions

* `BraidedDualizability.BrTensModel.GridHom.ofPlaneHom`: the extension;
* `BraidedDualizability.BrTensModel.GridHom.atPoint`: the component at the point.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.UnitVect

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B C : Plane k P Q}

/-- The morphism of the planes of a colour. -/
abbrev colourPlaneHom (F : PlaneHom A B) :
    ∀ b : Bool, PlaneHom (colourPlane A b) (colourPlane B b)
  | false => PlaneHom.id (trivialPlane k P Q)
  | true => F

variable (F : PlaneHom A B) {t u v w tu uv : Bool} {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)

/-- The comparison of the products of splittings of a plane. -/
def colourPlaneν (c : ColourSplit t u w) (X : (colourPlane A t).Cell i j h p q g)
    (Y : (colourPlane A u).Cell i j h p q g) :
    (colourPlaneProd B c).obj g h (((colourPlaneHom F t).box g h).obj X)
        (((colourPlaneHom F u).box g h).obj Y) ≅
      ((colourPlaneHom F w).box g h).obj ((colourPlaneProd A c).obj g h X Y) := by
  cases c
  · cases u
    · exact colourν (F.row p q g) (.left false) h X Y
    · exact colourν (F.row p q g) (.left true) h X Y
  · exact colourν (F.row p q g) .right h X Y

/-- The comparison of the units of the empty colour. -/
def colourPlaneOneIso {b : Bool} (hb : b = false) :
    (colourPlaneOne B hb).cell i j h p q g ≅
      ((colourPlaneHom F b).box g h).obj ((colourPlaneOne A hb).cell i j h p q g) := by
  subst hb
  exact colourOneIso (F.row p q g) rfl h

/-- The comparisons of the products of splittings of a plane respect associativity. -/
theorem colourPlaneν_α (a : ColourSplit t u tu) (b : ColourSplit tu v w) (c : ColourSplit u v uv)
    (d : ColourSplit t uv w) (X : (colourPlane A t).Cell i j h p q g)
    (Y : (colourPlane A u).Cell i j h p q g) (Z : (colourPlane A v).Cell i j h p q g) :
    (colourPlaneProd B b).map g h (colourPlaneν F g h a X Y).hom (𝟙 _) ≫
        (colourPlaneν F g h b _ Z).hom ≫
          ((colourPlaneHom F w).box g h).map (colourPlaneα g h a b c d X Y Z).hom =
      (colourPlaneα g h a b c d _ _ _).hom ≫
        (colourPlaneProd B d).map g h (𝟙 _) (colourPlaneν F g h c Y Z).hom ≫
          (colourPlaneν F g h d X _).hom := by
  cases a <;> cases b <;> cases c <;> cases d
  · cases v
    · exact colourν_α (F.row p q g) (.left false) (.left false) (.left false) (.left false) h X Y Z
    · exact colourν_α (F.row p q g) (.left false) (.left true) (.left true) (.left true) h X Y Z
  · exact colourν_α (F.row p q g) (.left true) .right .right (.left true) h X Y Z
  · exact colourν_α (F.row p q g) .right .right (.left false) .right h X Y Z

/-- The comparisons of the products of splittings of a plane are natural. -/
theorem colourPlaneν_naturality (c : ColourSplit t u w)
    {X X' : (colourPlane A t).Cell i j h p q g} (f : X ⟶ X')
    {Y Y' : (colourPlane A u).Cell i j h p q g} (f' : Y ⟶ Y') :
    (colourPlaneProd B c).map g h (((colourPlaneHom F t).box g h).map f)
        (((colourPlaneHom F u).box g h).map f') ≫ (colourPlaneν F g h c X' Y').hom =
      (colourPlaneν F g h c X Y).hom ≫
        ((colourPlaneHom F w).box g h).map ((colourPlaneProd A c).map g h f f') := by
  cases c
  · cases u
    · exact colourν_naturality (F.row p q g) (.left false) h f f'
    · exact colourν_naturality (F.row p q g) (.left true) h f f'
  · exact colourν_naturality (F.row p q g) .right h f f'

/-- The comparisons commute with composition along the rows. -/
theorem colourPlaneν_comp (c : ColourSplit t u w) {l : P} (h' : j ≤ l)
    (X : (colourPlane A t).Cell i j h p q g)
    (Y : (colourPlane A u).Cell i j h p q g) (X' : (colourPlane A t).Cell j l h' p q g)
    (Y' : (colourPlane A u).Cell j l h' p q g) :
    (((colourPlaneProd B c).row p q g).interchange h h' _ _ _ _).hom ≫
        (colourPlaneProd B c).map g (h.trans h') (((colourPlaneHom F t).row p q g).μ h h' X X').hom
          (((colourPlaneHom F u).row p q g).μ h h' Y Y').hom ≫
            (colourPlaneν F g (h.trans h') c _ _).hom =
      ((colourPlane B w).row p q g).mulHom h h' (colourPlaneν F g h c X Y).hom
          (colourPlaneν F g h' c X' Y').hom ≫
        (((colourPlaneHom F w).row p q g).μ h h' _ _).hom ≫
          ((colourPlaneHom F w).box g (h.trans h')).map
            (((colourPlaneProd A c).row p q g).interchange h h' X Y X' Y').hom := by
  cases c
  · cases u
    · exact colourν_comp (F.row p q g) (.left false) h h' X Y X' Y'
    · exact colourν_comp (F.row p q g) (.left true) h h' X Y X' Y'
  · exact colourν_comp (F.row p q g) .right h h' X Y X' Y'

/-- The comparisons respect units along the rows. -/
theorem colourPlaneν_unit (c : ColourSplit t u w) (i : P) :
    (((colourPlaneProd B c).row p q g).unitIso i).hom ≫
        (colourPlaneProd B c).map g le_rfl (((colourPlaneHom F t).row p q g).ε i).hom
          (((colourPlaneHom F u).row p q g).ε i).hom ≫ (colourPlaneν F g le_rfl c _ _).hom =
      (((colourPlaneHom F w).row p q g).ε i).hom ≫
        ((colourPlaneHom F w).box g le_rfl).map
          (((colourPlaneProd A c).row p q g).unitIso i).hom := by
  cases c
  · cases u
    · exact colourν_unit (F.row p q g) (.left false) i
    · exact colourν_unit (F.row p q g) (.left true) i
  · exact colourν_unit (F.row p q g) .right i

/-- The comparisons commute with composition along the columns. -/
theorem colourPlaneν_vcomp (c : ColourSplit t u w) {r : Q} (g' : q ≤ r)
    (X : (colourPlane A t).Cell i j h p q g)
    (Y : (colourPlane A u).Cell i j h p q g) (X' : (colourPlane A t).Cell i j h q r g')
    (Y' : (colourPlane A u).Cell i j h q r g') :
    ((colourPlaneProd B c).vinterchange g g' h _ _ _ _).hom ≫
        (colourPlaneProd B c).map (g.trans g') h ((colourPlaneHom F t).vμ g g' h X X').hom
          ((colourPlaneHom F u).vμ g g' h Y Y').hom ≫
            (colourPlaneν F (g.trans g') h c _ _).hom =
      ((colourPlane B w).vprod g g').map h (colourPlaneν F g h c X Y).hom
          (colourPlaneν F g' h c X' Y').hom ≫
        ((colourPlaneHom F w).vμ g g' h _ _).hom ≫
          ((colourPlaneHom F w).box (g.trans g') h).map
            ((colourPlaneProd A c).vinterchange g g' h X Y X' Y').hom := by
  cases c
  · cases u
    · exact colourν_comp (F.col i j h) (.left false) g g' X Y X' Y'
    · exact colourν_comp (F.col i j h) (.left true) g g' X Y X' Y'
  · exact colourν_comp (F.col i j h) .right g g' X Y X' Y'

/-- The comparisons respect units along the columns. -/
theorem colourPlaneν_vunit (c : ColourSplit t u w) (p : Q) :
    ((colourPlaneProd B c).vunitIso p h).hom ≫
        (colourPlaneProd B c).map le_rfl h ((colourPlaneHom F t).vε p h).hom
          ((colourPlaneHom F u).vε p h).hom ≫ (colourPlaneν F le_rfl h c _ _).hom =
      ((colourPlaneHom F w).vε p h).hom ≫
        ((colourPlaneHom F w).box le_rfl h).map ((colourPlaneProd A c).vunitIso p h).hom := by
  cases c
  · cases u
    · exact colourν_unit (F.col i j h) (.left false) p
    · exact colourν_unit (F.col i j h) (.left true) p
  · exact colourν_unit (F.col i j h) .right p

/-- The comparisons respect symmetry. -/
theorem colourPlaneν_σ (a : ColourSplit t u w) (b : ColourSplit u t w)
    (X : (colourPlane A t).Cell i j h p q g) (Y : (colourPlane A u).Cell i j h p q g) :
    (colourPlaneν F g h a X Y).hom ≫
        ((colourPlaneHom F w).box g h).map (colourPlaneσ g h a b X Y).hom =
      (colourPlaneσ g h a b _ _).hom ≫ (colourPlaneν F g h b Y X).hom := by
  cases a <;> cases b
  · exact colourν_σ (F.row p q g) (.left false) (.left false) h X Y
  · exact colourν_σ (F.row p q g) (.left true) .right h X Y
  · exact colourν_σ (F.row p q g) .right (.left true) h X Y

/-- A colour of one point is one of two constant ones. -/
theorem colour_cases (S : Fin 1 → Bool) : S = (fun _ ↦ false) ∨ S = fun _ ↦ true := by
  rcases IsColourEmpty.or_eq_const S with h | h
  · exact Or.inl (funext h)
  · exact Or.inr h

namespace GridHom

/-- The morphism of grids on one colour of a morphism of planes. -/
def ofPlaneHom : GridHom (GridData.ofPlane A) (GridData.ofPlane B) where
  hom S := colourPlaneHom F (S 0)
  ν {_ _ _} s {_ _} g {_ _} h := colourPlaneν F g h (.ofSum (s 0))
  oneIso {_} hS {_ _} g {_ _} h := colourPlaneOneIso F g h (hS 0)
  ν_naturality {_ _ _} s {_ _} g {_ _} h :=
    colourPlaneν_naturality F g h (.ofSum (s 0))
  ν_comp {_ _ _} s {_ _} g {_ _ _} h h' := colourPlaneν_comp F g h (.ofSum (s 0)) h'
  ν_unit {_ _ _} s {_ _} g i := colourPlaneν_unit F g (.ofSum (s 0)) i
  ν_vcomp {_ _ _} s {_ _ _} g g' {_ _} h := colourPlaneν_vcomp F g h (.ofSum (s 0)) g'
  ν_vunit {_ _ _} s p {_ _} h := colourPlaneν_vunit F h (.ofSum (s 0)) p
  oneIso_comp {S} hS {p q} g {i j l} h h' := by
    obtain rfl : S = fun _ ↦ false := funext hS
    exact colourOneIso_comp (F.row p q g) rfl h h'
  oneIso_unit {S} hS {p q} g i := by
    obtain rfl : S = fun _ ↦ false := funext hS
    exact colourOneIso_unit (F.row p q g) rfl i
  oneIso_vcomp {S} hS {p q r} g g' {i j} h := by
    obtain rfl : S = fun _ ↦ false := funext hS
    exact colourOneIso_comp (F.col i j h) rfl g g'
  oneIso_vunit {S} hS p {i j} h := by
    obtain rfl : S = fun _ ↦ false := funext hS
    exact colourOneIso_unit (F.col i j h) rfl p
  ν_α {T U V TU UV W} h₁ h₂ h₃ h₄ {p q} g {i j} h :=
    colourPlaneν_α F g h (.ofSum (h₁ 0)) (.ofSum (h₂ 0)) (.ofSum (h₃ 0)) (.ofSum (h₄ 0))
  ν_σ {_ _ _} h₁ h₂ {_ _} g {_ _} h :=
    colourPlaneν_σ F g h (.ofSum (h₁ 0)) (.ofSum (h₂ 0))
  ν_υ {E S} hE h₁ {p q} g {i j} h := by
    obtain rfl : E = fun _ ↦ false := funext hE
    rcases colour_cases S with rfl | rfl <;>
      first
        | (have e := h₁ 0; simp at e; done)
        | exact colourν_υ (F.row p q g) rfl (.left false) h
        | exact colourν_υ (F.row p q g) rfl (.left true) h

variable (A B) in
/-- Evaluation at the point. -/
def atPoint : GridHom (GridData.ofPlane A) (GridData.ofPlane B) ⥤ PlaneHom A B where
  obj G := G.hom (fullColour 1)
  map η := η.app (fullColour 1)

variable (A) in
/-- The unit cells of the grid of a plane generate freely. -/
theorem _root_.BraidedDualizability.BrTensModel.GridData.isUnitGrid_ofPlane :
    (GridData.ofPlane A).IsUnitGrid := fun p q g ↦ by
  rw [GridData.level_ofPlane]
  exact LevelData.isUnitCollage_ofCollage _

/-- Icons between morphisms of grids of planes are determined at the point. -/
instance : (atPoint A B).Faithful where
  map_injective {F G} η θ e := GridHom.hom_ext fun S ↦ by
    rcases IsColourEmpty.or_eq_const S with hS | rfl
    · exact app_ext_of_isUnitGrid (GridData.isUnitGrid_ofPlane A) hS
        (fun g _ _ h ↦ η.oneIso_comm hS g h) (fun g _ _ h ↦ θ.oneIso_comm hS g h)
    · exact e

open scoped Classical in
/-- Icons of morphisms of planes extend to their grids. -/
instance : (atPoint A B).Full where
  map_surjective {F G} θ := by
    choose unit hunit using fun (S : Fin 1 → Bool) (hS : IsColourEmpty S) ↦
      exists_unit_icon (GridData.isUnitGrid_ofPlane A) hS F G
    let η : ∀ S, F.hom S ⟶ G.hom S := fun S ↦
      if hS : IsColourEmpty S then unit S hS
      else ((IsColourEmpty.or_eq_const S).resolve_left hS).symm ▸ θ
    have hη : ∀ {S} (hS : IsColourEmpty S), η S = unit S hS := fun hS ↦ dif_pos hS
    have hone : ∀ {S} (hS : IsColourEmpty S) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j),
        (F.oneIso hS g h).hom ≫ PlaneHom.Icon.cellApp (η S) g h
          (((GridData.ofPlane A).one hS).cell i j h p q g) = (G.oneIso hS g h).hom :=
      fun {S} hS {p q} g {i j} h ↦ by rw [hη hS]; exact hunit S hS g h
    refine ⟨{ app := η, ν_comm := fun {T U W} s {p q} g {i j} h X Y ↦ ?_, oneIso_comm := hone },
      dif_neg not_isColourEmpty_true⟩
    rcases s.isColourEmpty_or with ⟨hT, rfl⟩ | ⟨hU, rfl⟩
    · exact ν_comm_of_isColourEmpty_left η (GridData.isUnitGrid_ofPlane A) hT s g h (hone hT g h)
        X Y
    · exact ν_comm_of_isColourEmpty_right η (GridData.isUnitGrid_ofPlane A) hU s g h (hone hU g h)
        X Y

/-- The extension of an identity is the identity. -/
theorem ofPlaneHom_id (A : Plane k P Q) :
    ofPlaneHom (PlaneHom.id A) = GridHom.id (GridData.ofPlane A) := by
  refine ext_of_comparisons (funext fun S ↦ ?_) ?_ ?_
  · change colourPlaneHom (PlaneHom.id A) (S 0) = PlaneHom.id (colourPlane A (S 0))
    cases S 0 <;> rfl
  · intro T U W s p q g i j h
    change ∀ X Y, HEq (colourPlaneν (PlaneHom.id A) g h (.ofSum (s 0)) X Y) (Iso.refl _)
    rcases colour_cases T with rfl | rfl <;> rcases colour_cases U with rfl | rfl <;>
      rcases colour_cases W with rfl | rfl <;> intro X Y <;> first
      | (have e := s 0; simp at e; done)
      | exact heq_of_eq (congrFun (congrFun (eq_of_heq
          (colourν_id (B := A.row p q g) (.left false) h)) X) Y)
      | exact heq_of_eq (congrFun (congrFun (eq_of_heq
          (colourν_id (B := A.row p q g) (.left true) h)) X) Y)
      | exact heq_of_eq (congrFun (congrFun (eq_of_heq
          (colourν_id (B := A.row p q g) .right h)) X) Y)
  · intro S hS p q g i j h
    obtain rfl : S = fun _ ↦ false := funext hS
    exact colourOneIso_id (B := A.row p q g) rfl h

/-- The extension of a morphism restricts to that of its restriction. -/
theorem pullback_ofPlaneHom {P' Q' : Type} [Preorder P'] [Preorder Q'] (F : PlaneHom A B)
    (f : P' →o P) (e : Q' →o Q) :
    HEq ((ofPlaneHom F).pullback (ColourMap.id 1) f e) (ofPlaneHom (F.restrict f e)) := by
  refine heq_of_heq (GridData.pullback_id_ofPlane A f e) (GridData.pullback_id_ofPlane B f e)
    (fun S ↦ ?_) ?_ ?_
  · change HEq ((colourPlaneHom F (S 0)).restrict f e) (colourPlaneHom (F.restrict f e) (S 0))
    cases S 0 <;> rfl
  · intro T U W s p q g i j h
    rcases colour_cases T with rfl | rfl <;> rcases colour_cases U with rfl | rfl <;>
      rcases colour_cases W with rfl | rfl <;> intro X Y X' Y' hX hY <;> first
      | (have e := s 0; simp at e; done)
      | (cases eq_of_heq hX; cases eq_of_heq hY; exact HEq.rfl)
  · intro S hS p q g i j h
    obtain rfl : S = fun _ ↦ false := funext hS
    exact HEq.rfl

end GridHom

end BraidedDualizability.BrTensModel

end
