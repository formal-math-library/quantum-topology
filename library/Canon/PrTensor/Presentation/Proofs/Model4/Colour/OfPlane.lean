import Canon.PrTensor.Presentation.Proofs.Model.UnitData
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CanonicalUnits
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CopowerPlane

/-!
# A plane as a grid on one colour

A plane gives a grid on one point: the trivial plane at the empty colour, and copowers for the
products. On every row and on every column it is the canonical level diagram of the collage there,
so it has canonical units and, for a Morita plane, it is Morita.

## Main definitions

* `BraidedDualizability.BrTensModel.colourPlane`: the plane of a colour;
* `BraidedDualizability.BrTensModel.GridData.ofPlane`: the grid of a plane.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

variable (k) in
/-- The unit of vector spaces squares to itself. -/
abbrev unitSquareIso : 𝟙_ (code k).Obj ⊗ 𝟙_ (code k).Obj ≅ 𝟙_ (code k).Obj :=
  λ_ (𝟙_ (code k).Obj)

variable (k P Q) in
/-- The units of vector spaces are a point of the trivial plane. -/
def trivialPlanePoint : PlanePoint (trivialPlane k P Q) where
  row _ _ _ := trivialPoint k P
  vcompIso := fun {_ _ _} _ _ {_ _} _ ↦ unitSquareIso k
  vunitIso := fun _ {_ _} _ ↦ Iso.refl _
  vcompIso_assoc g g' g'' _ _ _ := (trivialPoint k Q).compIso_assoc g g' g''
  vcompIso_lu g _ _ _ := (trivialPoint k Q).compIso_lu g
  vcompIso_ru g _ _ _ := (trivialPoint k Q).compIso_ru g
  vcompIso_comp {p q r} g g' {i j l} h h' := by
    change (copowerInterchange (trivialCollage k P) (fun _ _ _ ↦ tensorCopower) h h'
      (𝟙_ (code k).Obj) (𝟙_ (code k).Obj) (𝟙_ (code k).Obj) (𝟙_ (code k).Obj)).hom ≫
        bimap (curriedTensor (code k).Obj) (unitSquareIso k).hom (unitSquareIso k).hom ≫
          (unitSquareIso k).hom =
      bimap (curriedTensor (code k).Obj) (unitSquareIso k).hom (unitSquareIso k).hom ≫
        (unitSquareIso k).hom
    rw [copowerInterchange_trivial]
    refine tensor_hom_ext₄ fun a b c d ↦ ?_
    erw [pair_tensorμ_assoc, pair_bimap_curriedTensor_assoc, pair_bimap_curriedTensor_assoc]
    obtain ⟨r, rfl⟩ := bijective_smul_id.2 a
    obtain ⟨s, rfl⟩ := bijective_smul_id.2 b
    obtain ⟨t, rfl⟩ := bijective_smul_id.2 c
    obtain ⟨v, rfl⟩ := bijective_smul_id.2 d
    simp [smul_smul]
    ring_nf
  vcompIso_unit {p q r} g g' i := by
    change tensorCopower.ι (𝟙_ (code k).Obj) (𝟙_ _) (𝟙 _) ≫
      bimap (curriedTensor (code k).Obj) (𝟙 (𝟙_ _)) (𝟙 (𝟙_ _)) ≫ (λ_ (𝟙_ _)).hom = 𝟙 _
    refine Eq.trans ?_ (one_rightUnitor k)
    rw [unitors_equal]
  vunitIso_comp _ _ _ _ h h' := by
    change (λ_ (𝟙_ (code k).Obj)).hom ≫ 𝟙 _ =
      (trivialCollage k P).mulHom h h' (𝟙 _) (𝟙 _) ≫ (λ_ _).hom
    simp
  vunitIso_unit _ _ := Category.comp_id _

variable (A : Plane k P Q)

/-- The plane of a colour. -/
abbrev colourPlane : Bool → Plane k P Q
  | false => trivialPlane k P Q
  | true => A

/-- The chosen copowers on the boxes of the plane of a colour. -/
abbrev colourPlaneCopower : ∀ (b : Bool) (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q),
    Copower k ((colourPlane A b).Cell i j h p q g)
  | false, _, _, _, _, _, _ => tensorCopower
  | true, i, j, h, p, q, g => copower ((A.row p q g).hom i j h)

/-- The product of planes of a splitting. -/
def colourPlaneProd : ∀ {t u w : Bool}, ColourSplit t u w →
    PlaneProduct (colourPlane A t) (colourPlane A u) (colourPlane A w)
  | _, _, _, .left b => leftPlaneProduct (colourPlane A b) (colourPlaneCopower A b)
  | _, _, _, .right =>
      rightPlaneProduct A fun i j h p q g ↦ rightCopower ((A.row p q g).hom i j h)

/-- The point of the empty colour. -/
def colourPlaneOne : ∀ {e : Bool}, e = false → PlanePoint (colourPlane A e)
  | false, _ => trivialPlanePoint k P Q

variable {A}
variable {t u v r tu uv tv vr tuv uvr w : Bool} {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)

/-- The collage of a row at a colour. -/
theorem colourPlane_row (b : Bool) :
    (colourPlane A b).row p q g = colourCollage (A.row p q g) b := by
  cases b <;> rfl

/-- The collage of a column at a colour. -/
theorem colourPlane_col (b : Bool) :
    (colourPlane A b).col i j h = colourCollage (A.col i j h) b := by
  cases b <;> rfl

/-- Associativity of the products of splittings of a plane. -/
def colourPlaneα (p₁ : ColourSplit t u tu) (p₂ : ColourSplit tu v w) (p₃ : ColourSplit u v uv)
    (p₄ : ColourSplit t uv w) (X : (colourPlane A t).Cell i j h p q g)
    (Y : (colourPlane A u).Cell i j h p q g) (Z : (colourPlane A v).Cell i j h p q g) :
    (colourPlaneProd A p₂).obj g h ((colourPlaneProd A p₁).obj g h X Y) Z ≅
      (colourPlaneProd A p₄).obj g h X ((colourPlaneProd A p₃).obj g h Y Z) := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · cases v
    · exact colourα (A.row p q g) (.left false) (.left false) (.left false) (.left false) h X Y Z
    · exact colourα (A.row p q g) (.left false) (.left true) (.left true) (.left true) h X Y Z
  · exact colourα (A.row p q g) (.left true) .right .right (.left true) h X Y Z
  · exact colourα (A.row p q g) .right .right (.left false) .right h X Y Z

/-- Symmetry of the products of splittings of a plane. -/
def colourPlaneσ (p₁ : ColourSplit t u w) (p₂ : ColourSplit u t w)
    (X : (colourPlane A t).Cell i j h p q g) (Y : (colourPlane A u).Cell i j h p q g) :
    (colourPlaneProd A p₁).obj g h X Y ≅ (colourPlaneProd A p₂).obj g h Y X := by
  cases p₁ <;> cases p₂
  · exact colourσ (A.row p q g) (.left false) (.left false) h X Y
  · exact colourσ (A.row p q g) (.left true) .right h X Y
  · exact colourσ (A.row p q g) .right (.left true) h X Y

/-- The unit isomorphism of the products of splittings of a plane. -/
def colourPlaneυ {e s : Bool} (he : e = false) (c : ColourSplit e s s)
    (X : (colourPlane A s).Cell i j h p q g) :
    (colourPlaneProd A c).obj g h ((colourPlaneOne A he).cell i j h p q g) X ≅ X := by
  cases c
  cases s
  · exact colourυ (A.row p q g) rfl (.left false) h X
  · exact colourυ (A.row p q g) rfl (.left true) h X

section Views

omit g h

/-- The product on a row is that of the collage of the row. -/
theorem colourPlaneProd_row (c : ColourSplit t u w) {p q : Q} (g : p ≤ q) :
    HEq ((colourPlaneProd A c).row p q g) (colourProd (A.row p q g) c) := by
  cases c
  · cases u <;> rfl
  · rfl

/-- The product on a column is that of the collage of the column. -/
theorem colourPlaneProd_col (c : ColourSplit t u w) {i j : P} (h : i ≤ j) :
    HEq ((colourPlaneProd A c).col i j h) (colourProd (A.col i j h) c) := by
  cases c
  · cases u <;> rfl
  · rfl

/-- The unit on a row is that of the collage of the row. -/
theorem colourPlaneOne_row {e : Bool} (he : e = false) {p q : Q} (g : p ≤ q) :
    HEq ((colourPlaneOne A he).row p q g) (colourOne (A.row p q g) he) := by
  subst he
  rfl

/-- The unit on a column is that of the collage of the column. -/
theorem colourPlaneOne_col {e : Bool} (he : e = false) {i j : P} (h : i ≤ j) :
    HEq ((colourPlaneOne A he).col i j h) (colourOne (A.col i j h) he) := by
  subst he
  rfl

variable {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)

/-- Associativity is that of the row. -/
theorem colourPlaneα_row (a : ColourSplit t u tu) (b : ColourSplit tu v w) (c : ColourSplit u v uv)
    (d : ColourSplit t uv w) :
    HEq (colourPlaneα (A := A) g h a b c d) (colourα (A.row p q g) a b c d h) := by
  cases a <;> cases b <;> cases c <;> cases d
  · cases v <;> rfl
  all_goals rfl

/-- Associativity is that of the column. -/
theorem colourPlaneα_col (a : ColourSplit t u tu) (b : ColourSplit tu v w) (c : ColourSplit u v uv)
    (d : ColourSplit t uv w) :
    HEq (colourPlaneα (A := A) g h a b c d) (colourα (A.col i j h) a b c d g) := by
  cases a <;> cases b <;> cases c <;> cases d
  · cases v <;> rfl
  all_goals rfl

/-- Symmetry is that of the row. -/
theorem colourPlaneσ_row (a : ColourSplit t u w) (b : ColourSplit u t w) :
    HEq (colourPlaneσ (A := A) g h a b) (colourσ (A.row p q g) a b h) := by
  cases a <;> cases b <;> rfl

/-- Symmetry is that of the column. -/
theorem colourPlaneσ_col (a : ColourSplit t u w) (b : ColourSplit u t w) :
    HEq (colourPlaneσ (A := A) g h a b) (colourσ (A.col i j h) a b g) := by
  cases a <;> cases b <;> rfl

/-- The unit isomorphism is that of the row. -/
theorem colourPlaneυ_row {e s : Bool} (he : e = false) (c : ColourSplit e s s) :
    HEq (colourPlaneυ (A := A) g h he c) (colourυ (A.row p q g) he c h) := by
  cases c
  cases s <;> rfl

/-- The unit isomorphism is that of the column. -/
theorem colourPlaneυ_col {e s : Bool} (he : e = false) (c : ColourSplit e s s) :
    HEq (colourPlaneυ (A := A) g h he c) (colourυ (A.col i j h) he c g) := by
  cases c
  cases s <;> rfl

end Views

namespace GridData

variable (A)

/-- The grid on one colour of a plane, with the canonical unit data. -/
def ofPlane : GridData k 1 P Q where
  plane S := colourPlane A (S 0)
  prod s := colourPlaneProd A (.ofSum (s 0))
  one hS := colourPlaneOne A (hS 0)
  α h₁ h₂ h₃ h₄ _ _ g _ _ h :=
    colourPlaneα g h (.ofSum (h₁ 0)) (.ofSum (h₂ 0)) (.ofSum (h₃ 0)) (.ofSum (h₄ 0))
  σ h₁ h₂ _ _ g _ _ h := colourPlaneσ g h (.ofSum (h₁ 0)) (.ofSum (h₂ 0))
  υ hE h₁ _ _ g _ _ h := colourPlaneυ g h (hE 0) (.ofSum (h₁ 0))
  α_naturality {T U V TU UV W} h₁ h₂ h₃ h₄ {p q} g {i j} h := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b,
      ColourSplit.ofSum (h₃ 0) = c, ColourSplit.ofSum (h₄ 0) = d
    revert a b c d
    generalize T 0 = t, U 0 = u, V 0 = v, TU 0 = tu, UV 0 = uv, W 0 = w
    intro a b c d X X' f Y Y' f' Z Z' f''
    cases a <;> cases b <;> cases c <;> cases d
    · cases v
      · exact colourα_naturality (B := A.row p q g) (.left false) (.left false) (.left false)
          (.left false) h f f' f''
      · exact colourα_naturality (B := A.row p q g) (.left false) (.left true) (.left true)
          (.left true) h f f' f''
    · exact colourα_naturality (B := A.row p q g) (.left true) .right .right (.left true) h f f' f''
    · exact colourα_naturality (B := A.row p q g) .right .right (.left false) .right h f f' f''
  σ_naturality {T U W} h₁ h₂ {p q} g {i j} h := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b
    revert a b
    generalize T 0 = t, U 0 = u, W 0 = w
    intro a b X X' f Y Y' f'
    cases a <;> cases b
    · exact colourσ_naturality (B := A.row p q g) (.left false) (.left false) h f f'
    · exact colourσ_naturality (B := A.row p q g) (.left true) .right h f f'
    · exact colourσ_naturality (B := A.row p q g) .right (.left true) h f f'
  α_comp {T U V TU UV W} h₁ h₂ h₃ h₄ {p q} g {i j l} h h' := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b,
      ColourSplit.ofSum (h₃ 0) = c, ColourSplit.ofSum (h₄ 0) = d
    revert a b c d
    generalize T 0 = t, U 0 = u, V 0 = v, TU 0 = tu, UV 0 = uv, W 0 = w
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d
    · cases v
      · exact colourα_comp (B := A.row p q g) (.left false) (.left false) (.left false)
          (.left false) h h'
      · exact colourα_comp (B := A.row p q g) (.left false) (.left true) (.left true)
          (.left true) h h'
    · exact colourα_comp (B := A.row p q g) (.left true) .right .right (.left true) h h'
    · exact colourα_comp (B := A.row p q g) .right .right (.left false) .right h h'
  α_unit {T U V TU UV W} h₁ h₂ h₃ h₄ {p q} g i := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b,
      ColourSplit.ofSum (h₃ 0) = c, ColourSplit.ofSum (h₄ 0) = d
    revert a b c d
    generalize T 0 = t, U 0 = u, V 0 = v, TU 0 = tu, UV 0 = uv, W 0 = w
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d
    · cases v
      · exact colourα_unit (B := A.row p q g) (.left false) (.left false) (.left false)
          (.left false) i
      · exact colourα_unit (B := A.row p q g) (.left false) (.left true) (.left true) (.left true) i
    · exact colourα_unit (B := A.row p q g) (.left true) .right .right (.left true) i
    · exact colourα_unit (B := A.row p q g) .right .right (.left false) .right i
  α_vunit {T U V TU UV W} h₁ h₂ h₃ h₄ p {i j} h := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b,
      ColourSplit.ofSum (h₃ 0) = c, ColourSplit.ofSum (h₄ 0) = d
    revert a b c d
    generalize T 0 = t, U 0 = u, V 0 = v, TU 0 = tu, UV 0 = uv, W 0 = w
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d
    · cases v
      · exact colourα_unit (B := A.col i j h) (.left false) (.left false) (.left false)
          (.left false) p
      · exact colourα_unit (B := A.col i j h) (.left false) (.left true) (.left true) (.left true) p
    · exact colourα_unit (B := A.col i j h) (.left true) .right .right (.left true) p
    · exact colourα_unit (B := A.col i j h) .right .right (.left false) .right p
  σ_comp {T U W} h₁ h₂ {p q} g {i j l} h h' := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b
    revert a b
    generalize T 0 = t, U 0 = u, W 0 = w
    intro a b
    cases a <;> cases b
    · exact colourσ_comp (B := A.row p q g) (.left false) (.left false) h h'
    · exact colourσ_comp (B := A.row p q g) (.left true) .right h h'
    · exact colourσ_comp (B := A.row p q g) .right (.left true) h h'
  σ_unit {T U W} h₁ h₂ {p q} g i := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b
    revert a b
    generalize T 0 = t, U 0 = u, W 0 = w
    intro a b
    cases a <;> cases b
    · exact colourσ_unit (B := A.row p q g) (.left false) (.left false) i
    · exact colourσ_unit (B := A.row p q g) (.left true) .right i
    · exact colourσ_unit (B := A.row p q g) .right (.left true) i
  σ_vcomp {T U W} h₁ h₂ {p q r} g g' {i j} h := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b
    revert a b
    generalize T 0 = t, U 0 = u, W 0 = w
    intro a b
    cases a <;> cases b
    · exact colourσ_comp (B := A.col i j h) (.left false) (.left false) g g'
    · exact colourσ_comp (B := A.col i j h) (.left true) .right g g'
    · exact colourσ_comp (B := A.col i j h) .right (.left true) g g'
  σ_vunit {T U W} h₁ h₂ p {i j} h := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b
    revert a b
    generalize T 0 = t, U 0 = u, W 0 = w
    intro a b
    cases a <;> cases b
    · exact colourσ_unit (B := A.col i j h) (.left false) (.left false) p
    · exact colourσ_unit (B := A.col i j h) (.left true) .right p
    · exact colourσ_unit (B := A.col i j h) .right (.left true) p
  σ_σ {T U W} h₁ h₂ {p q} g {i j} h := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b
    revert a b
    generalize T 0 = t, U 0 = u, W 0 = w
    intro a b
    cases a <;> cases b
    · exact colourσ_σ (B := A.row p q g) (.left false) (.left false) h
    · exact colourσ_σ (B := A.row p q g) (.left true) .right h
    · exact colourσ_σ (B := A.row p q g) .right (.left true) h
  υ_naturality {E S} hE h₁ {p q} g {i j} h := by
    generalize hE 0 = he, ColourSplit.ofSum (h₁ 0) = a
    revert he a
    generalize E 0 = e, S 0 = s
    intro he a X X' f
    cases a
    cases s
    · exact colourυ_naturality (B := A.row p q g) (u := false) rfl (.left false) h f
    · exact colourυ_naturality (B := A.row p q g) (u := true) rfl (.left true) h f
  υ_comp {E S} hE h₁ {p q} g {i j l} h h' := by
    generalize hE 0 = he, ColourSplit.ofSum (h₁ 0) = a
    revert he a
    generalize E 0 = e, S 0 = s
    intro he a
    cases a
    cases s
    · exact colourυ_comp (B := A.row p q g) (u := false) rfl (.left false) h h'
    · exact colourυ_comp (B := A.row p q g) (u := true) rfl (.left true) h h'
  υ_unit {E S} hE h₁ {p q} g i := by
    generalize hE 0 = he, ColourSplit.ofSum (h₁ 0) = a
    revert he a
    generalize E 0 = e, S 0 = s
    intro he a
    cases a
    cases s
    · exact colourυ_unit (B := A.row p q g) (u := false) rfl (.left false) i
    · exact colourυ_unit (B := A.row p q g) (u := true) rfl (.left true) i
  υ_vcomp {E S} hE h₁ {p q r} g g' {i j} h := by
    generalize hE 0 = he, ColourSplit.ofSum (h₁ 0) = a
    revert he a
    generalize E 0 = e, S 0 = s
    intro he a
    cases a
    cases s
    · exact colourυ_comp (B := A.col i j h) (u := false) rfl (.left false) g g'
    · exact colourυ_comp (B := A.col i j h) (u := true) rfl (.left true) g g'
  υ_vunit {E S} hE h₁ p {i j} h := by
    generalize hE 0 = he, ColourSplit.ofSum (h₁ 0) = a
    revert he a
    generalize E 0 = e, S 0 = s
    intro he a
    cases a
    cases s
    · exact colourυ_unit (B := A.col i j h) (u := false) rfl (.left false) p
    · exact colourυ_unit (B := A.col i j h) (u := true) rfl (.left true) p
  α_vcomp {T U V TU UV W} h₁ h₂ h₃ h₄ {p q r} g g' {i j} h := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b,
      ColourSplit.ofSum (h₃ 0) = c, ColourSplit.ofSum (h₄ 0) = d
    revert a b c d
    generalize T 0 = t, U 0 = u, V 0 = v, TU 0 = tu, UV 0 = uv, W 0 = w
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d
    · cases v
      · exact colourα_comp (B := A.col i j h) (.left false) (.left false) (.left false)
          (.left false) g g'
      · exact colourα_comp (B := A.col i j h) (.left false) (.left true) (.left true)
          (.left true) g g'
    · exact colourα_comp (B := A.col i j h) (.left true) .right .right (.left true) g g'
    · exact colourα_comp (B := A.col i j h) .right .right (.left false) .right g g'
  α_pentagon {T U V R TU UV VR TUV UVR W} h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ {p q} g {i j} h := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b,
      ColourSplit.ofSum (h₃ 0) = c, ColourSplit.ofSum (h₄ 0) = d, ColourSplit.ofSum (h₅ 0) = e,
      ColourSplit.ofSum (h₆ 0) = f, ColourSplit.ofSum (h₇ 0) = f', ColourSplit.ofSum (h₈ 0) = a',
      ColourSplit.ofSum (h₉ 0) = b', ColourSplit.ofSum (h₀ 0) = c'
    revert a b c d e f f' a' b' c'
    generalize T 0 = t, U 0 = u, V 0 = v, R 0 = r, TU 0 = tu, UV 0 = uv, VR 0 = vr,
      TUV 0 = tuv, UVR 0 = uvr, W 0 = w
    intro a b c d e f f' a' b' c'
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases f' <;>
      cases a' <;> cases b' <;> cases c'
    · cases r
      · exact colourα_pentagon (B := A.row p q g) (.left false) (.left false) (.left false)
          (.left false) (.left false) (.left false) (.left false) (.left false) (.left false)
          (.left false) h
      · exact colourα_pentagon (B := A.row p q g) (.left false) (.left false) (.left true)
          (.left false) (.left false) (.left true) (.left true) (.left true) (.left true)
          (.left true) h
    · exact colourα_pentagon (B := A.row p q g) (.left false) (.left true) .right (.left true)
        (.left true) .right (.left true) .right (.left true) (.left true) h
    · exact colourα_pentagon (B := A.row p q g) (.left true) .right .right .right (.left true)
        .right (.left true) (.left false) .right .right h
    · exact colourα_pentagon (B := A.row p q g) .right .right .right (.left false) .right
        (.left false) .right (.left false) (.left false) .right h
  σ_hexagon {T U V TU UV TV W} h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ {p q} g {i j} h := by
    generalize ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b,
      ColourSplit.ofSum (h₃ 0) = c, ColourSplit.ofSum (h₄ 0) = d, ColourSplit.ofSum (h₅ 0) = e,
      ColourSplit.ofSum (h₆ 0) = f, ColourSplit.ofSum (h₇ 0) = a', ColourSplit.ofSum (h₈ 0) = b',
      ColourSplit.ofSum (h₉ 0) = c'
    revert a b c d e f a' b' c'
    generalize T 0 = t, U 0 = u, V 0 = v, TU 0 = tu, UV 0 = uv, TV 0 = tv, W 0 = w
    intro a b c d e f a' b' c'
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases a' <;>
      cases b' <;> cases c'
    · exact colourσ_hexagon (B := A.row p q g) (.left false) (.left false) (.left false)
        (.left false) (.left false) (.left false) (.left false) (.left false) (.left false) h
    · exact colourσ_hexagon (B := A.row p q g) (.left false) (.left true) (.left true) (.left true)
        .right (.left false) (.left true) (.left true) .right h
    · exact colourσ_hexagon (B := A.row p q g) (.left true) .right .right (.left true) .right
        .right (.left false) .right (.left false) h
    · exact colourσ_hexagon (B := A.row p q g) .right .right (.left false) .right (.left true)
        (.left true) .right (.left true) (.left true) h
  α_υ {E T U W} hE h₁ h₂ h₃ {p q} g {i j} h := by
    generalize hE 0 = he, ColourSplit.ofSum (h₁ 0) = a, ColourSplit.ofSum (h₂ 0) = b,
      ColourSplit.ofSum (h₃ 0) = c
    revert he a b c
    generalize E 0 = e, T 0 = t, U 0 = u, W 0 = w
    intro he a b c
    cases a
    cases b <;> cases c
    · cases u
      · exact colourα_υ (B := A.row p q g) rfl (.left false) (.left false) (.left false) h
      · exact colourα_υ (B := A.row p q g) rfl (.left false) (.left true) (.left true) h
    · exact colourα_υ (B := A.row p q g) rfl (.left true) .right (.left true) h

/-- The rows of the grid of a plane are the canonical diagrams of its rows. -/
theorem level_ofPlane (p q : Q) (g : p ≤ q) :
    (ofPlane A).level p q g = LevelData.ofCollage (A.row p q g) :=
  LevelData.ext_of_heq (fun S ↦ colourPlane_row g (S 0)) (fun _ ↦ colourPlaneProd_row _ g)
    (fun _ ↦ colourPlaneOne_row _ g) (fun _ _ _ _ _ _ h ↦ colourPlaneα_row g h _ _ _ _)
    (fun _ _ _ _ h ↦ colourPlaneσ_row g h _ _) (fun _ _ _ _ h ↦ colourPlaneυ_row g h _ _)

/-- The columns of the grid of a plane are the canonical diagrams of its columns. -/
theorem colLevel_ofPlane (i j : P) (h : i ≤ j) :
    (ofPlane A).colLevel i j h = LevelData.ofCollage (A.col i j h) :=
  LevelData.ext_of_heq (fun S ↦ colourPlane_col h (S 0)) (fun _ ↦ colourPlaneProd_col _ h)
    (fun _ ↦ colourPlaneOne_col _ h) (fun _ _ _ _ _ _ g ↦ colourPlaneα_col g h _ _ _ _)
    (fun _ _ _ _ g ↦ colourPlaneσ_col g h _ _) (fun _ _ _ _ g ↦ colourPlaneυ_col g h _ _)

/-- The grid of a plane has canonical units. -/
theorem hasCanonicalUnits_ofPlane : (ofPlane A).HasCanonicalUnits where
  plane_empty {S} hS := by
    change colourPlane A (S 0) = _
    rw [hS 0]
  level p q g := by
    rw [level_ofPlane]
    exact LevelData.hasCanonicalUnits_ofCollage _
  colLevel i j h := by
    rw [colLevel_ofPlane]
    exact LevelData.hasCanonicalUnits_ofCollage _

/-- The grid of a Morita plane is Morita. -/
theorem isMorita_ofPlane {A : Plane k P Q} (hA : A.IsMorita) : (ofPlane A).IsMorita :=
  isMorita_of_levels
    (fun p q g ↦ level_ofPlane A p q g ▸ LevelData.isMoritaLevel_ofCollage (hA.row p q g))
    (fun i j h ↦ colLevel_ofPlane A i j h ▸ LevelData.isMoritaLevel_ofCollage (hA.col i j h))

/-- Every grid on one colour with canonical units is that of its plane. -/
theorem HasCanonicalUnits.eq_ofPlane {L : GridData k 1 P Q} (hL : L.HasCanonicalUnits) :
    L = ofPlane (L.plane (fullColour 1)) :=
  hL.ext_plane (hasCanonicalUnits_ofPlane _) rfl

/-- The grid of a plane restricts to that of the restricted plane. -/
theorem pullback_id_ofPlane {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P)
    (e : Q' →o Q) :
    (ofPlane A).pullback (ColourMap.id 1) f e = ofPlane (A.restrict f e) :=
  ((hasCanonicalUnits_ofPlane A).pullback _ f e).ext_plane (hasCanonicalUnits_ofPlane _) rfl

end GridData

end BraidedDualizability.BrTensModel

end
