import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingProd
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlane

/-!
# The plane of a pairing

A pairing of centred collages is a plane on three points and the preorder of the collages: its
rows are the triangles of the pairing and its columns are the collages.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredPairing.toPlane`: the plane.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredPairing

variable {A₁ A₂ A₃ : PrCode k}
  [MonoidalCategory A₁.Obj] [BraidedCategory A₁.Obj] [MonoidalPreadditive A₁.Obj]
  [MonoidalLinear k A₁.Obj] [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₂.Obj] [BraidedCategory A₂.Obj] [MonoidalPreadditive A₂.Obj]
  [MonoidalLinear k A₂.Obj] [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₃.Obj] [BraidedCategory A₃.Obj] [MonoidalPreadditive A₃.Obj]
  [MonoidalLinear k A₃.Obj] [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {X : CentredCollage k Q A₁.Obj A₂.Obj} {Y : CentredCollage k Q A₂.Obj A₃.Obj}
  {Z : CentredCollage k Q A₁.Obj A₃.Obj} (T : CentredPairing X Y Z)

/-- The associator of composition along the preorder. -/
def planeAssoc {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) :
    ∀ {i j : Fin 3} (h : i ≤ j) (a : (T.triangle p q g).Cell i j h)
      (b : (T.triangle q r g').Cell i j h) (c : (T.triangle r s g'').Cell i j h),
      (T.vprod (g.trans g') g'').obj h ((T.vprod g g').obj h a b) c ≅
        (T.vprod g (g'.trans g'')).obj h a ((T.vprod g' g'').obj h b c) :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => fun (a b c : A₁.Obj) ↦ (α_ a b c :)
  | 0, 1, _ => fun a b c ↦ (X.collage.assoc g g' g'' a b c :)
  | 0, 2, _ => fun a b c ↦ (Z.collage.assoc g g' g'' a b c :)
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => fun (a b c : A₂.Obj) ↦ (α_ a b c :)
  | 1, 2, _ => fun a b c ↦ (Y.collage.assoc g g' g'' a b c :)
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => fun (a b c : A₃.Obj) ↦ (α_ a b c :)

/-- The left unitor of composition along the preorder. -/
def planeLeftUnitor {p q : Q} (g : p ≤ q) : ∀ {i j : Fin 3} (h : i ≤ j),
    ((T.vprod le_rfl g).functor i j h).obj ((T.vpoint p).cell i j h) ≅ 𝟭 _ :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => leftUnitorNatIso A₁.Obj
  | 0, 1, _ => X.collage.leftUnitor g
  | 0, 2, _ => Z.collage.leftUnitor g
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => leftUnitorNatIso A₂.Obj
  | 1, 2, _ => Y.collage.leftUnitor g
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => leftUnitorNatIso A₃.Obj

/-- The right unitor of composition along the preorder. -/
def planeRightUnitor {p q : Q} (g : p ≤ q) : ∀ {i j : Fin 3} (h : i ≤ j),
    ((T.vprod g le_rfl).functor i j h).flip.obj ((T.vpoint q).cell i j h) ≅ 𝟭 _ :=
  fun {i j} h ↦ match i, j, h with
  | 0, 0, _ => rightUnitorNatIso A₁.Obj
  | 0, 1, _ => X.collage.rightUnitor g
  | 0, 2, _ => Z.collage.rightUnitor g
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => rightUnitorNatIso A₂.Obj
  | 1, 2, _ => Y.collage.rightUnitor g
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => rightUnitorNatIso A₃.Obj

variable {p q r s t : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) (e : s ≤ t)

/-- The associator along the preorder is natural in the first variable. -/
theorem planeAssoc_naturality_left {i j : Fin 3} (h : i ≤ j) :
    ∀ {a a' : (T.triangle p q g).Cell i j h} (f : a ⟶ a') (b : (T.triangle q r g').Cell i j h)
      (c : (T.triangle r s g'').Cell i j h),
      ((((T.vprod (g.trans g') g'').functor i j h)).map
            ((((T.vprod g g').functor i j h).map f).app b)).app c ≫
          (T.planeAssoc g g' g'' h a' b c).hom =
        (T.planeAssoc g g' g'' h a b c).hom ≫
          (((T.vprod g (g'.trans g'')).functor i j h).map f).app
            ((T.vprod g' g'').obj h b c) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact fun {a a'} (f : a ⟶ a') b c ↦ associator_naturality_left (C := A₁.Obj) f b c
  · intro a a' f b c
    exact X.collage.assoc_naturality_left g g' g'' f b c
  · intro a a' f b c
    exact Z.collage.assoc_naturality_left g g' g'' f b c
  · exact fun {a a'} (f : a ⟶ a') b c ↦ associator_naturality_left (C := A₂.Obj) f b c
  · intro a a' f b c
    exact Y.collage.assoc_naturality_left g g' g'' f b c
  · exact fun {a a'} (f : a ⟶ a') b c ↦ associator_naturality_left (C := A₃.Obj) f b c

/-- The associator along the preorder is natural in the second variable. -/
theorem planeAssoc_naturality_middle {i j : Fin 3} (h : i ≤ j) :
    ∀ (a : (T.triangle p q g).Cell i j h) {b b' : (T.triangle q r g').Cell i j h} (f : b ⟶ b')
      (c : (T.triangle r s g'').Cell i j h),
      (((T.vprod (g.trans g') g'').functor i j h).map
            ((((T.vprod g g').functor i j h).obj a).map f)).app c ≫
          (T.planeAssoc g g' g'' h a b' c).hom =
        (T.planeAssoc g g' g'' h a b c).hom ≫
          (((T.vprod g (g'.trans g'')).functor i j h).obj a).map
            ((((T.vprod g' g'').functor i j h).map f).app c) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact fun a {b b'} f c ↦ associator_naturality_middle (C := A₁.Obj) a f c
  · intro a b b' f c
    exact X.collage.assoc_naturality_middle g g' g'' a f c
  · intro a b b' f c
    exact Z.collage.assoc_naturality_middle g g' g'' a f c
  · exact fun a {b b'} f c ↦ associator_naturality_middle (C := A₂.Obj) a f c
  · intro a b b' f c
    exact Y.collage.assoc_naturality_middle g g' g'' a f c
  · exact fun a {b b'} f c ↦ associator_naturality_middle (C := A₃.Obj) a f c

/-- The associator along the preorder is natural in the third variable. -/
theorem planeAssoc_naturality_right {i j : Fin 3} (h : i ≤ j) :
    ∀ (a : (T.triangle p q g).Cell i j h) (b : (T.triangle q r g').Cell i j h)
      {c c' : (T.triangle r s g'').Cell i j h} (f : c ⟶ c'),
      (((T.vprod (g.trans g') g'').functor i j h).obj
            ((T.vprod g g').obj h a b)).map f ≫
          (T.planeAssoc g g' g'' h a b c').hom =
        (T.planeAssoc g g' g'' h a b c).hom ≫
          (((T.vprod g (g'.trans g'')).functor i j h).obj a).map
            ((((T.vprod g' g'').functor i j h).obj b).map f) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact fun a b {c c'} f ↦ associator_naturality_right (C := A₁.Obj) a b f
  · intro a b c c' f
    exact X.collage.assoc_naturality_right g g' g'' a b f
  · intro a b c c' f
    exact Z.collage.assoc_naturality_right g g' g'' a b f
  · exact fun a b {c c'} f ↦ associator_naturality_right (C := A₂.Obj) a b f
  · intro a b c c' f
    exact Y.collage.assoc_naturality_right g g' g'' a b f
  · exact fun a b {c c'} f ↦ associator_naturality_right (C := A₃.Obj) a b f

/-- The pentagon along the preorder. -/
theorem planeAssoc_pentagon {i j : Fin 3} (h : i ≤ j) :
    ∀ (a : (T.triangle p q g).Cell i j h) (b : (T.triangle q r g').Cell i j h)
      (c : (T.triangle r s g'').Cell i j h) (d : (T.triangle s t e).Cell i j h),
      (((T.vprod ((g.trans g').trans g'') e).functor i j h).map
            (T.planeAssoc g g' g'' h a b c).hom).app d ≫
          (T.planeAssoc g (g'.trans g'') e h a
              ((T.vprod g' g'').obj h b c) d).hom ≫
            (((T.vprod g ((g'.trans g'').trans e)).functor i j h).obj a).map
              (T.planeAssoc g' g'' e h b c d).hom =
        (T.planeAssoc (g.trans g') g'' e h ((T.vprod g g').obj h a b) c d).hom ≫
          (T.planeAssoc g g' (g''.trans e) h a b
            ((T.vprod g'' e).obj h c d)).hom := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact fun a b c d ↦ MonoidalCategory.pentagon (C := A₁.Obj) a b c d
  · exact fun a b c d ↦ X.collage.pentagon g g' g'' e a b c d
  · exact fun a b c d ↦ Z.collage.pentagon g g' g'' e a b c d
  · exact fun a b c d ↦ MonoidalCategory.pentagon (C := A₂.Obj) a b c d
  · exact fun a b c d ↦ Y.collage.pentagon g g' g'' e a b c d
  · exact fun a b c d ↦ MonoidalCategory.pentagon (C := A₃.Obj) a b c d

/-- The triangle along the preorder. -/
theorem planeAssoc_triangle {i j : Fin 3} (h : i ≤ j) :
    ∀ (a : (T.triangle p q g).Cell i j h) (b : (T.triangle q r g').Cell i j h),
      (T.planeAssoc g le_rfl g' h a ((T.vpoint q).cell i j h) b).hom ≫
          (((T.vprod g g').functor i j h).obj a).map ((T.planeLeftUnitor g' h).hom.app b) =
        (((T.vprod g g').functor i j h).map ((T.planeRightUnitor g h).hom.app a)).app b := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact fun a b ↦ MonoidalCategory.triangle (C := A₁.Obj) a b
  · exact fun a b ↦ X.collage.triangle g g' a b
  · exact fun a b ↦ Z.collage.triangle g g' a b
  · exact fun a b ↦ MonoidalCategory.triangle (C := A₂.Obj) a b
  · exact fun a b ↦ Y.collage.triangle g g' a b
  · exact fun a b ↦ MonoidalCategory.triangle (C := A₃.Obj) a b

/-- The associator along the preorder commutes with composition in the triangles. -/
theorem planeAssoc_comp {i j l : Fin 3} (h : i ≤ j) (h' : j ≤ l) :
    ∀ (a : (T.triangle p q g).Cell i j h) (b : (T.triangle q r g').Cell i j h)
      (c : (T.triangle r s g'').Cell i j h) (a' : (T.triangle p q g).Cell j l h')
      (b' : (T.triangle q r g').Cell j l h') (c' : (T.triangle r s g'').Cell j l h'),
      ((T.vprod (g.trans g') g'').interchange h h' ((T.vprod g g').obj h a b) c
            ((T.vprod g g').obj h' a' b') c').hom ≫
          (T.vprod (g.trans g') g'').map (h.trans h')
              ((T.vprod g g').interchange h h' a b a' b').hom (𝟙 _) ≫
            (T.planeAssoc g g' g'' (h.trans h') ((T.triangle p q g).mul h h' a a')
              ((T.triangle q r g').mul h h' b b') ((T.triangle r s g'').mul h h' c c')).hom =
        (T.triangle p s ((g.trans g').trans g'')).mulHom h h' (T.planeAssoc g g' g'' h a b c).hom
            (T.planeAssoc g g' g'' h' a' b' c').hom ≫
          ((T.vprod g (g'.trans g'')).interchange h h' a ((T.vprod g' g'').obj h b c) a'
            ((T.vprod g' g'').obj h' b' c')).hom ≫
            (T.vprod g (g'.trans g'')).map (h.trans h') (𝟙 _)
              ((T.vprod g' g'').interchange h h' b c b' c').hom := by
  induction i, j, l, h, h' using Collage.forall_monotone_three
  · exact (X.toPlane.vassoc_comp g g' g'' (i := 0) (j := 0) (l := 0)
      (by decide) (by decide))
  · exact (X.toPlane.vassoc_comp g g' g'' (i := 0) (j := 0) (l := 1)
      (by decide) (by decide))
  · exact (Z.toPlane.vassoc_comp g g' g'' (i := 0) (j := 0) (l := 1)
      (by decide) (by decide))
  · exact (X.toPlane.vassoc_comp g g' g'' (i := 0) (j := 1) (l := 1)
      (by decide) (by decide))
  · intro m₁ m₂ m₃ n₁ n₂ n₃
    have e := T.interchange_inv_assoc g g' m₁ n₁ m₂ n₂ g'' m₃ n₃
    exact e
  · exact (Z.toPlane.vassoc_comp g g' g'' (i := 0) (j := 1) (l := 1)
      (by decide) (by decide))
  · exact (X.toPlane.vassoc_comp g g' g'' (i := 1) (j := 1) (l := 1)
      (by decide) (by decide))
  · exact (Y.toPlane.vassoc_comp g g' g'' (i := 0) (j := 0) (l := 1)
      (by decide) (by decide))
  · exact (Y.toPlane.vassoc_comp g g' g'' (i := 0) (j := 1) (l := 1)
      (by decide) (by decide))
  · exact (Y.toPlane.vassoc_comp g g' g'' (i := 1) (j := 1) (l := 1)
      (by decide) (by decide))

/-- The left unitor along the preorder commutes with composition in the triangles. -/
theorem planeLeftUnitor_comp {i j l : Fin 3} (h : i ≤ j) (h' : j ≤ l) :
    ∀ (a : (T.triangle p q g).Cell i j h) (a' : (T.triangle p q g).Cell j l h'),
      ((T.vprod le_rfl g).interchange h h' ((T.vpoint p).cell i j h) a ((T.vpoint p).cell j l h')
            a').hom ≫
          (T.vprod le_rfl g).map (h.trans h') ((T.vpoint p).compIso h h').hom (𝟙 _) ≫
            (T.planeLeftUnitor g (h.trans h')).hom.app ((T.triangle p q g).mul h h' a a') =
        (T.triangle p q g).mulHom h h' ((T.planeLeftUnitor g h).hom.app a)
          ((T.planeLeftUnitor g h').hom.app a') := by
  induction i, j, l, h, h' using Collage.forall_monotone_three
  · exact (X.toPlane.vleftUnitor_comp g (i := 0) (j := 0) (l := 0)
      (by decide) (by decide))
  · exact (X.toPlane.vleftUnitor_comp g (i := 0) (j := 0) (l := 1)
      (by decide) (by decide))
  · exact (Z.toPlane.vleftUnitor_comp g (i := 0) (j := 0) (l := 1)
      (by decide) (by decide))
  · exact (X.toPlane.vleftUnitor_comp g (i := 0) (j := 1) (l := 1)
      (by decide) (by decide))
  · intro m n
    have e := T.interchange_inv_lu g m n
    exact e
  · exact (Z.toPlane.vleftUnitor_comp g (i := 0) (j := 1) (l := 1)
      (by decide) (by decide))
  · exact (X.toPlane.vleftUnitor_comp g (i := 1) (j := 1) (l := 1)
      (by decide) (by decide))
  · exact (Y.toPlane.vleftUnitor_comp g (i := 0) (j := 0) (l := 1)
      (by decide) (by decide))
  · exact (Y.toPlane.vleftUnitor_comp g (i := 0) (j := 1) (l := 1)
      (by decide) (by decide))
  · exact (Y.toPlane.vleftUnitor_comp g (i := 1) (j := 1) (l := 1)
      (by decide) (by decide))

/-- The right unitor along the preorder commutes with composition in the triangles. -/
theorem planeRightUnitor_comp {i j l : Fin 3} (h : i ≤ j) (h' : j ≤ l) :
    ∀ (a : (T.triangle p q g).Cell i j h) (a' : (T.triangle p q g).Cell j l h'),
      ((T.vprod g le_rfl).interchange h h' a ((T.vpoint q).cell i j h) a'
            ((T.vpoint q).cell j l h')).hom ≫
          (T.vprod g le_rfl).map (h.trans h') (𝟙 _) ((T.vpoint q).compIso h h').hom ≫
            (T.planeRightUnitor g (h.trans h')).hom.app ((T.triangle p q g).mul h h' a a') =
        (T.triangle p q g).mulHom h h' ((T.planeRightUnitor g h).hom.app a)
          ((T.planeRightUnitor g h').hom.app a') := by
  induction i, j, l, h, h' using Collage.forall_monotone_three
  · exact (X.toPlane.vrightUnitor_comp g (i := 0) (j := 0) (l := 0)
      (by decide) (by decide))
  · exact (X.toPlane.vrightUnitor_comp g (i := 0) (j := 0) (l := 1)
      (by decide) (by decide))
  · exact (Z.toPlane.vrightUnitor_comp g (i := 0) (j := 0) (l := 1)
      (by decide) (by decide))
  · exact (X.toPlane.vrightUnitor_comp g (i := 0) (j := 1) (l := 1)
      (by decide) (by decide))
  · intro m n
    have e := T.interchange_inv_ru g m n
    exact e
  · exact (Z.toPlane.vrightUnitor_comp g (i := 0) (j := 1) (l := 1)
      (by decide) (by decide))
  · exact (X.toPlane.vrightUnitor_comp g (i := 1) (j := 1) (l := 1)
      (by decide) (by decide))
  · exact (Y.toPlane.vrightUnitor_comp g (i := 0) (j := 0) (l := 1)
      (by decide) (by decide))
  · exact (Y.toPlane.vrightUnitor_comp g (i := 0) (j := 1) (l := 1)
      (by decide) (by decide))
  · exact (Y.toPlane.vrightUnitor_comp g (i := 1) (j := 1) (l := 1)
      (by decide) (by decide))

/-- The plane of a pairing. -/
def toPlane : Plane k (Fin 3) Q where
  row := T.triangle
  vprod g g' := T.vprod g g'
  vpoint := T.vpoint
  vassoc g g' g'' _ _ h a b c := T.planeAssoc g g' g'' h a b c
  vassoc_naturality_left g g' g'' _ _ h := T.planeAssoc_naturality_left g g' g'' h
  vassoc_naturality_middle g g' g'' _ _ h := T.planeAssoc_naturality_middle g g' g'' h
  vassoc_naturality_right g g' g'' _ _ h := T.planeAssoc_naturality_right g g' g'' h
  vleftUnitor g _ _ h := T.planeLeftUnitor g h
  vrightUnitor g _ _ h := T.planeRightUnitor g h
  vpentagon g g' g'' e _ _ h := T.planeAssoc_pentagon g g' g'' e h
  vtriangle g g' _ _ h := T.planeAssoc_triangle g g' h
  vassoc_comp g g' g'' _ _ _ h h' := T.planeAssoc_comp g g' g'' h h'
  vassoc_unit g g' g'' i := by
    fin_cases i
    · exact X.toPlane.vassoc_unit g g' g'' 0
    · exact X.toPlane.vassoc_unit g g' g'' 1
    · exact Y.toPlane.vassoc_unit g g' g'' 1
  vleftUnitor_comp g _ _ _ h h' := T.planeLeftUnitor_comp g h h'
  vrightUnitor_comp g _ _ _ h h' := T.planeRightUnitor_comp g h h'
  vleftUnitor_unit g i := by
    fin_cases i
    · exact X.toPlane.vleftUnitor_unit g 0
    · exact X.toPlane.vleftUnitor_unit g 1
    · exact Y.toPlane.vleftUnitor_unit g 1
  vrightUnitor_unit g i := by
    fin_cases i
    · exact X.toPlane.vrightUnitor_unit g 0
    · exact X.toPlane.vrightUnitor_unit g 1
    · exact Y.toPlane.vrightUnitor_unit g 1

end CentredPairing

end BraidedDualizability.BrTensModel

end
