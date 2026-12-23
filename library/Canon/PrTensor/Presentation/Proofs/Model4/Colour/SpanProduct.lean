import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CodedBases
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PurePoint
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PureProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.Span
import Canon.PrTensor.Presentation.Proofs.Model4.Core.Transpose

/-!
# Products of spans of planes

Coded Deligne–Kelly products of the boxes of two spans of planes at disjoint colours make up, row
by row and column by column, the products of the spans of rows and of columns. These fit into a
plane: the exchange of the two compositions is componentwise on pure cells, so it is unique and
coherent, and the result is a span of planes at the union of the colours.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneSpan.prodSpan`: the product of two spans of planes.

## Main results

* `BraidedDualizability.BrTensModel.PlaneSpan.isComplete_prodSpan`: it is complete if they are.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel
open Transpose (inv_square inv_hexagon inv_pentagon bimap_id_left bimap_id_right)

universe u

section Aux

variable {C : Type*} [Category C] {x y u₁ u₂ v₁ v₂ : C}

/-- An isomorphism whose inverse is given is the other one reversed. -/
private theorem eq_symm_of_hom (a : x ≅ y) (b : y ≅ x) (e : a.hom = b.inv) : b = a.symm :=
  Iso.ext ((cancel_mono a.hom).1 (by rw [Iso.symm_hom, a.inv_hom_id, e, b.hom_inv_id]))

/-- Two exchanges which are inverse after comparisons are inverse. -/
private theorem eq_inv_of_comparisons {b : x ≅ y} {a : y ⟶ x} (f₁ : x ≅ u₁) (f₂ : u₁ ≅ u₂)
    {g₁ : y ⟶ v₁} {g₂ : v₁ ⟶ v₂} {t : v₂ ⟶ u₂} {t' : u₂ ⟶ v₂}
    (e₁ : a ≫ f₁.hom ≫ f₂.hom = g₁ ≫ g₂ ≫ t)
    (e₂ : b.hom ≫ g₁ ≫ g₂ = f₁.hom ≫ f₂.hom ≫ t') (ht : t' ≫ t = 𝟙 u₂) : a = b.inv := by
  rw [← cancel_epi b.hom, b.hom_inv_id, ← cancel_mono (f₁ ≪≫ f₂).hom]
  simp only [Iso.trans_hom, Category.assoc, Category.id_comp]
  rw [e₁, reassoc_of% e₂, ht, Category.comp_id]

/-- A hexagon read backwards, with given inverses. -/
private theorem hexagon_of_inv {a b c d e f : C} (α : a ≅ b) (γ : e ≅ f) (β : b ≅ c) (δ : f ≅ d)
    {A : c ⟶ d} {M : a ⟶ e} (w : α.hom ≫ β.hom ≫ A = M ≫ γ.hom ≫ δ.hom) {α' : b ⟶ a}
    {β' : c ⟶ b} {γ' : f ⟶ e} {δ' : d ⟶ f} (hβ : β' = β.inv) (hα : α' = α.inv)
    (hδ : δ' = δ.inv) (hγ : γ' = γ.inv) : β' ≫ α' ≫ M = A ≫ δ' ≫ γ' := by
  rw [hα, hβ, hγ, hδ]
  exact inv_hexagon α γ β δ w

/-- A comparison read backwards. -/
private theorem inv_comp_of_comparison (b : x ≅ y) {g₁ : y ⟶ v₁} {g₂ : v₁ ⟶ v₂} {f : x ⟶ u₁}
    {t' : u₁ ⟶ v₂} {t : v₂ ⟶ u₁} (e : b.hom ≫ g₁ ≫ g₂ = f ≫ t') (ht : t' ≫ t = 𝟙 u₁) :
    b.inv ≫ f = g₁ ≫ g₂ ≫ t := by
  rw [Iso.inv_comp_eq, reassoc_of% e, ht, Category.comp_id]

end Aux

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q} {T U W : Fin m → Bool}

namespace PlaneSpan

variable (X : PlaneSpan B T) (Y : PlaneSpan B U) (d : IsColourSum T U W)
  (code : ∀ (i j : P), i ≤ j → ∀ (p q : Q), p ≤ q → PrCode k)
  (box : ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q),
    X.plane.Cell i j h p q g × Y.plane.Cell i j h p q g ⥤ (code i j h p q g).Obj)
  (hd : ∀ i j h p q g, IsDeligneKellyProduct k (Functor.curry.obj (box i j h p q g)))
  (hb : ∀ i j h p q g, IsBase k (box i j h p q g))

/-- The products of the boxes of a row. -/
def rowBases (p q : Q) (g : p ≤ q) :
    CollageBases (X.plane.row p q g) (Y.plane.row p q g) :=
  CollageBases.ofBoxes (fun i j h ↦ code i j h p q g) (fun i j h ↦ box i j h p q g)
    (fun i j h ↦ hd i j h p q g) fun i j h ↦ hb i j h p q g

/-- The products of the boxes of a column. -/
def colBases (i j : P) (h : i ≤ j) :
    CollageBases (X.plane.col i j h) (Y.plane.col i j h) :=
  CollageBases.ofBoxes (fun p q g ↦ code i j h p q g) (fun p q g ↦ box i j h p q g)
    (fun p q g ↦ hd i j h p q g) fun p q g ↦ hb i j h p q g

/-- The product of the spans of a row. -/
abbrev prodRow (p q : Q) (g : p ≤ q) : CollageSpan (fun a ↦ (B a).row p q g) W :=
  CollageSpan.prod (X.rowSpan p q g) (Y.rowSpan p q g) d
    (rowBases X Y code box hd hb p q g).product
    ((rowBases X Y code box hd hb p q g).isMoritaDiagram (X.isMorita.row p q g)
      (Y.isMorita.row p q g))
    (rowBases X Y code box hd hb p q g).isBase_pairs
    (rowBases X Y code box hd hb p q g).isDeligneProduct

/-- The product of the spans of a column. -/
abbrev prodCol (i j : P) (h : i ≤ j) : CollageSpan (fun a ↦ (B a).col i j h) W :=
  CollageSpan.prod (X.colSpan i j h) (Y.colSpan i j h) d
    (colBases X Y code box hd hb i j h).product
    ((colBases X Y code box hd hb i j h).isMoritaDiagram (X.isMorita.col i j h)
      (Y.isMorita.col i j h))
    (colBases X Y code box hd hb i j h).isBase_pairs
    (colBases X Y code box hd hb i j h).isDeligneProduct

/-- Composition along `Q` on the boxes of three rows. -/
def prodVMul {p q r : Q} (g : p ≤ q) (g' : q ≤ r) :
    PureMul (fun a ↦ (B a).vprod g g') (prodRow X Y d code box hd hb p q g)
      (prodRow X Y d code box hd hb q r g') (prodRow X Y d code box hd hb p r (g.trans g')) where
  functor i j h := (prodCol X Y d code box hd hb i j h).collage.comp g g'
  cocontinuous_left i j h := (prodCol X Y d code box hd hb i j h).collage.cocontinuous_left g g'
  cocontinuous_right i j h := (prodCol X Y d code box hd hb i j h).collage.cocontinuous_right g g'
  ν {i j} h x y := (prodCol X Y d code box hd hb i j h).μ g g' x y
  ν_naturality {i j} h _ _ f _ _ f' := (prodCol X Y d code box hd hb i j h).μ_naturality g g' f f'

/-- Composition along `P` on the boxes of three columns. -/
def prodHMul {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    PureMul (fun a ↦ (B a).colProd h h') (prodCol X Y d code box hd hb i j h)
      (prodCol X Y d code box hd hb j l h') (prodCol X Y d code box hd hb i l (h.trans h')) where
  functor p q g := (prodRow X Y d code box hd hb p q g).collage.comp h h'
  cocontinuous_left p q g := (prodRow X Y d code box hd hb p q g).collage.cocontinuous_left h h'
  cocontinuous_right p q g := (prodRow X Y d code box hd hb p q g).collage.cocontinuous_right h h'
  ν {p q} g x y := (prodRow X Y d code box hd hb p q g).μ h h' x y
  ν_naturality {p q} g _ _ f _ _ f' := (prodRow X Y d code box hd hb p q g).μ_naturality h h' f f'

/-- The two exchanges are inverse to each other. -/
theorem prodHMul_interchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) (Z₁ : (prodRow X Y d code box hd hb p q g).collage.Cell i j h)
    (Z₂ : (prodRow X Y d code box hd hb q r g').collage.Cell i j h)
    (Z₁' : (prodRow X Y d code box hd hb p q g).collage.Cell j l h')
    (Z₂' : (prodRow X Y d code box hd hb q r g').collage.Cell j l h') :
    (prodHMul X Y d code box hd hb h h').interchange g g' Z₁ Z₁' Z₂ Z₂' =
      ((prodVMul X Y d code box hd hb g g').interchange h h' Z₁ Z₂ Z₁' Z₂').symm := by
  let M := prodVMul X Y d code box hd hb g g'
  let N := prodHMul X Y d code box hd hb h h'
  refine eq_symm_of_hom (M.interchange h h' Z₁ Z₂ Z₁' Z₂') _
    (M.interchange_ext h h' (θ := fun A A' C C' ↦ (M.interchange h h' A A' C C').hom)
      (θ' := fun A A' C C' ↦ (N.interchange g g' A C A' C').inv)
      (fun {_ _} f {_ _} f₁ {_ _} f' {_ _} f₁' ↦ M.interchange_naturality h h' f f₁ f' f₁')
      (fun {_ _} f {_ _} f₁ {_ _} f' {_ _} f₁' ↦
        inv_square _ _ (N.interchange_naturality g g' f f' f₁ f₁'))
      (fun x y x' y' ↦ ?_) Z₁ Z₂ Z₁' Z₂')
  exact eq_inv_of_comparisons
    ((prodCol X Y d code box hd hb i l (h.trans h')).collage.mulIso g g'
      ((prodRow X Y d code box hd hb p q g).μ h h' x x')
      ((prodRow X Y d code box hd hb q r g').μ h h' y y'))
    ((prodCol X Y d code box hd hb i l (h.trans h')).μ g g' _ _)
    (M.interchange_pure h h' x y x' y') (N.interchange_pure g g' x x' y y')
    (((prodRow X Y d code box hd hb p r (g.trans g')).pure i l (h.trans h')).map_comp _ _ |>.symm
      |>.trans ((congrArg _ (funext fun s ↦
        ((B s.1).vprod g g').interchange h h' (x s) (y s) (x' s) (y' s) |>.inv_hom_id)).trans
          (CategoryTheory.Functor.map_id _ _)))

/-- The exchange along `Q` is the inverse of the exchange along `P`. -/
theorem prodVMul_interchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) (Z₁ : (prodRow X Y d code box hd hb p q g).collage.Cell i j h)
    (Z₂ : (prodRow X Y d code box hd hb q r g').collage.Cell i j h)
    (Z₁' : (prodRow X Y d code box hd hb p q g).collage.Cell j l h')
    (Z₂' : (prodRow X Y d code box hd hb q r g').collage.Cell j l h') :
    ((prodVMul X Y d code box hd hb g g').interchange h h' Z₁ Z₂ Z₁' Z₂').hom =
      ((prodHMul X Y d code box hd hb h h').interchange g g' Z₁ Z₁' Z₂ Z₂').inv :=
  (congrArg Iso.inv (prodHMul_interchange X Y d code box hd hb g g' h h' Z₁ Z₂ Z₁' Z₂')).symm

/-- The product of units along `Q` reversed is componentwise on pure cells. -/
theorem prodHMul_unitIso_inv (p : Q) {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    ((prodHMul X Y d code box hd hb h h').unitIso p).inv ≫
        ((prodCol X Y d code box hd hb i l (h.trans h')).ε p).hom =
      (prodRow X Y d code box hd hb p p le_rfl).collage.mulHom h h'
          ((prodCol X Y d code box hd hb i j h).ε p).hom
          ((prodCol X Y d code box hd hb j l h').ε p).hom ≫
        ((prodRow X Y d code box hd hb p p le_rfl).μ h h' _ _).hom ≫
          ((prodRow X Y d code box hd hb p p le_rfl).pure i l (h.trans h')).map
            (tuplePointComp (S := W) (fun a ↦ (B a).vpoint p) h h').hom :=
  inv_comp_of_comparison _ ((prodHMul X Y d code box hd hb h h').unitIso_pure p)
    (((prodRow X Y d code box hd hb p p le_rfl).pure i l (h.trans h')).map_comp _ _ |>.symm
      |>.trans ((congrArg _ (funext fun s ↦ ((B s.1).vpoint p).compIso h h' |>.inv_hom_id)).trans
        (CategoryTheory.Functor.map_id _ _)))

/-- The product of units along `P` reversed is componentwise on pure cells. -/
theorem prodVMul_unitIso_inv {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (i : P) :
    ((prodVMul X Y d code box hd hb g g').unitIso i).inv ≫
        ((prodRow X Y d code box hd hb p r (g.trans g')).ε i).hom =
      (prodCol X Y d code box hd hb i i le_rfl).collage.mulHom g g'
          ((prodRow X Y d code box hd hb p q g).ε i).hom
          ((prodRow X Y d code box hd hb q r g').ε i).hom ≫
        ((prodCol X Y d code box hd hb i i le_rfl).μ g g' _ _).hom ≫
          ((prodCol X Y d code box hd hb i i le_rfl).pure p r (g.trans g')).map
            (tuplePointComp (S := W) (fun a ↦ (B a).colPoint i) g g').hom :=
  inv_comp_of_comparison _ ((prodVMul X Y d code box hd hb g g').unitIso_pure i)
    (((prodRow X Y d code box hd hb p r (g.trans g')).pure i i le_rfl).map_comp _ _ |>.symm
      |>.trans ((congrArg _ (funext fun s ↦ ((B s.1).vprod g g').unitIso i |>.hom_inv_id)).trans
        (CategoryTheory.Functor.map_id _ _)))

/-- The comparison of the two units. -/
def prodPointUnit (i : P) (p : Q) :
    (prodRow X Y d code box hd hb p p le_rfl).collage.unit i ≅
      (prodCol X Y d code box hd hb i i le_rfl).collage.unit p :=
  (prodRow X Y d code box hd hb p p le_rfl).ε i ≪≫
    ((prodRow X Y d code box hd hb p p le_rfl).pure i i le_rfl).mapIso
      (tuplePointUnit W (fun a ↦ (B a).vpoint p) i) ≪≫
    ((prodCol X Y d code box hd hb i i le_rfl).ε p).symm

/-- The comparison of the two units is componentwise on pure cells. -/
theorem prodPointUnit_pure (i : P) (p : Q) :
    (prodPointUnit X Y d code box hd hb i p).hom ≫
        ((prodCol X Y d code box hd hb i i le_rfl).ε p).hom =
      ((prodRow X Y d code box hd hb p p le_rfl).ε i).hom ≫
        ((prodRow X Y d code box hd hb p p le_rfl).pure i i le_rfl).map
          (tuplePointUnit W (fun a ↦ (B a).vpoint p) i).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))))

/-- The comparison of the two units reversed is componentwise on pure cells. -/
theorem prodPointUnit_inv (i : P) (p : Q) :
    (prodPointUnit X Y d code box hd hb i p).inv ≫
        ((prodRow X Y d code box hd hb p p le_rfl).ε i).hom =
      ((prodCol X Y d code box hd hb i i le_rfl).ε p).hom ≫
        ((prodCol X Y d code box hd hb i i le_rfl).pure p p le_rfl).map
          (tuplePointUnit W (fun a ↦ (B a).colPoint i) p).hom :=
  (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))

/-- The units along `Q` as a point of a row. -/
def prodVPoint (p : Q) : CollagePoint (prodRow X Y d code box hd hb p p le_rfl).collage :=
  pointOfPure (prodRow X Y d code box hd hb p p le_rfl) (fun a ↦ (B a).vpoint p)
    (fun i j h ↦ (prodCol X Y d code box hd hb i j h).collage.unit p)
    (fun {i j} h ↦ (prodCol X Y d code box hd hb i j h).ε p)
    (fun h h' ↦ ((prodHMul X Y d code box hd hb h h').unitIso p).symm)
    (fun i ↦ prodPointUnit X Y d code box hd hb i p)
    (fun h h' ↦ prodHMul_unitIso_inv X Y d code box hd hb p h h')
    (fun i ↦ prodPointUnit_pure X Y d code box hd hb i p)

/-- The units along `P` as a point of a column. -/
def prodHPoint (i : P) : CollagePoint (prodCol X Y d code box hd hb i i le_rfl).collage :=
  pointOfPure (prodCol X Y d code box hd hb i i le_rfl) (fun a ↦ (B a).colPoint i)
    (fun p q g ↦ (prodRow X Y d code box hd hb p q g).collage.unit i)
    (fun {p q} g ↦ (prodRow X Y d code box hd hb p q g).ε i)
    (fun g g' ↦ ((prodVMul X Y d code box hd hb g g').unitIso i).symm)
    (fun p ↦ (prodPointUnit X Y d code box hd hb i p).symm)
    (fun g g' ↦ prodVMul_unitIso_inv X Y d code box hd hb g g' i)
    (fun p ↦ prodPointUnit_inv X Y d code box hd hb i p)

/-- The associator along `Q` commutes with composition along `P`. -/
theorem prod_vassoc_comp {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j l : P}
    (h : i ≤ j) (h' : j ≤ l) (A : (prodCol X Y d code box hd hb i j h).collage.Cell p q g)
    (A₁ : (prodCol X Y d code box hd hb i j h).collage.Cell q r g')
    (A₂ : (prodCol X Y d code box hd hb i j h).collage.Cell r s g'')
    (C : (prodCol X Y d code box hd hb j l h').collage.Cell p q g)
    (C₁ : (prodCol X Y d code box hd hb j l h').collage.Cell q r g')
    (C₂ : (prodCol X Y d code box hd hb j l h').collage.Cell r s g'') :
    ((prodVMul X Y d code box hd hb (g.trans g') g'').interchange h h'
          ((prodVMul X Y d code box hd hb g g').obj h A A₁) A₂
          ((prodVMul X Y d code box hd hb g g').obj h' C C₁) C₂).hom ≫
        (prodVMul X Y d code box hd hb (g.trans g') g'').map (h.trans h')
            ((prodVMul X Y d code box hd hb g g').interchange h h' A A₁ C C₁).hom (𝟙 _) ≫
          ((prodCol X Y d code box hd hb i l (h.trans h')).collage.assoc g g' g'' _ _ _).hom =
      (prodRow X Y d code box hd hb p s ((g.trans g').trans g'')).collage.mulHom h h'
          ((prodCol X Y d code box hd hb i j h).collage.assoc g g' g'' A A₁ A₂).hom
          ((prodCol X Y d code box hd hb j l h').collage.assoc g g' g'' C C₁ C₂).hom ≫
        ((prodVMul X Y d code box hd hb g (g'.trans g'')).interchange h h' A _ C _).hom ≫
          (prodVMul X Y d code box hd hb g (g'.trans g'')).map (h.trans h') (𝟙 _)
            ((prodVMul X Y d code box hd hb g' g'').interchange h h' A₁ A₂ C₁ C₂).hom := by
  let N := prodHMul X Y d code box hd hb h h'
  let L := (prodCol X Y d code box hd hb i l (h.trans h')).collage
  exact hexagon_of_inv
    (((L.comp (g.trans g') g'').mapIso (N.interchange g g' A C A₁ C₁)).app _)
    (((L.comp g (g'.trans g'')).obj _).mapIso (N.interchange g' g'' A₁ C₁ A₂ C₂))
    (N.interchange (g.trans g') g'' _ _ A₂ C₂) (N.interchange g (g'.trans g'') A C _ _)
    (N.interchange_assoc g g' g'' A C A₁ C₁ A₂ C₂)
    (prodVMul_interchange X Y d code box hd hb (g.trans g') g'' h h' _ A₂ _ C₂)
    ((bimap_id_right _ _ _).trans (congrArg (fun t ↦ ((L.comp (g.trans g') g'').map t).app _)
      (prodVMul_interchange X Y d code box hd hb g g' h h' A A₁ C C₁)))
    (prodVMul_interchange X Y d code box hd hb g (g'.trans g'') h h' A _ C _)
    ((bimap_id_left _ _ _).trans (congrArg (fun t ↦ ((L.comp g (g'.trans g'')).obj _).map t)
      (prodVMul_interchange X Y d code box hd hb g' g'' h h' A₁ A₂ C₁ C₂)))

/-- The associator along `Q` respects units along `P`. -/
theorem prod_vassoc_unit {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) (i : P) :
    ((prodVMul X Y d code box hd hb (g.trans g') g'').unitIso i).hom ≫
        (prodVMul X Y d code box hd hb (g.trans g') g'').map le_rfl
            ((prodVMul X Y d code box hd hb g g').unitIso i).hom (𝟙 _) ≫
          ((prodCol X Y d code box hd hb i i le_rfl).collage.assoc g g' g''
            ((prodRow X Y d code box hd hb p q g).collage.unit i)
            ((prodRow X Y d code box hd hb q r g').collage.unit i)
            ((prodRow X Y d code box hd hb r s g'').collage.unit i)).hom =
      ((prodVMul X Y d code box hd hb g (g'.trans g'')).unitIso i).hom ≫
        (prodVMul X Y d code box hd hb g (g'.trans g'')).map le_rfl (𝟙 _)
          ((prodVMul X Y d code box hd hb g' g'').unitIso i).hom := by
  let K := fun {p q : Q} (g : p ≤ q) {r : Q} (g' : q ≤ r) ↦ prodVMul X Y d code box hd hb g g'
  let L := (prodCol X Y d code box hd hb i i le_rfl).collage
  have := inv_hexagon (A := 𝟙 _)
    (((L.comp (g.trans g') g'').mapIso ((K g g').unitIso i).symm).app _)
    (((L.comp g (g'.trans g'')).obj _).mapIso ((K g' g'').unitIso i).symm)
    ((K (g.trans g') g'').unitIso i).symm ((K g (g'.trans g'')).unitIso i).symm
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((prodHPoint X Y d code box hd hb i).compIso_assoc g g' g''))
  exact (congrArg (fun t ↦ _ ≫ t ≫ _) (bimap_id_right _ _ _)).trans (this.trans
    ((Category.id_comp _).trans (congrArg (fun t ↦ _ ≫ t) (bimap_id_left _ _ _).symm)))

/-- The left unitor along `Q` commutes with composition along `P`. -/
theorem prod_vleftUnitor_comp {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (A : (prodCol X Y d code box hd hb i j h).collage.Cell p q g)
    (C : (prodCol X Y d code box hd hb j l h').collage.Cell p q g) :
    ((prodVMul X Y d code box hd hb le_rfl g).interchange h h'
          ((prodCol X Y d code box hd hb i j h).collage.unit p) A
          ((prodCol X Y d code box hd hb j l h').collage.unit p) C).hom ≫
        (prodVMul X Y d code box hd hb le_rfl g).map (h.trans h')
            ((prodVPoint X Y d code box hd hb p).compIso h h').hom (𝟙 _) ≫
          ((prodCol X Y d code box hd hb i l (h.trans h')).collage.leftUnitor g).hom.app _ =
      (prodRow X Y d code box hd hb p q g).collage.mulHom h h'
        (((prodCol X Y d code box hd hb i j h).collage.leftUnitor g).hom.app A)
        (((prodCol X Y d code box hd hb j l h').collage.leftUnitor g).hom.app C) := by
  have e := (prodHMul X Y d code box hd hb h h').interchange_lu g A C
  erw [prodHMul_interchange] at e
  have := inv_pentagon
    ((((prodCol X Y d code box hd hb i l (h.trans h')).collage.comp le_rfl g).mapIso
      ((prodHMul X Y d code box hd hb h h').unitIso _)).app _)
    ((prodVMul X Y d code box hd hb le_rfl g).interchange h h' _ A _ C).symm e
  exact (congrArg (fun t ↦ _ ≫ t ≫ _) (bimap_id_right _ _ _)).trans this

/-- The right unitor along `Q` commutes with composition along `P`. -/
theorem prod_vrightUnitor_comp {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (A : (prodCol X Y d code box hd hb i j h).collage.Cell p q g)
    (C : (prodCol X Y d code box hd hb j l h').collage.Cell p q g) :
    ((prodVMul X Y d code box hd hb g le_rfl).interchange h h' A
          ((prodCol X Y d code box hd hb i j h).collage.unit q) C
          ((prodCol X Y d code box hd hb j l h').collage.unit q)).hom ≫
        (prodVMul X Y d code box hd hb g le_rfl).map (h.trans h') (𝟙 _)
            ((prodVPoint X Y d code box hd hb q).compIso h h').hom ≫
          ((prodCol X Y d code box hd hb i l (h.trans h')).collage.rightUnitor g).hom.app _ =
      (prodRow X Y d code box hd hb p q g).collage.mulHom h h'
        (((prodCol X Y d code box hd hb i j h).collage.rightUnitor g).hom.app A)
        (((prodCol X Y d code box hd hb j l h').collage.rightUnitor g).hom.app C) := by
  have e := (prodHMul X Y d code box hd hb h h').interchange_ru g A C
  erw [prodHMul_interchange] at e
  have := inv_pentagon
    ((((prodCol X Y d code box hd hb i l (h.trans h')).collage.comp g le_rfl).obj _).mapIso
      ((prodHMul X Y d code box hd hb h h').unitIso _))
    ((prodVMul X Y d code box hd hb g le_rfl).interchange h h' A _ C _).symm e
  exact (congrArg (fun t ↦ _ ≫ t ≫ _) (bimap_id_left _ _ _)).trans this

/-- The left unitor along `Q` respects units along `P`. -/
theorem prod_vleftUnitor_unit {p q : Q} (g : p ≤ q) (i : P) :
    ((prodVMul X Y d code box hd hb le_rfl g).unitIso i).hom ≫
        (prodVMul X Y d code box hd hb le_rfl g).map le_rfl
            (prodPointUnit X Y d code box hd hb i p).hom (𝟙 _) ≫
          ((prodCol X Y d code box hd hb i i le_rfl).collage.leftUnitor g).hom.app
            ((prodRow X Y d code box hd hb p q g).collage.unit i) = 𝟙 _ := by
  have := inv_pentagon (A := 𝟙 _)
    ((((prodCol X Y d code box hd hb i i le_rfl).collage.comp le_rfl g).mapIso
      ((prodHPoint X Y d code box hd hb i).unitIso _)).app _)
    ((prodHPoint X Y d code box hd hb i).compIso le_rfl g)
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((prodHPoint X Y d code box hd hb i).compIso_lu g))
  exact (congrArg (fun t ↦ _ ≫ t ≫ _) (bimap_id_right _ _ _)).trans this

/-- The right unitor along `Q` respects units along `P`. -/
theorem prod_vrightUnitor_unit {p q : Q} (g : p ≤ q) (i : P) :
    ((prodVMul X Y d code box hd hb g le_rfl).unitIso i).hom ≫
        (prodVMul X Y d code box hd hb g le_rfl).map le_rfl (𝟙 _)
            (prodPointUnit X Y d code box hd hb i q).hom ≫
          ((prodCol X Y d code box hd hb i i le_rfl).collage.rightUnitor g).hom.app
            ((prodRow X Y d code box hd hb p q g).collage.unit i) = 𝟙 _ := by
  have := inv_pentagon (A := 𝟙 _)
    ((((prodCol X Y d code box hd hb i i le_rfl).collage.comp g le_rfl).obj _).mapIso
      ((prodHPoint X Y d code box hd hb i).unitIso _))
    ((prodHPoint X Y d code box hd hb i).compIso g le_rfl)
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((prodHPoint X Y d code box hd hb i).compIso_ru g))
  exact (congrArg (fun t ↦ _ ≫ t ≫ _) (bimap_id_left _ _ _)).trans this

/-- The plane on the products of the boxes. -/
def prodPlane : Plane k P Q where
  row p q g := (prodRow X Y d code box hd hb p q g).collage
  vprod g g' := (prodVMul X Y d code box hd hb g g').product
  vpoint := prodVPoint X Y d code box hd hb
  vassoc g g' g'' _ _ h := (prodCol X Y d code box hd hb _ _ h).collage.assoc g g' g''
  vassoc_naturality_left g g' g'' _ _ h :=
    (prodCol X Y d code box hd hb _ _ h).collage.assoc_naturality_left g g' g''
  vassoc_naturality_middle g g' g'' _ _ h :=
    (prodCol X Y d code box hd hb _ _ h).collage.assoc_naturality_middle g g' g''
  vassoc_naturality_right g g' g'' _ _ h :=
    (prodCol X Y d code box hd hb _ _ h).collage.assoc_naturality_right g g' g''
  vleftUnitor g _ _ h := (prodCol X Y d code box hd hb _ _ h).collage.leftUnitor g
  vrightUnitor g _ _ h := (prodCol X Y d code box hd hb _ _ h).collage.rightUnitor g
  vpentagon g g' g'' e _ _ h := (prodCol X Y d code box hd hb _ _ h).collage.pentagon g g' g'' e
  vtriangle g g' _ _ h := (prodCol X Y d code box hd hb _ _ h).collage.triangle g g'
  vassoc_comp g g' g'' _ _ _ := prod_vassoc_comp X Y d code box hd hb g g' g''
  vassoc_unit g g' g'' := prod_vassoc_unit X Y d code box hd hb g g' g''
  vleftUnitor_comp g _ _ _ := prod_vleftUnitor_comp X Y d code box hd hb g
  vrightUnitor_comp g _ _ _ := prod_vrightUnitor_comp X Y d code box hd hb g
  vleftUnitor_unit g := prod_vleftUnitor_unit X Y d code box hd hb g
  vrightUnitor_unit g := prod_vrightUnitor_unit X Y d code box hd hb g

/-- The product of two spans of planes. -/
def prodSpan : PlaneSpan B W where
  plane := prodPlane X Y d code box hd hb
  isMorita :=
    { row := fun p q g ↦ (prodRow X Y d code box hd hb p q g).isMoritaDiagram
      col := fun i j h ↦ (prodCol X Y d code box hd hb i j h).isMoritaDiagram }
  pure i j h p q g := (prodRow X Y d code box hd hb p q g).pure i j h
  isBase i j h p q g := (prodRow X Y d code box hd hb p q g).isTransformationBase i j h
  isSpanning i j h p q g := (prodRow X Y d code box hd hb p q g).isSpanningBase i j h
  rowStr p q g := SpanStructure.ofSpan (prodRow X Y d code box hd hb p q g)
  colStr i j h := SpanStructure.ofSpan (prodCol X Y d code box hd hb i j h)
  interchange_pure g g' _ _ _ h h' :=
    (prodVMul X Y d code box hd hb g g').interchange_pure h h'
  unitIso_pure g g' i := (prodVMul X Y d code box hd hb g g').unitIso_pure i
  compIso_pure p _ _ _ h h' := prodHMul_unitIso_inv X Y d code box hd hb p h h'
  pointUnit_pure p i := prodPointUnit_pure X Y d code box hd hb i p

/-- The product of complete spans is complete. -/
theorem isComplete_prodSpan (hX : X.IsComplete) (hY : Y.IsComplete) :
    (prodSpan X Y d code box hd hb).IsComplete where
  row p q g :=
    have h' : (prodRow X Y d code box hd hb p q g).IsComplete :=
      CollageSpan.isComplete_prod d _ _ _ _ (hX.row p q g) (hY.row p q g)
    ⟨h'.isMultilinear, h'.isMultilinearBase⟩
  col i j h :=
    have h' : (prodCol X Y d code box hd hb i j h).IsComplete :=
      CollageSpan.isComplete_prod d _ _ _ _ (hX.col i j h) (hY.col i j h)
    ⟨h'.isMultilinear, h'.isMultilinearBase⟩

end PlaneSpan

end BraidedDualizability.BrTensModel

end
