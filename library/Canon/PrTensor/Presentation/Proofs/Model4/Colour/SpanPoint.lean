import Canon.PrTensor.Presentation.Proofs.Model.TupleUnit
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.Span

/-!
# The point of a span of planes at an empty colour

At an empty colour the pure cells of the empty tuples are a point of every row and of every
column of a span of planes, and these two points commute with interchange and with both units.

## Main results

* `BraidedDualizability.BrTensModel.PlaneSpan.point_interchange` and its three companions.
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q} {E : Fin m → Bool}

section Aux

variable {A A' C : Collage k P} (Φ : CollageProduct A A' C)

/-- A composite of comparisons on pure cells, naturality applied. -/
private theorem cube_aux {i j l : P} {h : i ≤ j} {h' : j ≤ l}
    {X₁ X₂ X₃ : A.Cell i l (h.trans h')} {Y₁ Y₂ Y₃ : A'.Cell i l (h.trans h')}
    {c₁ c₂ c₃ : C.Cell i j h} {d₁ d₂ d₃ : C.Cell j l h'}
    {z z₁ z₃ z₄ o : C.Cell i l (h.trans h')}
    (I : C.mul h h' c₁ d₁ ⟶ Φ.obj (h.trans h') X₁ Y₁) {a : X₁ ⟶ X₂} {a' : Y₁ ⟶ Y₂}
    {e₁ : X₂ ⟶ X₃} {e₁' : Y₂ ⟶ Y₃} {b : Φ.obj (h.trans h') X₃ Y₃ ⟶ z}
    {b' : Φ.obj (h.trans h') X₂ Y₂ ⟶ z₁} {w : z₁ ⟶ z} {e₂ : z ⟶ o}
    {m : c₁ ⟶ c₂} {m' : d₁ ⟶ d₂} {f : c₂ ⟶ c₃} {f' : d₂ ⟶ d₃}
    {d : C.mul h h' c₂ d₂ ⟶ z₃} {d' : C.mul h h' c₃ d₃ ⟶ z₄} {w' : z₃ ⟶ z₄}
    {ι : z₃ ⟶ z₁} {e₃ : z₄ ⟶ o}
    (nv : Φ.map _ e₁ e₁' ≫ b = b' ≫ w)
    (c : I ≫ Φ.map _ a a' ≫ b' = C.mulHom h h' m m' ≫ d ≫ ι)
    (nh : C.mulHom h h' f f' ≫ d' = d ≫ w') (key : ι ≫ w ≫ e₂ = w' ≫ e₃) :
    I ≫ Φ.map _ (a ≫ e₁) (a' ≫ e₁') ≫ b ≫ e₂ =
      C.mulHom h h' (m ≫ f) (m' ≫ f') ≫ d' ≫ e₃ := by
  rw [← CollageProduct.map_comp, ← Collage.mulHom_comp, Category.assoc, Category.assoc,
    reassoc_of% nv, reassoc_of% c, key, ← reassoc_of% nh]

/-- A composite of comparisons of units on pure cells, naturality applied. -/
private theorem unit_aux {i : P} {X₁ X₂ X₃ : A.Cell i i le_rfl} {Y₁ Y₂ Y₃ : A'.Cell i i le_rfl}
    {z z₁ z₂ o u : C.Cell i i le_rfl} (I : u ⟶ Φ.obj le_rfl X₁ Y₁) {a : X₁ ⟶ X₂}
    {a' : Y₁ ⟶ Y₂} {e₁ : X₂ ⟶ X₃} {e₁' : Y₂ ⟶ Y₃} {b : Φ.obj le_rfl X₃ Y₃ ⟶ z}
    {b' : Φ.obj le_rfl X₂ Y₂ ⟶ z₁} {w : z₁ ⟶ z} {e₂ : z ⟶ o} {d : u ⟶ z₂} {ι : z₂ ⟶ z₁}
    {e₃ : z₂ ⟶ o} (nv : Φ.map _ e₁ e₁' ≫ b = b' ≫ w)
    (c : I ≫ Φ.map _ a a' ≫ b' = d ≫ ι) (key : ι ≫ w ≫ e₂ = e₃) :
    I ≫ Φ.map _ (a ≫ e₁) (a' ≫ e₁') ≫ b ≫ e₂ = d ≫ e₃ := by
  rw [← CollageProduct.map_comp, Category.assoc, reassoc_of% nv, reassoc_of% c, key]

/-- A composite of comparisons of points on pure cells, naturality applied. -/
private theorem point_aux {i j l : P} {h : i ≤ j} {h' : j ≤ l}
    {c₁ c₂ c₃ : C.Cell i j h} {d₁ d₂ d₃ : C.Cell j l h'}
    {z₁ z₂ z₃ z₄ o : C.Cell i l (h.trans h')}
    (I : C.mul h h' c₁ d₁ ⟶ z₁) {a : z₁ ⟶ z₂} {e₁ : z₂ ⟶ o} {m : c₁ ⟶ c₂} {m' : d₁ ⟶ d₂}
    {f : c₂ ⟶ c₃} {f' : d₂ ⟶ d₃} {d : C.mul h h' c₂ d₂ ⟶ z₃} {d' : C.mul h h' c₃ d₃ ⟶ z₄}
    {ι : z₃ ⟶ z₂} {w' : z₃ ⟶ z₄} {e₃ : z₄ ⟶ o}
    (c : I ≫ a = C.mulHom h h' m m' ≫ d ≫ ι)
    (nh : C.mulHom h h' f f' ≫ d' = d ≫ w') (key : ι ≫ e₁ = w' ≫ e₃) :
    I ≫ a ≫ e₁ = C.mulHom h h' (m ≫ f) (m' ≫ f') ≫ d' ≫ e₃ := by
  rw [← Collage.mulHom_comp, Category.assoc, reassoc_of% c, key, ← reassoc_of% nh]

end Aux

namespace PlaneSpan

variable (X : PlaneSpan B E) (hE : IsColourEmpty E)

/-- The points of rows and columns commute with interchange. -/
theorem point_interchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) :
    ((X.plane.vprod g g').interchange h h' (((X.rowSpan p q g).point hE).cell i j h)
          (((X.rowSpan q r g').point hE).cell i j h) (((X.rowSpan p q g).point hE).cell j l h')
          (((X.rowSpan q r g').point hE).cell j l h')).hom ≫
        (X.plane.vprod g g').map (h.trans h') (((X.rowSpan p q g).point hE).compIso h h').hom
            (((X.rowSpan q r g').point hE).compIso h h').hom ≫
          (((X.colSpan i l (h.trans h')).point hE).compIso g g').hom =
      (X.plane.row p r (g.trans g')).mulHom h h' (((X.colSpan i j h).point hE).compIso g g').hom
          (((X.colSpan j l h').point hE).compIso g g').hom ≫
        (((X.rowSpan p r (g.trans g')).point hE).compIso h h').hom := by
  let n := fun (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q) ↦
    TupleCell.nil (fun a ↦ (B a).row p q g) hE i j h
  let e := fun {i j : P} {h : i ≤ j} {p q : Q} {g : p ≤ q} (x y : BoxTuple B E i j h p q g) ↦
    TupleCell.emptyIso hE x y
  have nv := (X.colStr i l (h.trans h')).μ_naturality g g'
    (e (BoxTuple.hmul h h' (n i j h p q g) (n j l h' p q g)) (n i l (h.trans h') p q g)).hom
    (e (BoxTuple.hmul h h' (n i j h q r g') (n j l h' q r g')) (n i l (h.trans h') q r g')).hom
  have nh := (X.rowStr p r (g.trans g')).μ_naturality h h'
    (e (BoxTuple.vmul g g' (n i j h p q g) (n i j h q r g')) (n i j h p r (g.trans g'))).hom
    (e (BoxTuple.vmul g g' (n j l h' p q g) (n j l h' q r g'))
      (n j l h' p r (g.trans g'))).hom
  have c := X.interchange_pure g g' h h' (n i j h p q g) (n i j h q r g') (n j l h' p q g)
    (n j l h' q r g')
  refine cube_aux (X.plane.vprod g g') _ nv c nh ?_
  exact ((congrArg (_ ≫ ·) ((X.pure _ _ _ _ _ _).map_comp _ _).symm).trans
    ((X.pure _ _ _ _ _ _).map_comp _ _).symm).trans
      ((congrArg _ (TupleCell.hom_eq hE _ _)).trans ((X.pure _ _ _ _ _ _).map_comp _ _))

/-- The points of rows and columns respect units along the rows. -/
theorem point_unitIso {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (i : P) :
    ((X.plane.vprod g g').unitIso i).hom ≫
        (X.plane.vprod g g').map le_rfl (((X.rowSpan p q g).point hE).unitIso i).hom
            (((X.rowSpan q r g').point hE).unitIso i).hom ≫
          (((X.colSpan i i le_rfl).point hE).compIso g g').hom =
      (((X.rowSpan p r (g.trans g')).point hE).unitIso i).hom := by
  have nv := (X.colStr i i le_rfl).μ_naturality g g'
    (TupleCell.emptyIso hE (BoxTuple.hunit B E i g)
      (TupleCell.nil (fun a ↦ (B a).row p q g) hE i i le_rfl)).hom
    (TupleCell.emptyIso hE (BoxTuple.hunit B E i g')
      (TupleCell.nil (fun a ↦ (B a).row q r g') hE i i le_rfl)).hom
  have c := X.unitIso_pure g g' i
  refine unit_aux (X.plane.vprod g g') _ nv c ?_
  exact ((congrArg (_ ≫ ·) ((X.pure _ _ _ _ _ _).map_comp _ _).symm).trans
    ((X.pure _ _ _ _ _ _).map_comp _ _).symm).trans (congrArg _ (TupleCell.hom_eq hE _ _))

/-- The points of rows and columns respect units along the columns. -/
theorem point_compIso (p : Q) {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    ((X.plane.vpoint p).compIso h h').hom ≫
        (((X.colSpan i l (h.trans h')).point hE).unitIso p).hom =
      (X.plane.row p p le_rfl).mulHom h h' (((X.colSpan i j h).point hE).unitIso p).hom
          (((X.colSpan j l h').point hE).unitIso p).hom ≫
        (((X.rowSpan p p le_rfl).point hE).compIso h h').hom := by
  have nh := (X.rowStr p p le_rfl).μ_naturality h h'
    (TupleCell.emptyIso hE (BoxTuple.vunit B E h p)
      (TupleCell.nil (fun a ↦ (B a).row p p le_rfl) hE i j h)).hom
    (TupleCell.emptyIso hE (BoxTuple.vunit B E h' p)
      (TupleCell.nil (fun a ↦ (B a).row p p le_rfl) hE j l h')).hom
  have c := X.compIso_pure p h h'
  refine point_aux _ c nh ?_
  exact ((X.pure _ _ _ _ _ _).map_comp _ _).symm.trans
    ((congrArg _ (TupleCell.hom_eq hE _ _)).trans ((X.pure _ _ _ _ _ _).map_comp _ _))

/-- The two points agree on the two units. -/
theorem point_pointUnit (p : Q) (i : P) :
    ((X.plane.vpoint p).unitIso i).hom ≫ (((X.colSpan i i le_rfl).point hE).unitIso p).hom =
      (((X.rowSpan p p le_rfl).point hE).unitIso i).hom := by
  have c := X.pointUnit_pure p i
  change _ ≫ ((X.colStr i i le_rfl).ε p).hom ≫ _ = ((X.rowStr p p le_rfl).ε i).hom ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) c).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact ((X.pure _ _ _ _ _ _).map_comp _ _).symm.trans (congrArg _ (TupleCell.hom_eq hE _ _))

end PlaneSpan

end BraidedDualizability.BrTensModel

end
