import Canon.PrTensor.Presentation.Proofs.Model.TuplePairing
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PurePoint

/-!
# Points and pairings of spans

Three points of spans that are componentwise on pure cells, one at each colour of a splitting,
and a pairing along the splitting. If the point at the whole is the product of the points at the
parts by isomorphisms which are componentwise on pure cells, these commute with composites and
units.

## Main definitions

* `BraidedDualizability.BrTensModel.PurePointComparison`: points which are componentwise on pure
  cells.

## Main results

* `BraidedDualizability.BrTensModel.pairingPoint_comp`: products of points commute with composites.
* `BraidedDualizability.BrTensModel.pairingPoint_unit`: they respect units.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}
  {S T U W : Fin m → Bool} {π : ∀ a, CollagePoint (B a)}

/-- A point of the collage of a span which is the componentwise one on pure cells. -/
structure PurePointComparison (π : ∀ a, CollagePoint (B a)) {X : CollageSpan B S}
    (e : CollagePoint X.collage) where
  /-- Its cells are pure. -/
  c : ∀ {i j : P} (h : i ≤ j), e.cell i j h ≅ (X.pure i j h).obj (tuplePoint π h)
  /-- Its composites are componentwise. -/
  c_comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    (e.compIso h h').hom ≫ (c (h.trans h')).hom =
      X.collage.mulHom h h' (c h).hom (c h').hom ≫ (X.μ h h' _ _).hom ≫
        (X.pure i l (h.trans h')).map (tuplePointComp π h h').hom
  /-- Its units are componentwise. -/
  c_unit : ∀ i : P,
    (e.unitIso i).hom ≫ (c le_rfl).hom =
      (X.ε i).hom ≫ (X.pure i i le_rfl).map (tuplePointUnit S π i).hom

variable {d : IsColourSum T U W} {X : CollageSpan B T} {Y : CollageSpan B U} {Z : CollageSpan B W}
  {eX : CollagePoint X.collage} {eY : CollagePoint Y.collage} {eZ : CollagePoint Z.collage}
  (ρ : CollageSpan.Pairing d X Y Z) (aX : PurePointComparison π eX)
  (aY : PurePointComparison π eY) (aZ : PurePointComparison π eZ)
  (θ : ∀ {i j : P} (h : i ≤ j),
    eZ.cell i j h ≅ ρ.prod.obj h (eX.cell i j h) (eY.cell i j h))
  (hθ : ∀ {i j : P} (h : i ≤ j),
    (θ h).hom ≫ ρ.prod.map h (aX.c h).hom (aY.c h).hom ≫ (ρ.ν h (tuplePoint π h)).hom =
      (aZ.c h).hom)

include hθ in
/-- The product of points commutes with composites. -/
theorem pairingPoint_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    (eZ.compIso h h').hom ≫ (θ (h.trans h')).hom =
      Z.collage.mulHom h h' (θ h).hom (θ h').hom ≫ (ρ.prod.interchange h h' _ _ _ _).hom ≫
        ρ.prod.map (h.trans h') (eX.compIso h h').hom (eY.compIso h h').hom := by
  obtain ⟨cX, hcX⟩ : ∃ c : ∀ {i j : P} (h : i ≤ j), eX.cell i j h ≅
      (X.pure i j h).obj ((TupleCell.left d i j h).obj (tuplePoint π h)),
      @c = fun {i j} h ↦ aX.c h := ⟨_, rfl⟩
  obtain ⟨cY, hcY⟩ : ∃ c : ∀ {i j : P} (h : i ≤ j), eY.cell i j h ≅
      (Y.pure i j h).obj ((TupleCell.right d i j h).obj (tuplePoint π h)),
      @c = fun {i j} h ↦ aY.c h := ⟨_, rfl⟩
  obtain ⟨pX, hpX⟩ : ∃ e : X.collage.mul h h'
      ((X.pure i j h).obj ((TupleCell.left d i j h).obj (tuplePoint π h)))
      ((X.pure j l h').obj ((TupleCell.left d j l h').obj (tuplePoint π h'))) ≅
        (X.pure i l (h.trans h')).obj ((TupleCell.left d i l _).obj
          (TupleCell.mul h h' (tuplePoint π h) (tuplePoint π h'))),
      e = X.μ h h' _ _ := ⟨_, rfl⟩
  obtain ⟨pY, hpY⟩ : ∃ e : Y.collage.mul h h'
      ((Y.pure i j h).obj ((TupleCell.right d i j h).obj (tuplePoint π h)))
      ((Y.pure j l h').obj ((TupleCell.right d j l h').obj (tuplePoint π h'))) ≅
        (Y.pure i l (h.trans h')).obj ((TupleCell.right d i l _).obj
          (TupleCell.mul h h' (tuplePoint π h) (tuplePoint π h'))),
      e = Y.μ h h' _ _ := ⟨_, rfl⟩
  have eP : ∀ {i j : P} (h : i ≤ j), (θ h).hom ≫ ρ.prod.map h (cX h).hom (cY h).hom ≫
      (ρ.ν h (tuplePoint π h)).hom = (aZ.c h).hom := fun h ↦ by
    subst hcX hcY
    exact hθ h
  have eC : (ρ.prod.interchange h h' _ _ _ _).hom ≫ ρ.prod.map (h.trans h') pX.hom pY.hom ≫
      (ρ.ν (h.trans h') (TupleCell.mul h h' (tuplePoint π h) (tuplePoint π h'))).hom =
        Z.collage.mulHom h h' (ρ.ν h (tuplePoint π h)).hom (ρ.ν h' (tuplePoint π h')).hom ≫
          (Z.μ h h' (tuplePoint π h) (tuplePoint π h')).hom := by
    subst hpX hpY
    exact ρ.ν_comp h h' (tuplePoint π h) (tuplePoint π h')
  have eA : (eX.compIso h h').hom ≫ (cX (h.trans h')).hom =
      X.collage.mulHom h h' (cX h).hom (cX h').hom ≫ pX.hom ≫
        (X.pure i l (h.trans h')).map
          ((TupleCell.left d i l _).map (tuplePointComp π h h').hom) := by
    subst hpX hcX
    exact aX.c_comp h h'
  have eB : (eY.compIso h h').hom ≫ (cY (h.trans h')).hom =
      Y.collage.mulHom h h' (cY h).hom (cY h').hom ≫ pY.hom ≫
        (Y.pure i l (h.trans h')).map
          ((TupleCell.right d i l _).map (tuplePointComp π h h').hom) := by
    subst hpY hcY
    exact aY.c_comp h h'
  let O := ρ.prod.mapIso (h.trans h') (cX (h.trans h')) (cY (h.trans h')) ≪≫
    ρ.ν (h.trans h') (tuplePoint π (h.trans h'))
  refine (cancel_mono O.hom).1 ?_
  simp only [O, Iso.trans_hom, CollageProduct.mapIso_hom, Category.assoc]
  rw [eP, aZ.c_comp]
  conv_rhs => rw [CollageProduct.map_comp_assoc, eA, eB, ← CollageProduct.map_comp_assoc,
    ← CollageProduct.map_comp_assoc, ρ.ν_naturality, ← reassoc_of% ρ.prod.interchange_naturality,
    reassoc_of% eC, Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, Category.assoc,
    Category.assoc, eP, eP]

include hθ in
/-- The product of points respects units. -/
theorem pairingPoint_unit (i : P) :
    (eZ.unitIso i).hom ≫ (θ le_rfl).hom =
      (ρ.prod.unitIso i).hom ≫ ρ.prod.map le_rfl (eX.unitIso i).hom (eY.unitIso i).hom := by
  obtain ⟨cX, hcX⟩ : ∃ c : eX.cell i i le_rfl ≅ (X.pure i i le_rfl).obj
      ((TupleCell.left d i i le_rfl).obj (tuplePoint π le_rfl)),
      c = aX.c le_rfl := ⟨_, rfl⟩
  obtain ⟨cY, hcY⟩ : ∃ c : eY.cell i i le_rfl ≅ (Y.pure i i le_rfl).obj
      ((TupleCell.right d i i le_rfl).obj (tuplePoint π le_rfl)),
      c = aY.c le_rfl := ⟨_, rfl⟩
  obtain ⟨pX, hpX⟩ : ∃ e : X.collage.unit i ≅ (X.pure i i le_rfl).obj
      ((TupleCell.left d i i le_rfl).obj (TupleCell.unit B W i)), e = X.ε i := ⟨_, rfl⟩
  obtain ⟨pY, hpY⟩ : ∃ e : Y.collage.unit i ≅ (Y.pure i i le_rfl).obj
      ((TupleCell.right d i i le_rfl).obj (TupleCell.unit B W i)), e = Y.ε i := ⟨_, rfl⟩
  have eP : (θ le_rfl).hom ≫ ρ.prod.map le_rfl cX.hom cY.hom ≫
      (ρ.ν le_rfl (tuplePoint π le_rfl)).hom = (aZ.c le_rfl).hom := by
    subst hcX hcY
    exact hθ le_rfl
  have eC : (ρ.prod.unitIso i).hom ≫ ρ.prod.map le_rfl pX.hom pY.hom ≫
      (ρ.ν le_rfl (TupleCell.unit B W i)).hom = (Z.ε i).hom := by
    subst hpX hpY
    exact ρ.ν_unit i
  have eA : (eX.unitIso i).hom ≫ cX.hom = pX.hom ≫ (X.pure i i le_rfl).map
      ((TupleCell.left d i i le_rfl).map (tuplePointUnit W π i).hom) := by
    subst hpX hcX
    exact aX.c_unit i
  have eB : (eY.unitIso i).hom ≫ cY.hom = pY.hom ≫ (Y.pure i i le_rfl).map
      ((TupleCell.right d i i le_rfl).map (tuplePointUnit W π i).hom) := by
    subst hpY hcY
    exact aY.c_unit i
  let O := ρ.prod.mapIso le_rfl cX cY ≪≫ ρ.ν le_rfl (tuplePoint π le_rfl)
  refine (cancel_mono O.hom).1 ?_
  simp only [O, Iso.trans_hom, CollageProduct.mapIso_hom, Category.assoc]
  rw [eP, aZ.c_unit]
  conv_rhs => rw [CollageProduct.map_comp_assoc, eA, eB, ← CollageProduct.map_comp_assoc,
    ρ.ν_naturality, reassoc_of% eC]

end BraidedDualizability.BrTensModel

end
