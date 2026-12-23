import Canon.PrTensor.Presentation.Proofs.Model.PairingExists
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PairingConj
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PairingPoint
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PairingSquare
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlanePairing

/-!
# Pairings of complete spans of planes exist

The spans of every row and of every column have pairings; the two bifunctors of a box agree on
pure cells, so there is one isomorphism between them, along which the pairings of the columns
move to the bifunctors of the rows. The two exchanges so obtained commute because they do on pure
cells.

## Main results

* `BraidedDualizability.BrTensModel.exists_planePairing`: pairings of complete spans.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q} {S T U W : Fin m → Bool}

/-- Two natural comparisons with the same target give a natural comparison of their sources. -/
private theorem trans_symm_naturality {C : Type*} [Category C] {A A' B B' D D' : C} (a : A ≅ D)
    (a' : A' ≅ D') (b : B ≅ D) (b' : B' ≅ D') {u : A ⟶ A'} {v : B ⟶ B'} {z : D ⟶ D'}
    (e : u ≫ a'.hom = a.hom ≫ z) (e' : v ≫ b'.hom = b.hom ≫ z) :
    u ≫ (a' ≪≫ b'.symm).hom = (a ≪≫ b.symm).hom ≫ v := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% e, ← cancel_mono b'.hom]
  simp [e']

namespace PlaneSpan

variable (X : PlaneSpan B S)

/-- Composition along `Q` of rows is componentwise on pure cells. -/
def vprodComparison {p q r : Q} (g : p ≤ q) (g' : q ≤ r) :
    PureComparison (fun a ↦ (B a).vprod g g') (X₀ := X.rowSpan p q g) (X₁ := X.rowSpan q r g')
      (X₂ := X.rowSpan p r (g.trans g')) (X.plane.vprod g g') where
  c {i j} h x y := (X.colStr i j h).μ g g' x y
  c_comp h h' x y x' y' := X.interchange_pure g g' h h' x y x' y'
  c_unit i := X.unitIso_pure g g' i

/-- The units along `Q` are componentwise on pure cells. -/
def vpointComparison (p : Q) :
    PurePointComparison (fun a ↦ (B a).vpoint p) (X := X.rowSpan p p le_rfl)
      (X.plane.vpoint p) where
  c {i j} h := (X.colStr i j h).ε p
  c_comp h h' := X.compIso_pure p h h'
  c_unit i := X.pointUnit_pure p i

end PlaneSpan

variable {d : IsColourSum T U W} {X : PlaneSpan B T} {Y : PlaneSpan B U} {Z : PlaneSpan B W}

/-- Pairings of the rows and pairings of the columns with the bifunctors and comparisons of the
rows make a pairing of spans of planes. -/
theorem nonempty_planePairing_of_pairings
    (ρ : ∀ p q g, CollageSpan.Pairing d (X.rowSpan p q g) (Y.rowSpan p q g) (Z.rowSpan p q g))
    (κ : ∀ i j h, CollageSpan.Pairing d (X.colSpan i j h) (Y.colSpan i j h) (Z.colSpan i j h))
    (φ : ∀ (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q),
      (κ i j h).prod.functor p q g ≅ (ρ p q g).prod.functor i j h)
    (hφ : ∀ {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q) (x : BoxTuple B W i j h p q g),
      (CollageProductConj.pairIso (κ i j h).prod (fun p q g ↦ (ρ p q g).prod.functor i j h)
          (φ i j h) g _ _).hom ≫ ((ρ p q g).ν h x).hom = ((κ i j h).ν g x).hom) :
    Nonempty (PlanePairing d X Y Z) := by
  let col : ∀ i j h, CollageSpan.Pairing d (X.colSpan i j h) (Y.colSpan i j h) (Z.colSpan i j h) :=
    fun i j h ↦ pairingConj (κ i j h) (fun p q g ↦ (ρ p q g).prod.functor i j h) (φ i j h)
      (fun p q g ↦ (ρ p q g).isDeligneProduct i j h) (fun {p q} g x ↦ (ρ p q g).ν h x)
      (fun {_ _} g x ↦ hφ h g x)
  let E : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r),
      PairingExchange (ρ p q g) (ρ q r g') (ρ p r (g.trans g')) (X.vprodComparison g g')
        (Y.vprodComparison g g') (Z.vprodComparison g g') := fun g g' ↦
    { iso := fun {i j} h ↦ (col i j h).prod.interchange g g'
      iso_naturality := fun {i j} h ↦ (col i j h).prod.interchange_naturality g g'
      iso_pure := fun {i j} h x y ↦ (col i j h).ν_comp g g' x y }
  refine ⟨{
    prod := {
      row := fun p q g ↦ (ρ p q g).prod
      vinterchange := fun {_ _ _} g g' {i j} h ↦ (col i j h).prod.interchange g g'
      vunitIso := fun p {i j} h ↦ (col i j h).prod.unitIso p
      vinterchange_naturality := fun {_ _ _} g g' {i j} h ↦
        (col i j h).prod.interchange_naturality g g'
      vinterchange_assoc := fun {_ _ _ _} g g' g'' {i j} h ↦
        (col i j h).prod.interchange_assoc g g' g''
      vinterchange_lu := fun {_ _} g {i j} h ↦ (col i j h).prod.interchange_lu g
      vinterchange_ru := fun {_ _} g {i j} h ↦ (col i j h).prod.interchange_ru g
      vinterchange_comp := fun {_ _ _} g g' {i j l} h h' ↦ (E g g').iso_comp h h'
      vinterchange_unit := fun g g' i ↦ (E g g').iso_unit i
      vunitIso_comp := fun p {i j l} h h' ↦ pairingPoint_comp (ρ p p le_rfl)
        (X.vpointComparison p) (Y.vpointComparison p) (Z.vpointComparison p)
        (fun {i j} h ↦ (col i j h).prod.unitIso p) (fun {i j} h ↦ (col i j h).ν_unit p) h h'
      vunitIso_unit := fun p i ↦ pairingPoint_unit (ρ p p le_rfl)
        (X.vpointComparison p) (Y.vpointComparison p) (Z.vpointComparison p)
        (fun {i j} h ↦ (col i j h).prod.unitIso p) (fun {i j} h ↦ (col i j h).ν_unit p) i }
    isDeligneProduct := fun i j h p q g ↦ (ρ p q g).isDeligneProduct i j h
    ν := fun h _ _ g x ↦ (ρ _ _ g).ν h x
    ν_naturality := fun h _ _ g _ _ f ↦ (ρ _ _ g).ν_naturality h f
    ν_comp := fun h h' _ _ g x y ↦ (ρ _ _ g).ν_comp h h' x y
    ν_unit := fun i _ _ g ↦ (ρ _ _ g).ν_unit i
    vν_comp := fun {_ _ _} g g' {i j} h x y ↦ (col i j h).ν_comp g g' x y
    vν_unit := fun p {i j} h ↦ (col i j h).ν_unit p }⟩

/-- Complete spans of planes at the parts and at the whole of a splitting have a pairing. -/
theorem exists_planePairing (d : IsColourSum T U W) {X : PlaneSpan B T} {Y : PlaneSpan B U}
    {Z : PlaneSpan B W} (hX : X.IsComplete) (hY : Y.IsComplete) (hZ : Z.IsComplete) :
    Nonempty (PlanePairing d X Y Z) := by
  let ρ := fun p q g ↦ (CollageSpan.exists_pairing d (hX.row p q g) (hY.row p q g)
    (hZ.row p q g)).some
  let κ := fun i j h ↦ (CollageSpan.exists_pairing d (hX.col i j h) (hY.col i j h)
    (hZ.col i j h)).some
  choose φ hφ using fun (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q) ↦
    IsBase.exists_pairIso (X.isBase i j h p q g) (Y.isBase i j h p q g)
      (TupleCell.split (fun a ↦ (B a).row p q g) d i j h)
      (T := (κ i j h).prod.functor p q g) (T' := (ρ p q g).prod.functor i j h)
      ⟨(κ i j h).prod.cocontinuous_left p q g, (κ i j h).prod.cocontinuous_right p q g⟩
      ⟨(ρ p q g).prod.cocontinuous_left i j h, (ρ p q g).prod.cocontinuous_right i j h⟩
      (fun x ↦ (κ i j h).ν g x ≪≫ ((ρ p q g).ν h x).symm) (fun {x y} f ↦
        trans_symm_naturality ((κ i j h).ν g x) ((κ i j h).ν g y) ((ρ p q g).ν h x)
          ((ρ p q g).ν h y) ((κ i j h).ν_naturality g f) ((ρ p q g).ν_naturality h f))
  refine nonempty_planePairing_of_pairings ρ κ φ fun {i j} h {p q} g x ↦ ?_
  have e : ((φ i j h p q g).hom.app _).app _ = ((κ i j h).ν g x ≪≫ ((ρ p q g).ν h x).symm).hom :=
    hφ i j h p q g x
  exact (Iso.eq_comp_inv _).1 e

end BraidedDualizability.BrTensModel

end
