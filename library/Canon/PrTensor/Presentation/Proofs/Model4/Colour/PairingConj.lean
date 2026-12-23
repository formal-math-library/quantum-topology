import Canon.PrTensor.Presentation.Proofs.Model.TuplePairing
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductConj

/-!
# Pairings with replaced bifunctors

A pairing of spans keeps its comparisons on pure cells when the bifunctors of its product are
replaced by isomorphic ones, by isomorphisms carrying the old comparisons to the new.

## Main definitions

* `BraidedDualizability.BrTensModel.pairingConj`: the pairing with the given bifunctors.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel CollageProductConj

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}
  {T U W : Fin m → Bool} {d : IsColourSum T U W} {X : CollageSpan B T} {Y : CollageSpan B U}
  {Z : CollageSpan B W} (π : CollageSpan.Pairing d X Y Z)
  (G : ∀ i j h, X.collage.Cell i j h ⥤ Y.collage.Cell i j h ⥤ Z.collage.Cell i j h)
  (e : ∀ i j h, π.prod.functor i j h ≅ G i j h)
  (hG : ∀ i j h, IsDeligneKellyProduct k (G i j h))
  (ν : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B W i j h),
    ((G i j h).obj ((X.pure i j h).obj ((TupleCell.left d i j h).obj x))).obj
        ((Y.pure i j h).obj ((TupleCell.right d i j h).obj x)) ≅ (Z.pure i j h).obj x)
  (hν : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B W i j h),
    (pairIso π.prod G e h _ _).hom ≫ (ν h x).hom = (π.ν h x).hom)

/-- The pairing with the given bifunctors. -/
def pairingConj : CollageSpan.Pairing d X Y Z where
  prod := conj π.prod G e
  isDeligneProduct := hG
  ν := ν
  ν_naturality {i j} h {x y} f := by
    suffices hs : TensModel.bimap (G i j h) ((X.pure i j h).map ((TupleCell.left d i j h).map f))
        ((Y.pure i j h).map ((TupleCell.right d i j h).map f)) ≫ (ν h y).hom =
      (ν h x).hom ≫ (Z.pure i j h).map f from hs
    rw [← cancel_epi (pairIso π.prod G e h _ _).hom, ← pairIso_naturality_assoc, hν h y,
      π.ν_naturality h f, reassoc_of% (hν h x)]
  ν_comp {i j l} h h' x y := by
    obtain ⟨μX, hμX⟩ : ∃ f : X.collage.mul h h'
        ((X.pure i j h).obj ((TupleCell.left d i j h).obj x))
        ((X.pure j l h').obj ((TupleCell.left d j l h').obj y)) ⟶
          (X.pure i l (h.trans h')).obj ((TupleCell.left d i l _).obj (TupleCell.mul h h' x y)),
        f = (X.μ h h' _ _).hom := ⟨_, rfl⟩
    obtain ⟨μY, hμY⟩ : ∃ f : Y.collage.mul h h'
        ((Y.pure i j h).obj ((TupleCell.right d i j h).obj x))
        ((Y.pure j l h').obj ((TupleCell.right d j l h').obj y)) ⟶
          (Y.pure i l (h.trans h')).obj ((TupleCell.right d i l _).obj (TupleCell.mul h h' x y)),
        f = (Y.μ h h' _ _).hom := ⟨_, rfl⟩
    have eC : (π.prod.interchange h h' _ _ _ _).hom ≫ π.prod.map (h.trans h') μX μY ≫
        (π.ν (h.trans h') (TupleCell.mul h h' x y)).hom =
          Z.collage.mulHom h h' (π.ν h x).hom (π.ν h' y).hom ≫ (Z.μ h h' x y).hom := by
      subst hμX hμY
      exact π.ν_comp h h' x y
    suffices hs : (conjInterchange π.prod G e h h' _ _ _ _).hom ≫
        TensModel.bimap (G i l (h.trans h')) μX μY ≫
          (ν (h.trans h') (TupleCell.mul h h' x y)).hom =
        Z.collage.mulHom h h' (ν h x).hom (ν h' y).hom ≫ (Z.μ h h' x y).hom by
      subst hμX hμY
      exact hs
    rw [← cancel_epi (Z.collage.mulHom h h' (pairIso π.prod G e h _ _).hom
      (pairIso π.prod G e h' _ _).hom), conjInterchange_hom_assoc, Collage.mulHom_comp_assoc,
      hν h x, hν h' y, ← pairIso_naturality_assoc, hν (h.trans h'), eC]
  ν_unit i := by
    obtain ⟨εX, hεX⟩ : ∃ f : X.collage.unit i ⟶ (X.pure i i le_rfl).obj
        ((TupleCell.left d i i le_rfl).obj (TupleCell.unit B W i)), f = (X.ε i).hom := ⟨_, rfl⟩
    obtain ⟨εY, hεY⟩ : ∃ f : Y.collage.unit i ⟶ (Y.pure i i le_rfl).obj
        ((TupleCell.right d i i le_rfl).obj (TupleCell.unit B W i)), f = (Y.ε i).hom := ⟨_, rfl⟩
    have eC : (π.prod.unitIso i).hom ≫ π.prod.map le_rfl εX εY ≫
        (π.ν le_rfl (TupleCell.unit B W i)).hom = (Z.ε i).hom := by
      subst hεX hεY
      exact π.ν_unit i
    suffices hs : ((π.prod.unitIso i).hom ≫ (pairIso π.prod G e le_rfl _ _).hom) ≫
        TensModel.bimap (G i i le_rfl) εX εY ≫ (ν le_rfl (TupleCell.unit B W i)).hom =
          (Z.ε i).hom by
      subst hεX hεY
      exact hs
    rw [Category.assoc, ← pairIso_naturality_assoc, hν le_rfl, eC]

end BraidedDualizability.BrTensModel

end
