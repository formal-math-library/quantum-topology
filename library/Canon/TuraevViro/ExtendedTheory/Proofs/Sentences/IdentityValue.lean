/-
The values on a triangulated identity surface of circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.IdentityValue
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.WhiskeredValues
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.IdentityColours

/-!
# The values on the identity surface of circles

A triangulation of the identity surface of `n` circles, both ends outgoing, with colours on the
first discs and right duals on the second ones, has the space of the morphisms into the value of
the identity surface, naturally in the colours of the first discs.  It is the part that an
insertion system of the identity surface glues below a triangulation.

## Main results

* `ShortProofs.TuraevViroExtended.exists_identityPiece`: the isomorphism.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open scoped CategoryTheory.Prod

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier)
  [e.functor.Additive] [e.functor.Linear k]
  (r : {r : TensorCat.SimpleClass C → k //
    ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) {n : ℕ}

/-- The colours of the identity surface: `Y` on the first discs, the right duals of `i` on the
second ones. -/
abbrev identityColours (Y i : Fin n → DrinfeldCenter C) : Fin n ⊕ Fin n → DrinfeldCenter C :=
  Sum.elim Y fun j => (i j)ᘁ

/-- **The values on a triangulated identity surface.** -/
theorem exists_identityPiece
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (R : SurfaceTriangulation false
      (BordismB.cylinder (Oriented.CobBicat.as (TuraevViro.circles n))).bendIn
      (Sum.map (markedPoint n) (markedPoint n))) :
    ∃ J : ∀ Y i : Fin n → DrinfeldCenter C,
        ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
            (middleMap Z (𝟙 (TuraevViro.circles n))).functor.obj
              ((circleProduct Z n).obj fun j => e.functor.obj ((i j)ᘁ))) ≃ₗ[k]
          LinearMap.range (R.closure.projector k
            (fun j => (identityColours Y i j : Center C)) r),
      ∀ (Y Y' i : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j) H,
        (J Y' i ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ H)).1 =
          R.closure.colourMap k (Y := fun j => (identityColours Y i j : Center C))
            (Y' := fun j => (identityColours Y' i j : Center C))
            (fun j => (Sum.rec g (fun b => 𝟙 ((i b)ᘁ)) j :
              identityColours Y i j ⟶ identityColours Y' i j))
            (J Y i H).1 := by
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := TuraevViro.Surfaces.exists_identityColour R
  obtain ⟨Φ, hΦ⟩ := exists_identityValue Z e r hdim n R.closure c hc₁ hc₂ hc₃ hc₄.ge
  let T : ∀ i : Fin n → DrinfeldCenter C,
      (middleMap Z (𝟙 (TuraevViro.circles n))).functor.obj
          ((circleProduct Z n).obj fun j => e.functor.obj ((i j)ᘁ)) ≅
        (circleProduct Z n).obj fun j => e.functor.obj ((i j)ᘁ) := fun i =>
    FinSemisimpleLinCat.appIso (C := V.imageObj Z (TuraevViro.circles n))
      (D := V.imageObj Z (TuraevViro.circles n)) (Z.mapId (TuraevViro.circles n)) _
  refine ⟨fun Y i => (Linear.homCongr k (Iso.refl _) (T i)).trans
    (Φ (identityColours Y i)), fun Y Y' i g H => ?_⟩
  let G : ∀ j, identityColours Y i j ⟶ identityColours Y' i j := fun j =>
    Sum.rec g (fun b => 𝟙 ((i b)ᘁ)) j
  have hid : (circleProduct Z n).map (fun j => e.functor.map (G (Sum.inr j))) = 𝟙 _ :=
    (congrArg (circleProduct Z n).map (funext fun j => e.functor.map_id _)).trans
      ((circleProduct Z n).map_id _)
  have hJ : ∀ (Y : Fin n → DrinfeldCenter C) H,
      Linear.homCongr k (Iso.refl ((circleProduct Z n).obj fun j => e.functor.obj ((Y j)ᘁ))) (T i) H =
        H ≫ (T i).hom := fun Y H =>
    (Linear.homCongr_apply k _ _ H).trans ((Category.assoc _ _ _).trans (Category.id_comp _))
  refine (congrArg (fun z => (Φ (identityColours Y' i) z).1) ((hJ Y' _).trans ?_)).trans
    ((hΦ _ _ G (H ≫ (T i).hom)).trans (congrArg (fun z =>
      R.closure.colourMap k (fun j => G j) (Φ (identityColours Y i) z).1) (hJ Y H)).symm)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact ((congrArg ((H ≫ (T i).hom) ≫ ·) hid).trans (Category.comp_id _)).symm

end ShortProofs.TuraevViroExtended

end
