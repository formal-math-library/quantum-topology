/-
Marked chains as chains of morphisms of pointed objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedCategory
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Marked chains as functors

A marking of a chain is a functor from its indices to the pointed objects, and maps of chains
carry it along the functors of their maps of marked spaces.

## Main definitions and results

* `BraidedDualizability.FFT.ChainData.Marking.functor`
* `ChainData.Marking.valueArrow`, `PointedChain.valueArrow_mapMarking`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ}

namespace ChainData

/-- A vertex of a chain as a pointed object. -/
abbrev pointedObj (P : ChainData h n) (i : Fin (n + 1)) : PointedObj P.base :=
  ⟨P.obj i, P.point i⟩

namespace Marking

variable {P : ChainData h n} (m : P.Marking)

/-- A marking as a functor to pointed objects. -/
def functor : Fin (n + 1) ⥤ PointedObj P.base where
  obj := P.pointedObj
  map {i j} f := PointedObj.homMk (P := P.pointedObj i) (Q := P.pointedObj j) (P.arr i j f.le)
    (m.pointing i j f.le)
  map_id i := by
    refine PointedObj.homMk_eq_homMk_iff.2 ⟨(P.unit i).symm, ?_⟩
    rw [m.pointing_unit, moveTo_moveTo]
    exact (congrArg (moveTo _) (P.unit i).hom_inv_id).trans (moveTo_id _)
  map_comp {i j l} f g := by
    refine PointedObj.homMk_eq_homMk_iff.2 ⟨(P.comp i j l f.le g.le).symm, ?_⟩
    rw [m.pointing_comp i j l f.le g.le, moveTo_moveTo]
    exact (congrArg (moveTo _) (P.comp i j l f.le g.le).hom_inv_id).trans (moveTo_id _)

variable {W' : SimplicialObject (SimplicialObject SSet.{u})} {S' : Type u}
  {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} {a : MarkedBicat h'}
  (F : MarkMap h h') (ha : F.obj P.base = a)

/-- The morphism of pointed objects between two indices, along a map of marked spaces. -/
def valueArrow {i j : Fin (n + 1)} (hij : i ≤ j) : Arrow (PointedObj a) :=
  (mapPointed F ha).mapArrow.obj (Arrow.mk (m.functor.map (homOfLE hij)))

/-- The values of an image are the values of the marking along the composite. -/
theorem valueArrow_image {W₁ : SimplicialObject (SimplicialObject SSet.{u})} {S₁ : Type u}
    {σ₁ : W₁ _⦋0⦌ ⟶ discreteSpace S₁} {h₁ : IsMarked σ₁} {l : ℕ} (f : MarkMap h h₁)
    (θ : Fin (l + 1) →o Fin (n + 1)) {C : ChainData h₁ l} (e : P.image f θ = C)
    (G : MarkMap h₁ h') (hG : G.obj C.base = a) (hF : markMapComp f G = F)
    {i j : Fin (l + 1)} (hij : i ≤ j) :
    (PointedChain.transportMarking e (m.image f θ)).valueArrow G hG hij =
      m.valueArrow F ha (θ.monotone hij) := by
  subst e hF
  exact (congrArg (fun T : PointedObj P.base ⥤ PointedObj a => T.mapArrow.obj
    (Arrow.mk (m.functor.map (homOfLE (θ.monotone hij))))) (mapPointed_comp f G rfl hG ha)).symm

end Marking

end ChainData

namespace PointedChain

/-- The values of a marking carried along a map of chains. -/
theorem valueArrow_mapMarking {P Q : PointedChain.{u}} {a : MarkedBicat h} (f : P ⟶ Q)
    (G : MarkMap Q.isMarked h) (ha : G.obj Q.data.base = a) (F : MarkMap P.isMarked h)
    (hF : markMapComp f.map G = F) (hb : F.obj P.data.base = a) (m : P.data.Marking)
    {i j : Fin (Q.length + 1)} (hij : i ≤ j) :
    (Hom.mapMarking f m).valueArrow G ha hij = m.valueArrow F hb (f.index.monotone hij) :=
  m.valueArrow_image F hb f.map f.index f.image_eq G ha hF hij

end PointedChain

end BraidedDualizability.FFT

end
