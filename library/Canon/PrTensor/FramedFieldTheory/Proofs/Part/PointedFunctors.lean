/-
Faithful functors of pointed objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedCategory
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Functors of pointed objects bijective on cells

A map of marked spaces bijective on cells gives a faithful functor of pointed objects. So two
functors with a common right inverse, one of them faithful, agree on the morphisms between its
values.

## Main results

* `BraidedDualizability.FFT.faithful_mapPointed`
* `BraidedDualizability.FFT.mapArrow_eq_of_rightInverse`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

/-- Two functors with a common right inverse, one of them faithful, agree on morphisms between
values of the right inverse. -/
theorem mapArrow_eq_of_rightInverse {C D : Type*} [Category C] [Category D] (T : C ⥤ D)
    {S S' : D ⥤ C} (h : T ⋙ S = 𝟭 C) (h' : T ⋙ S' = 𝟭 C) [S.Faithful] {x y : C}
    (φ : T.obj x ⟶ T.obj y) :
    S.mapArrow.obj (Arrow.mk φ) = S'.mapArrow.obj (Arrow.mk φ) := by
  have hx : ∀ z, S.obj (T.obj z) = z := Functor.congr_obj h
  let ψ : x ⟶ y := eqToHom (hx x).symm ≫ S.map φ ≫ eqToHom (hx y)
  have e : φ = T.map ψ := S.map_injective (by
    refine Eq.trans ?_ (Functor.congr_hom h ψ).symm
    simp [ψ])
  rw [e]
  exact (congrArg (fun U : C ⥤ C => U.mapArrow.obj (Arrow.mk ψ)) h).trans
    (congrArg (fun U : C ⥤ C => U.mapArrow.obj (Arrow.mk ψ)) h').symm

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {h' : IsMarked σ'} {a : MarkedBicat h} {a' : MarkedBicat h'}

/-- A map of marked spaces bijective on cells gives a faithful functor of pointed objects. -/
theorem faithful_mapPointed (F : MarkMap h h') (ha : F.obj a = a')
    (hF : ∀ {b c : MarkedBicat h} (f g : MarkedArr h b c),
      Function.Bijective fun α : f.point ⟶ g.point => F.cell α) :
    (mapPointed F ha).Faithful where
  map_injective {P Q} φ φ' e := by
    subst ha
    obtain ⟨f, π, rfl⟩ := PointedObj.homMk_surjective φ
    obtain ⟨g, π', rfl⟩ := PointedObj.homMk_surjective φ'
    obtain ⟨θ, hθ⟩ := PointedObj.homMk_eq_homMk_iff.1 e
    obtain ⟨α, hα : F.cell α = θ.hom⟩ := (hF f g).2 θ.hom
    obtain ⟨β, hβ : F.cell β = θ.inv⟩ := (hF g f).2 θ.inv
    refine PointedObj.homMk_eq_homMk_iff.2 ⟨⟨α, β, ?_, ?_⟩, ?_⟩
    · exact (hF f f).1 (by
        show F.cell (α ≫ β) = F.cell (𝟙 _)
        rw [F.cell_comp, hα, hβ, F.cell_id]
        exact θ.hom_inv_id)
    · exact (hF g g).1 (by
        show F.cell (β ≫ α) = F.cell (𝟙 _)
        rw [F.cell_comp, hα, hβ, F.cell_id]
        exact θ.inv_hom_id)
    · have key : Function.Injective fun π : Pointing P.point Q.point g => mapPointing F π := by
        intro π₁ π₂ e'
        exact (hF _ _).1 ((cancel_mono (F.compCell P.point g)).1 e')
      refine key ?_
      show mapPointing F (moveTo π α) = mapPointing F π'
      rw [mapPointing_moveTo, hα]
      exact hθ

end BraidedDualizability.FFT

end
