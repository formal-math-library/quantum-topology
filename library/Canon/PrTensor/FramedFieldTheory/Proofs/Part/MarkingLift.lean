/-
Markings and maps of marked spaces which are bijective on cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Spine

/-!
# Markings lift along jointly bijective maps

A family of maps of marked spaces which is jointly bijective on cells between any two edges is
jointly bijective on markings: this transports markings along paths and decomposes them over
products. A coherent chain of length zero has exactly one marking.

## Main results

* `BraidedDualizability.FFT.ChainData.bijective_image_family`
* `BraidedDualizability.FFT.ChainData.bijective_image`
* `BraidedDualizability.FFT.ChainData.existsUnique_marking_zero`
-/

universe u w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT.ChainData

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ}

section Family

variable {ι : Type w} {W' : ι → SimplicialObject (SimplicialObject SSet.{u})} {S' : ι → Type u}
  {σ' : ∀ t, (W' t) _⦋0⦌ ⟶ discreteSpace (S' t)} {h' : ∀ t, IsMarked (σ' t)}

/-- A family of maps of marked spaces jointly bijective on cells is so on pointings. -/
theorem bijective_mapPointing_family (F : ∀ t, MarkMap h (h' t))
    (hF : ∀ {a b : MarkedBicat h} (f g : MarkedArr h a b),
      Function.Bijective fun (α : f.point ⟶ g.point) t ↦ (F t).cell α)
    {a b c : MarkedBicat h} (p : MarkedArr h a b) (q : MarkedArr h a c) (f : MarkedArr h b c) :
    Function.Bijective fun (π : Pointing p q f) t ↦ mapPointing (F t) π := by
  refine ⟨fun π π' e ↦ (hF q (compArr p f)).1 (funext fun t ↦ ?_), fun x ↦ ?_⟩
  · exact (cancel_mono ((F t).compCell p f)).1 (congrFun e t)
  · obtain ⟨π, hπ⟩ := (hF q (compArr p f)).2 fun t ↦ x t ≫ inv ((F t).compCell p f)
    exact ⟨π, funext fun t ↦ (IsIso.eq_comp_inv _).1 (congrFun hπ t)⟩

variable (F : ∀ t, MarkMap h (h' t))
  (hF : ∀ {a b : MarkedBicat h} (f g : MarkedArr h a b),
    Function.Bijective fun (α : f.point ⟶ g.point) t ↦ (F t).cell α)

include hF in
/-- **A family of maps jointly bijective on cells is jointly bijective on markings.** -/
theorem bijective_image_family (P : ChainData h n) :
    Function.Bijective fun (y : P.Marking) t ↦ y.image (F t) OrderHom.id := by
  refine ⟨fun y y' e ↦ Marking.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦ ?_), fun x ↦ ?_⟩
  · exact (bijective_mapPointing_family F hF _ _ _).1 (funext fun t ↦
      congrArg (fun z ↦ z.pointing i j hij) (congrFun e t))
  · choose π hπ using fun i j (hij : i ≤ j) ↦ (bijective_mapPointing_family F hF
      (P.point i) (P.point j) (P.arr i j hij)).2 fun t ↦ (x t).pointing i j hij
    have hπ' : ∀ t i j hij, mapPointing (F t) (π i j hij) = (x t).pointing i j hij :=
      fun t i j hij ↦ congrFun (hπ i j hij) t
    refine ⟨{ pointing := π, pointing_unit := fun i ↦ ?_,
              pointing_comp := fun i j l hij hjl ↦ ?_ }, funext fun t ↦ ?_⟩
    · refine (bijective_mapPointing_family F hF _ _ _).1 (funext fun t ↦ ?_)
      have key := mapPointing_moveTo_idPointing (F t) (P.point i) (P.unit i).hom
      exact ((hπ' t i i le_rfl).trans ((x t).pointing_unit i)).trans key.symm
    · refine (bijective_mapPointing_family F hF _ _ _).1 (funext fun t ↦ ?_)
      have key := mapPointing_moveTo_compPointing (F t) (π i j hij) (π j l hjl)
        (P.comp i j l hij hjl).hom
      rw [hπ' t i j hij, hπ' t j l hjl] at key
      exact ((hπ' t i l (le_trans hij hjl)).trans ((x t).pointing_comp i j l hij hjl)).trans
        key.symm
    · exact Marking.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦ hπ' t i j hij)

end Family

/-- A map of marked spaces bijective on cells is bijective on markings. -/
theorem bijective_image {W' : SimplicialObject (SimplicialObject SSet.{u})} {S' : Type u}
    {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} (F : MarkMap h h')
    (hF : ∀ {a b : MarkedBicat h} (f g : MarkedArr h a b),
      Function.Bijective fun (α : f.point ⟶ g.point) ↦ F.cell α)
    (P : ChainData h n) :
    Function.Bijective fun y : P.Marking ↦ y.image F OrderHom.id := by
  have := bijective_image_family (fun _ : PUnit.{1} ↦ F) (fun f g ↦
    ⟨fun α β e ↦ (hF f g).1 (congrFun e PUnit.unit), fun x ↦ ((hF f g).2 (x PUnit.unit)).imp
      fun α e ↦ funext fun _ ↦ e⟩) P
  exact ⟨fun y y' e ↦ this.1 (funext fun _ ↦ e),
    fun x ↦ (this.2 fun _ ↦ x).imp fun y e ↦ congrFun e PUnit.unit⟩

/-- A coherent chain of length zero has exactly one marking. -/
theorem existsUnique_marking_zero {P : ChainData h 0} (hP : P.IsCoherent) :
    ∃! _y : P.Marking, True := by
  have he : ∀ i : Fin 1, i = 0 := fun i ↦ Subsingleton.elim i 0
  let π : ∀ i j (hij : i ≤ j), Pointing (P.point i) (P.point j) (P.arr i j hij) := fun i j hij ↦
    by
      obtain rfl : i = j := (he i).trans (he j).symm
      exact moveTo (idPointing (P.point i)) (P.unit i).hom
  refine ⟨{ pointing := π, pointing_unit := fun i ↦ rfl,
            pointing_comp := fun i j l hij hjl ↦ ?_ }, trivial, fun y _ ↦ ?_⟩
  · obtain rfl := he i
    obtain rfl := he j
    obtain rfl := he l
    exact (hP.compPointing_unit_left (i := 0) (l := 0) (hil := le_rfl)
      (moveTo (idPointing (P.point 0)) (P.unit 0).hom)).symm
  · refine Marking.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦ ?_)
    obtain rfl := he i
    obtain rfl := he j
    exact y.pointing_unit 0

end BraidedDualizability.FFT.ChainData
