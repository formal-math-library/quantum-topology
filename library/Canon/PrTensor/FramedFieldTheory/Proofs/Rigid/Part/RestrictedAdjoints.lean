/-
Adjoints of the 1-cells under a part of a space with markings.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.OneCellAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.RestrictedGood

/-!
# Adjoints under a part of a space with markings

When pointings of a witness marking move along paths and read good cells, a part with exactly
the good cells between its 1-cells, with lifts of valid pointings, has adjoints of the 1-cells
under it, as soon as the map of the whole space is bijective on 2-morphisms.

* `BraidedDualizability.RigidField.admitsAdjointCells_of_witnessPart`: the adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {W W' : SimplicialObject (SimplicialObject SSet.{u + 1})}
  {σ : W _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)}
  {σ' : W' _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)}
  {hW : IsMarked σ} {hW' : IsMarked σ'}
  {Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
  {hΦ : ∀ x : levelPoint W 0, markOf (pinnedMark _) (mapPoint Φ x) =
    endMark P hP R (markOf σ x)}
  {mark : ∀ a : ℕ, levelPoint W a → markedRow P hP R hA a}
  (H : IsWitnessMarking hA σ Φ mark) {i : W' ⟶ W}
  (hi : ∀ x, markOf σ (mapPoint i x) = markOf σ' x)
  {hΦ' : ∀ x : levelPoint W' 0, markOf (pinnedMark _) (mapPoint (i ≫ Φ) x) =
    endMark P hP R (markOf σ' x)}

include H

/-- **Adjoints under a part.** -/
theorem admitsAdjointCells_of_witnessPart (hC : Closed P (markedComparison P.complete) R)
    (hR : CarrierClosed P (markedComparison P.complete) R)
    (hpath : ∀ {a b : MarkedBicat hW} (f₀ f₁ : a ⟶ b) (φ : f₀ ⟶ f₁)
      (R' : (Δ[1] : SSet.{u + 1}) ⟶ (W _⦋1⦌) _⦋0⦌),
      intervalVertex 0 ≫ R' = SSet.const f₀.edge → intervalVertex 1 ≫ R' = SSet.const f₁.edge →
      HoPoint.arrow φ = (pathArrow R').map (constMap (W _⦋1⦌)) →
      H.pointing (hΦ := hΦ) f₁ = H.pointing (hΦ := hΦ) f₀ ≫
        markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ φ)
    {good : Set (((W _⦋1⦌) _⦋1⦌) _⦋0⦌)}
    (hgood : ∀ {a b : MarkedBicat hW} {s t : a ⟶ b} (μ : s ⟶ t) (c : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌),
      HoPoint.arrow μ = HoArrow.ofEdge c →
        (c ∈ good ↔ IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) s)
          (H.pointing (hΦ := hΦ) t)
          (markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ μ)))
    (hinc : ∀ a b, IsComponentInclusion ((i.app a).app b))
    (hrange : ∀ c : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌,
      edgeSource (W _⦋1⦌) c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
      edgeTarget (W _⦋1⦌) c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
      (c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) ↔ c ∈ good))
    (hlift : ∀ {a b : MarkedBicat hW'}
      (g : (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.obj a ⟶
        (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.obj b)
      {τ : markPoint b.mark ⟶ markPoint a.mark ≫ g},
      IsValid P (markedComparison P.complete) R τ →
        ∃ (g' : a ⟶ b) (j : (witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.map g' ≅ g),
          AlikePointings P (markedComparison P.complete) R
            ((H.precomp i hi).pointing (hΦ := hΦ') g') (τ ≫ markPoint a.mark ◁ j.inv))
    (hfull : ∀ {a b : MarkedBicat hW} (f g : a ⟶ b)
      (β : (witnessMap hW Φ hΦ).pseudofunctor.map f ⟶ (witnessMap hW Φ hΦ).pseudofunctor.map g),
      ∃ η : f ⟶ g, (witnessMap hW Φ hΦ).pseudofunctor.map₂ η = β)
    (hfaith : ∀ a b : MarkedBicat hW',
      ((witnessMap hW' (i ≫ Φ) hΦ').pseudofunctor.mapFunctor a b).Faithful)
    {Y : SimplicialObject (SimplicialObject SSet.{u + 1})} (ψ : W' ⟶ Y)
    (hsurj : ∀ c : levelPoint Y 1, ∃ (a b : MarkedBicat hW') (f : a ⟶ b),
      SSet.π₀.mk (mapPoint ψ f.edge) = SSet.π₀.mk c) :
    AdmitsAdjointCells Y :=
  admitsAdjointCells_of_witnessMarking (H.precomp i hi) hC hR
    (H.isGood_map₂_part hi hpath hgood hinc hrange) hlift
    (H.exists_map₂_eq_part hi hpath hgood hinc hrange (hfull _ _ _)) hfaith ψ hsurj

end BraidedDualizability.RigidField

end
