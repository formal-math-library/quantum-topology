/-
Adjoints of the 1-cells under a space with markings.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.FirstCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.AllAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.LiftAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.WitnessLaws

/-!
# Adjoints of the 1-cells under a space with markings

In a presented space every 1-morphism has adjoints. Hence, when the markings of a marked space
over the pinned 1-cells obey the laws and its map is faithful on 2-morphisms, each of its
1-morphisms has adjoints, and so has every 1-cell of a space under it that its 1-morphisms reach.

* `BraidedDualizability.RigidField.admitsAdjointCells_of_witnessMarking`: the adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {W : SimplicialObject (SimplicialObject SSet.{u + 1})}
  {σ : W _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)} {hW : IsMarked σ}
  {Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
  {hΦ : ∀ x : levelPoint W 0, markOf (pinnedMark _) (mapPoint Φ x) =
    endMark P hP R (markOf σ x)}
  {mark : ∀ a : ℕ, levelPoint W a → markedRow P hP R hA a}
  (H : IsWitnessMarking hA σ Φ mark)

include H

/-- **Adjoints of the 1-cells from markings.** Under a marked space over the pinned 1-cells with
marked rows whose markings obey the laws, faithfully on 2-morphisms, the 1-cells reached by
1-morphisms have adjoints. -/
theorem admitsAdjointCells_of_witnessMarking (hC : Closed P (markedComparison P.complete) R)
    (hR : CarrierClosed P (markedComparison P.complete) R)
    (hgood : ∀ {a b : MarkedBicat hW} {f g : a ⟶ b} (η : f ⟶ g),
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
        (H.pointing (hΦ := hΦ) g)
        (markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ η))
    (hlift : ∀ {a b : MarkedBicat hW}
      (g : (witnessMap hW Φ hΦ).pseudofunctor.obj a ⟶ (witnessMap hW Φ hΦ).pseudofunctor.obj b)
      {τ : markPoint b.mark ⟶ markPoint a.mark ≫ g},
      IsValid P (markedComparison P.complete) R τ →
        ∃ (g' : a ⟶ b) (i : (witnessMap hW Φ hΦ).pseudofunctor.map g' ≅ g),
          AlikePointings P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) g')
            (τ ≫ markPoint a.mark ◁ i.inv))
    (hfull : ∀ {a b : MarkedBicat hW} {f g : a ⟶ b}
      {θ : (witnessMap hW Φ hΦ).pseudofunctor.map f ⟶ (witnessMap hW Φ hΦ).pseudofunctor.map g},
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) f)
        (H.pointing (hΦ := hΦ) g) (markPoint a.mark ◁ θ) →
          ∃ η : f ⟶ g, (witnessMap hW Φ hΦ).pseudofunctor.map₂ η = θ)
    (hfaith : ∀ a b : MarkedBicat hW,
      ((witnessMap hW Φ hΦ).pseudofunctor.mapFunctor a b).Faithful)
    {Y : SimplicialObject (SimplicialObject SSet.{u + 1})} (ψ : W ⟶ Y)
    (hsurj : ∀ c : levelPoint Y 1, ∃ (a b : MarkedBicat hW) (f : a ⟶ b),
      SSet.π₀.mk (mapPoint ψ f.edge) = SSet.π₀.mk c) :
    AdmitsAdjointCells Y := by
  intro c
  obtain ⟨a, b, f, hf⟩ := hsurj c
  have L := H.markingLaws hC hgood hlift hfull
  have hC₀ := fun x y => essSurj_markedHom P.complete x y
  have hm := (hgood (𝟙 f)).source.alikePointings
  obtain ⟨hr, hl⟩ :=
    exists_adjunctions_levelHomotopyBicat P ((witnessMap hW Φ hΦ).pseudofunctor.map f)
  refine (hasAdjointCells_mapPoint_of_adjunctions ψ ?_ ?_).congr hf
  · exact (L.exists_liftsAdjunction_right hC₀ hR hC (f := f) hm hr).imp fun _ h =>
      h.nonempty_adjunction _
  · exact (L.exists_liftsAdjunction_left hC₀ hR hC (f := f) hm hl).imp fun _ h =>
      h.nonempty_adjunction _

end BraidedDualizability.RigidField

end
