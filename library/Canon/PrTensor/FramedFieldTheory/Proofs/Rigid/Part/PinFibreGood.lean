/-
Good 2-morphisms of the points over the pins over a part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PinFibrePart
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.RestrictedGood

/-!
# Goodness over the part

When pointings of the points over the pins move along paths and read good marked cells, over a
part on valid and good cells every 2-morphism is good, and a good 2-morphism between images is
an image when it is one from all points over the pins.

* `BraidedDualizability.RigidField.IsWitnessMarking.isGood_map₂_pinFibreIncl`,
  `IsWitnessMarking.exists_map₂_eq_pinFibreIncl`: goodness and fullness.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismProgram.Noncompact

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {θ : labelledPins (endMark P hP R) ⟶
    ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ markedSpace P hP R hA}
  {hW : IsMarked (pinFibreMark hA θ)} {hW' : IsMarked (pinFibreOverMark hA θ ι)}
  (H : IsWitnessMarking hA (pinFibreMark hA θ) (fibrePinned hA θ) (fibreRow hA θ))
  (hpath : ∀ {a b : MarkedBicat hW} (f₀ f₁ : a ⟶ b) (φ : f₀ ⟶ f₁)
    (R' : (Δ[1] : SSet.{u + 1}) ⟶ ((pinFibre hA θ) _⦋1⦌) _⦋0⦌),
    intervalVertex 0 ≫ R' = SSet.const f₀.edge → intervalVertex 1 ≫ R' = SSet.const f₁.edge →
    HoPoint.arrow φ = (pathArrow R').map (constMap ((pinFibre hA θ) _⦋1⦌)) →
    H.pointing (hΦ := markOf_fibrePinned hA θ) f₁ = H.pointing (hΦ := markOf_fibrePinned hA θ) f₀ ≫
      markPoint a.mark ◁
        (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map₂ φ)
  (hcell : ∀ {a b : MarkedBicat hW} {s t : a ⟶ b} (μ : s ⟶ t)
    (c : (((pinFibre hA θ) _⦋1⦌) _⦋1⦌) _⦋0⦌), HoPoint.arrow μ = HoArrow.ofEdge c →
      (c ∈ cellsPreimage (pinFibreSnd hA θ) (goodMarked P hP R hA) ↔
        IsGood P (markedComparison P.complete) R
          (H.pointing (hΦ := markOf_fibrePinned hA θ) s)
          (H.pointing (hΦ := markOf_fibrePinned hA θ) t)
          (markPoint a.mark ◁ (witnessMap hW (fibrePinned hA θ)
            (markOf_fibrePinned hA θ)).pseudofunctor.map₂ μ)))
  (hinc : ∀ a b, IsComponentInclusion (((pinFibreIncl hA θ ι).app a).app b))
  (hrange : ∀ c : (((pinFibre hA θ) _⦋1⦌) _⦋1⦌) _⦋0⦌,
    edgeSource ((pinFibre hA θ) _⦋1⦌) c ∈
      Set.range ((((pinFibreIncl hA θ ι).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
    edgeTarget ((pinFibre hA θ) _⦋1⦌) c ∈
      Set.range ((((pinFibreIncl hA θ ι).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
    (c ∈ Set.range ((((pinFibreIncl hA θ ι).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) ↔
      c ∈ cellsPreimage (pinFibreSnd hA θ) (goodMarked P hP R hA)))

include hpath hcell hinc hrange

/-- **Over the part every 2-morphism is good.** -/
theorem IsWitnessMarking.isGood_map₂_pinFibreIncl {a b : MarkedBicat hW'} {f g : a ⟶ b}
    (η : f ⟶ g) :
    IsGood P (markedComparison P.complete) R
      ((H.precomp _ markOf_pinFibreIncl).pointing
        (hΦ := markOf_pinFibreIncl_fibrePinned) f)
      ((H.precomp _ markOf_pinFibreIncl).pointing
        (hΦ := markOf_pinFibreIncl_fibrePinned) g)
      (markPoint a.mark ◁ (witnessMap hW' (pinFibreIncl hA θ ι ≫ fibrePinned hA θ)
        markOf_pinFibreIncl_fibrePinned).pseudofunctor.map₂ η) :=
  H.isGood_map₂_part markOf_pinFibreIncl hpath hcell hinc hrange η

/-- **A good 2-morphism between images over the part is an image.** -/
theorem IsWitnessMarking.exists_map₂_eq_pinFibreIncl {a b : MarkedBicat hW'} {f g : a ⟶ b}
    (hfull : ∀ {a b : MarkedBicat hW} (f g : a ⟶ b)
      (β : (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map f ⟶
        (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map g),
      ∃ η : f ⟶ g,
        (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map₂ η = β)
    {α : (witnessMap hW' (pinFibreIncl hA θ ι ≫ fibrePinned hA θ)
        markOf_pinFibreIncl_fibrePinned).pseudofunctor.map f ⟶
      (witnessMap hW' (pinFibreIncl hA θ ι ≫ fibrePinned hA θ)
        markOf_pinFibreIncl_fibrePinned).pseudofunctor.map g}
    (hg : IsGood P (markedComparison P.complete) R
      ((H.precomp _ markOf_pinFibreIncl).pointing
        (hΦ := markOf_pinFibreIncl_fibrePinned) f)
      ((H.precomp _ markOf_pinFibreIncl).pointing
        (hΦ := markOf_pinFibreIncl_fibrePinned) g)
      (markPoint a.mark ◁ α)) :
    ∃ η : f ⟶ g, (witnessMap hW' (pinFibreIncl hA θ ι ≫ fibrePinned hA θ)
      markOf_pinFibreIncl_fibrePinned).pseudofunctor.map₂ η = α :=
  H.exists_map₂_eq_part_of_full markOf_pinFibreIncl hpath hcell hinc hrange hfull hg

end BraidedDualizability.RigidField

end
