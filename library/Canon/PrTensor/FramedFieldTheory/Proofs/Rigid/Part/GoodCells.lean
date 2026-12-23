/-
Good cells of the marked space read on chosen names of their sides.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.WitnessLaws
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Laws

/-!
# Good cells on chosen names

The sides, the 2-morphism and the pointings in the goodness of a marked 2-cell are determined by
their edges and arrows, so the cell is good exactly when the 2-morphism is good for any such data.
Goodness of a 2-morphism passes along invertible 2-morphisms of its sides which carry the
pointings to each other.

* `BraidedDualizability.RigidField.mem_goodMarked_iff`: good marked cells.
* `BraidedDualizability.RigidField.isGood_iff_of_conj`: moving the sides.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u w w' u'

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}

section Cell

variable (w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)
  {qa qb : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
  (h₀ : repointedObject (underCell P hP R hA (K := squareShape) w) (0 : Fin 2) = qa)
  (h₁ : repointedObject (underCell P hP R hA (K := squareShape) w) (1 : Fin 2) = qb)

include h₀ h₁

/-- **A marked 2-cell is good exactly when its 2-morphism is good for the pointings of its
sides.** -/
theorem mem_goodMarked_iff
    {f f' : (⟨endMark P hP R qa⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨endMark P hP R qb⟩}
    (μ : f ⟶ f') (π : markPoint qb ⟶ markPoint qa ≫ f) (σ : markPoint qb ⟶ markPoint qa ≫ f')
    (hμ : HoPoint.arrow μ =
      HoArrow.ofEdge (repointedPin (underCell P hP R hA (K := squareShape) w)))
    (hπ : HoPoint.arrow π =
      markClassAt P hP R hA (K := squareShape) w (0 : Fin 2) (0 : Fin 2) 1 (Fin.zero_le _))
    (hσ : HoPoint.arrow σ =
      markClassAt P hP R hA (K := squareShape) w (1 : Fin 2) (0 : Fin 2) 1 (Fin.zero_le _)) :
    w ∈ goodMarked P hP R hA ↔
      IsGood P (markedComparison P.complete) R π σ (markPoint qa ◁ μ) := by
  subst h₀ h₁
  refine ⟨?_, fun h => ⟨f, f', μ, π, σ, hμ, hπ, hσ, h⟩⟩
  rintro ⟨g, g', ν, π', σ', hν, hπ', hσ', h⟩
  obtain rfl : g = f := FFT.markedArr_ext (congrArg HoArrow.src (hν.trans hμ.symm))
  obtain rfl : g' = f' := FFT.markedArr_ext (congrArg HoArrow.tgt (hν.trans hμ.symm))
  obtain rfl : ν = μ := HoPoint.arrow_injective (hν.trans hμ.symm)
  obtain rfl : π' = π := HoPoint.arrow_injective (hπ'.trans hπ.symm)
  obtain rfl : σ' = σ := HoPoint.arrow_injective (hσ'.trans hσ.symm)
  exact h

end Cell

variable {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B} {x y : B}
  {p : labelObj P C₀ (vectObj P C₀) ⟶ x} {q : labelObj P C₀ (vectObj P C₀) ⟶ y}
  {f g f' g' : x ⟶ y} {π : q ⟶ p ≫ f} {σ : q ⟶ p ≫ g} {π' : q ⟶ p ≫ f'} {σ' : q ⟶ p ≫ g'}

/-- **Goodness moves along the sides.** -/
theorem isGood_iff_of_conj (I : f' ≅ f) (J : g' ≅ g) (hπ : π = π' ≫ p ◁ I.hom)
    (hσ : σ = σ' ≫ p ◁ J.hom) {μ : f ⟶ g} {μ' : f' ⟶ g'} (h : I.hom ≫ μ = μ' ≫ J.hom) :
    IsGood P C₀ R π σ (p ◁ μ) ↔ IsGood P C₀ R π' σ' (p ◁ μ') := by
  subst hπ hσ
  constructor <;> intro hg
  · have := (hg.iso_comp (whiskerLeftIso p I)).comp_iso (whiskerLeftIso p J).symm
    simpa [← whiskerLeft_comp, reassoc_of% h] using this
  · have := (hg.iso_comp (whiskerLeftIso p I).symm).comp_iso (whiskerLeftIso p J)
    simpa [← whiskerLeft_comp, ← h] using this

end BraidedDualizability.RigidField

end
