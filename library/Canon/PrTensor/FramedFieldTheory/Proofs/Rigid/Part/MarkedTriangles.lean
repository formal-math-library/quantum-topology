/-
Valid and good marked triangles over a closed sub-4-category.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Composites
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedComposites

/-!
# Valid and good marked triangles

In a marked triangle of pinned 1-cells with points at its vertices the side opposite the middle
vertex is pointed validly when the other two are, and a cell between two such triangles is good
on that side when it is good on the other two. Good cells stacked with one middle pointing
compose.

* `BraidedDualizability.RigidField.Closed.exists_isValid_triangle`: valid sides.
* `BraidedDualizability.RigidField.Closed.exists_isGood_triangles`: horizontal composites.
* `BraidedDualizability.RigidField.Closed.exists_isGood_stack`: vertical composites.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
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
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}
  (hC : Closed P (markedComparison P.complete) R)
  {h : IsMarked (pinnedMark ((A.obj (1 : ℕ)).cells 1))}
  {z₀ z₁ z₂ : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌}

include hC

/-- A marked triangle with two validly pointed sides has the third side validly pointed. -/
theorem Closed.exists_isValid_triangle (T : FFT.PointedSimplex h 2) (y : T.chain.Marking)
    (h₀ : T.point 0 = pointEdge z₀) (h₁ : T.point 1 = pointEdge z₁)
    (h₂ : T.point 2 = pointEdge z₂)
    {f : (⟨pointEnd z₀⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd z₁⟩}
    {g : (⟨pointEnd z₁⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd z₂⟩}
    (hf : f.edge = edgeOf _ T.simplex 0 1) (hg : g.edge = edgeOf _ T.simplex 1 2)
    {π : unitArr P hP z₁ ⟶ unitArr P hP z₀ ≫ f} {ρ : unitArr P hP z₂ ⟶ unitArr P hP z₁ ≫ g}
    (eπ : HoPoint.arrow π = HoPoint.arrow (y.pointing 0 1 (by decide)))
    (eρ : HoPoint.arrow ρ = HoPoint.arrow (y.pointing 1 2 (by decide)))
    (hπ : IsValid P (markedComparison P.complete) R π)
    (hρ : IsValid P (markedComparison P.complete) R ρ) :
    ∃ (f₁ : (⟨pointEnd z₀⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd z₂⟩)
      (π₁ : unitArr P hP z₂ ⟶ unitArr P hP z₀ ≫ f₁), f₁.edge = edgeOf _ T.simplex 0 2 ∧
        HoPoint.arrow π₁ = HoPoint.arrow (y.pointing 0 2 (by decide)) ∧
        IsValid P (markedComparison P.complete) R π₁ := by
  obtain ⟨f₁, c, hf₁, hc⟩ := FFT.PointedSimplex.exists_composite_pointing T y
    (p := unitArr P hP z₀) (q := unitArr P hP z₁) (r := unitArr P hP z₂) h₀.symm h₁.symm h₂.symm
    hf hg eπ eρ
  exact ⟨f₁, _, hf₁, hc, hC.isValid_composite hπ hρ c⟩

/-- A cell between two marked triangles which is good on two sides is good on the third. -/
theorem Closed.exists_isGood_triangles
    {G : (((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋2⦌) _⦋1⦌) _⦋0⦌} (T T' : FFT.PointedSimplex h 2)
    (y : T.chain.Marking) (y' : T'.chain.Marking) (hT : T.simplex = edgeSource _ G)
    (hT' : T'.simplex = edgeTarget _ G) (hTT : ∀ i, T'.point i = T.point i)
    (h₀ : T.point 0 = pointEdge z₀) (h₁ : T.point 1 = pointEdge z₁)
    (h₂ : T.point 2 = pointEdge z₂)
    {f f' : (⟨pointEnd z₀⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd z₁⟩}
    {g g' : (⟨pointEnd z₁⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd z₂⟩}
    {φ : f ⟶ f'} {ψ : g ⟶ g'}
    (eφ : HoPoint.arrow φ = HoArrow.ofEdge
      ((((pinned ((A.obj (1 : ℕ)).cells 1)).map (SimplexCategory.δ (2 : Fin 3)).op).app
        (op ⦋1⦌)).app (op ⦋0⦌) G))
    (eψ : HoPoint.arrow ψ = HoArrow.ofEdge
      ((((pinned ((A.obj (1 : ℕ)).cells 1)).map (SimplexCategory.δ (0 : Fin 3)).op).app
        (op ⦋1⦌)).app (op ⦋0⦌) G))
    {π : unitArr P hP z₁ ⟶ unitArr P hP z₀ ≫ f} {π' : unitArr P hP z₁ ⟶ unitArr P hP z₀ ≫ f'}
    {ρ : unitArr P hP z₂ ⟶ unitArr P hP z₁ ≫ g} {ρ' : unitArr P hP z₂ ⟶ unitArr P hP z₁ ≫ g'}
    (eπ : HoPoint.arrow π = HoPoint.arrow (y.pointing 0 1 (by decide)))
    (eπ' : HoPoint.arrow π' = HoPoint.arrow (y'.pointing 0 1 (by decide)))
    (eρ : HoPoint.arrow ρ = HoPoint.arrow (y.pointing 1 2 (by decide)))
    (eρ' : HoPoint.arrow ρ' = HoPoint.arrow (y'.pointing 1 2 (by decide)))
    (hφ : IsGood P (markedComparison P.complete) R π π' (unitArr P hP z₀ ◁ φ))
    (hψ : IsGood P (markedComparison P.complete) R ρ ρ' (unitArr P hP z₁ ◁ ψ)) :
    ∃ (f₁ f₂ : (⟨pointEnd z₀⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd z₂⟩)
      (ν : f₁ ⟶ f₂) (π₁ : unitArr P hP z₂ ⟶ unitArr P hP z₀ ≫ f₁)
      (π₂ : unitArr P hP z₂ ⟶ unitArr P hP z₀ ≫ f₂),
        HoPoint.arrow ν = HoArrow.ofEdge
          ((((pinned ((A.obj (1 : ℕ)).cells 1)).map (SimplexCategory.δ (1 : Fin 3)).op).app
            (op ⦋1⦌)).app (op ⦋0⦌) G) ∧
        HoPoint.arrow π₁ = HoPoint.arrow (y.pointing 0 2 (by decide)) ∧
        HoPoint.arrow π₂ = HoPoint.arrow (y'.pointing 0 2 (by decide)) ∧
        IsGood P (markedComparison P.complete) R π₁ π₂ (unitArr P hP z₀ ◁ ν) := by
  obtain ⟨f₁, f₂, ν, c, c', hν, hsq, hc, hc'⟩ := FFT.PointedSimplex.exists_composite_pointings
    T T' y y' hT hT' hTT (p := unitArr P hP z₀) (q := unitArr P hP z₁) (r := unitArr P hP z₂)
    h₀.symm h₁.symm h₂.symm eφ eψ eπ eπ' eρ eρ'
  exact ⟨f₁, f₂, ν, _, _, hν, hc, hc', hC.isGood_composite hφ hψ c c' hsq⟩

/-- Good cells stacked with one middle pointing compose. -/
theorem Closed.exists_isGood_stack
    {t : (((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋2⦌) _⦋0⦌}
    {f f' g g' : (⟨pointEnd z₀⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd z₁⟩}
    {φ : f ⟶ f'} {ψ : g ⟶ g'}
    (eφ : HoPoint.arrow φ = HoArrow.ofEdge
      ((((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌).map (SimplexCategory.δ (2 : Fin 3)).op).app
        (op ⦋0⦌) t))
    (eψ : HoPoint.arrow ψ = HoArrow.ofEdge
      ((((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌).map (SimplexCategory.δ (0 : Fin 3)).op).app
        (op ⦋0⦌) t))
    {π : unitArr P hP z₁ ⟶ unitArr P hP z₀ ≫ f} {π' : unitArr P hP z₁ ⟶ unitArr P hP z₀ ≫ f'}
    {ρ : unitArr P hP z₁ ⟶ unitArr P hP z₀ ≫ g} {ρ' : unitArr P hP z₁ ⟶ unitArr P hP z₀ ≫ g'}
    (e : HoPoint.arrow π' = HoPoint.arrow ρ)
    (hφ : IsGood P (markedComparison P.complete) R π π' (unitArr P hP z₀ ◁ φ))
    (hψ : IsGood P (markedComparison P.complete) R ρ ρ' (unitArr P hP z₀ ◁ ψ)) :
    ∃ χ : f ⟶ g', HoPoint.arrow χ = HoArrow.ofEdge
        ((((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌).map (SimplexCategory.δ (1 : Fin 3)).op).app
          (op ⦋0⦌) t) ∧
      IsGood P (markedComparison P.complete) R π ρ' (unitArr P hP z₀ ◁ χ) := by
  obtain ⟨χ, rfl, hχ, hν⟩ := exists_comp_of_triangle eφ eψ
  rw [eqToHom_refl, Category.id_comp] at hχ
  subst hχ
  obtain rfl : π' = ρ := HoPoint.arrow_injective e
  have hg := hC.isGood_comp hφ hψ
  rw [← whiskerLeft_comp] at hg
  exact ⟨_, hν, hg⟩

end BraidedDualizability.RigidField

end
