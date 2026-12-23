/-
Adjoints of 1-morphisms at the vector spaces from loops and universal units and counits.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.VectEnds
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Pairings
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.LabelLevels
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Formal
import Canon.PrTensor.Presentation.Proofs.AdjointOne.CounitSection
import Canon.PrTensor.Presentation.Proofs.AdjointOne.UnitRetraction

/-!
# Adjoints at the vector spaces from their three ingredients

Let `S` have every central algebra and every centred bimodule category. If the loops of the vector
spaces have both adjoints, paired 1-morphisms out of the vector spaces have universal units and
paired 1-morphisms into them universal counits, then every 1-morphism out of or into the vector
spaces has both adjoints.

* `BraidedDualizability.AdjointOne.exists_adjunctions_out`: 1-morphisms out of the vector spaces.
* `BraidedDualizability.AdjointOne.exists_adjunctions_in`: 1-morphisms into the vector spaces.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.AdjointOne

open HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

open Reading LevelOne

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  (h₁ : ∀ {X Y : BrTensCat k} (C : CentralAlg X Y), S.one C)
  (h₂ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D), S.two M)
  (hL : ∀ l : vectObj P C₀ ⟶ vectObj P C₀,
    Bicategory.IsLeftAdjoint l ∧ Bicategory.IsRightAdjoint l)
  (hU : ∀ {j : (oneLabels P).Bicat C₀} {f : vectObj P C₀ ⟶ j} {g : j ⟶ vectObj P C₀}
    (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
      (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence],
    ∃ η : 𝟙 (vectObj P C₀) ⟶ f ≫ g,
      (∀ g', Function.Surjective fun t : g ⟶ g' => η ≫ f ◁ t) ∧
        ∀ t : g ⟶ g, η ≫ f ◁ t = η → t = 𝟙 g)
  (hC : ∀ {i : (oneLabels P).Bicat C₀} {f : i ⟶ vectObj P C₀} {g : vectObj P C₀ ⟶ i}
    (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
      (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence],
    ∃ ε : g ≫ f ⟶ 𝟙 (vectObj P C₀),
      (∀ f', Function.Surjective fun t : f' ⟶ f => g ◁ t ≫ ε) ∧
        ∀ t : f ⟶ f, g ◁ t ≫ ε = ε → t = 𝟙 f)

include h₁ h₂ hL

section Out

include hU

/-- A 1-morphism out of the vector spaces is left adjoint to one it is paired with. -/
theorem nonempty_adjunction_out {j : (oneLabels P).Bicat C₀} {f : vectObj P C₀ ⟶ j}
    {g : j ⟶ vectObj P C₀}
    (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
      (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence] : Nonempty (f ⊣ g) := by
  obtain ⟨η, hη, hη'⟩ := hU h
  obtain ⟨ε, -, -, hε⟩ := exists_counit_section h₁ h₂ h
  have := (hL (f ≫ g)).1
  exact nonempty_adjunction_of_unit η ε hη hη' hε

end Out

section In

include hC

/-- A 1-morphism into the vector spaces is left adjoint to one it is paired with. -/
theorem nonempty_adjunction_in {i : (oneLabels P).Bicat C₀} {f : i ⟶ vectObj P C₀}
    {g : vectObj P C₀ ⟶ i}
    (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
      (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence] : Nonempty (f ⊣ g) := by
  obtain ⟨ε, hε, hε'⟩ := hC h
  obtain ⟨η, hη⟩ := exists_unit_retraction h₁ h₂ h
  have := (hL (g ≫ f)).2
  exact nonempty_adjunction_of_counit η ε hε hε' hη

end In

include hU hC

/-- A 1-morphism out of the vector spaces has both adjoints. -/
theorem exists_adjunctions_out {j : (oneLabels P).Bicat C₀} (f : vectObj P C₀ ⟶ j) :
    (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f) := by
  let F := ((oneLabels P).label C₀ f).1
  let G : S.One j.val (vectObj P C₀).val := ⟨mopAlg F, h₁ _⟩
  let G' : S.One j.val (vectObj P C₀).val := ⟨mopInvAlg F, h₁ _⟩
  exact ⟨⟨G, nonempty_adjunction_out h₁ h₂ hL hU (f := f) (g := G) (mopAlgPairing F)⟩,
    ⟨G', nonempty_adjunction_in h₁ h₂ hL hC (f := G') (g := f) (mopInvAlgPairing F)⟩⟩

/-- A 1-morphism into the vector spaces has both adjoints. -/
theorem exists_adjunctions_in {i : (oneLabels P).Bicat C₀} (f : i ⟶ vectObj P C₀) :
    (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f) := by
  let F := ((oneLabels P).label C₀ f).1
  let G : S.One (vectObj P C₀).val i.val := ⟨mopAlg F, h₁ _⟩
  let G' : S.One (vectObj P C₀).val i.val := ⟨mopInvAlg F, h₁ _⟩
  exact ⟨⟨G, nonempty_adjunction_in h₁ h₂ hL hC (f := f) (g := G) (mopAlgPairing F)⟩,
    ⟨G', nonempty_adjunction_out h₁ h₂ hL hU (f := G') (g := f) (mopInvAlgPairing F)⟩⟩

end BraidedDualizability.AdjointOne

end
