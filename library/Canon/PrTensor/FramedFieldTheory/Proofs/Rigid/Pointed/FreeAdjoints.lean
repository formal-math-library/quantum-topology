/-
Free adjunctions with opposites in a space of all braided tensor categories.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointLabels
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Label
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.Adjoints
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Label
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Assembly

/-!
# Free adjunctions with opposites

In a space presented by all braided tensor categories a 1-morphism out of the vector spaces is
left adjoint to its opposite, and its unit is carried to any universal one by an automorphism of
the right adjoint. The universal unit is free along the second factor, so the adjunction may be
taken with a free unit; dually for the other opposite and the counit.

* `BraidedDualizability.RigidField.freeAdjoints`: the free adjunctions.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability

namespace AdjointPaste

variable {B : Type u'} [Bicategory.{w, w'} B] {a b : B}

/-- An adjunction may be given any universal unit. -/
theorem exists_adjunction_unit_eq {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) {η : 𝟙 a ⟶ f ≫ g}
    (hη : Function.Surjective fun t : g ⟶ g => η ≫ f ◁ t)
    (hη' : ∀ t : g ⟶ g, η ≫ f ◁ t = η → t = 𝟙 g) : ∃ adj' : f ⊣ g, adj'.unit = η := by
  obtain ⟨s, hs⟩ := hη adj.unit
  simp only at hs
  let t : g ⟶ g :=
    (ρ_ g).inv ≫ g ◁ η ≫ (α_ g f g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom
  have ht : adj.unit ≫ f ◁ t = η := by
    calc adj.unit ≫ f ◁ t
        = 𝟙 _ ⊗≫ (adj.unit ▷ 𝟙 a ≫ (f ≫ g) ◁ η) ⊗≫ f ◁ adj.counit ▷ g ⊗≫ 𝟙 _ := by
          simp only [t]; bicategory
      _ = 𝟙 _ ⊗≫ η ⊗≫ leftZigzag adj.unit adj.counit ▷ g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = η := by rw [adj.left_triangle]; bicategory
  have hcancel : ∀ u : g ⟶ g, adj.unit ≫ f ◁ u = adj.unit → u = 𝟙 g := fun u hu => by
    calc u = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ u := by
          rw [adj.right_triangle]; bicategory
      _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ (adj.counit ▷ g ≫ 𝟙 b ◁ u) ⊗≫ 𝟙 _ := by
          simp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ g ◁ (adj.unit ≫ f ◁ u) ⊗≫ adj.counit ▷ g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          rw [hu]; simp only [rightZigzag]; bicategory
      _ = 𝟙 g := by rw [adj.right_triangle]; bicategory
  let i : g ≅ g :=
    { hom := t
      inv := s
      hom_inv_id := hcancel _ (by rw [whiskerLeft_comp, reassoc_of% ht, hs])
      inv_hom_id := hη' _ (by rw [whiskerLeft_comp, reassoc_of% hs, ht]) }
  exact ⟨adj.ofIsoRight i, ht⟩

/-- An adjunction may be given any universal counit. -/
theorem exists_adjunction_counit_eq {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) {ε : g ≫ f ⟶ 𝟙 b}
    (hε : Function.Surjective fun t : f ⟶ f => g ◁ t ≫ ε)
    (hε' : ∀ t : f ⟶ f, g ◁ t ≫ ε = ε → t = 𝟙 f) : ∃ adj' : f ⊣ g, adj'.counit = ε := by
  obtain ⟨s, hs⟩ := hε adj.counit
  simp only at hs
  let t : f ⟶ f :=
    (λ_ f).inv ≫ adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom
  have ht : g ◁ t ≫ adj.counit = ε := by
    calc g ◁ t ≫ adj.counit
        = 𝟙 _ ⊗≫ g ◁ adj.unit ▷ f ⊗≫ ((g ≫ f) ◁ ε ≫ adj.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
          simp only [t]; bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ f ⊗≫ ε ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [rightZigzag]; bicategory
      _ = ε := by rw [adj.right_triangle]; bicategory
  have hcancel : ∀ u : f ⟶ f, g ◁ u ≫ adj.counit = adj.counit → u = 𝟙 f := fun u hu => by
    calc u = u ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          rw [adj.left_triangle]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 a ◁ u ≫ adj.unit ▷ f) ⊗≫ f ◁ adj.counit ⊗≫ 𝟙 _ := by
          simp only [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ adj.unit ▷ f ⊗≫ f ◁ (g ◁ u ≫ adj.counit) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          rw [hu]; simp only [leftZigzag]; bicategory
      _ = 𝟙 f := by rw [adj.left_triangle]; bicategory
  let i : f ≅ f :=
    { hom := s
      inv := t
      hom_inv_id := hcancel _ (by rw [whiskerLeft_comp, Category.assoc, ht, hs])
      inv_hom_id := hε' _ (by rw [whiskerLeft_comp, Category.assoc, hs, ht]) }
  exact ⟨adj.ofIsoLeft i, ht⟩

end AdjointPaste

namespace RigidField

open Reading LevelOne AdjointOne AdjointPaste

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {B : Type u'} [Bicategory.{w, w'} B]
  (C₀ : Comparison P.complete B)

/-- **Free adjunctions.** In a space presented by all braided tensor categories every labelled
1-morphism out of the vector spaces has free adjunctions with its opposites. -/
theorem freeAdjoints : FreeAdjoints P C₀ := by
  have h₁ : ∀ {X Y : BrTensCat k} (C : CentralAlg X Y), (⊤ : SubBrTens k).one C := fun _ => trivial
  have h₂ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D),
      (⊤ : SubBrTens k).two M := fun _ => trivial
  have h₃ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N : CenteredBimod C D} (f : M ⟶ N),
      (⊤ : SubBrTens k).three f := fun _ => trivial
  have hL : ∀ l : vectObj P C₀ ⟶ vectObj P C₀,
      Bicategory.IsLeftAdjoint l ∧ Bicategory.IsRightAdjoint l := fun l =>
    ⟨isLeftAdjoint_loop h₁ h₂ h₃ l, isRightAdjoint_loop h₁ h₂ h₃ l⟩
  refine ⟨fun {j} d => ?_, fun {j} d => ?_⟩
  · obtain ⟨adj⟩ := nonempty_adjunction_out h₁ h₂ hL
      (fun h _ => exists_unit_universal h₂ h₃ h) (f := d) (g := mopLabel P C₀ d)
      (mopAlgPairing ((oneLabels P).label C₀ d).1)
    obtain ⟨η, hfree, hη, hη'⟩ := exists_unit_universal_free h₂ h₃ (f := d)
      (g := mopLabel P C₀ d) (mopAlgPairing ((oneLabels P).label C₀ d).1)
    obtain ⟨adj', rfl⟩ := exists_adjunction_unit_eq adj (hη _) hη'
    exact ⟨adj', hfree⟩
  · obtain ⟨adj⟩ := nonempty_adjunction_in h₁ h₂ hL
      (fun h _ => exists_counit_universal h₂ h₃ h) (f := mopInvLabel P C₀ d) (g := d)
      (mopInvAlgPairing ((oneLabels P).label C₀ d).1)
    obtain ⟨ε, hfree, hε, hε'⟩ := exists_counit_universal_free h₂ h₃ (f := mopInvLabel P C₀ d)
      (g := d) (mopInvAlgPairing ((oneLabels P).label C₀ d).1)
    obtain ⟨adj', rfl⟩ := exists_adjunction_counit_eq adj (hε _) hε'
    exact ⟨adj', hfree⟩

end RigidField

end BraidedDualizability
