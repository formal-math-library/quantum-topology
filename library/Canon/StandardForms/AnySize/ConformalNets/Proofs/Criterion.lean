import Canon.StandardForms.AnySize.ConformalNets.Proofs.AmbidextrousClasses
import Canon.StandardForms.AnySize.ConformalNets.Proofs.PairingCells

/-!
# A criterion for full dualizability

In a symmetric monoidal complete 3-fold Segal space of any universe an object is fully dualizable
when it has a dual in the homotopy category with evaluation and coevaluation in a set of 1-morphisms
of the homotopy 2-category, each of which has adjoints on both sides in the set, with units and
counits that are classes of 1-morphisms with two-sided adjoints of the homotopy 2-categories of
arrows.

## Main results

* `StandardForms.AnySize.isFullyDualizable_of_exactPairing`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLurie FieldTheoryResults

noncomputable section

namespace StandardForms.AnySize

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (hA : IsSymmetricMonoidalComplete A)

include hA in
/-- The cells of the bar construction of each degree are complete. -/
theorem isCompleteSegalSpace_deloopingCells {k : ℕ} (hk₀ : 0 < k) (hk : k < 4) :
    IsCompleteSegalSpace (((deloopingSpace A).cells k) _⦋1⦌) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hk
    (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (B := A) (i := ⟨j, by omega⟩)
      fun m => (hA.2 m).2.2 _) _

/-- The components of a set of 1-morphisms of the homotopy 2-category. -/
def componentsOf
    (S : ∀ {a b : HomotopyBicategory (A.obj (1 : ℕ)) (hA.2 (1 : ℕ)).1}, (a ⟶ b) → Prop) :
    Set (SSet.π₀ ((((deloopingSpace A).cells (1 + 1)) _⦋1⦌) _⦋0⦌)) :=
  {c | ∃ (a b : HomotopyBicategory (A.obj (1 : ℕ)) (hA.2 (1 : ℕ)).1) (f : a ⟶ b), S f ∧
    c = morClass hA (hoCat.homMk (HomotopyBicategory.Hom.arrow f))}

/-- **Full dualizability from a duality with adjoints.** -/
theorem isFullyDualizable_of_exactPairing
    (S : ∀ {a b : HomotopyBicategory (A.obj (1 : ℕ)) (hA.2 (1 : ℕ)).1}, (a ⟶ b) → Prop)
    (hS : ∀ {a b : HomotopyBicategory (A.obj (1 : ℕ)) (hA.2 (1 : ℕ)).1} (f : a ⟶ b), S f →
      (∃ g : b ⟶ a, S g ∧ HasCellAdjunction (n := 0) f g) ∧
        ∃ g : b ⟶ a, S g ∧ HasCellAdjunction (n := 0) g f)
    {x y : (A.obj (1 : ℕ)).Obj}
    (p : letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
        (FusionFieldTheory.segalDiagram_hoDiagram hA).monoidalCategory
      ExactPairing (hoCat.mk x) (hoCat.mk y))
    (hcoev : letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
        (FusionFieldTheory.segalDiagram_hoDiagram hA).monoidalCategory
      morClass hA p.coevaluation' ∈ componentsOf hA S)
    (hev : letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
        (FusionFieldTheory.segalDiagram_hoDiagram hA).monoidalCategory
      morClass hA p.evaluation' ∈ componentsOf hA S) : IsFullyDualizable A y := by
  let hP := FusionFieldTheory.segalDiagram_hoDiagram hA
  let m : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hP.monoidalCategory
  let _ : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ m := hP.symmetricCategory
  have c₂ := isCompleteSegalSpace_deloopingCells hA (k := 1 + 1) (by omega) (by omega)
  have c₃ := isCompleteSegalSpace_deloopingCells hA (k := 1 + 1 + 1) (by omega) (by omega)
  let G : ∀ k, Set (SSet.π₀ ((((deloopingSpace A).cells k) _⦋1⦌) _⦋0⦌)) := fun k =>
    match k with
    | 1 => {SSet.π₀.mk (deloopingArrow A x), SSet.π₀.mk (deloopingArrow A y)}
    | 2 => componentsOf hA S
    | 3 => {c | IsAmbidextrousClass c}
    | _ => Set.univ
  refine isFullyDualizable_of_adjointsAmong A hA G (fun k hk₀ hk c hc => ?_) y (Or.inr rfl)
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · let := p
    obtain ⟨ω, η, ε, hω, h₁, h₂, hη, hε⟩ := exists_cells_of_exactPairing hA p
    obtain ⟨ω', η', ε', hω', h₁', h₂', hη', hε'⟩ := exists_cells_of_exactPairing hA
      (BraidedCategory.exactPairing_swap (hoCat.mk x) (hoCat.mk y))
    have hη' : raise η'.edgeClass ∈ componentsOf hA S :=
      (hη'.trans (morClass_comp_right hA _ (β_ (hoCat.mk y) (hoCat.mk x)).inv)) ▸ hcoev
    have hε' : raise ε'.edgeClass ∈ componentsOf hA S :=
      (hε'.trans (morClass_comp_left hA (β_ (hoCat.mk x) (hoCat.mk y)).hom _)) ▸ hev
    rw [← hη] at hcoev
    rw [← hε] at hev
    rcases hc with rfl | rfl
    · exact ⟨⟨ω, η, ε, hω, h₁, h₂ ▸ Or.inr rfl, hcoev, hev⟩,
        ⟨ω', η', ε', hω', h₂', h₁' ▸ Or.inr rfl, hη', hε'⟩⟩
    · exact ⟨⟨ω', η', ε', hω', h₁', h₂' ▸ Or.inl rfl, hη', hε'⟩,
        ⟨ω, η, ε, hω, h₂, h₁ ▸ Or.inl rfl, hcoev, hev⟩⟩
  · obtain ⟨a, b, f, hf, rfl⟩ := hc
    obtain ⟨⟨g, hg, hfg⟩, g', hg', hgf⟩ := hS f hf
    obtain ⟨ω, η, ε, hω, h₁, h₂, hη, hε⟩ :=
      exists_cells_of_hasCellAdjunction (n := 0) (hA.2 (1 : ℕ)) c₂ c₃ hfg
    obtain ⟨ω', η', ε', hω', h₁', h₂', hη', hε'⟩ :=
      exists_cells_of_hasCellAdjunction (n := 0) (hA.2 (1 : ℕ)) c₂ c₃ hgf
    exact ⟨⟨ω, η, ε, hω, h₁.trans (arrClass_eq_morClass hA _),
        ⟨_, _, g, hg, h₂.trans (arrClass_eq_morClass hA _)⟩, hη, hε⟩,
      ⟨ω', η', ε', hω', h₂'.trans (arrClass_eq_morClass hA _),
        ⟨_, _, g', hg', h₁'.trans (arrClass_eq_morClass hA _)⟩, hη', hε'⟩⟩
  · obtain ⟨d, ⟨ω, η, ε, hω, h₁, h₂⟩, ω', η', ε', hω', h₁', h₂'⟩ := hc
    exact ⟨⟨ω, η, ε, hω, h₁, ⟨c, ⟨ω', η', ε', hω', h₁'.trans h₂.symm, h₂'⟩, ω, η, ε, hω, h₁, rfl⟩,
        trivial, trivial⟩,
      ω', η', ε', hω', h₂', ⟨c, ⟨ω', η', ε', hω', rfl, h₂'⟩, ω, η, ε, hω, h₁, h₂.trans h₁'.symm⟩,
      trivial, trivial⟩

end StandardForms.AnySize
