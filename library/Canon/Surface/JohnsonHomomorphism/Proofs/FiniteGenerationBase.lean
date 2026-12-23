/-
Finite generation of the Torelli group of a bordered surface from the certificate alone.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.Torus
import Canon.Lemmas.StableMappingClass.BoundingPair.Proofs.BasePair
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryMarking
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Kernel
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Realisation
import Canon.Surface.JohnsonHomomorphism.Proofs.FiniteGeneration

/-!
# Finite generation of the Torelli group, reduced to the certificate

On every surface of type `(g, 1, 0)` with `g ≥ 3` the boundary has a parametrisation and a marking
in which it is the surface relator; there the marked action identifies the mapping class group
with the stabiliser of the relator and some bounding pair map of genus one is a conjugate of the
standard one.  So Johnson's finite generation theorem follows from the certificate that a finite
set of conjugates is invariant.

## Main results

* `StableMappingClass.exists_boundingPairMaps_closure_eq_of_check`
-/

open scoped Manifold ContDiff
open Set Function
open Surface (IsBoundingPair IsPositiveDehnTwist Mod torelliGroup)

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- **Johnson's finite generation theorem from the certificate.**  On a surface of genus `g ≥ 3`
with one boundary circle bounding pair maps lie in the Torelli group and finitely many of them
generate it, once the extensions of the twists to pairs of neighbours in genus three and four
preserve the groups spanned by the conjugates listed in `W`. -/
theorem exists_boundingPairMaps_closure_eq_of_check (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsOfType S g 1 0) (hg : 3 ≤ g) {W : List (List ℕ)} (hW : [] ∈ W)
    (hcheck : ∀ k, k = 3 ∨ k = 4 → ∀ (U : Fin 2 ↪o Fin k), Handles.IsNeighbours U →
      ∀ β ∈ WordTable.twistPairs.map WordTable.TablePair.aut,
        ∀ y ∈ Handles.triples k (WordTable.conjugateSet W),
        Handles.ext U β * y * (Handles.ext U β)⁻¹ ∈ Handles.triples k (WordTable.conjugateSet W) ∧
        (Handles.ext U β)⁻¹ * y * Handles.ext U β ∈
          Handles.triples k (WordTable.conjugateSet W)) :
    (∀ (a b : Set S) (Ta Tb : Mod o (∅ : Set S)), IsBoundingPair a b →
      Disjoint (a ∪ b) ((𝓡∂ 2).boundary S) → IsPositiveDehnTwist o ∅ a Ta →
      IsPositiveDehnTwist o ∅ b Tb → Ta * Tb⁻¹ ∈ torelliGroup o) ∧
    (∃ (n : ℕ) (a b : Fin n → Set S) (Ta Tb : Fin n → Mod o (∅ : Set S)),
      (∀ i, IsBoundingPair (a i) (b i) ∧ Disjoint (a i ∪ b i) ((𝓡∂ 2).boundary S) ∧
        IsPositiveDehnTwist o ∅ (a i) (Ta i) ∧ IsPositiveDehnTwist o ∅ (b i) (Tb i)) ∧
      Subgroup.closure (Set.range fun i => Ta i * (Tb i)⁻¹) = torelliGroup o) ∧
    Group.FG (torelliGroup o) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  have := hS.compactSpace
  obtain ⟨c, hci, hcr⟩ := Assembly.exists_boundaryCircle_of_isOfType o hS
  have hcb : ∀ z, c z ∈ (𝓡∂ 2).boundary S := fun z => hcr ▸ mem_range_self z
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci hcb
  obtain ⟨a, b, Ta, Tb, α, hab, hd, ha, hb, hα, hval⟩ :=
    exists_boundingPair_markedAction_eq (o := o) hS c hci hcb μ hμ
  refine exists_boundingPairMaps_closure_eq_of_certificate hS hg (hcb 1) μ
    (injective_markedAction hS (by omega) (hcb 1) μ)
    (range_markedAction hS (by omega) (hcb 1) μ c rfl hci hcr (ε := 1)
      (by rw [Units.val_one, zpow_one]; exact hμ))
    ⟨a, b, Ta, Tb, 0, by omega, ⟨α, hα⟩, hab, hd, ha, hb, ?_⟩ hW hcheck
  simpa using hval

end StableMappingClass
