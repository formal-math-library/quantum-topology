/-
Homological stability of mapping class groups of surfaces: proof.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.Capping
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.Torus
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.TwistKernel
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Kernel
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Realisation
import Canon.Lemmas.StableMappingClass.Closing.DiscStability
import Canon.Lemmas.StableMappingClass.Closing.Excision.Disc
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom
import Canon.StableMappingClass.Stability.Statements

/-!
# Homological stability of mapping class groups: proof

The mapping class group of a surface with one boundary circle is the stabiliser of the surface
relator in the automorphisms of a free group; gluing on a torus becomes adding a handle and
gluing on a disc becomes passing to the closed surface group up to conjugation.

## Main results

* `StableMappingClass.homologicalStability_proved`.
-/

open scoped Manifold ContDiff
open CategoryTheory Set Function

noncomputable section

namespace StableMappingClass

open Surface Surface.Johnson FundamentalGroup

/-- Markings with the boundary at the relator reach the whole stabiliser of the relator. -/
private theorem range_markedAction_circleClass {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    (c : C(Circle, S)) (hc : range c = (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g)) (ε : ℤˣ) (hci : Injective c)
    (hμ : μ (circleClass c) = surfaceRelator g ^ (ε : ℤ)) :
    (markedAction (o := o) (hc.subset (mem_range_self 1)) μ).range = wordStabilizer g :=
  range_markedAction hS hg _ μ c rfl hci hc (ε := ε) hμ

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S₁ : Type} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁]
  {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₀]
  [IsManifold (𝓡 2) ∞ S₀]
  (o : Manifold.Orientation (𝓡∂ 2) S) (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
  (o₀ : Manifold.Orientation (𝓡 2) S₀) {g : ℕ}

/-- **Homological stability of mapping class groups (Harer).**

Route: the published proofs let mapping class groups act on complexes of arcs and curves; here
they act through their markings on the free group, a Dehn–Nielsen–Baer theorem for one boundary
circle (`range_markedAction`, `injective_boundaryAction`), and the induction runs through the
stabilisers of ends of a chain of loops.  Extension by the identity is
`IsGluingOn.existsUnique_isExtensionHom`, the gluings exist by `exists_isGluingOn_torus` and
`exists_isGluingOn_disc`, and in markings the torus adds a handle
(`exists_markedAction_extension`).  The connectivity of the arc complexes is
`FreeModel.acyclic_interleaved`, the transitivity that comes from the classification of surfaces
is `FreeModel.exists_mem_wordStabilizer_map_eq`, so `Tower.isExactInRange` holds and the spectral
sequence argument, done with long exact sequences, is
`GroupStability.StabilityTower.bijective_trivialMap_incl`.  Several boundary circles are handles
with a fixed loop (`Boundaries.bijective_protectedIncl`).  Closing the last circle uses the
resolution by systems of discs: its excision is `Closing.discSystem_excision`, for which the
Birman exact sequence is `Closing.twistKernel_of_le_range_markedAction`, and its consequence is
`Closing.bijective_trivialMap_discOut`.  The chains of loops give gluing on a torus for
`2 i + 4 ≤ g` when `i ≥ 1`; only the weaker range `3 i + 3 ≤ g` of the statement is recorded. -/
theorem homologicalStability_proved (hS : Surface.IsOfType S g 1 0)
    (hS₁ : Surface.IsOfType S₁ (g + 1) 1 0) (hS₀ : Surface.IsOfType S₀ g 0 0) :
    ((∃ e : S → S₁, IsGluingOn o o₁ e 1 2) ∧
      ∀ e : S → S₁, IsGluingOn o o₁ e 1 2 →
        (∃! φ, IsExtensionHom o o₁ e φ) ∧
        ∀ φ, IsExtensionHom o o₁ e φ → ∀ i : ℕ, 3 * i + 3 ≤ g →
          IsIso (groupHomology.map (A := Rep.trivial ℤ (Surface.Mod o (∅ : Set S)) ℤ)
            (B := Rep.trivial ℤ (Surface.Mod o₁ (∅ : Set S₁)) ℤ) φ (𝟙 _) i)) ∧
    ((∃ e : S → S₀, IsGluingOn o o₀ e 0 1) ∧
      ∀ e : S → S₀, IsGluingOn o o₀ e 0 1 →
        (∃! φ, IsExtensionHom o o₀ e φ) ∧
        ∀ φ, IsExtensionHom o o₀ e φ → ∀ i : ℕ, 3 * i + 3 ≤ g →
          IsIso (groupHomology.map (A := Rep.trivial ℤ (Surface.Mod o (∅ : Set S)) ℤ)
            (B := Rep.trivial ℤ (Surface.Mod o₀ (∅ : Set S₀)) ℤ) φ (𝟙 _) i)) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.connectedSpace
  have := hS₁.compactSpace
  have := hS₁.t2Space
  have := hS₀.compactSpace
  have := hS₀.t2Space
  refine ⟨⟨exists_isGluingOn_torus o o₁ hS hS₁, fun e he =>
    ⟨he.existsUnique_isExtensionHom,
      fun φ hφ i hi => ?_⟩⟩,
    exists_isGluingOn_disc o o₀ hS hS₀, fun e he =>
      ⟨he.existsUnique_isExtensionHom,
        fun φ hφ i hi => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact Assembly.isIso_map_of_bijective φ 0 (Assembly.bijective_trivialMap_zero φ)
    · exact Assembly.isIso_map_torus hS (by omega) hS₁ he
        (range_markedAction_circleClass hS (by omega))
        (range_markedAction_circleClass hS₁ (by omega)) hφ
        (Assembly.bijective_stabExt_back_of_exact Tower.isExactInRange hi)
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact Assembly.isIso_map_of_bijective φ 0 (Assembly.bijective_trivialMap_zero φ)
    · exact Assembly.isIso_map_capping hS (by omega) hS₀ he
        (range_markedAction_circleClass hS (by omega)) hφ
        (Closing.bijective_trivialMap_discOut
          (Closing.discSystem_excision (by omega) fun h hh =>
            Assembly.twistKernel_of_range (by omega) fun S' _ _ _ o' hS' =>
              range_markedAction_circleClass hS' (by omega)) hi)

end StableMappingClass
