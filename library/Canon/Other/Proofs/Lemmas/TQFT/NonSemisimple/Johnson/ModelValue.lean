import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.NetworkValue

/-!
# Values of drawn graphs with coloured loops

A graph in space with a framed link, for each colouring of the link and of some circles of the
graph isotopic to a drawing of a diagram with these colours, has with combinations on the link
the extended renormalised value of the diagram, linearly in the colours of the circles. If the
link enters the diagram only in a middle that evaluates to a multiple of one morphism, the value
is that multiple times a number that does not see the combinations.

## Main results

* `Canon.SpaceRibbonGraph.valueWithLoops_eq_of_isDrawing`
* `Canon.SpaceRibbonGraph.valueWithLoops_eq_mul_of_middle`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

open UnrolledWeightModule RenormalizedInvariant ModifiedTraceConstruction Skein SlicedTangle

variable {r : ℕ} [r.AtLeastTwo] {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- A graph and a link that are drawn by a diagram with open colours have the extended renormalised
value of the diagram. -/
theorem valueWithLoops_eq_of_isDrawing (G : SpaceRibbonGraph r)
    (hd : Disjoint L.image G.1.image)
    (D : (Fin L.numComponents → UnrolledWeightModule r) →
      ClosedRibbonGraphDiagram (UnrolledWeightModule r))
    {Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ}
    (hD : ∀ u, (∀ i, u i ∈ (Ω i).support) → ∃ G' : SpaceRibbonGraph r,
      (G.withLoops L u hd).IsIsotopic G' ∧ IsDrawing (RibbonPicture.ofGraph G'.1) (D u))
    {y : ℂ} (hy : IsExtendedRenormalizedValue D Ω y) : G.valueWithLoops L Ω = y := by
  classical
  obtain ⟨value, hvalue, rfl⟩ := hy
  rw [valueWithLoops, dif_pos hd]
  refine Finset.sum_congr rfl fun u hu => congrArg (_ * ·) ?_
  obtain ⟨G', hG, hdraw⟩ := hD u (Fintype.mem_piFinset.1 hu)
  exact HasValue.value_eq ⟨G', D u, hG, hdraw, hvalue u hu⟩

/-- A link that enters the diagram only in a middle which evaluates to `φ` times a morphism `q`
gives `φ` times the trace of the outside and `q`. -/
theorem valueWithLoops_eq_mul_of_middle (G : SpaceRibbonGraph r)
    (hd : Disjoint L.image G.1.image)
    {s : List (TangleEnd (UnrolledWeightModule r))} {e : TangleEnd (UnrolledWeightModule r)}
    (he : e ∈ s) (hP : Projective e.1) (B : WeightDiagram [] s) (A : WeightDiagram s [])
    (Z : (Fin L.numComponents → UnrolledWeightModule r) → WeightDiagram s s)
    {Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ}
    (hD : ∀ u, (∀ i, u i ∈ (Ω i).support) → ∃ G' : SpaceRibbonGraph r,
      (G.withLoops L u hd).IsIsotopic G' ∧
        IsDrawing (RibbonPicture.ofGraph G'.1) ((B.comp (Z u)).comp A))
    {φ : ℂ} {q : endsObject id s ⟶ endsObject id s} (hZ : colourSum Ω Z = φ • q) :
    G.valueWithLoops L Ω =
      φ * typicalTrace r _ (endsObject_mem_ideal he hP)
        (A.eval id couponColour ≫ B.eval id couponColour ≫ q) := by
  refine valueWithLoops_eq_of_isDrawing G hd (fun u => (B.comp (Z u)).comp A) hD ?_
  have hline := isExtendedRenormalizedValue_line he hP (fun u => B.comp (Z u))
    (fun _ : Fin 0 → UnrolledWeightModule r => A) Ω Fin.elim0
  have hB : colourSum Ω (fun u => B.comp (Z u)) = φ • (B.eval id couponColour ≫ q) := by
    rw [← Linear.comp_smul, ← hZ, colourSum, colourSum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [SlicedTangle.eval_comp, Linear.comp_smul]
  rw [colourSum_const, hB, Linear.comp_smul, map_smul, smul_eq_mul] at hline
  rwa [show Fin.append Ω Fin.elim0 = Ω from funext fun i => by
    induction i using Fin.addCases with
    | left i => exact Fin.append_left Ω Fin.elim0 i
    | right i => exact i.elim0] at hline

variable {n N : ℕ} (G : (Fin n → UnrolledWeightModule r) → SpaceRibbonGraph r)

end Canon.SpaceRibbonGraph

end
