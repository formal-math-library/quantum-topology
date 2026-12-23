import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Comparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LoopProduct
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Meridian

/-!
# Meridians of several components

Meridian circles with framing number zero round components of a link coloured by typical modules,
each run against its component, multiply the value by the product of the scalars of the open Hopf
links.

## Main results

* `Canon.SpaceRibbonGraph.value_withLoops_meridians`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- Meridians of components of a coloured link, each run against its component, multiply the value
by the product of `∑ q^(-a ν)` over the weights `ν` of their colours. -/
theorem SpaceRibbonGraph.value_withLoops_meridians (G : SpaceRibbonGraph r)
    (W C : SpatialFramedLink) (idx : Fin C.numComponents → Fin W.numComponents)
    (a : Fin W.numComponents → ℂ) (b : Fin C.numComponents → ℂ)
    (hd : Disjoint W.toFramedLink.image G.1.image)
    (hP : (G.withLoops W.toFramedLink
      (fun i => highestWeightModule r (a i)) hd).HasProjectiveStrand)
    (hC : Disjoint C.toFramedLink.image
      (G.withLoops W.toFramedLink (fun i => highestWeightModule r (a i)) hd).1.image)
    (hf : ∀ j, C.framingNumber j = 0)
    (hchart : ∀ j, ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (s : ℝ → ℝ),
      (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧
      Function.Injective φ ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
      StrictAnti s ∧ Continuous s ∧
      (∀ x, φ x ∈ W.toLink.image ∪ G.1.image ∪ (⋃ (k) (_ : k ≠ j), range (C.curve k)) ↔
        x 0 = 0 ∧ x 1 = 0) ∧
      (∀ z, φ !₂[0, 0, z] = W.curve (idx j) (s z)) ∧
      ∀ t, C.curve j t = φ !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]) :
    ((G.withLoops W.toFramedLink (fun i => highestWeightModule r (a i)) hd).withLoops C.toFramedLink
        (fun j => highestWeightModule r (b j)) hC).value =
      (∏ j, ∑ i : Fin r, qPow r (-(a (idx j) * hwWeight r (b j) i))) *
        (G.withLoops W.toFramedLink (fun i => highestWeightModule r (a i)) hd).value := by
  refine value_withLoops_eq_prod _ C _ (fun j => ∑ i : Fin r,
    qPow r (-(a (idx j) * hwWeight r (b j) i))) hC fun j m f hj h₁ h₂ => ?_
  obtain ⟨φ, s, hφ, hinj, ho, hs, hsc, haxis, hrun, hcurve⟩ := hchart j
  have hW : W.toFramedLink.image = W.toLink.image := W.image_toFramedLink_eq_iUnion
  refine value_withLoops_meridian_antitone ((G.withLoops W.toFramedLink
    (fun i => highestWeightModule r (a i)) hd).withLoops (C.selectComponents f).toFramedLink
    (fun k : Fin m => highestWeightModule r (b (f k))) h₁)
    (.inl (Fin.natAdd m (Fin.castAdd G.1.numLoops (idx j)))) (a (idx j)) ?_
    (hasProjectiveStrand_withLoops hP _ _ h₁) 
    (C.selectComponents ⟨fun _ : Fin 1 => j, injective_of_subsingleton _⟩) rfl (fun k =>
      ?_) φ hφ hinj
    ho (fun x => ?_) ?_ (fun _ t => hcurve t) (b j) h₂
  · show Fin.append _ (Fin.append _ G.1.loopColour) (Fin.natAdd m _) = _
    erw [Fin.append_right, Fin.append_left]
    rfl
  · exact hf j
  · erw [image_withLoops, image_withLoops]
    rw [hW]
    refine ⟨fun hx => (haxis x).1 ?_, fun hx => .inr (.inl ?_)⟩
    · rcases hx with hx | hx
      · erw [SpatialFramedLink.image_toFramedLink_eq_iUnion] at hx
        obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        exact .inr (mem_iUnion₂.2 ⟨f k, fun h => hj ⟨k, h⟩, hk⟩)
      · exact .inl hx
    · have hx' : x = !₂[0, 0, x 2] := by
        ext i; fin_cases i <;> simp [hx.1, hx.2]
      rw [hx', hrun]
      exact mem_iUnion.2 ⟨idx j, s (x 2), rfl⟩
  · refine ⟨s, hs, hsc, fun z => ⟨mem_univ _, ?_⟩⟩
    refine (hrun z).trans ?_
    show _ = (Fin.append _ (Fin.append _ G.1.loop) (Fin.natAdd m _) (s z)).proj
    erw [Fin.append_right, Fin.append_left]
    rfl

end Canon

end
