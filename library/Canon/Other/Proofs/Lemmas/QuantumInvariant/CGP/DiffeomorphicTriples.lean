import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Unique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Drawn
import Canon.Other.Proofs.QuantumInvariant.CGP.Invariant

/-!
# Diffeomorphic triples

A presentation of a triple followed by an orientation-preserving diffeomorphism presents the
diffeomorphic triple with the same degrees, so the value of the invariant passes to it.

## Main results

* `Canon.SurgeryRibbonDiagram.Presents.of_isDiffeomorphic`
* `Canon.ColouredTriple.IsCGPInvariant.of_isDiffeomorphic`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo] {X X' : ColouredTriple r}

/-- A presentation of a triple presents every diffeomorphic triple, with the same degrees. -/
theorem SurgeryRibbonDiagram.Presents.of_isDiffeomorphic {D : SurgeryRibbonDiagram r}
    {g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {L : SpatialFramedLink}
    (hP : D.Presents X g L) (h : X.IsDiffeomorphic X') : D.Presents X' g L := by
  obtain ⟨num, T, τ, ψ, σ, hD, hτ, hg, hc, hdeg⟩ := hP
  obtain ⟨φ, ho, hφc, f, hf, hω⟩ := h
  refine ⟨num, T, τ, φ ∘ ψ, _, hD, hτ, hg.comp_diffeomorph φ ho, ?_, fun i γ γ' hγ hγ' => ?_⟩
  · refine hc.trans_of_contMDiffOn (g := φ) (fun x hx => ?_) isOpen_univ (subset_univ _)
      φ.contMDiff.contMDiffOn
      (fun y _ => (φ.mfderivToContinuousLinearEquiv (by simp) y).injective) hφc
    have hout : toSphereThree x ∉ L.toLink.sphereImage := fun hL =>
      disjoint_left.1 hD.disjoint (toSphereThree_injective.mem_set_image.1 hL) hx
    exact (((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp
      (hg := hg.exterior_localDiffeomorph _ hout)).mdifferentiableAt (by simp))
  · have hmem : ∀ w, φ.symm (γ' w) ∈ X.graph.imageᶜ := fun w hX => (γ' w).2 <| by
      rw [← φ.apply_symm_apply (γ' w).1]
      exact hφc.image_eq.subset (mem_image_of_mem _ hX)
    let γ₀ : C(Circle, ↥X.graph.imageᶜ) :=
      ⟨fun w => ⟨φ.symm (γ' w), hmem w⟩,
        (φ.symm.continuous.comp (continuous_subtype_val.comp γ'.continuous)).subtype_mk _⟩
    have hfγ : f.comp γ₀ = γ' := ContinuousMap.ext fun w =>
      Subtype.ext ((hf _).trans (φ.apply_symm_apply _))
    rw [hdeg i γ γ₀ hγ fun w => by
      show φ.symm (γ' w) = _
      rw [hγ' w]
      exact φ.symm_apply_apply _]
    rw [← hω, singularHomologyMap_loopHomologyClass, hfγ]

namespace ColouredTriple

/-- A diffeomorphism keeps a projective strand. -/
theorem HasProjectiveEdge.of_isDiffeomorphic (hp : X.HasProjectiveEdge)
    (h : X.IsDiffeomorphic X') : X'.HasProjectiveEdge := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨φ, -, ⟨eL, eE, -, hL, hE, -, -⟩, -⟩ := h
  rcases e with i | i
  · exact ⟨.inl (eL i), (congrArg _ (hL i)).mpr he⟩
  · exact ⟨.inr (eE i), (congrArg _ (hE i)).mpr he⟩

/-- Diffeomorphic triples have the same values. -/
theorem IsCGPInvariant.of_isDiffeomorphic (h : X.IsDiffeomorphic X') (hX' : X'.IsCompatible)
    {x : ℂ} (hx : X.IsCGPInvariant x) : X'.IsCGPInvariant x := by
  obtain ⟨-, hr, D, g, L, Ω, y, hP, ⟨-, hcomp⟩, hval⟩ := hx
  exact ⟨hX', hr, D, g, L, Ω, y, hP.of_isDiffeomorphic h, ⟨⟨L, hP.of_isDiffeomorphic h⟩,
    hcomp.imp_right fun hc => ⟨hc.1, hc.2.of_isDiffeomorphic h⟩⟩, hval⟩

end ColouredTriple

end Canon

end
