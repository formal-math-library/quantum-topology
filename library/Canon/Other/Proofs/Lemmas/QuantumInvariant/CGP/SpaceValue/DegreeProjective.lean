import Canon.Other.Proofs.Lemmas.Manifold.Graph.MeridiansSphere
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Class

/-!
# A graph with a class that is somewhere not integral has a projective strand

The meridians generate, so some meridian has a value that is the class of no integer, and the
colour of its strand has this degree.

## Main results

* `Canon.SpaceRibbonGraph.hasProjectiveStrand_of_isCompatible`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- Where strands are carried onto strands the colours are the same. -/
lemma SpaceRibbonGraph.hasProjectiveStrand_iff_of_isCarriedBy {G G' : SpaceRibbonGraph r}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : EmbeddedRibbonGraph.IsCarriedBy f G.1 G'.1) :
    G.HasProjectiveStrand ↔ G'.HasProjectiveStrand := by
  obtain ⟨eL, eE, eC, hL, hE, -⟩ := h
  constructor
  · rintro ⟨i | i, hi⟩
    · exact ⟨.inl (eL i), by
        show Projective (G'.1.loopColour (eL i))
        rw [hL i]; exact hi⟩
    · exact ⟨.inr (eE i), by
        show Projective (G'.1.edgeColour (eE i))
        rw [hE i]; exact hi⟩
  · rintro ⟨i | i, hi⟩
    · exact ⟨.inl (eL.symm i), by
        show Projective (G.1.loopColour (eL.symm i))
        rw [← hL, eL.apply_symm_apply]; exact hi⟩
    · exact ⟨.inr (eE.symm i), by
        show Projective (G.1.edgeColour (eE.symm i))
        rw [← hE, eE.apply_symm_apply]; exact hi⟩

/-- A compatible class that is the class of no integer on some loop leaves a projective strand. -/
theorem SpaceRibbonGraph.hasProjectiveStrand_of_isCompatible (R : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible) (z : singularHomology 1 ↥R.inSphere.imageᶜ)
    (hz : θ z ∉ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    R.HasProjectiveStrand := by
  set N : AddSubgroup (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
    ((QuotientAddGroup.mk' _).comp (Int.castAddHom ℂ)).range
  have hN : ∀ g, g ∈ N ↔ g ∈ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := fun g => Iff.rfl
  by_contra hR
  have himg : R.inSphere.image = toSphereThree '' R.1.image :=
    R.1.image_map contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective
  let j : C(↥(toSphereThree '' R.1.image)ᶜ, ↥R.inSphere.imageᶜ) :=
    ⟨fun p => ⟨p, fun hp => p.2 (himg.le hp)⟩, continuous_subtype_val.subtype_mk _⟩
  have h0 : ((QuotientAddGroup.mk' N).comp θ).comp (singularHomologyMap 1 j) = 0 := by
    refine R.1.hom_ext_meridians_sphere R.2 (A := (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ⧸ N)
      (χ := ((QuotientAddGroup.mk' N).comp θ).comp (singularHomologyMap 1 j)) (χ' := 0)
      fun e γ hγ => ?_
    show QuotientAddGroup.mk' N (θ (singularHomologyMap 1 j (loopHomologyClass _))) = 0
    rw [singularHomologyMap_loopHomologyClass, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, hN]
    by_contra hg
    refine hR ⟨e, projective_of_weightDegree hg ?_⟩
    have hcol : R.inSphere.strandColour e = R.1.strandColour e := by
      rcases e with i | i <;> rfl
    rw [← hcol]
    refine hθ e _ ?_
    obtain ⟨φ, h1, h2, h3, h4, ⟨s, hs, hsc, hsa⟩, h6⟩ := hγ
    refine ⟨toSphereThree ∘ φ, fun x => IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := SphereThree)
        (h1 x) (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _),
      toSphereThree_injective.comp h2,
      IsOrientationPreserving.comp preservesOrientationAt_toSphereThree h3
        (fun y => (CircleSurgery.isLocalDiffeomorphAt_toSphereThree y).mdifferentiableAt (by simp))
        (fun y => (h1 y).mdifferentiableAt (by simp)),
      fun x => ?_, ⟨s, hs, hsc, fun w => ⟨?_, ?_⟩⟩, fun w => congrArg toSphereThree (h6 w)⟩
    · show toSphereThree (φ x) ∈ R.inSphere.image ↔ _
      rw [himg, toSphereThree_injective.mem_set_image, h4]
    · rcases e with i | i <;> exact (hsa w).1
    · show toSphereThree (φ _) = _
      rw [(hsa w).2]
      rcases e with i | i <;> rfl
  obtain ⟨w, rfl⟩ : ∃ w, singularHomologyMap 1 j w = z := by
    let j' : C(↥R.inSphere.imageᶜ, ↥(toSphereThree '' R.1.image)ᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (himg.ge hp)⟩, continuous_subtype_val.subtype_mk _⟩
    refine ⟨singularHomologyMap 1 j' z, ?_⟩
    rw [← singularHomologyMap_comp, show j.comp j' = ContinuousMap.id _ from rfl,
      singularHomologyMap_id]
  exact hz ((hN _).1 ((QuotientAddGroup.eq_zero_iff _).1 (DFunLike.congr_fun h0 w)))

end Canon

end
