import Canon.Other.Proofs.Lemmas.Algebra.LagrangianRelation
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Lagrangian
import Canon.Other.Proofs.TQFT.Weighted.WeightedBordism

/-!
# Weights under surgery inside a filling

When a filling of a surface changes by surgery along tubes in its interior, the weights of its
composites with bordisms out of the surface change by an amount free of that bordism plus the
Maslov index, against the meridian and longitude planes, of the values on the tubes of the classes
of the composite minus the cores.

## Main results

* `Canon.WeightedBordism.weight_comp_of_isSurgeryAlong`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.WeightedBordism

variable {S T U : ExtendedSurface} [IsEmpty S.surface.carrier] (x x' : WeightedBordism S T)
  {ι : Type*} [Fintype ι] {τ : ι → Circle × ℂ → x.bordism.carrier}
  {σ : ι → Circle × ℂ → x'.bordism.carrier} {ψ : x.bordism.carrier → x'.bordism.carrier}

/-- Surgery along tubes in a filling changes the weight of a composite by an amount free of the
other factor plus the index of the values on the tubes in the composite. -/
theorem weight_comp_of_isSurgeryAlong (h : x.bordism.IsSurgeryAlong x'.bordism τ σ ψ)
    (y : WeightedBordism T U) :
    (x'.comp y).weight = (x.comp y).weight + (x'.weight - x.weight -
        maslovIndex (tubesForm ι) (LinearMap.ker (LinearMap.fst ℝ (ι → ℝ) (ι → ℝ)))
          (LinearMap.ker (LinearMap.snd ℝ (ι → ℝ) (ι → ℝ)))
          (relationPreimage (x.bordism.exteriorRelation
            h.gluing.link.isEmbeddedTubeFamily h.range_subset) T.lagrangian)) +
      maslovIndex (tubesForm ι) (LinearMap.ker (LinearMap.fst ℝ (ι → ℝ) (ι → ℝ)))
        (LinearMap.ker (LinearMap.snd ℝ (ι → ℝ) (ι → ℝ)))
        (relationPreimage ((x.bordism.comp y.bordism).exteriorRelation
          (Bordism.isFramedLinkTubes_compTubes y.bordism h.gluing.link
            h.range_subset).isEmbeddedTubeFamily
          (x.bordism.range_compTubes_subset h.range_subset y.bordism)) U.lagrangian) := by
  have hf : IsLagrangian T.surface.cupForm (y.bordism.pullLagrangian U.lagrangian) :=
    y.bordism.isLagrangian_pullLagrangian U.isLagrangian
  have key := maslovIndex_relation_assoc (a := LinearMap.ker (LinearMap.fst ℝ (ι → ℝ) (ι → ℝ)))
    (b := LinearMap.ker (LinearMap.snd ℝ (ι → ℝ) (ι → ℝ))) tubesForm_isAlt T.surface.cupForm_isAlt
    tubesForm_nondegenerate T.surface.cupForm_nondegenerate
    (x.bordism.isLagrangian_exteriorRelation h.gluing.link h.range_subset)
    isLagrangian_ker_fst isLagrangian_ker_snd T.isLagrangian hf
  rw [x.bordism.relationImage_exteriorRelation_ker_fst h.gluing.link h.range_subset S.lagrangian,
    h.relationImage_exteriorRelation_ker_snd S.lagrangian,
    ← x.bordism.relationPreimage_exteriorRelation_comp y.bordism h.gluing.link h.range_subset
      U.isLagrangian] at key
  simp only [comp]
  linarith

end Canon.WeightedBordism

end
