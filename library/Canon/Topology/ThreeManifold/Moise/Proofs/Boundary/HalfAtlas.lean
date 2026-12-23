/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Domain
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The smooth structure of a smooth domain

A space embedded as a smooth domain in a smooth three-manifold without boundary is a smooth
manifold with boundary, with charts that are charts of the ambient manifold followed by
translations.  So every topological three-manifold, possibly with boundary, has a smooth
structure.

## Main results

* `Manifold3.exists_halfSpaceAtlas`
* `Manifold3.exists_smoothStructure_halfSpace`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X M : Type*} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  [TopologicalSpace M]

/-- About each point of the domain there is a chart of the ambient manifold in which, after a
translation, the domain is the upper half-space. -/
private theorem exists_translatedChart {D : Set X} {x : X}
    (h : D ∈ 𝓝 x ∨ ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X, x ∈ φ.source ∧
      ∀ q ∈ φ.source, q ∈ D ↔ 0 ≤ φ q 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X, x ∈ φ.source ∧
      ∃ v : E3, ∀ q ∈ φ.source, q ∈ D ↔ 0 ≤ (φ q + v) 0 := by
  rcases h with h | ⟨φ, hφ, hx, hφD⟩
  · set c := chartAt E3 x
    set u : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    set O := c.source ∩ c ⁻¹' {y | (c x) 0 - 1 < y 0} ∩ interior D
    have hO : IsOpen O := (c.continuousOn.isOpen_inter_preimage c.open_source
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))).inter isOpen_interior
    refine ⟨c.restr O, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3))
      (IsManifold.chart_mem_maximalAtlas x) hO, ?_, (1 - (c x) 0) • u, fun q hq => ?_⟩
    all_goals rw [c.restr_source' O hO] at *
    · exact ⟨mem_chart_source E3 x, ⟨mem_chart_source E3 x, by simp⟩,
        mem_interior_iff_mem_nhds.2 h⟩
    · refine iff_of_true (interior_subset hq.2.2) ?_
      have h1 : (c x) 0 - 1 < (c q) 0 := hq.2.1.2
      simp [u]
      linarith
  · exact ⟨φ, hφ, hx, 0, by simpa using hφD⟩

/-- **The smooth structure of a smooth domain.** A space embedded in a smooth three-manifold so
that its image is near each of its points a neighbourhood or a half-space of a chart is a smooth
manifold with boundary in which each extended chart is a chart of the ambient manifold followed by
a translation. -/
theorem exists_halfSpaceAtlas {ι : M → X} (hι : IsEmbedding ι)
    (h : ∀ p, range ι ∈ 𝓝 (ι p) ∨ ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X, ι p ∈ φ.source ∧
      ∀ q ∈ φ.source, q ∈ range ι ↔ 0 ≤ φ q 0) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) M,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ M ∧
        ∀ p : M, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X, ∃ g : E3 → E3, ι p ∈ φ.source ∧
          ContDiff ℝ ∞ g ∧ (∀ y, Injective (fderiv ℝ g y)) ∧
          ∀ q : M, ι q ∈ φ.source → q ∈ (extChartAt (𝓡∂ 3) p).source ∧
            extChartAt (𝓡∂ 3) p q = g (φ (ι q)) := by
  classical
  choose φ hφ hpφ v hv using fun p => exists_translatedChart (h p)
  let toHalf := Canon.OpenCollarExtension.clamp 3
  have htoHalf : ∀ w : E3, 0 ≤ w 0 → (toHalf w).val = w := fun w hw => by
    simp [toHalf, Canon.OpenCollarExtension.clamp, Canon.OpenCollarExtension.depth, hw]
  let c : M → OpenPartialHomeomorph M (EuclideanHalfSpace 3) := fun p =>
    haveI : Nonempty M := ⟨p⟩
    have hinv : ∀ y : EuclideanHalfSpace 3, y.val - v p ∈ (φ p).target →
        ι (invFun ι ((φ p).symm (y.val - v p))) = (φ p).symm (y.val - v p) := fun y hy =>
      invFun_eq ((hv p _ ((φ p).map_target hy)).2 (by
        rw [(φ p).right_inv hy, sub_add_cancel]
        exact y.2))
    have hval : ∀ q, ι q ∈ (φ p).source → (toHalf (φ p (ι q) + v p)).val = φ p (ι q) + v p :=
      fun q hq => htoHalf _ ((hv p _ hq).1 (mem_range_self q))
    { toFun := fun q => toHalf (φ p (ι q) + v p)
      invFun := fun y => invFun ι ((φ p).symm (y.val - v p))
      source := ι ⁻¹' (φ p).source
      target := {y | y.val - v p ∈ (φ p).target}
      map_source' := fun q hq => by
        simp only [mem_ofPred_eq, hval q hq, add_sub_cancel_right]
        exact (φ p).map_source hq
      map_target' := fun y hy => by
        simp only [mem_preimage, hinv y hy]
        exact (φ p).map_target hy
      left_inv' := fun q hq => by
        simp only [hval q hq, add_sub_cancel_right, (φ p).left_inv hq]
        exact leftInverse_invFun hι.injective q
      right_inv' := fun y hy => by
        simp only [hinv y hy, (φ p).right_inv hy, sub_add_cancel]
        exact Subtype.ext (htoHalf _ y.2)
      open_source := (φ p).open_source.preimage hι.continuous
      open_target := (φ p).open_target.preimage (continuous_subtype_val.sub continuous_const)
      continuousOn_toFun := toHalf.continuous.comp_continuousOn
        (((φ p).continuousOn.comp hι.continuous.continuousOn fun q hq => hq).add
          continuousOn_const)
      continuousOn_invFun := hι.isInducing.continuousOn_iff.2
        (((φ p).continuousOn_symm.comp (continuous_subtype_val.sub continuous_const).continuousOn
          fun y hy => hy).congr fun y hy => hinv y hy) }
  have hc : ∀ p q, ι q ∈ (φ p).source → (c p q).val = φ p (ι q) + v p :=
    fun p q hq => htoHalf _ ((hv p _ hq).1 (mem_range_self q))
  let cs : ChartedSpace (EuclideanHalfSpace 3) M :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hpφ
      chart_mem_atlas := fun p => mem_range_self p }
  refine ⟨cs, @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (𝓡∂ 3) ∞ M _ cs ?_, fun p =>
    ⟨φ p, hφ p, fun y => y + v p, hpφ p, contDiff_id.add contDiff_const, fun y => ?_,
      fun q hq => ⟨by rw [extChartAt_source]; exact hq, ?_⟩⟩⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ w ⟨⟨hwa, hwb⟩, hwr⟩
    have hval : ((𝓡∂ 3).symm w).val = w := (𝓡∂ 3).right_inv hwr
    have hwt : w - v a ∈ (φ a).target := hval ▸ hwa
    have hwb' : (φ a).symm (w - v a) ∈ (φ b).source := by
      have h1 : ι ((c a).symm ((𝓡∂ 3).symm w)) ∈ (φ b).source := hwb
      have h2 : φ a (ι ((c a).symm ((𝓡∂ 3).symm w))) + v a = w := by
        rw [← hc a _ ((c a).map_target hwa), (c a).right_inv hwa, hval]
      rwa [← h2, add_sub_cancel_right, (φ a).left_inv ((c a).map_target hwa)]
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (φ b ∘ (φ a).symm) (w - v a) :=
      (contMDiffAt_of_mem_maximalAtlas (hφ b) hwb').comp _
        (contMDiffAt_symm_of_mem_maximalAtlas (hφ a) hwt)
    have h2 : ContDiffAt ℝ ∞ (fun z => φ b ((φ a).symm (z - v a)) + v b) w :=
      ((contMDiffAt_iff_contDiffAt.1 h1).comp w
        (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
    have key : ∀ z ∈ range (𝓡∂ 3), (𝓡∂ 3).symm z ∈ (c a).target →
        (c a).symm ((𝓡∂ 3).symm z) ∈ (c b).source →
        (c b ((c a).symm ((𝓡∂ 3).symm z))).val = φ b ((φ a).symm (z - v a)) + v b := by
      intro z hzr hza hzb
      have h3 : φ a (ι ((c a).symm ((𝓡∂ 3).symm z))) + v a = z := by
        rw [← hc a _ ((c a).map_target hza), (c a).right_inv hza]
        exact (𝓡∂ 3).right_inv hzr
      rw [hc b _ hzb]
      conv_rhs => rw [← h3, add_sub_cancel_right, (φ a).left_inv ((c a).map_target hza)]
    exact h2.contDiffWithinAt.congr (fun z hz => key z hz.2 hz.1.1 hz.1.2) (key w hwr hwa hwb)
  · rw [fderiv_add_const, fderiv_fun_id]
    exact injective_id
  · rw [extChartAt_coe]
    exact hc p q hq

/-- **Smoothability.** Every topological three-manifold, possibly with boundary, has a smooth
structure. -/
theorem exists_smoothStructure_halfSpace {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) M,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ M := by
  obtain ⟨X, _, _, _, _, hX, D, -, hD, ⟨f⟩⟩ := exists_smoothDomain hM
  have := hX
  have hr : range (Subtype.val ∘ f.symm : M → X) = D := by
    rw [range_comp, f.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  obtain ⟨cs, hcs, -⟩ := exists_halfSpaceAtlas (ι := (Subtype.val ∘ f.symm : M → X))
    (IsEmbedding.subtypeVal.comp f.symm.isEmbedding)
    (fun p => by rw [hr]; exact hD _ (f.symm p).2)
  exact ⟨cs, hcs⟩

end Manifold3

end
