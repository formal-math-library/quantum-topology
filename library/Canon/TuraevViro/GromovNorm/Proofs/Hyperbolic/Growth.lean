/-
Manifolds with hyperbolic interior of finite volume grow at most in proportion to the volume.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Count
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Realisation
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Cores
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Counting
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Irreducible
import Canon.TuraevViro.GromovNorm.Proofs.Hyperbolic.Drilled

/-!
# The rate of a hyperbolic manifold

A structure of finite volume has a thick net, whose sites drill the wide tubes out of the
manifold. The pieces of the drilled manifold are proportional in number to the volume and give
a gluing of tetrahedra, and the rates of the manifold are at most a multiple of that number.

## Main results

* `TuraevViro.exists_hyperbolicBound`: the rates are at most a universal multiple of the volume.
-/

noncomputable section

open Set Topology Hyperbolic Hyperbolic.ThickTriangulation Hyperbolic.SiteCells
open scoped Manifold ContDiff Real

namespace TuraevViro

/-- An oriented manifold bounded by tori has no orientation reversing hyperbolic isometries in the
group of a structure on its interior. -/
theorem Assembly.IsToralManifold.le_orientationPreserving {M : Type} [TopologicalSpace M]
    (h : Assembly.IsToralManifold M)
    (S : CompleteStructure ↥(TopManifold.boundary 3 M)ᶜ) : S.Γ ≤ orientationPreserving := by
  have := h.compactSpace
  have := h.t2Space
  have := h.manifold.1
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace h.manifold
  let := cs
  have : IsManifold (𝓡∂ 3) ∞ M := hcs
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨μ⟩ := h.oriented
  have hopen : IsOpen (TopManifold.boundary 3 M)ᶜ :=
    (TopManifold.isClosed_boundary_of_forall_exists_chart
      fun x => h.manifold.exists_halfSpace_chart x).isOpen_compl
  have : Nonempty ↥(TopManifold.boundary 3 M)ᶜ := ⟨S.proj (UpperHalfSpace.mk 0 1 one_pos)⟩
  exact S.le_orientationPreserving_of_isOrientableManifold
    ((Bridge.isOrientableManifold_of_isOrientableB_halfSpace
      (Assembly.isOrientableB_of_rOrientation μ)).of_isOpenEmbedding
        hopen.isOpenEmbedding_subtypeVal)

/-- **Lane H**: there is a constant such that a compact oriented manifold bounded by tori with
hyperbolic interior of finite volume has rates at most that multiple of the volume.

Route: the drilling of a thick net and `TuraevViro.Drilled.upperGrowthRate_le_card`. -/
theorem exists_hyperbolicBound : ∃ D : ℝ, Assembly.HyperbolicBound D := by
  classical
  obtain ⟨K⟩ := nonempty_scale
  obtain ⟨N, hN⟩ := exists_neighbour_bound.{0} K
  refine ⟨110 * π * Real.log 2 * (2 * ((2 : ℝ) ^ N) ^ 4 / (ballVolume (K.δ / 2)).toReal),
    fun M _ h _ S hvol T => ?_⟩
  have := h.compactSpace
  have := h.t2Space
  have hΓ := h.le_orientationPreserving S
  have hS : S.volume < ⊤ := hvol.lt_top
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace h.manifold
  let := cs
  have hopen : IsOpen (TopManifold.boundary 3 M)ᶜ :=
    (TopManifold.isClosed_boundary_of_forall_exists_chart
      fun x => ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩).isOpen_compl
  have := hopen.locallyCompactSpace
  have : ConnectedSpace ↥(TopManifold.boundary 3 M)ᶜ :=
    S.proj_surj.connectedSpace S.proj_continuous
  -- the drilling of a thick net
  obtain ⟨Nt⟩ := nonempty_thickNet K hΓ
  obtain ⟨C, hC⟩ := (Nt.action hΓ hS).nonempty_equivariant_centres
  obtain ⟨R, hR, hRout, hcells⟩ := Nt.exists_outer_representatives hΓ hS
  have hcount := (Nt.drilling hΓ hS).card_keptOrbit_le R N hcells fun a ha => by
    obtain ⟨ho, q, -, hq⟩ := hRout a ha
    exact hN _ S Nt hΓ hS a ho q hq
  obtain ⟨n, G, m, hn, hG, hm, ⟨φ⟩⟩ := (Nt.drilling hΓ hS).exists_gluing hC
    (fun u v => Nt.pointMap_eq_iff hΓ hS) (Nt.continuous_pointMap hΓ hS)
    (Nt.isOpenMap_pointMap hΓ hS) (Nt.surjective_pointMap hΓ hS)
  obtain ⟨k, ν, hν, hcores⟩ := Nt.exists_core_tubes hΓ hS
  -- the boundary tori
  obtain ⟨l, ⟨β⟩⟩ := h.tori
  obtain ⟨μ⟩ := h.oriented
  let B : Manifold3.BoundaryTori M l :=
    { torus := fun i x => (β.symm (i, x) : M)
      isEmbedding := fun i =>
        IsEmbedding.subtypeVal.comp (β.symm.isEmbedding.comp (isEmbedding_prodMkRight i))
      disjoint := fun i j hij => disjoint_left.2 fun y ⟨a, ha⟩ ⟨b, hb⟩ =>
        hij (congrArg Prod.fst (β.symm.injective (Subtype.ext (ha.trans hb.symm))))
      iUnion_range := by
        rw [← TopManifold.boundary_eq_modelBoundary]
        ext y
        simp only [mem_iUnion, mem_range]
        exact ⟨fun ⟨i, x, hx⟩ => hx ▸ (β.symm (i, x)).2, fun hy =>
          ⟨(β ⟨y, hy⟩).1, (β ⟨y, hy⟩).2,
            congrArg Subtype.val (β.symm_apply_apply ⟨y, hy⟩)⟩⟩ }
  refine (Drilled.upperGrowthRate_le_card B μ (Homeomorph.refl _) hν G hG (· ∈ m)
    (fun t a c hac => ?_) (φ.trans (Homeomorph.setCongr (by rw [hcores]))) T).trans
    (EReal.coe_le_coe_iff.2 ?_)
  · rw [hG (t, a)]
    exact (hm (t, a) c (Ne.symm hac)).symm
  -- the count
  set v := S.volume.toReal
  set b := (ballVolume (K.δ / 2)).toReal
  have hb : 0 < b := ENNReal.toReal_pos (ballVolume_pos (half_pos K.δ_pos)).ne'
    (ballVolume_lt_top _).ne
  have hnR : (n : ℝ) ≤ 2 * ((2 : ℝ) ^ N) ^ 4 / b * v := by
    calc (n : ℝ) ≤ 2 * ((R.card : ℝ) * ((2 : ℝ) ^ N) ^ 4) := by
          exact_mod_cast hn.trans (Nat.mul_le_mul_left 2 hcount)
      _ ≤ 2 * (v / b * ((2 : ℝ) ^ N) ^ 4) := by gcongr
      _ = _ := by ring
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, mul_assoc _ _ v]
  exact mul_le_mul_of_nonneg_left hnR (by positivity)

end TuraevViro

end
