import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Kuperberg
import Canon.Other.Proofs.QuantumInvariant.Kuperberg.Invariant

/-!
# Exchanging the two families of circles of a Heegaard diagram

Exchanging alpha and beta and reversing the orientation of the surface gives a diagram of the same
manifold, and exchanges the crossing lists of its circles.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

noncomputable section

/-- The reflection of the plane in its diagonal. -/
def diagonalFlip : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv

theorem diagonalFlip_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    diagonalFlip v i = v (Equiv.swap 0 1 i) := by
  simp [diagonalFlip, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.symm_swap]

theorem preservesOrientation_neg_real :
    PreservesOrientation (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) realOrientation (-realOrientation) := by
  refine (preservesOrientation_or_neg ?_ realOrientation realOrientation).resolve_left fun h => ?_
  · exact neg_involutive.bijective
  · rw [preservesOrientation_self_iff_det_pos] at h
    rw [← neg_one_smul ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ), LinearMap.det_smul] at h
    norm_num at h

theorem preservesOrientation_diagonalFlip :
    PreservesOrientation diagonalFlip.toLinearEquiv.toLinearMap (euclideanOrientation 2)
      (-(euclideanOrientation 2)) := by
  rw [euclideanOrientation, Module.Basis.orientation, neg_rayOfNeZero,
    preservesOrientation_rayOfNeZero_iff _ _ rfl
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm))]
  rw [Module.Basis.det_self, one_mul, AlternatingMap.neg_apply, neg_pos]
  set B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) with hB
  have : frameMap diagonalFlip.toLinearEquiv.toLinearMap rfl B =
      fun i => B (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
        (Equiv.swap (0 : Fin 2) 1 (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)) i))) := by
    funext i
    obtain ⟨j, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).surjective i
    ext l
    simp only [frameMap, hB, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      diagonalFlip_apply, Module.Basis.reindex_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    fin_cases j <;> fin_cases l <;> simp
  rw [this]
  have hperm : (fun i => B (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
      (Equiv.swap (0 : Fin 2) 1 (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)) i)))) =
      B ∘ ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm).permCongr
          (Equiv.swap (0 : Fin 2) 1)) := by
    funext i
    simp [Equiv.permCongr_apply]
  rw [hperm, AlternatingMap.map_perm]
  simp [Equiv.Perm.sign_permCongr, Module.Basis.det_self]

section CurveSystem

variable {S : Type*} {m k : ℕ}

/-- The curve system with alpha and beta exchanged. -/
def CurveSystem.swap (H : CurveSystem S m k) : CurveSystem S m k := ⟨H.beta, H.alpha, H.base⟩

theorem CurveSystem.crossings_swap (H : CurveSystem S m k) : H.swap.crossings = H.crossings :=
  inter_comm _ _

theorem CurveSystem.complement_swap (H : CurveSystem S m k) : H.swap.complement = H.complement :=
  congrArg compl (union_comm _ _)

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

theorem isPositiveChart_flip {o : ManifoldOrientation (𝓡 2) S}
    {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (hc : IsPositiveChart o c) :
    IsPositiveChart (-o) (c.transHomeomorph diagonalFlip.toHomeomorph) := by
  have hatlas : c.transHomeomorph diagonalFlip.toHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 2) ∞ S := by
    rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
    have hflip : diagonalFlip.toHomeomorph.toOpenPartialHomeomorph ∈
        contDiffGroupoid ∞ (𝓡 2) := by
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      refine ⟨?_, ?_⟩
      · simpa [contDiffPregroupoid] using diagonalFlip.contDiff.contDiffOn
      · simpa [contDiffPregroupoid] using diagonalFlip.symm.contDiff.contDiffOn
    refine mem_maximalAtlas_iff.2 fun e he => ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
      exact (contDiffGroupoid ∞ (𝓡 2)).trans ((contDiffGroupoid ∞ (𝓡 2)).symm hflip)
        (mem_maximalAtlas_iff.1 hc.1 e he).1
    · rw [← OpenPartialHomeomorph.trans_assoc]
      exact (contDiffGroupoid ∞ (𝓡 2)).trans (mem_maximalAtlas_iff.1 hc.1 e he).2 hflip
  refine ⟨hatlas, fun z hz => ?_⟩
  replace hz : z ∈ c.source := by simpa using hz
  have hd : differential (𝓡 2) (𝓡 2) (c.transHomeomorph diagonalFlip.toHomeomorph) z =
      (diagonalFlip : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (differential (𝓡 2) (𝓡 2) c z) := by
    have h := mfderiv_comp z (f := c) (g := diagonalFlip)
      diagonalFlip.differentiableAt.mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas hc.1 hz).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, diagonalFlip.fderiv] at h
    exact h
  rw [hd, ManifoldOrientation.neg_orient]
  have h := (hc.2 z hz).comp preservesOrientation_diagonalFlip
  rw [← preservesOrientation_neg_iff] at h
  rwa [show -(-(euclideanOrientation 2)) = (euclideanOrientation 2) from neg_neg
      (euclideanOrientation 2)] at h

namespace CurveSystem.CrossingChart

variable {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S} {p : S}

/-- A crossing chart followed by the reflection in the diagonal is a crossing chart of the
exchanged system for the opposite orientation. -/
def flip (c : H.CrossingChart o p) : H.swap.CrossingChart (-o) p :=
  ⟨c.chart.transHomeomorph diagonalFlip.toHomeomorph, isPositiveChart_flip c.isPositive,
    by simpa using c.mem_source, by simp [c.apply_eq_zero], by simp [c.target_eq],
    fun z hz => by
      simpa [diagonalFlip_apply, CurveSystem.alphaUnion, CurveSystem.swap,
        CurveSystem.betaUnion] using c.beta_iff z (by simpa using hz),
    fun z hz => by
      simpa [diagonalFlip_apply, CurveSystem.alphaUnion, CurveSystem.swap,
        CurveSystem.betaUnion] using c.alpha_iff z (by simpa using hz)⟩

theorem flip_chart_apply (c : H.CrossingChart o p) (z : S) (i : Fin 2) :
    c.flip.chart z i = c.chart z (Equiv.swap 0 1 i) := by
  simp [flip, CurveSystem.CrossingChart.chart, diagonalFlip_apply]

end CurveSystem.CrossingChart

end CurveSystem

theorem isHeegaardSplitting_swap {M : Type*} [TopologicalSpace M] {g : ℕ} {U V : Set M}
    (h : IsHeegaardSplitting g U V) : IsHeegaardSplitting g V U where
  isClosed_left := h.isClosed_right
  isClosed_right := h.isClosed_left
  union_eq_univ := by rw [union_comm]; exact h.union_eq_univ
  isHandlebody_left := h.isHandlebody_right
  isHandlebody_right := h.isHandlebody_left
  inter_eq_boundary_left := by rw [inter_comm]; exact h.inter_eq_boundary_right
  inter_eq_boundary_right := by rw [inter_comm]; exact h.inter_eq_boundary_left

namespace PointedHeegaardDiagram

/-- The diagram with the two families exchanged, on the surface with the opposite orientation. -/
def swap (Hd : PointedHeegaardDiagram) : PointedHeegaardDiagram where
  surface := Hd.surface
  orientation := -Hd.orientation
  genus := Hd.genus
  numBasepoints := Hd.numBasepoints
  isSurfaceOfGenus := Hd.isSurfaceOfGenus
  numBasepoints_pos := Hd.numBasepoints_pos
  curves := Hd.curves.swap
  alpha_circle := Hd.beta_circle
  beta_circle := Hd.alpha_circle
  alpha_disjoint := Hd.beta_disjoint
  beta_disjoint := Hd.alpha_disjoint
  isTransverse p hp := (Hd.isTransverse p (Hd.curves.crossings_swap ▸ hp)).map
    CurveSystem.CrossingChart.flip
  base_mem_complement i := Hd.curves.complement_swap.symm ▸ Hd.base_mem_complement i
  existsUnique_base_alpha := Hd.existsUnique_base_beta
  existsUnique_base_beta := Hd.existsUnique_base_alpha

theorem isOrientedDiagramFor_swap {Hd : PointedHeegaardDiagram} {M : ClosedOrientedManifold 3}
    (h : Hd.IsOrientedDiagramFor M) : Hd.swap.IsOrientedDiagramFor M := by
  obtain ⟨ι, U, V, hι, hs, hr, hU, hV, hν⟩ := h
  refine ⟨ι, V, U, hι, isHeegaardSplitting_swap hs, hr.trans (inter_comm _ _),
      (inter_comm U V) ▸ hV,
    (inter_comm U V) ▸ hU, fun y => ?_⟩
  obtain ⟨ν, hpos, hneg, hor⟩ := hν y
  refine ⟨-ν, ?_, ?_, ?_⟩
  · have h0 : Tendsto (Neg.neg : ℝ → ℝ) (𝓝[>] 0) (𝓝[<] 0) := by
      simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
    filter_upwards [h0.eventually hneg] with t ht
    simpa [smul_neg, neg_smul] using ht
  · have h0 : Tendsto (Neg.neg : ℝ → ℝ) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
    filter_upwards [h0.eventually hpos] with t ht
    simpa [smul_neg, neg_smul] using ht
  · have hflip := (preservesOrientation_neg_real.prodMap
      (preservesOrientation_id (-(Hd.orientation.orient y))))
    rw [show prodOrientation (-realOrientation) (-(Hd.orientation.orient y)) =
        prodOrientation realOrientation (Hd.orientation.orient y) by
      rw [prodOrientation_neg_left, prodOrientation_neg_right]
      exact @neg_neg (Orientation ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) _) Module.Ray.instInvolutiveNeg
          _] at hflip
    have hcomp : (normalFirstMap (𝓡 3) (𝓡 2) ι y (-ν)).toLinearMap =
        (normalFirstMap (𝓡 3) (𝓡 2) ι y ν).toLinearMap ∘ₗ
          (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      simp [normalFirstMap]
    have := hflip.comp hor
    rw [← hcomp] at this
    exact this

end PointedHeegaardDiagram

end

end Canon.Floer.Heegaard

namespace Canon

open Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

namespace IsKuperbergReadOff

variable {Hd : PointedHeegaardDiagram} {n : ℕ}
  {upper lower : Fin (Hd.genus + Hd.numBasepoints - 1) → List (Fin n)} {s : Fin n → Bool}
  {point : Fin n ≃ Hd.curves.crossings}
  {a b : Fin (Hd.genus + Hd.numBasepoints - 1) → Circle → Hd.surface} {θ φ : Fin n → ℝ}

theorem nodup_upper (h : IsKuperbergReadOff Hd upper lower s point a b θ φ) (i) :
    (upper i).Nodup :=
  (h.2.2.2.2.2.1 i).imp fun hlt => fun hpq => hlt.ne (congrArg θ hpq)

theorem nodup_lower (h : IsKuperbergReadOff Hd upper lower s point a b θ φ) (j) :
    (lower j).Nodup :=
  (h.2.2.2.2.2.2.1 j).imp fun hlt => fun hpq => hlt.ne (congrArg φ hpq)

theorem existsUnique_upper (h : IsKuperbergReadOff Hd upper lower s point a b θ φ) (p) :
    ∃! i, p ∈ upper i := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (point p).2.2
  refine ⟨i, (h.2.2.2.1 i p).2 hi, fun j hj => by_contra fun hne => ?_⟩
  exact Set.disjoint_left.1 (Hd.beta_disjoint hne) ((h.2.2.2.1 j p).1 hj) hi

theorem existsUnique_lower (h : IsKuperbergReadOff Hd upper lower s point a b θ φ) (p) :
    ∃! j, p ∈ lower j := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (point p).2.1
  refine ⟨i, (h.2.2.2.2.1 i p).2 hi, fun j hj => by_contra fun hne => ?_⟩
  exact Set.disjoint_left.1 (Hd.alpha_disjoint hne) ((h.2.2.2.2.1 j p).1 hj) hi

end IsKuperbergReadOff

/-- The lists and signs of a diagram, with the two families exchanged, are those of the exchanged
diagram on the surface with the opposite orientation. -/
theorem IsKuperbergCode.swap {Hd : PointedHeegaardDiagram} {n : ℕ}
    {upper lower : Fin (Hd.genus + Hd.numBasepoints - 1) → List (Fin n)} {s : Fin n → Bool}
    (h : IsKuperbergCode Hd upper lower s) :
    IsKuperbergCode Hd.swap lower upper s := by
  obtain ⟨pt, a, b, θ, φ, ha, hb, hangle, hmu, hml, hup, hlow, hpu, hpl, hsign⟩ := h
  refine ⟨pt.trans (Equiv.setCongr Hd.curves.crossings_swap.symm), b, a, φ, θ, hb, ha,
    fun p => (hangle p).symm, hml, hmu, hlow, hup, hpl, hpu, fun i j p hi hj c => ?_⟩
  have hc := hsign j i p hj hi
  let c' : Hd.curves.CrossingChart Hd.orientation (pt p) :=
    cast (by rw [show -Hd.swap.orientation = Hd.orientation from neg_neg _]; rfl) c.flip
  have hc' : ∀ (z : Hd.surface) (l : Fin 2), c'.chart z l = c.chart z (Equiv.swap 0 1 l) := by
    intro z l
    rw [← CurveSystem.CrossingChart.flip_chart_apply c z l]
    have key : ∀ {o o' : ManifoldOrientation (𝓡 2) Hd.surface} (e : o = o')
        (d : Hd.curves.CrossingChart o (pt p)) (h : Hd.curves.CrossingChart o (pt p) =
          Hd.curves.CrossingChart o' (pt p)), (cast h d).chart = d.chart := by
      rintro o o' rfl d h
      rfl
    exact congrArg (fun g => g z l) (key (neg_neg Hd.orientation) c.flip _)
  have := hc c'
  simp only [hc', Equiv.swap_apply_left, Equiv.swap_apply_right] at this
  rw [mul_comm] at this
  exact this

/-- The invariant for a Hopf algebra is one for its dual. -/
theorem IsKuperbergInvariant.dual {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] [IsInvolutoryHopf k H] [NeZero (Module.finrank k H : k)]
        {M : ClosedOrientedManifold 3}
    {x : k} (h : IsKuperbergInvariant k H M x) :
    IsKuperbergInvariant k (DualHopf k H) M x := by
  obtain ⟨Hd, hM, h1, n, u, l, s, hD, hx⟩ := h
  refine ⟨Hd.swap, PointedHeegaardDiagram.isOrientedDiagramFor_swap hM, h1, n, l, u, s, hD.swap, ?_⟩
  obtain ⟨pt, a, b, θ, φ, hr⟩ := hD
  exact (Kuperberg.kuperbergValue_swap_dual hr.nodup_upper hr.existsUnique_upper hr.nodup_lower
    hr.existsUnique_lower s).trans hx

/-- An invariant for the dual of a Hopf algebra is one for the algebra itself. -/
theorem IsKuperbergInvariant.of_dual {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] [IsInvolutoryHopf k H] [NeZero (Module.finrank k H : k)]
        {M : ClosedOrientedManifold 3}
    {x : k} (h : IsKuperbergInvariant k (DualHopf k H) M x) :
    IsKuperbergInvariant k H M x := by
  obtain ⟨Hd, hM, h1, n, u, l, s, hD, hx⟩ := h
  refine ⟨Hd.swap, PointedHeegaardDiagram.isOrientedDiagramFor_swap hM, h1, n, l, u, s, hD.swap, ?_⟩
  obtain ⟨pt, a, b, θ, φ, hr⟩ := hD
  exact (Kuperberg.kuperbergValue_swap_dual hr.nodup_lower hr.existsUnique_lower hr.nodup_upper
    hr.existsUnique_upper s).symm.trans hx

end Canon
