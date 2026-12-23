/-
Tests for surfaces with a marked point on each boundary circle.
-/
import Canon.Surface.ESurface
import Canon.Lemmas.Manifold.DoubledPoint
import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.Surface.PantsSurface
import Canon.Lemmas.Topology.ConnectedComponentSum
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Sum
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Tests for `Surface.ESurface`

* Example: the standard pair of pants with the lowest points of its three circles marked; its
  three marked points are boundary points, one on each circle, and interior points are unmarked.
* Examples: the sphere, which has no boundary, and the disjoint union of two e-surfaces.
* Non-examples: the plane, which is not compact, the Klein bottle, which is compact but has no
  orientation, and the sphere with a doubled point, which is not Hausdorff, carry no such
  structure; two points on one boundary circle cannot both be marked.
* A surface without boundary has no marked point: the sphere, with either of its orientations.
* Two e-surfaces side by side form an e-surface, so it need not be connected.
-/

namespace Surface.ESurfaceSanity

open scoped Manifold ContDiff
open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']

/-- Without boundary nothing is marked. -/
theorem markedPoints_eq_empty (X : ESurface I S) (h : I.boundary S = ∅) : X.markedPoints = ∅ :=
  subset_empty_iff.1 (h ▸ X.markedPoints_subset)

/-- An interior point is not marked. -/
theorem not_mem_markedPoints (X : ESurface I S) {x : S} (hx : x ∉ I.boundary S) :
    x ∉ X.markedPoints := fun h => hx (X.markedPoints_subset h)

/-- Non-example. Two different points of one boundary circle are not both marked. -/
theorem eq_of_mem_of_mem (X : ESurface I S) {p q : S} (hp : p ∈ X.markedPoints)
    (hq : q ∈ X.markedPoints) (h : q ∈ connectedComponentIn (I.boundary S) p) : p = q := by
  obtain ⟨r, -, huniq⟩ := X.existsUnique_markedPoint p (X.markedPoints_subset hp)
  exact (huniq p ⟨hp, mem_connectedComponentIn (X.markedPoints_subset hp)⟩).trans
    (huniq q ⟨hq, h⟩).symm

/-- Every boundary circle has a marked point. -/
theorem exists_mem_of_mem_boundary (X : ESurface I S) {x : S} (hx : x ∈ I.boundary S) :
    ∃ p ∈ X.markedPoints, connectedComponentIn (I.boundary S) p =
      connectedComponentIn (I.boundary S) x := by
  obtain ⟨p, ⟨hp, hpx⟩, -⟩ := X.existsUnique_markedPoint x hx
  exact ⟨p, hp, (connectedComponentIn_eq hpx).symm⟩

/-- An e-surface is metrizable. -/
theorem metrizableSpace (X : ESurface I S) : TopologicalSpace.MetrizableSpace S := by
  have := X.t2Space
  have := X.compactSpace
  have : FiniteDimensional ℝ E := .of_finrank_pos (X.finrank_eq_two ▸ two_pos)
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H S
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable S

/-- Non-example. The plane carries no structure of e-surface, as it is not compact. -/
theorem isEmpty_plane : IsEmpty (ESurface 𝓘(ℝ, ℂ) ℂ) :=
  ⟨fun X => not_compactSpace_iff.2 inferInstance X.compactSpace⟩

/-- Non-example. A point, a compact manifold of dimension zero, carries no structure of
e-surface. -/
theorem isEmpty_point :
    IsEmpty (ESurface 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))) :=
  ⟨fun X => by have := X.finrank_eq_two; simp at this⟩

/-- Non-example. On the pair of pants every e-surface marks some point. -/
theorem markedPoints_nonempty (X : ESurface (𝓡∂ 2) PantsModel.Pants) :
    X.markedPoints.Nonempty := by
  have h := PantsModel.vertices_subset
  obtain ⟨v, hv⟩ : (Planar.vertices 2 Planar.pantsHoles).Nonempty := insert_nonempty _ _
  have hb : (⟨v, (h hv).1⟩ : PantsModel.Pants) ∈ (𝓡∂ 2).boundary PantsModel.Pants := by
    rw [PantsModel.boundary_eq]; exact h hv
  obtain ⟨p, hp, -⟩ := exists_mem_of_mem_boundary X hb
  exact ⟨p, hp⟩

/-- Non-example. The line, of dimension one, carries no structure of e-surface. -/
theorem isEmpty_line : IsEmpty (ESurface 𝓘(ℝ, ℝ) ℝ) :=
  ⟨fun X => by have := X.finrank_eq_two; simp at this⟩

/-- Non-example. The Klein bottle, a compact Hausdorff surface without boundary, carries no
structure of e-surface, as it has no orientation. -/
theorem isEmpty_kleinBottle : IsEmpty (ESurface (𝓡∂ 2) Manifold.KleinBottle) :=
  ⟨fun X => Manifold.KleinBottle.not_isOrientable ⟨X.orientation⟩⟩

/-- Non-example. The sphere with a doubled point is compact and oriented and has no boundary, but
it is not Hausdorff: it carries no structure of e-surface. -/
theorem isEmpty_doubledPoint (N : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsEmpty (ESurface (𝓡 2) (DoubledPoint (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) N)) := by
  refine ⟨fun X => DoubledPoint.not_t2Space (fun h => ?_) X.t2Space⟩
  have := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 2)) (chartAt _ N N)
  refine not_isOpen_singleton (chartAt (EuclideanSpace ℝ (Fin 2)) N N) ?_
  rw [← image_singleton]
  exact (chartAt _ N).isOpen_image_of_subset_source h (by simp)

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin (2 + 1))
local notation "S₂" => sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

/-- Example. The sphere, which has no boundary, with no marked point. -/
noncomputable def sphereExample :
    ESurface (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) where
  orientation := Classical.choice <| by
      classical
      -- orient the sphere by its outward normal
      have hfin : Module.finrank ℝ E₃ = 2 + 1 := finrank_euclideanSpace_fin
      let f : S₂ → E₂ → E₃ := fun y u => ((extChartAt (𝓡 2) y).symm u).1
      have hc : ContMDiff (𝓡 2) 𝓘(ℝ, E₃) 1 (Subtype.val : S₂ → E₃) :=
        have := Fact.mk hfin
        contMDiff_coe_sphere
      have hf (y : S₂) : ContDiffOn ℝ 1 (f y) (extChartAt (𝓡 2) y).target :=
        contMDiffOn_iff_contDiffOn.1 (hc.comp_contMDiffOn (contMDiffOn_extChartAt_symm y))
      have ho (y : S₂) : IsOpen (extChartAt (𝓡 2) y).target := isOpen_extChartAt_target y
      have chain {x y p : S₂} (hx : p ∈ (extChartAt (𝓡 2) x).source)
          (hy : p ∈ (extChartAt (𝓡 2) y).source) :
          fderiv ℝ (f x) (extChartAt (𝓡 2) x p) =
            (fderiv ℝ (f y) (extChartAt (𝓡 2) y p)).comp (tangentCoordChange (𝓡 2) x y p) := by
        have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 2) ⟨hx, hy⟩
        rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hT
        have hg : HasFDerivAt (f y) (fderiv ℝ (f y) (extChartAt (𝓡 2) y p))
            ((extChartAt (𝓡 2) y ∘ (extChartAt (𝓡 2) x).symm) (extChartAt (𝓡 2) x p)) := by
          rw [Function.comp_apply, (extChartAt (𝓡 2) x).left_inv hx]
          exact (((hf y).contDiffAt ((ho y).mem_nhds
            ((extChartAt (𝓡 2) y).map_source hy))).differentiableAt (by simp)).hasFDerivAt
        have hn := (continuousAt_extChartAt_symm' hx).preimage_mem_nhds
          (t := (extChartAt (𝓡 2) y).source) (by
            rw [(extChartAt (𝓡 2) x).left_inv hx]
            exact (isOpen_extChartAt_source y).mem_nhds hy)
        refine ((hg.comp _ hT).congr_of_eventuallyEq ?_).fderiv
        filter_upwards [hn] with u hu
        exact congrArg Subtype.val ((extChartAt (𝓡 2) y).left_inv hu).symm
      have hm (x : S₂) : mfderiv (𝓡 2) 𝓘(ℝ, E₃) (Subtype.val : S₂ → E₃) x =
          fderiv ℝ (f x) (extChartAt (𝓡 2) x x) := by
        have h := ((hc x).mdifferentiableAt (by simp)).mfderiv
        rw [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h
        exact h
      have hinj (x : S₂) : Function.Injective (fderiv ℝ (f x) (extChartAt (𝓡 2) x x)) :=
        have := Fact.mk hfin
        fun u v h => mfderiv_coe_sphere_injective (n := 2) x
          (((DFunLike.congr_fun (hm x) u).trans h).trans (DFunLike.congr_fun (hm x) v).symm)
      have horth (x : S₂) (u : E₂) :
          inner ℝ x.1 (fderiv ℝ (f x) (extChartAt (𝓡 2) x x) u) = 0 :=
        have := Fact.mk hfin
        Submodule.mem_orthogonal_singleton_iff_inner_right.1
          ((range_mfderiv_coe_sphere (n := 2) x).le ⟨u, DFunLike.congr_fun (hm x) u⟩)
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      let b3 := (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis
      let s : E₃ → (E₂ →L[ℝ] E₃) → ℝ := fun v L => b3.det (Matrix.vecCons v fun i => L (b i))
      have hmul (v : E₃) (L : E₂ →L[ℝ] E₃) (T : E₂ →L[ℝ] E₂) :
          s v (L.comp T) = LinearMap.det (T : E₂ →ₗ[ℝ] E₂) * s v L := by
        let η := (b3.det.curryLeft v).compLinearMap (L : E₂ →ₗ[ℝ] E₃)
        have h := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b η) (fun i => T (b i))
        have h2 := b.det_comp (T : E₂ →ₗ[ℝ] E₂) b
        rw [b.det_self, mul_one] at h2
        calc s v (L.comp T) = η (fun i => T (b i)) := rfl
          _ = η b * b.det (fun i => T (b i)) := h
          _ = η b * LinearMap.det (T : E₂ →ₗ[ℝ] E₂) := congrArg (η b * ·) h2
          _ = _ := mul_comm _ _
      have hne (v : E₃) (L : E₂ →L[ℝ] E₃) (hv : ‖v‖ = 1) (hi : Function.Injective L)
          (hL : ∀ u, inner ℝ v (L u) = 0) : s v L ≠ 0 := by
        have hli : LinearIndependent ℝ
            (Matrix.vecCons v (fun i => L (b i)) : Fin (2 + 1) → E₃) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_succ] at hg
          have hg' : g 0 • v + L (∑ i, g i.succ • b i) = 0 := by
            simp only [map_sum, map_smul]
            exact hg
          have h0 : g 0 = 0 := by
            have h := congrArg (fun w => inner ℝ v w) hg'
            simp only [inner_add_right, hL, inner_smul_right, real_inner_self_eq_norm_sq, hv,
              inner_zero_right] at h
            simpa using h
          rw [h0, zero_smul, zero_add] at hg'
          have h1 := Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => g i.succ)
            (hi (hg'.trans (map_zero L).symm))
          intro i
          exact Fin.cases h0 h1 i
        have h := b3.isUnit_det (basisOfLinearIndependentOfCardEqFinrank hli (by simp))
        rw [coe_basisOfLinearIndependentOfCardEqFinrank] at h
        exact h.ne_zero
      have hdet : Continuous (fun w : Fin (2 + 1) → E₃ => b3.det w) := by
        simp only [Module.Basis.det_apply]
        exact Continuous.matrix_det (continuous_matrix fun i j =>
          (LinearMap.continuous_of_finiteDimensional (b3.coord i)).comp (continuous_apply j))
      let o : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂)) :=
        (Module.finBasis ℝ E₂).orientation
      let O : S₂ → _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂)) := fun x =>
        if 0 < s x.1 (fderiv ℝ (f x) (extChartAt (𝓡 2) x x)) then o else -o
      have key (x₀ : S₂) : ∀ᶠ x in nhds x₀, ∃ A : E₂ ≃ₗ[ℝ] E₂,
          (∀ v, A v = tangentCoordChange (𝓡 2) x x₀ x v) ∧
            _root_.Orientation.map (Fin (Module.finrank ℝ E₂)) A (O x) = O x₀ := by
        let F : S₂ → ℝ := fun p => s p.1 (fderiv ℝ (f x₀) (extChartAt (𝓡 2) x₀ p))
        have hG : ContinuousAt (fun p : S₂ => fderiv ℝ (f x₀) (extChartAt (𝓡 2) x₀ p)) x₀ :=
          ContinuousAt.comp (g := fderiv ℝ (f x₀))
            (((hf x₀).continuousOn_fderiv_of_isOpen (ho x₀) (by simp)).continuousAt
              ((ho x₀).mem_nhds (mem_extChartAt_target x₀))) (continuousAt_extChartAt x₀)
        have hw : ContinuousAt (fun p : S₂ => (Matrix.vecCons p.1 (fun i =>
            fderiv ℝ (f x₀) (extChartAt (𝓡 2) x₀ p) (b i)) : Fin (2 + 1) → E₃)) x₀ := by
          refine continuousAt_pi.2 fun i => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · exact continuous_subtype_val.continuousAt
          · exact hG.clm_apply continuousAt_const
        have hF : ContinuousAt F x₀ := hdet.continuousAt.comp hw
        have hF0 : F x₀ ≠ 0 := hne _ _ (norm_eq_of_mem_sphere x₀) (hinj x₀) (horth x₀)
        have hFF : ContinuousAt (fun p => F p * F x₀) x₀ := hF.mul continuousAt_const
        have hev : ∀ᶠ p in nhds x₀, 0 < F p * F x₀ :=
          hFF.preimage_mem_nhds (Ioi_mem_nhds (mul_self_pos.2 hF0))
        filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) x₀, hev] with x hx hs
        have hch := chain (mem_extChartAt_source (I := 𝓡 2) x) hx
        have hT : Function.Injective
            (tangentCoordChange (𝓡 2) x x₀ x : E₂ →ₗ[ℝ] E₂) := fun u v h => hinj x (by
          rw [hch]
          exact congrArg (fderiv ℝ (f x₀) (extChartAt (𝓡 2) x₀ x)) h)
        obtain ⟨A, hA⟩ : ∃ A : E₂ ≃ₗ[ℝ] E₂,
            (A : E₂ →ₗ[ℝ] E₂) = (tangentCoordChange (𝓡 2) x x₀ x : E₂ →ₗ[ℝ] E₂) :=
          ⟨LinearEquiv.ofInjectiveEndo _ hT, LinearMap.ext fun _ => rfl⟩
        refine ⟨A, fun v => DFunLike.congr_fun hA v, ?_⟩
        have hd : s x.1 (fderiv ℝ (f x) (extChartAt (𝓡 2) x x)) =
            LinearMap.det (A : E₂ →ₗ[ℝ] E₂) * F x := by
          rw [hch, hA]
          exact hmul _ _ _
        have hA0 : LinearMap.det (A : E₂ →ₗ[ℝ] E₂) ≠ 0 := A.isUnit_det'.ne_zero
        have hcard := Fintype.card_fin (Module.finrank ℝ E₂)
        change _root_.Orientation.map _ A
          (if 0 < s x.1 (fderiv ℝ (f x) (extChartAt (𝓡 2) x x)) then o else -o) =
            if 0 < F x₀ then o else -o
        rw [hd]
        rcases lt_or_gt_of_ne hA0 with d | d <;>
          rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨p, q⟩ | ⟨p, q⟩
        · rw [if_neg (not_lt.2 (mul_neg_of_neg_of_pos d p).le), if_pos q]
          exact ((_root_.Orientation.map_eq_neg_iff_det_neg (-o) A hcard).2 d).trans (neg_neg o)
        · rw [if_pos (mul_pos_of_neg_of_neg d p), if_neg (not_lt.2 q.le)]
          exact (_root_.Orientation.map_eq_neg_iff_det_neg o A hcard).2 d
        · rw [if_pos (mul_pos d p), if_pos q]
          exact (_root_.Orientation.map_eq_iff_det_pos o A hcard).2 d
        · rw [if_neg (not_lt.2 (mul_neg_of_pos_of_neg d p).le), if_neg (not_lt.2 q.le)]
          exact (_root_.Orientation.map_eq_iff_det_pos (-o) A hcard).2 d
      exact ⟨{ toFun := O, locally_const := key }⟩
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := inferInstance
  markedPoints := ∅
  markedPoints_subset := empty_subset _
  existsUnique_markedPoint x hx := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx

/-- Example. The disjoint union of two e-surfaces, with the marked points of both. -/
noncomputable def sumExample (X : ESurface I S) (X' : ESurface I S') : ESurface I (S ⊕ S') where
  orientation := X.orientation.sum X'.orientation
  finrank_eq_two := X.finrank_eq_two
  t2Space := have := X.t2Space; have := X'.t2Space; inferInstance
  compactSpace := have := X.compactSpace; have := X'.compactSpace; inferInstance
  markedPoints := Sum.inl '' X.markedPoints ∪ Sum.inr '' X'.markedPoints
  markedPoints_subset := by
    rw [ModelWithCorners.boundary_disjointUnion]
    exact union_subset_union (image_mono X.markedPoints_subset) (image_mono X'.markedPoints_subset)
  existsUnique_markedPoint := by
    rw [ModelWithCorners.boundary_disjointUnion]
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨p, hp, h⟩ := X.existsUnique_markedPoint x hx
      rw [connectedComponentIn_sum_inl]
      refine ⟨Sum.inl p, by simpa using hp, ?_⟩
      rintro _ ⟨hq, q, hq', rfl⟩
      exact congrArg Sum.inl (h q ⟨by simpa using hq, hq'⟩)
    · obtain ⟨p, hp, h⟩ := X'.existsUnique_markedPoint x hx
      rw [connectedComponentIn_sum_inr]
      refine ⟨Sum.inr p, by simpa using hp, ?_⟩
      rintro _ ⟨hq, q, hq', rfl⟩
      exact congrArg Sum.inr (h q ⟨by simpa using hq, hq'⟩)

/-- Example. An e-surface need not be connected and may have no boundary: the disjoint union of
two spheres is an e-surface, with no marked point. -/
theorem exists_two_spheres : ∃ X : ESurface (𝓡 2)
    (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1),
      X.markedPoints = ∅ :=
  ⟨sumExample sphereExample sphereExample, by simp [sumExample, sphereExample]⟩

section HalfPlane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M]

/-- Example. On a compact Hausdorff surface over the half-plane an orientation and the choice of a
point on each boundary circle make an e-surface. -/
def ofChoice (o : Manifold.Orientation (𝓡∂ 2) M)
    (p : {p : ConnectedComponents ((𝓡∂ 2).boundary M) → (𝓡∂ 2).boundary M //
      ∀ c, (p c : ConnectedComponents _) = c}) : ESurface (𝓡∂ 2) M where
  orientation := o
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := inferInstance
  markedPoints := range fun c => (p.1 c : M)
  markedPoints_subset := by
    rintro _ ⟨c, rfl⟩
    exact (p.1 c).2
  existsUnique_markedPoint x hx := by
    rw [connectedComponentIn_eq_image hx]
    refine ⟨p.1 (⟨x, hx⟩ : (𝓡∂ 2).boundary M), ⟨mem_range_self _, _,
      ConnectedComponents.coe_eq_coe'.1 (p.2 _), rfl⟩, ?_⟩
    rintro _ ⟨⟨c, rfl⟩, y, hy, e⟩
    rw [← ConnectedComponents.coe_eq_coe'.2 hy, Subtype.ext e, p.2]

/-- Over the half-plane nothing else is an e-surface: it is an orientation of a compact Hausdorff
surface with a point chosen on each boundary circle. -/
theorem bijective_ofChoice : Function.Bijective fun q : Manifold.Orientation (𝓡∂ 2) M ×
    {p : ConnectedComponents ((𝓡∂ 2).boundary M) → (𝓡∂ 2).boundary M //
      ∀ c, (p c : ConnectedComponents _) = c} => ofChoice q.1 q.2 := by
  constructor
  · rintro ⟨o, p⟩ ⟨o', p'⟩ h
    have ho : o = o' := congrArg ESurface.orientation h
    have hm : (range fun c => (p.1 c : M)) = range fun c => (p'.1 c : M) :=
      congrArg ESurface.markedPoints h
    refine Prod.ext ho (Subtype.ext (funext fun c => ?_))
    obtain ⟨c', e⟩ := hm.subset (mem_range_self c)
    have e' := Subtype.ext e
    rw [← e', ← p.2 c, ← e', p'.2]
  · intro X
    have h (c : ConnectedComponents ((𝓡∂ 2).boundary M)) :
        ∃ y : (𝓡∂ 2).boundary M, (y : M) ∈ X.markedPoints ∧ (y : ConnectedComponents _) = c := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y, ⟨hy, hyx⟩, -⟩ := X.existsUnique_markedPoint x x.2
      rw [connectedComponentIn_eq_image x.2] at hyx
      obtain ⟨z, hz, rfl⟩ := hyx
      exact ⟨z, hy, ConnectedComponents.coe_eq_coe'.2 hz⟩
    choose p hp hc using h
    refine ⟨(X.orientation, ⟨p, hc⟩), ?_⟩
    have hm : (range fun c => (p c : M)) = X.markedPoints := by
      refine Subset.antisymm (range_subset_iff.2 hp) fun y hy => ?_
      have hb := X.markedPoints_subset hy
      refine ⟨(⟨y, hb⟩ : (𝓡∂ 2).boundary M), ?_⟩
      refine (X.existsUnique_markedPoint y hb).unique ⟨hp _, ?_⟩ ⟨hy, mem_connectedComponentIn hb⟩
      rw [connectedComponentIn_eq_image hb]
      exact ⟨_, ConnectedComponents.coe_eq_coe'.1 (hc _), rfl⟩
    obtain ⟨o, h₁, h₂, h₃, P, h₄, h₅⟩ := X
    obtain rfl : _ = P := hm
    rfl

end HalfPlane

open PantsModel

/-- Non-example. No e-surface structure on the pair of pants marks both real points of its outer
circle. -/
theorem not_marked_twice (X : ESurface (𝓡∂ 2) Pants) (h : lift 2 ∈ X.markedPoints) :
    lift (-2) ∉ X.markedPoints := by
  intro h'
  have hc : ∀ {z : ℂ}, ‖z‖ = 2 → z ∈ pants.carrier := fun hz =>
    (pants.mem_sdiff_inner.2 ⟨0, by simp [pants, hz]⟩ : _ ∈ pants.carrier \ pants.inner).1
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  have h2' : ‖(-2 : ℂ)‖ = 2 := by simp
  have hk : (lift 2 : ℂ) ∈ sphere (pants.centre 0) (pants.radius 0) := by
    rw [val_lift (hc h2)]
    simp [pants]
  have := eq_of_mem_of_mem X h h' (by
    rw [pants.connectedComponentIn_boundary hk, mem_preimage, val_lift (hc h2')]
    simp [pants])
  have := injOn_lift (hc h2) (hc h2') this
  norm_num at this

/-- Non-example. No e-surface structure on the pair of pants marks its centre. -/
theorem centre_not_marked (X : ESurface (𝓡∂ 2) Pants) : lift 0 ∉ X.markedPoints := by
  have h0 : (0 : ℂ) ∈ pants.inner := by
    simp [CircleDomain.inner, CircleDomain.defining, pants, Fin.forall_fin_succ]
    norm_num
  refine not_mem_markedPoints X fun hb => ?_
  rw [PantsModel.boundary_eq, mem_preimage, val_lift (pants.inner_subset_carrier h0)] at hb
  exact hb.2 h0

/-- Example. The pair of pants with the lowest point of each circle marked. -/
noncomputable def pantsExample : ESurface (𝓡∂ 2) Pants where
  orientation := pants.orientation
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := pants.compactSpace (by simp [pants])
  markedPoints := Subtype.val ⁻¹' Planar.vertices 2 Planar.pantsHoles
  markedPoints_subset p hp := by
    rw [boundary_eq]
    exact vertices_subset hp
  existsUnique_markedPoint := existsUnique_vertex

/-- Example. The pair of pants has three marked points, on three different circles. -/
theorem pants_markedPoints :
    pantsExample.markedPoints = {lift Planar.outerPoint, lift Planar.leftPoint,
      lift Planar.rightPoint} := by
  have h := vertices_subset
  rw [vertices_eq] at h
  ext p
  change (p : ℂ) ∈ Planar.vertices 2 Planar.pantsHoles ↔ _
  rw [vertices_eq]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (e | e | e) <;> rw [← e, lift_val] <;> simp
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (val_lift (h (by simp)).1)
    · exact Or.inr (Or.inl (val_lift (h (by simp)).1))
    · exact Or.inr (Or.inr (val_lift (h (by simp)).1))

/-- Example. The centre of the pair of pants is not marked. -/
theorem pants_centre_not_marked : lift 0 ∉ pantsExample.markedPoints := by
  have h0 : (0 : ℂ) ∈ pants.inner := by
    simp [CircleDomain.inner, CircleDomain.defining, pants, Fin.forall_fin_succ]
    norm_num
  refine not_mem_markedPoints _ fun hb => ?_
  rw [PantsModel.boundary_eq, mem_preimage, val_lift (pants.inner_subset_carrier h0)] at hb
  exact hb.2 h0

omit [ChartedSpace H S] [IsManifold I ∞ S] in
/-- A component of a subset, seen in an open and closed part. -/
theorem connectedComponentIn_image {T : Type*} [TopologicalSpace T] {f : S → T}
    (ho : Topology.IsOpenEmbedding f) (hc : IsClosed (range f)) {B : Set T} {x : S}
    (hx : f x ∈ B) : connectedComponentIn B (f x) = f '' connectedComponentIn (f ⁻¹' B) x := by
  have hr : connectedComponentIn B (f x) ⊆ range f :=
    isPreconnected_connectedComponentIn.subset_isClopen ⟨hc, ho.isOpen_range⟩
      ⟨f x, mem_connectedComponentIn hx, x, rfl⟩
  refine Subset.antisymm ?_ <|
    (isPreconnected_connectedComponentIn.image f ho.continuous.continuousOn
      ).subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩
      (image_subset_iff.2 (connectedComponentIn_subset _ x))
  rw [← image_preimage_eq_of_subset hr]
  exact image_mono <| (isPreconnected_connectedComponentIn.preimage_of_isOpenMap ho.injective
    ho.isOpenMap hr).subset_connectedComponentIn (mem_connectedComponentIn hx)
    (preimage_mono (connectedComponentIn_subset B (f x)))

section SideBySide

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']

/-- Example. Two e-surfaces side by side, with the marked points of both. -/
def sum (X : ESurface I S) (Y : ESurface I S') : ESurface I (S ⊕ S') where
  orientation := X.orientation.sum Y.orientation
  finrank_eq_two := X.finrank_eq_two
  t2Space := by
    have := X.t2Space
    have := Y.t2Space
    infer_instance
  compactSpace := by
    have := X.compactSpace
    have := Y.compactSpace
    infer_instance
  markedPoints := Sum.inl '' X.markedPoints ∪ Sum.inr '' Y.markedPoints
  markedPoints_subset := by
    rw [ModelWithCorners.boundary_disjointUnion]
    exact union_subset_union (image_mono X.markedPoints_subset) (image_mono Y.markedPoints_subset)
  existsUnique_markedPoint := by
    have hl : (Sum.inl ⁻¹' I.boundary (S ⊕ S') : Set S) = I.boundary S := by
      rw [ModelWithCorners.boundary_disjointUnion]
      simp [preimage_image_eq _ Sum.inl_injective]
    have hr : (Sum.inr ⁻¹' I.boundary (S ⊕ S') : Set S') = I.boundary S' := by
      rw [ModelWithCorners.boundary_disjointUnion]
      simp [preimage_image_eq _ Sum.inr_injective]
    rintro (x | x) hx
    · rw [connectedComponentIn_image .inl isClosed_range_inl hx, hl]
      obtain ⟨p, ⟨hp, hpx⟩, h⟩ := X.existsUnique_markedPoint x (hl ▸ hx)
      refine ⟨Sum.inl p, ⟨Or.inl ⟨p, hp, rfl⟩, p, hpx, rfl⟩, ?_⟩
      rintro _ ⟨hq, q, hqx, rfl⟩
      exact congrArg _ (h q ⟨by simpa using hq, hqx⟩)
    · rw [connectedComponentIn_image .inr isClosed_range_inr hx, hr]
      obtain ⟨p, ⟨hp, hpx⟩, h⟩ := Y.existsUnique_markedPoint x (hr ▸ hx)
      refine ⟨Sum.inr p, ⟨Or.inr ⟨p, hp, rfl⟩, p, hpx, rfl⟩, ?_⟩
      rintro _ ⟨hq, q, hqx, rfl⟩
      exact congrArg _ (h q ⟨by simpa using hq, hqx⟩)

end SideBySide

/-- Example. The unit sphere with one of its orientations; nothing is marked. -/
def orientedSphereExample
    (o : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ESurface (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  orientation := o
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := inferInstance
  markedPoints := ∅
  markedPoints_subset := empty_subset _
  existsUnique_markedPoint x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- Example. Two spheres form an e-surface, which is not connected. -/
theorem nonempty_twoSpheres : Nonempty (ESurface (𝓡 2)
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨sum (orientedSphereExample (Manifold.sphereOrientation 2))
    (orientedSphereExample (Manifold.sphereOrientation 2))⟩

/-- The orientation is part of the structure: the sphere, where nothing is marked, carries two. -/
theorem exists_ne_sphere :
    ∃ X Y : ESurface (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), X ≠ Y := by
  refine ⟨orientedSphereExample (Manifold.sphereOrientation 2),
    orientedSphereExample (-Manifold.sphereOrientation 2), fun h => ?_⟩
  let x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact Module.Ray.ne_neg_self ((Manifold.sphereOrientation 2).toFun x)
    (congrArg (fun X => X.orientation.toFun x) h)

end Surface.ESurfaceSanity
