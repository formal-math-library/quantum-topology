/-
Fields on two 3-spheres that are homotopic off one point of each and not off one point.
-/
import Canon.Manifold.Orientation.Sum
import Canon.Sutured.Models.SphereHopfFields
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Hopf fields on two 3-spheres

On the disjoint union of two 3-spheres the constant field and the field of the Hopf map are
homotopic when a point is removed from each sphere.  When a point is removed from one sphere only,
they are not: the other sphere is whole.

## Main results

* `Sutured.Test.SphereHopfFields.exists_spinc_mk_eq_not_homotopic_off_point`: one `Spin^c`
  structure with two fields that are not homotopic off a point.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Metric Manifold

noncomputable section

namespace Sutured.Test.SphereHopfFields

attribute [local instance] fact_finrank_four

/-- Two 3-spheres. -/
abbrev TwoSpheres : Type := ThreeSphere ⊕ ThreeSphere

/-- The empty decoration of the two spheres. -/
def suturedTwo : SuturedManifold ((OverHalfSpace.orientation 3 (sphereOrientation 3)).sum
    (OverHalfSpace.orientation 3 (sphereOrientation 3))) where
  numAnnuli := 0
  collar i := i.elim0
  collar_isEmbedding i := i.elim0
  collar_subset i := i.elim0
  collar_disjoint i := i.elim0
  tori := ∅
  rPlus := ∅
  rMinus := ∅
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_empty
  isClosed_rMinus := isClosed_empty
  disjoint_rPlus_rMinus := disjoint_empty _
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar i := i.elim0
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [ModelWithCorners.boundary_disjointUnion, ModelWithCorners.Boundaryless.boundary_eq_empty]
    simp
  mem_rPlus_iff i := i.elim0
  mem_rMinus_iff i := i.elim0
  positive i := i.elim0

/-- One field on both spheres. -/
def both (v : ∀ p : ThreeSphere, TangentSpace (𝓡∂ 3) p) : ∀ x : TwoSpheres, TangentSpace (𝓡∂ 3) x
  | .inl p => mfderiv (𝓡∂ 3) (𝓡∂ 3) Sum.inl p (v p)
  | .inr p => mfderiv (𝓡∂ 3) (𝓡∂ 3) Sum.inr p (v p)

/-- Both spheres onto one. -/
def fold : TwoSpheres → ThreeSphere := Sum.elim id id

theorem contMDiff_fold : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ fold :=
  ContMDiff.sumElim contMDiff_id contMDiff_id

theorem connectedSpace_threeSphere : ConnectedSpace ThreeSphere := by
  have : ConnectedSpace (sphere (0 : E4) 1) := Subtype.connectedSpace (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact toSphere.symm.toHomeomorph.surjective.connectedSpace toSphere.symm.continuous

/-- A family of fields that is continuous on a part of the sphere is so on this part of each of the
two spheres. -/
theorem continuousOn_both {A : Set (ℝ × ThreeSphere)}
    {F : ℝ → ∀ p : ThreeSphere, TangentSpace (𝓡∂ 3) p}
    (hF : ContinuousOn
      (fun q : ℝ × ThreeSphere => (⟨q.2, F q.1 q.2⟩ : TangentBundle (𝓡∂ 3) ThreeSphere)) A) :
    ContinuousOn (fun q : ℝ × TwoSpheres =>
        (⟨q.2, both (F q.1) q.2⟩ : TangentBundle (𝓡∂ 3) TwoSpheres)) (Prod.map id Sum.inl '' A) ∧
      ContinuousOn (fun q : ℝ × TwoSpheres =>
        (⟨q.2, both (F q.1) q.2⟩ : TangentBundle (𝓡∂ 3) TwoSpheres)) (Prod.map id Sum.inr '' A) :=
  ⟨(Topology.IsInducing.id.prodMap Topology.IsEmbedding.inl.isInducing).continuousOn_image_iff.2
      (((ContMDiff.inl (n := ∞)).continuous_tangentMap (by simp)).comp_continuousOn hF),
    (Topology.IsInducing.id.prodMap Topology.IsEmbedding.inr.isInducing).continuousOn_image_iff.2
      (((ContMDiff.inr (n := ∞)).continuous_tangentMap (by simp)).comp_continuousOn hF)⟩

theorem both_ne_zero {v : ∀ p : ThreeSphere, TangentSpace (𝓡∂ 3) p} {x : TwoSpheres}
    (h : ∀ p, x = .inl p ∨ x = .inr p → v p ≠ 0) : both v x ≠ 0 := by
  rcases x with p | p
  · show mfderiv (𝓡∂ 3) (𝓡∂ 3) Sum.inl p (v p) ≠ 0
    rw [mfderiv_sumInl (p := Sum.inl p)]
    exact h p (Or.inl rfl)
  · show mfderiv (𝓡∂ 3) (𝓡∂ 3) Sum.inr p (v p) ≠ 0
    rw [mfderiv_sumInr]
    exact h p (Or.inr rfl)

theorem isBoundaryCompatible_both {v : ∀ p : ThreeSphere, TangentSpace (𝓡∂ 3) p}
    (hv : sutured.IsBoundaryCompatible v) : suturedTwo.IsBoundaryCompatible (both v) := by
  refine ⟨?_, fun x => both_ne_zero fun p _ => hv.2.1 p,
    fun x => ⟨fun h => h.1.elim, fun h => h.1.elim, fun i => i.elim0⟩, rfl⟩
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact ((ContMDiff.inl (n := ∞)).continuous_tangentMap (by simp)).comp hv.1
  · exact ((ContMDiff.inr (n := ∞)).continuous_tangentMap (by simp)).comp hv.1

/-- Fields that are homotopic off every point of the sphere are so off every point of the two
spheres, on the sphere of that point. -/
theorem areHomologousFields_both {u v : ∀ p : ThreeSphere, TangentSpace (𝓡∂ 3) p}
    (h : sutured.AreHomologousFields u v) :
    suturedTwo.AreHomologousFields (both u) (both v) := by
  have := connectedSpace_threeSphere
  rintro (p | p) -
  · obtain ⟨F, hF, h1, h2⟩ := h p (BoundarylessManifold.isInteriorPoint' p)
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hF h1 h2
    have hs : connectedComponent (Sum.inl p : TwoSpheres) ⊆ range Sum.inl :=
      isClopen_range_inl.connectedComponent_subset (mem_range_self p)
    refine ⟨fun t => both (F t), (continuousOn_both hF).1.mono ?_, fun t ht y hy => ?_,
      fun y hy => ?_⟩
    · rintro ⟨t, y⟩ ⟨ht, hy, hne⟩
      obtain ⟨q, rfl⟩ := hs hy
      exact ⟨(t, q), ⟨ht, mem_univ q, fun e => hne (congrArg Sum.inl e)⟩, rfl⟩
    · obtain ⟨q, rfl⟩ := hs hy.1
      refine ⟨both_ne_zero ?_, fun h => h.1.elim, fun h => h.1.elim, fun i => i.elim0⟩
      rintro r (e | e)
      · obtain rfl := Sum.inl_injective e
        exact (h1 t ht q ⟨mem_univ q, fun e => hy.2 (congrArg Sum.inl e)⟩).1
      · cases e
    · obtain ⟨q, rfl⟩ := hs hy.1
      obtain ⟨e1, e2⟩ := h2 q ⟨mem_univ q, fun e => hy.2 (congrArg Sum.inl e)⟩
      exact ⟨congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) Sum.inl q) e1,
        congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) Sum.inl q) e2⟩
  · obtain ⟨F, hF, h1, h2⟩ := h p (BoundarylessManifold.isInteriorPoint' p)
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hF h1 h2
    have hs : connectedComponent (Sum.inr p : TwoSpheres) ⊆ range Sum.inr :=
      isClopen_range_inr.connectedComponent_subset (mem_range_self p)
    refine ⟨fun t => both (F t), (continuousOn_both hF).2.mono ?_, fun t ht y hy => ?_,
      fun y hy => ?_⟩
    · rintro ⟨t, y⟩ ⟨ht, hy, hne⟩
      obtain ⟨q, rfl⟩ := hs hy
      exact ⟨(t, q), ⟨ht, mem_univ q, fun e => hne (congrArg Sum.inr e)⟩, rfl⟩
    · obtain ⟨q, rfl⟩ := hs hy.1
      refine ⟨both_ne_zero ?_, fun h => h.1.elim, fun h => h.1.elim, fun i => i.elim0⟩
      rintro r (e | e)
      · cases e
      · obtain rfl := Sum.inr_injective e
        exact (h1 t ht q ⟨mem_univ q, fun e => hy.2 (congrArg Sum.inr e)⟩).1
    · obtain ⟨q, rfl⟩ := hs hy.1
      obtain ⟨e1, e2⟩ := h2 q ⟨mem_univ q, fun e => hy.2 (congrArg Sum.inr e)⟩
      exact ⟨congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) Sum.inr q) e1,
        congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) Sum.inr q) e2⟩

/-- The part of a field on the second sphere. -/
def second (w : ∀ x : TwoSpheres, TangentSpace (𝓡∂ 3) x) (q : ThreeSphere) :
    TangentSpace (𝓡∂ 3) q :=
  mfderiv (𝓡∂ 3) (𝓡∂ 3) fold (Sum.inr q) (w (Sum.inr q))

theorem mfderiv_fold_inr (q : ThreeSphere) (w : TangentSpace (𝓡∂ 3) q) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) fold (Sum.inr q) (mfderiv (𝓡∂ 3) (𝓡∂ 3) Sum.inr q w) = w := by
  have h := mfderiv_comp_apply (I := 𝓡∂ 3) (I' := 𝓡∂ 3) (I'' := 𝓡∂ 3) (g := fold) (f := Sum.inr) q
    ((contMDiff_fold _).mdifferentiableAt (by simp))
    ((ContMDiff.inr (n := ∞) _).mdifferentiableAt (by simp)) w
  exact h.symm.trans (congrArg (fun L => L w) (mfderiv_id (I := 𝓡∂ 3) (x := q)))

theorem second_both (v : ∀ p : ThreeSphere, TangentSpace (𝓡∂ 3) p) (q : ThreeSphere) :
    second (both v) q = v q :=
  mfderiv_fold_inr q (v q)

theorem second_ne_zero {w : ∀ x : TwoSpheres, TangentSpace (𝓡∂ 3) x} {q : ThreeSphere}
    (h : w (Sum.inr q) ≠ 0) : second w q ≠ 0 := fun h0 => by
  have hw : mfderiv (𝓡∂ 3) (𝓡∂ 3) (Sum.inr : ThreeSphere → TwoSpheres) q (w (Sum.inr q)) =
      w (Sum.inr q) := by
    rw [mfderiv_sumInr]
    rfl
  have h1 := (mfderiv_fold_inr q (w (Sum.inr q))).symm.trans
    ((congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) fold (Sum.inr q)) hw).trans h0)
  exact h h1

/-- One point is not enough: two spheres have fields of one class that no homotopy off one given
point joins. -/
theorem exists_spinc_mk_eq_not_homotopic_off_point :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (u v : ∀ x : X, TangentSpace (𝓡∂ 3) x) (hu : γ.IsBoundaryCompatible u)
      (hv : γ.IsBoundaryCompatible v),
        SuturedManifold.Spinc.mk γ u hu = SuturedManifold.Spinc.mk γ v hv ∧
          ∃ x ∈ (𝓡∂ 3).interior X, ¬ ∃ F : ℝ → ∀ y : X, TangentSpace (𝓡∂ 3) y,
            ContinuousOn (fun p : ℝ × X => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) X))
              (Icc 0 1 ×ˢ {x}ᶜ) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ≠ x, F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) ∧
            ∀ y ≠ x, F 0 y = u y ∧ F 1 y = v y := by
  have hu := isBoundaryCompatible_lift continuous_const fun _ : ThreeSphere => one_ne_zero
  have hv := isBoundaryCompatible_lift (quatEquiv.continuous.comp contMDiff_vec.continuous)
    fun p => norm_ne_zero_iff.1 (by rw [Function.comp_apply, norm_quat]; exact one_ne_zero)
  refine ⟨TwoSpheres, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    suturedTwo, _, _, isBoundaryCompatible_both hu, isBoundaryCompatible_both hv,
    Quot.sound (areHomologousFields_both areHomologousFields),
    .inl (point ⟨1, by simp⟩), BoundarylessManifold.isInteriorPoint' _, ?_⟩
  rintro ⟨F, hF, h1, h2⟩
  refine not_homotopic ⟨fun t => second (F t), ?_,
    fun t ht q => second_ne_zero (h1 t ht (Sum.inr q) Sum.inr_ne_inl).1, fun q => ?_⟩
  · exact (contMDiff_fold.continuous_tangentMap (by simp)).comp_continuousOn
      (hF.comp (f := fun p : ℝ × ThreeSphere => (p.1, (Sum.inr p.2 : TwoSpheres))) (by fun_prop)
        fun p hp => ⟨hp.1, Sum.inr_ne_inl⟩)
  · obtain ⟨e1, e2⟩ := h2 (Sum.inr q) Sum.inr_ne_inl
    exact ⟨(congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) fold (Sum.inr q)) e1).trans (second_both _ q),
      (congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) fold (Sum.inr q)) e2).trans (second_both _ q)⟩

end Sutured.Test.SphereHopfFields
