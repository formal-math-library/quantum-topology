/-
The boundary curves of a surface in its double: essential and pairwise not homotopic.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Surface.InteriorModelUnoriented
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.Double
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveCentraliser
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard
import Canon.Other.Proofs.Manifold.Surface.Marked
import Canon.Surface.ConjugacyProblem.Proofs.Double.Crossing
import Canon.Surface.ConjugacyProblem.Proofs.Double.Loops
import Canon.Surface.Wajnryb.Proofs.Twists.Isotopic

/-!
# The boundary curves in the double

For a bordered surface whose double has genus at least two, the boundary circles are essential
curves of the double and no two are freely homotopic: a homotopy between two of them gives one in
each copy, and the loop of the two tracks would be a power of the curve, so trivial after folding.
What commutes with a boundary loop in the surface is a power of it.

* `NormalSurfaces.Conjugacy.IsCutDouble`: the standard setting.
* `NormalSurfaces.Conjugacy.IsCutDouble.not_null`
* `NormalSurfaces.Conjugacy.IsCutDouble.eq_of_loopHomotopic`
* `NormalSurfaces.Conjugacy.IsCutDouble.eq_zpow_of_commute`
-/

open Set Function Metric Topology TopManifold
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fromPath mapOfEq)

namespace NormalSurfaces.Conjugacy

variable {P : Canon.MarkedSurface} {G k : ℕ} {J₁ J₂ : P.carrier → Surface.standard G}
  {x : Fin k → Canon.SimpleClosedCurve (𝓡 2) (Surface.standard G)} {a : Fin k → ℝ → P.carrier}

/-- The standard surface is the double of the surface `P`, and the boundary is made of the
smooth curves `x`, read in the first copy by `a`. -/
structure IsCutDouble (J₁ J₂ : P.carrier → Surface.standard G)
    (x : Fin k → Canon.SimpleClosedCurve (𝓡 2) (Surface.standard G))
    (a : Fin k → ℝ → P.carrier) : Prop where
  genus : 2 ≤ G
  pos : 0 < k
  double : IsGluedDouble 2 J₁ J₂
  disjoint : Pairwise fun i i' => Disjoint (x i).range (x i').range
  lift : ∀ i t, J₁ (a i t) = x i t
  cover : ⋃ i, range (a i) = P.boundary

namespace IsCutDouble

variable (h : IsCutDouble J₁ J₂ x a)

/-- The boundary of the marked surface is that of the topological surface. -/
theorem boundary_eq (P : Canon.MarkedSurface) : boundary 2 P.carrier = P.boundary :=
  boundary_eq_modelBoundary

include h

theorem continuous_loop (i : Fin k) : Continuous (a i) :=
  h.double.1.isEmbedding.continuous_iff.2
    ((x i).contMDiff_toFun.continuous.congr fun t => (h.lift i t).symm)

theorem periodic_loop (i : Fin k) : Periodic (a i) 1 := fun t =>
  h.double.1.injective (by rw [h.lift, h.lift]; exact (x i).periodic t)

theorem loop_mem_boundary (i : Fin k) (t : ℝ) : a i t ∈ boundary 2 P.carrier := by
  rw [boundary_eq, ← h.cover]
  exact mem_iUnion.2 ⟨i, t, rfl⟩

theorem lift₂ (i : Fin k) (t : ℝ) : J₂ (a i t) = x i t :=
  (eq_of_mem_boundary h.double (h.loop_mem_boundary i t)).symm.trans (h.lift i t)

theorem compactSpace : CompactSpace (Surface.standard G) :=
  isCompact_univ_iff.1 (h.double.2.2.1 ▸
    (isCompact_range h.double.1.continuous).union (isCompact_range h.double.2.1.continuous))

/-- The copies change their roles. -/
theorem symm : IsCutDouble J₂ J₁ x a :=
  ⟨h.genus, h.pos, double_symm h.double, h.disjoint, h.lift₂, h.cover⟩

theorem image_boundary : J₁ '' P.boundary = ⋃ i, (x i).range := by
  rw [← h.cover, image_iUnion]
  exact iUnion_congr fun i => by
    rw [← range_comp]
    exact congrArg range (funext (h.lift i))

/-- A copy consists of its interior and the curves. -/
theorem range_copy : range J₁ = J₁ '' P.boundaryᶜ ∪ ⋃ i, (x i).range := by
  rw [← h.image_boundary, ← image_union, compl_union_self, image_univ]

theorem disjoint_interior : Disjoint (J₁ '' P.boundaryᶜ) (⋃ i, (x i).range) :=
  h.image_boundary ▸ disjoint_image_of_injective h.double.1.injective disjoint_compl_left

theorem disjoint_copies : Disjoint (J₁ '' P.boundaryᶜ) (J₂ '' P.boundaryᶜ) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨y', -, hy'⟩
  exact hy (boundary_eq P ▸ ((h.double.2.2.2 y y').1 hy'.symm).2)

theorem isOpen_interior : IsOpen (J₁ '' P.boundaryᶜ) := by
  have heq : J₁ '' P.boundaryᶜ = (range J₂)ᶜ := by
    ext p
    refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨y, hy, rfl⟩ ⟨y', hy'⟩
      exact hy (boundary_eq P ▸ ((h.double.2.2.2 y y').1 hy'.symm).2)
    · obtain ⟨y, rfl⟩ := ((h.double.2.2.1 ▸ mem_univ p : p ∈ range J₁ ∪ range J₂)).resolve_right hp
      exact ⟨y, fun hy =>
        hp ⟨y, (eq_of_mem_boundary h.double (boundary_eq P ▸ hy)).symm⟩, rfl⟩
  exact heq ▸ h.double.2.1.isClosed_range.isOpen_compl

theorem disjoint_loop {i i' : Fin k} (hne : i ≠ i') : Disjoint (range (a i)) (range (a i')) :=
  disjoint_left.2 fun _ ⟨t, ht⟩ ⟨s, hs⟩ => disjoint_left.1 (h.disjoint hne) ⟨t, rfl⟩
    ⟨s, by rw [← h.lift, ← h.lift, ht, hs]⟩

variable [ConnectedSpace P.carrier]

theorem isConnected_interior : IsConnected (J₁ '' P.boundaryᶜ) := by
  have := Manifold.connectedSpace_interior (J := 𝓡∂ 2) (F := P.carrier)
  refine IsConnected.image ?_ J₁ h.double.1.continuous.continuousOn
  rw [Canon.MarkedSurface.boundary, (𝓡∂ 2).compl_boundary]
  exact isConnected_iff_connectedSpace.2 this

/-- With a second curve the two copies hang together off the first, which is then not null. -/
private theorem not_null_of_ne {i j : Fin k} (hj : j ≠ i) (z : Surface.standard G) :
    ¬ Surface.LoopHomotopic (x i).toFun fun _ => z := by
  have := h.compactSpace
  have := (Surface.isOfType_of_homeomorph_standard
    (Homeomorph.refl (Surface.standard G))).connectedSpace
  let o := (Surface.standardOrientation G).toOther
  have hsub : (x i).range ⊆ ⋃ j, (x j).range := subset_iUnion (fun j => (x j).range) i
  have hr₁ := h.range_copy
  have hr₂ := h.symm.range_copy
  have hd₁ := h.disjoint_interior.mono_right hsub
  have hd₂ := h.symm.disjoint_interior.mono_right hsub
  refine (x i).not_loopHomotopic_const o ?_ z
  have hside : ∀ J : P.carrier → Surface.standard G,
      range J = J '' P.boundaryᶜ ∪ ⋃ j, (x j).range →
      Disjoint (J '' P.boundaryᶜ) (x i).range → range J ⊆ closure (J '' P.boundaryᶜ) →
      IsConnected (J '' P.boundaryᶜ) → IsPreconnected (range J \ (x i).range) :=
    fun J hr hd hcl hint => hint.isPreconnected.subset_closure
      (fun p hp => ⟨hr ▸ Or.inl hp, disjoint_left.1 hd hp⟩) (sdiff_subset.trans hcl)
  have hcl : ∀ J : P.carrier → Surface.standard G, Continuous J →
      range J ⊆ closure (J '' P.boundaryᶜ) := by
    rintro J hc _ ⟨y, rfl⟩
    refine map_mem_closure hc ?_ fun w hw => mem_image_of_mem J hw
    rw [← boundary_eq]
    exact dense_compl_boundary_of_forall_exists_chart
      (fun p => ⟨chartAt (EuclideanHalfSpace 2) p, mem_chart_source _ p⟩) y
  have hjr : x j 0 ∈ (range J₁ \ (x i).range) ∩ (range J₂ \ (x i).range) := by
    have : x j 0 ∉ (x i).range := fun hp => disjoint_left.1 (h.disjoint hj) ⟨0, rfl⟩ hp
    exact ⟨⟨⟨_, h.lift j 0⟩, this⟩, ⟨_, h.lift₂ j 0⟩, this⟩
  have := (hside J₁ hr₁ hd₁ (hcl J₁ h.double.1.continuous) h.isConnected_interior).union _
    hjr.1 hjr.2 (hside J₂ hr₂ hd₂ (hcl J₂ h.double.2.1.continuous) h.symm.isConnected_interior)
  rwa [← union_sdiff_distrib, h.double.2.2.1, ← compl_eq_univ_sdiff] at this

/-- A null-homotopic curve that is the whole boundary bounds a disc, which is one of the copies. -/
private theorem simplyConnectedSpace_of_null {i : Fin k} (hk : ∀ j, j = i) {z : Surface.standard G}
    (hnull : Surface.LoopHomotopic (x i).toFun fun _ => z) : SimplyConnectedSpace P.carrier := by
  have := h.compactSpace
  have := (Surface.isOfType_of_homeomorph_standard
    (Homeomorph.refl (Surface.standard G))).connectedSpace
  let o := (Surface.standardOrientation G).toOther
  have hsub : (x i).range ⊆ ⋃ j, (x j).range := subset_iUnion (fun j => (x j).range) i
  have hr₁ := h.range_copy
  have hr₂ := h.symm.range_copy
  have hd₁ := h.disjoint_interior.mono_right hsub
  have hd₂ := h.symm.disjoint_interior.mono_right hsub
  have hA₁ := h.isOpen_interior
  have hA₂ := h.symm.isOpen_interior
  have hone : ⋃ j, (x j).range = (x i).range :=
    Subset.antisymm (iUnion_subset fun j => by rw [hk j])
      (subset_iUnion (fun j => (x j).range) i)
  obtain ⟨M, _, _, _, _, _, o', ⟨Φ⟩⟩ := Canon.exists_overHalfSpace_two o
  obtain ⟨e, hball, he⟩ := Surface.exists_disc_of_loopHomotopic_const o' Φ (x i) (.inl rfl)
    (p := Φ z) (by simpa [Function.comp_def] using hnull.comp Φ.contMDiff.continuous)
  set U := e.symm '' ball 0 1
  set K := e.symm '' closedBall 0 1
  have hKU : U ∪ (x i).range = K := by rw [he, ← image_union, ball_union_sphere]
  have hUC : Disjoint U (x i).range := by
    rw [he]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp⟩
    obtain rfl := e.symm.injOn (hball (sphere_subset_closedBall hp'))
      (hball (ball_subset_closedBall hp)) hpp
    exact (mem_ball.1 hp).ne (mem_sphere.1 hp')
  have hUopen : IsOpen U := e.symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hball)
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono hball)
  have hUne : U.Nonempty := (nonempty_ball.2 one_pos).image _
  have hdisc : ∀ J : P.carrier → Surface.standard G, IsConnected (J '' P.boundaryᶜ) →
      range J = J '' P.boundaryᶜ ∪ ⋃ j, (x j).range →
      Disjoint (J '' P.boundaryᶜ) (x i).range → U ⊆ J '' P.boundaryᶜ → range J = K :=
    fun J hint hr hd hU => by
    have hsub : J '' P.boundaryᶜ ⊆ U := hint.isPreconnected
      |>.subset_left_of_subset_union hUopen hKc.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (hKU ▸ subset_union_left)) (fun p hp => by
          by_cases hpK : p ∈ K
          · exact .inl ((hKU.symm ▸ hpK : p ∈ U ∪ _).resolve_right (disjoint_left.1 hd hp))
          · exact .inr hpK) ⟨_, hU hUne.some_mem, hUne.some_mem⟩
    rw [hr, hone, ← hKU, hsub.antisymm hU]
  have hU : U ⊆ J₁ '' P.boundaryᶜ ∨ U ⊆ J₂ '' P.boundaryᶜ := by
    have hAA := h.disjoint_copies
    refine isPreconnected_iff_subset_of_disjoint.1 ((convex_ball _ _).isPreconnected.image _
      (e.continuousOn_symm.mono (ball_subset_closedBall.trans hball))) _ _ hA₁ hA₂ (fun p hp => ?_)
      (by rw [hAA.inter_eq, inter_empty])
    rcases (h.double.2.2.1 ▸ mem_univ p : p ∈ range J₁ ∪ range J₂) with hp' | hp'
    · rw [hr₁, hone] at hp'
      exact .inl (hp'.resolve_right (disjoint_left.1 hUC hp))
    · rw [hr₂, hone] at hp'
      exact .inr (hp'.resolve_right (disjoint_left.1 hUC hp))
  -- so the surface is a disc
  obtain ⟨J, hJ, hJK⟩ : ∃ J : P.carrier → Surface.standard G, IsClosedEmbedding J ∧
      range J = K := by
    rcases hU with hU | hU
    · exact ⟨J₁, h.double.1, hdisc J₁ h.isConnected_interior hr₁ hd₁ hU⟩
    · exact ⟨J₂, h.double.2.1, hdisc J₂ h.symm.isConnected_interior hr₂ hd₂ hU⟩
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  let φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ range J :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (⟨e.symm w, mem_image_of_mem _ w.2⟩ : K))
      ⟨fun u v huv => Subtype.ext (e.symm.injOn (hball u.2) (hball v.2)
        (congrArg Subtype.val huv)), fun ⟨_, w, hw, rfl⟩ => ⟨⟨w, hw⟩, rfl⟩⟩)
      ((e.continuousOn_symm.mono hball).domRestrict.subtype_mk _)).trans
      (Homeomorph.setCongr hJK.symm)
  exact (hJ.isEmbedding.toHomeomorph.trans φ.symm).toHomotopyEquiv.simplyConnectedSpace

omit [ConnectedSpace P.carrier] in
/-- The copies are not simply connected when the boundary is one curve: every map of the double to
the circle would lift to the line. -/
private theorem not_simplyConnectedSpace {i : Fin k} (hk : ∀ j, j = i) :
    ¬ SimplyConnectedSpace P.carrier := by
  intro
  have := _root_.ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (M := P.carrier) (𝓡∂ 2)
  let hole : Fin G := ⟨0, by have := h.genus; omega⟩
  let q := Surface.holeAngle G hole
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (q (x i 0))
  have cov := Circle.isCoveringMap_exp
  obtain ⟨u₁, ⟨h₁, hu₁⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (q.comp ⟨J₁, h.double.1.continuous⟩) (a i 0) θ (by simpa [h.lift] using hθ)
  obtain ⟨u₂, ⟨h₂, hu₂⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (q.comp ⟨J₂, h.double.2.1.continuous⟩) (a i 0) θ (by simpa [h.lift₂] using hθ)
  have hagree : u₁ ∘ a i = u₂ ∘ a i := cov.eq_of_comp_eq
    (u₁.continuous.comp (h.continuous_loop i)) (u₂.continuous.comp (h.continuous_loop i))
    (funext fun t => by
      have e₁ : Circle.exp (u₁ (a i t)) = q (J₁ (a i t)) := congrFun hu₁ (a i t)
      have e₂ : Circle.exp (u₂ (a i t)) = q (J₂ (a i t)) := congrFun hu₂ (a i t)
      show Circle.exp (u₁ (a i t)) = Circle.exp (u₂ (a i t))
      rw [e₁, e₂, h.lift, h.lift₂]) 0 (h₁.trans h₂.symm)
  obtain ⟨u, hu, hu'⟩ := exists_map_of_double h.double u₁ u₂ fun y hy => by
    rw [boundary_eq, ← h.cover] at hy
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    rw [hk j]
    exact congrFun hagree t
  have hq : q.comp (Surface.holeLoop G hole) =
      (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle)).comp
        (u.comp (Surface.holeLoop G hole)) := by
    ext w : 1
    rcases eq_or_eq_of_double h.double (Surface.holeLoop G hole w) with ⟨y, hy⟩ | ⟨y, hy⟩
    · simp only [ContinuousMap.comp_apply, ← hy, hu, ContinuousMap.coe_mk]
      exact (congrFun hu₁ y).symm
    · simp only [ContinuousMap.comp_apply, ← hy, hu', ContinuousMap.coe_mk]
      exact (congrFun hu₂ y).symm
  have hid : q.comp (Surface.holeLoop G hole) = ContinuousMap.id Circle :=
    ContinuousMap.ext fun w => Surface.holeAngle_holeLoop G hole w
  obtain ⟨c, hc⟩ := (id_nullhomotopic ℝ).comp_left (u.comp (Surface.holeLoop G hole))
  rw [ContinuousMap.id_comp] at hc
  have key := Circle.degree_eq_of_homotopic
    ((ContinuousMap.Homotopic.refl (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle))).comp hc)
  rw [← hq, hid, Circle.degree_id, show (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle)).comp
    (ContinuousMap.const Circle c) = ContinuousMap.const Circle (Circle.exp c) from rfl,
    Circle.degree_const] at key
  exact one_ne_zero key

/-- A null-homotopic boundary curve would make the double two discs glued along their edges. -/
theorem not_null (i : Fin k) (z : Surface.standard G) :
    ¬ Surface.LoopHomotopic (x i).toFun fun _ => z := fun hnull => by
  by_cases hk : ∀ j, j = i
  · exact h.not_simplyConnectedSpace hk (h.simplyConnectedSpace_of_null hk hnull)
  · push Not at hk
    obtain ⟨j, hj⟩ := hk
    exact h.not_null_of_ne hj z hnull

/-- The loop of a boundary curve is not trivial in the double. -/
theorem periodLoop_ne_one (i : Fin k) : fromPath (Path.Homotopic.Quotient.mk
    (periodLoop (x i).contMDiff_toFun.continuous (x i).periodic)) ≠ 1 :=
  fun e => h.not_null i _ (loopHomotopic_const_of_periodLoop_eq_one _ _ e)

/-- What commutes with a boundary curve in the double is a power of it. -/
theorem mem_zpowers_of_commute (i : Fin k) {c : FundamentalGroup (Surface.standard G) (x i 0)}
    (hc : Commute c (fromPath (Path.Homotopic.Quotient.mk
      (periodLoop (x i).contMDiff_toFun.continuous (x i).periodic)))) :
    c ∈ Subgroup.zpowers (fromPath (Path.Homotopic.Quotient.mk
      (periodLoop (x i).contMDiff_toFun.continuous (x i).periodic))) := by
  have := h.compactSpace
  have hG := Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard G))
  let S₀ : Canon.ClosedOrientedManifold 2 :=
    { carrier := Surface.standard G, orientation := (Surface.standardOrientation G).toOther }
  have : ConnectedSpace S₀.carrier := hG.connectedSpace
  obtain ⟨φ, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType S₀
    (Surface.IsOfType.isSurfaceOfType hG)
  exact Canon.SimpleClosedCurve.mem_zpowers_of_commute (S := S₀) h.genus
    ((Canon.homTwoCard_congr φ.toHomeomorph).trans
      (Canon.StandardSurface.homTwoCard_surface G)) (x i) _ (fun _ => rfl)
    (h.periodLoop_ne_one i) hc

/-- A boundary curve is not conjugate to its inverse. -/
theorem ne_conj_inv (i : Fin k) (c : FundamentalGroup (Surface.standard G) (x i 0)) :
    c * fromPath (Path.Homotopic.Quotient.mk
      (periodLoop (x i).contMDiff_toFun.continuous (x i).periodic)) * c⁻¹ ≠
      (fromPath (Path.Homotopic.Quotient.mk
        (periodLoop (x i).contMDiff_toFun.continuous (x i).periodic)))⁻¹ := by
  have := h.compactSpace
  have hG := Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard G))
  have := hG.connectedSpace
  have := (Canon.isMulTorsionFree_and_noncommutingPairsFree_of_surface
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint)
    (Surface.standardOrientation G).toOther (x i 0)).1
  set g := fromPath (Path.Homotopic.Quotient.mk
    (periodLoop (x i).contMDiff_toFun.continuous (x i).periodic))
  have hg : g ≠ 1 := h.periodLoop_ne_one i
  intro e
  have h2 : Commute (c * c) g := by
    refine mul_inv_eq_iff_eq_mul.1 ?_
    calc c * c * g * (c * c)⁻¹ = c * (c * g * c⁻¹) * c⁻¹ := by group
      _ = c * g⁻¹ * c⁻¹ := by rw [e]
      _ = (c * g * c⁻¹)⁻¹ := by group
      _ = g := by rw [e, inv_inv]
  obtain ⟨m, hm : g ^ m = c * c⟩ := h.mem_zpowers_of_commute i h2
  have h3 : g ^ (m + m) = 1 := by
    have h4 : c * g ^ m * c⁻¹ = g ^ (-m) := by rw [← conj_zpow, e, inv_zpow, zpow_neg]
    rw [hm, show c * (c * c) * c⁻¹ = c * c by group, ← hm] at h4
    rw [zpow_add]
    nth_rewrite 1 [h4]
    rw [zpow_neg, inv_mul_cancel]
  have hm0 : m + m = 0 := (IsMulTorsionFree.zpow_eq_one_iff_right hg).1 h3
  have hc : c = 1 := by
    refine (pow_eq_one_iff_left (n := 2) two_ne_zero).1 ?_
    rw [pow_two, ← hm, show m = 0 by omega, zpow_zero]
  rw [hc, one_mul, inv_one, mul_one] at e
  exact hg ((pow_eq_one_iff_left (n := 2) two_ne_zero).1
    (by rw [pow_two]; nth_rewrite 1 [e]; exact inv_mul_cancel g))

/-- In the surface what commutes with a boundary loop is a power of it. -/
theorem eq_zpow_of_commute (i : Fin k) {c : FundamentalGroup P.carrier (a i 0)}
    (hc : Commute c (fromPath (Path.Homotopic.Quotient.mk
      (periodLoop (h.continuous_loop i) (h.periodic_loop i))))) :
    ∃ n : ℤ, c = fromPath (Path.Homotopic.Quotient.mk
      (periodLoop (h.continuous_loop i) (h.periodic_loop i))) ^ n := by
  obtain ⟨q, hq, -⟩ := exists_fold h.double
  set g := fromPath (Path.Homotopic.Quotient.mk
    (periodLoop (h.continuous_loop i) (h.periodic_loop i)))
  let j : C(P.carrier, Surface.standard G) := ⟨J₁, h.double.1.continuous⟩
  have hj : mapOfEq j (h.lift i 0) g = fromPath (Path.Homotopic.Quotient.mk
      (periodLoop (x i).contMDiff_toFun.continuous (x i).periodic)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => h.lift i t))
  obtain ⟨n, hn⟩ := h.mem_zpowers_of_commute i (hj ▸ hc.map (mapOfEq j (h.lift i 0)))
  refine ⟨n, ?_⟩
  have hleft : ∀ d, mapOfEq q (show q (x i 0) = a i 0 by rw [← h.lift, hq])
      (mapOfEq j (h.lift i 0) d) = d := fun d => by
    induction d using Path.Homotopic.Quotient.ind with | mk p => ?_
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hq (p t)))
  simp only at hn
  rw [← hleft c, ← hn, ← hj, ← map_zpow, hleft]

/-- Boundary curves freely homotopic in the surface up to direction are the same, with the same
direction. -/
theorem eq_of_loopHomotopic {i i' : Fin k} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hh : Surface.LoopHomotopic (a i) fun t => a i' (ε * t)) : i = i' ∧ ε = 1 := by
  obtain ⟨H, hH, h0, h1, hper⟩ := hh
  have hend : H (1, 0) = a i' 0 := (h1 0).trans (congrArg (a i') (mul_zero ε))
  let r : Path (a i 0) (a i' 0) :=
    ⟨⟨fun s => H (s, 0), hH.comp (continuous_subtype_val.prodMk continuous_const)⟩, h0 0, hend⟩
  let j : C(P.carrier, Surface.standard G) := ⟨J₁, h.double.1.continuous⟩
  let j' : C(P.carrier, Surface.standard G) := ⟨J₂, h.double.2.1.continuous⟩
  let r₁ : Path (x i 0) (x i' 0) :=
    (r.map j.continuous).cast (h.lift i 0).symm (h.lift i' 0).symm
  let r₂ : Path (x i 0) (x i' 0) :=
    (r.map j'.continuous).cast (h.lift₂ i 0).symm (h.lift₂ i' 0).symm
  let ρ := periodLoop (x i).contMDiff_toFun.continuous (x i).periodic
  have hc' : Continuous fun t : ℝ => x i' (ε * t) :=
    (x i').contMDiff_toFun.continuous.comp (continuous_const.mul continuous_id)
  have hp' : Periodic (fun t : ℝ => x i' (ε * t)) 1 := fun t => by
    rcases hε with rfl | rfl
    · simpa using (x i').periodic t
    · simpa [mul_add, sub_eq_add_neg] using ((x i').periodic.sub_eq (-t))
  let m : Path (x i' 0) (x i' 0) := (periodLoop hc' hp').cast (by simp) (by simp)
  have e₁ : (ρ.trans r₁).Homotopic (r₁.trans m) := loop_trans_track
    (H := J₁ ∘ H) (h.double.1.continuous.comp hH) (fun s t => congrArg J₁ (hper s t)) _ _ _
    (fun t => by simp [ρ, h0, h.lift]) (fun t => by simp [m, h1, h.lift]) fun s => rfl
  by_cases hii : i = i'
  · subst hii
    refine ⟨rfl, hε.resolve_right fun hneg => ?_⟩
    have hm : m = ρ.symm := Path.ext (funext fun t => by
      simp only [m, ρ, Path.cast_coe, periodLoop_apply, Path.symm_apply, comp_apply, hneg,
        unitInterval.coe_symm_eq]
      rw [← (x i).periodic (-1 * (t : ℝ))]
      ring_nf)
    refine h.ne_conj_inv i (fromPath (Path.Homotopic.Quotient.mk r₁)) ?_
    have e := Path.Homotopic.Quotient.eq.2 e₁
    rw [hm] at e
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e
    rw [mul_inv_eq_iff_eq_mul]
    exact e
  · exfalso
    have e₂ : (ρ.trans r₂).Homotopic (r₂.trans m) := loop_trans_track
      (H := J₂ ∘ H) (h.double.2.1.continuous.comp hH) (fun s t => congrArg J₂ (hper s t)) _ _ _
      (fun t => by simp [ρ, h0, h.lift₂]) (fun t => by simp [m, h1, h.lift₂]) fun s => rfl
    set δ := fromPath (Path.Homotopic.Quotient.mk (r₁.trans r₂.symm))
    have hcomm : Commute δ (fromPath (Path.Homotopic.Quotient.mk ρ)) := by
      have q₁ := Path.Homotopic.Quotient.eq.2 e₁
      have q₂ := Path.Homotopic.Quotient.eq.2 e₂
      simp only [Path.Homotopic.Quotient.mk_trans] at q₁ q₂
      show (Path.Homotopic.Quotient.mk ρ).trans (.mk (r₁.trans r₂.symm)) =
        (Path.Homotopic.Quotient.mk (r₁.trans r₂.symm)).trans (.mk ρ)
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [← Path.Homotopic.Quotient.trans_assoc, q₁]
      have q₃ : (Path.Homotopic.Quotient.mk m).trans (Path.Homotopic.Quotient.mk r₂).symm =
          (Path.Homotopic.Quotient.mk r₂).symm.trans (.mk ρ) := by
        have := congrArg (fun z => ((Path.Homotopic.Quotient.mk r₂).symm.trans z).trans
          (Path.Homotopic.Quotient.mk r₂).symm) q₂
        simpa [Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk r₂).symm
            (Path.Homotopic.Quotient.mk r₂)] using this.symm
      rw [Path.Homotopic.Quotient.trans_assoc, q₃, Path.Homotopic.Quotient.trans_assoc]
    obtain ⟨q, hq, hq'⟩ := exists_fold h.double
    have hfix : ∀ t, J₁ (q (x i t)) = x i t := fun t => by rw [← h.lift, hq]
    have hone : δ = 1 := by
      obtain ⟨n, hn⟩ := h.mem_zpowers_of_commute i hcomm
      have hρ : mapOfEq (j.comp q) (hfix 0) (fromPath (Path.Homotopic.Quotient.mk ρ)) =
          fromPath (Path.Homotopic.Quotient.mk ρ) := by
        rw [FundamentalGroup.mapOfEq_apply]
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hfix t))
      have hδ : mapOfEq (j.comp q) (hfix 0) δ = 1 := by
        rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.one_def]
        refine (congrArg Path.Homotopic.Quotient.mk
          (show _ = r₁.trans r₁.symm from Path.ext (funext fun t => ?_))).trans ?_
        · simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply]
          split_ifs <;> simp [r₁, r₂, j, j', hq, hq']
        · simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      simp only at hn
      rw [← hn, map_zpow, hρ, hn] at hδ
      exact hδ
    refine not_homotopic_copy h.double
      (A := range (a i)) (B := ⋃ l : {l // l ≠ i}, range (a l.1))
      ((h.periodic_loop i).compact_of_continuous one_ne_zero (h.continuous_loop i)).isClosed
      (isClosed_iUnion_of_finite fun l =>
        ((h.periodic_loop l).compact_of_continuous one_ne_zero (h.continuous_loop l)).isClosed)
      (disjoint_iUnion_right.2 fun l => h.disjoint_loop (Ne.symm l.2))
      (by
        rw [boundary_eq, ← h.cover]
        refine Subset.antisymm (iUnion_subset fun l => ?_) (union_subset (subset_iUnion (fun l =>
          range (a l)) i) (iUnion_subset fun l => subset_iUnion (fun l => range (a l)) l.1))
        by_cases hl : l = i
        · exact hl ▸ subset_union_left
        · exact (subset_iUnion (fun l : {l // l ≠ i} => range (a l.1)) ⟨l, hl⟩).trans
            subset_union_right)
      r ⟨0, rfl⟩ (mem_iUnion.2 ⟨⟨i', Ne.symm hii⟩, 0, rfl⟩) ?_
    have hr : r₁.Homotopic r₂ := Path.Homotopic.Quotient.eq.1 (by
      have e := congrArg (fun z => Path.Homotopic.Quotient.trans z
        (Path.Homotopic.Quotient.mk r₂)) (show _ = Path.Homotopic.Quotient.refl _ from hone)
      simpa [δ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc] using e)
    exact Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl) hr

/-- Distinct boundary curves are not freely homotopic in the double. -/
theorem not_isHomotopicTo {i i' : Fin k} (hne : i ≠ i') : ¬ (x i).IsHomotopicTo (x i') := by
  rintro ⟨ε, hε, hh⟩
  obtain ⟨q, hq, -⟩ := exists_fold h.double
  refine hne (h.eq_of_loopHomotopic hε ?_).1
  have := hh.comp q.continuous
  simpa only [comp_def, ← h.lift, hq] using this

end IsCutDouble

end NormalSurfaces.Conjugacy
