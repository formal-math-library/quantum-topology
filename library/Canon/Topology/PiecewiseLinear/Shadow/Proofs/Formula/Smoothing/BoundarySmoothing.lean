/-
The oriented smoothing of the boundary of a combinatorial 4-manifold in finite dimension.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.BoundarySmoothing
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Smoothing.BoundaryLinks
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Smoothing.ListedOrientation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Smoothing.VertexFans
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Oriented smoothings of the boundary of a 4-manifold

The boundary of an oriented combinatorial 4-manifold has positive fans at its vertices, so it is
a manifold with vertex maps, and these give a smooth structure in which the tetrahedra are smooth.
A tetrahedron is positive when its listing after an apex is, and the vertex maps follow these
signs, so one orientation of the manifold makes the identity an oriented smoothing.

## Main results

* `Geometry.SimplicialComplex.Orientation.exists_isBoundarySmoothing_of_finiteDimensional`
-/

noncomputable section

open Set Filter Topology Function Module Canon Canon.TriangleSurface
open scoped Manifold ContDiff

namespace Manifold3

/-- The determinant in the standard basis is the triple product of the coordinates. -/
theorem stdBasis_det_eq_tripleProduct (y : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    stdBasis.det y =
      tripleProduct (WithLp.ofLp (y 0)) (WithLp.ofLp (y 1)) (WithLp.ofLp (y 2)) := by
  rw [Basis.det_apply, Matrix.det_fin_three, tripleProduct_eq]
  simp [stdBasis, Basis.toMatrix_apply]
  ring

/-- Exchanging two of four points reverses the determinant of their differences. -/
theorem stdBasis_det_sub_comp_swap (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) {j : Fin 4}
    (hj : j ≠ 0) :
    (stdBasis.det fun i => x (Equiv.swap 0 j i.succ) - x (Equiv.swap 0 j 0)) =
      -stdBasis.det fun i => x i.succ - x 0 := by
  simp only [stdBasis_det_eq_tripleProduct, tripleProduct_eq]
  fin_cases j <;> first | exact absurd rfl hj | (simp [Equiv.swap_apply_def]; ring)

end Manifold3

namespace Geometry.SimplicialComplex.Orientation

open Manifold3 Manifold3.Weights

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} (oW : W.Orientation 4)

omit oW in
/-- A listed tetrahedron of the boundary has one apex. -/
theorem exists_apex {u : Fin 4 → E} (hu : (W.boundary 4).IsOrderedFace u) :
    ∃ a, W.IsOrderedFace (Fin.cons a u : Fin 5 → E) ∧
      ∀ a', W.IsOrderedFace (Fin.cons a' u : Fin 5 → E) → a' = a := by
  have hcard : (Finset.univ.image u).card = 4 := by
    rw [Finset.card_image_of_injective _ hu.1, Finset.card_univ, Fintype.card_fin]
  obtain ⟨-, w, ⟨hw, huw, hwc⟩, huniq⟩ := (mem_boundary_iff_free hcard).1 hu.2
  obtain ⟨a, haw, hau⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.image u).card < w.card by omega)
  have himg : ∀ b, Finset.univ.image (Fin.cons b u : Fin 5 → E) =
      insert b (Finset.univ.image u) := fun b => by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have hinj : ∀ {b}, b ∉ Finset.univ.image u → Injective (Fin.cons b u : Fin 5 → E) := fun hb =>
    Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hb (hi ▸ Finset.mem_image_of_mem u
      (Finset.mem_univ i)), hu.1⟩
  have hweq : insert a (Finset.univ.image u) = w :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset haw huw)
      (by rw [Finset.card_insert_of_notMem hau]; omega)
  refine ⟨a, ⟨hinj hau, by rw [himg, hweq]; exact hw⟩, fun a' ha' => ?_⟩
  obtain ⟨hinj', hf⟩ := ha'
  have hau' : a' ∉ Finset.univ.image u := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact (Fin.cons_injective_iff.1 hinj').1 ⟨i, hi⟩
  rw [himg] at hf
  have hw' := huniq (insert a' (Finset.univ.image u))
    ⟨hf, Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem hau', hcard]⟩
  rw [← hweq] at hw'
  have : a' ∈ insert a (Finset.univ.image u) := hw' ▸ Finset.mem_insert_self a' _
  exact (Finset.mem_insert.1 this).resolve_right hau'

/-- A listed tetrahedron of the boundary is positive when its listing after an apex is. -/
def boundaryPos (u : Fin 4 → E) : Prop :=
  ∃ a, oW.toFun (Fin.cons a u : Fin 5 → E) = 1

variable {oW}

/-- Every apex decides the sign of a listed tetrahedron of the boundary. -/
theorem boundaryPos_iff {a : E} {u : Fin 4 → E} (hu : (W.boundary 4).IsOrderedFace u)
    (ha : W.IsOrderedFace (Fin.cons a u : Fin 5 → E)) :
    oW.boundaryPos u ↔ oW.toFun (Fin.cons a u : Fin 5 → E) = 1 := by
  obtain ⟨a₀, -, huniq⟩ := exists_apex hu
  refine ⟨fun ⟨a', ha'⟩ => ?_, fun h => ⟨a, h⟩⟩
  rwa [huniq a ha, ← huniq a' (oW.isOrderedFace_of_eq_one ha')]

/-- Exchanging two vertices changes the sign of a listed tetrahedron of the boundary. -/
theorem boundaryPos_comp_swap {u : Fin 4 → E} (hu : (W.boundary 4).IsOrderedFace u) {j : Fin 4}
    (hj : j ≠ 0) : oW.boundaryPos (u ∘ Equiv.swap 0 j) ↔ ¬ oW.boundaryPos u := by
  obtain ⟨a, ha, -⟩ := exists_apex hu
  have hu' : (W.boundary 4).IsOrderedFace (u ∘ Equiv.swap 0 j) :=
    ⟨hu.1.comp (Equiv.injective _), by
      rw [← Finset.image_image, Finset.image_univ_equiv]; exact hu.2⟩
  have hcons : (Fin.cons a (u ∘ Equiv.swap 0 j) : Fin 5 → E) =
      (Fin.cons a u : Fin 5 → E) ∘ Equiv.swap (Fin.succ 0) j.succ := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [Fin.cons_zero, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm, Fin.cons_zero]
    · rw [Fin.cons_succ, Function.comp_apply, Function.comp_apply,
        (Fin.succ_injective 4).swap_apply, Fin.cons_succ]
  have hne : Fin.succ (0 : Fin 4) ≠ j.succ := fun e => hj (Fin.succ_injective 4 e).symm
  have hsign := oW.toFun_comp_swap (Fin.cons a u : Fin 5 → E) hne
  rw [← hcons] at hsign
  have ha' : W.IsOrderedFace (Fin.cons a (u ∘ Equiv.swap 0 j) : Fin 5 → E) := by_contra fun hn => by
    rw [oW.toFun_eq_zero _ hn] at hsign
    rcases oW.toFun_eq_one_or _ ha with e | e <;> rw [e] at hsign <;> norm_num at hsign
  rw [boundaryPos_iff hu' ha', boundaryPos_iff hu ha, hsign]
  rcases oW.toFun_eq_one_or _ ha with e | e <;> simp [e]

/-- The vertex map of a fan follows the signs of the listings that begin at its vertex. -/
theorem boundaryPos_iff_of_fan (hW : W.IsCombinatorialManifoldWithBoundary 4) {v : E}
    {P : E → Fin 3 → ℝ} (hS : IsOrientedSphere (fanTriangles hW.1 v) (oW.fanPos v))
    (hP : IsPositiveFan (fanTriangles hW.1 v) (oW.fanPos v) P) {u : Fin 4 → E}
    (hu : (W.boundary 4).IsOrderedFace u) (hu0 : u 0 = v) :
    (oW.boundaryPos u →
      0 < stdBasis.det fun i => fanValue P v (u i.succ) - fanValue P v (u 0)) ∧
    (¬ oW.boundaryPos u →
      (stdBasis.det fun i => fanValue P v (u i.succ) - fanValue P v (u 0)) < 0) := by
  subst hu0
  have hne : ∀ i : Fin 3, u i.succ ≠ u 0 := fun i e => Fin.succ_ne_zero i (hu.1 e)
  simp only [fanValue_self, sub_zero, fanValue_of_ne P (hne _), stdBasis_det_eq_tripleProduct]
  have ht : ({u 1, u 2, u 3} : Finset E) ∈ fanTriangles hW.1 (u 0) := by
    rw [mem_fanTriangles]
    refine ⟨by simp [hu.1.eq_iff], Finset.card_eq_three.2 ⟨_, _, _, hu.1.ne (by decide),
      hu.1.ne (by decide), hu.1.ne (by decide), rfl⟩, ?_⟩
    convert hu.2 using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have hpos : oW.boundaryPos u ↔ oW.fanPos (u 0) (u 1) (u 2) (u 3) := by
    refine exists_congr fun w => ?_
    rw [show (Fin.cons w u : Fin 5 → E) = ![w, u 0, u 1, u 2, u 3] by
      funext i; fin_cases i <;> rfl]
  rw [hpos]
  refine ⟨hP _ _ _ ht, fun hn => ?_⟩
  show tripleProduct (P (u 1)) (P (u 2)) (P (u 3)) < 0
  have h' := hP _ _ _ (by rwa [Finset.insert_comm]) ((hS.coherent.swap _ _ _ ht).2 hn)
  rw [tripleProduct_swap] at h'
  linarith

variable [FiniteDimensional ℝ E]

/-- The boundary of an oriented combinatorial 4-manifold in finite dimension has an oriented
smoothing. -/
theorem exists_isBoundarySmoothing_of_finiteDimensional (oW : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (h : (W.boundary 4).space ≃ₜ M), oW.IsBoundarySmoothing h o := by
  classical
  set L := W.boundary 4
  have hLf : L.faces.Finite := finite_boundary hW.1 4
  rcases isEmpty_or_nonempty L.space with hM | hM
  · let cs := ChartedSpace.empty (EuclideanSpace ℝ (Fin 3)) L.space
    refine ⟨L.space, inferInstance, cs,
      isManifold_of_contDiffOn (𝓡 3) ∞ L.space fun e e' he => he.elim,
      ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, Homeomorph.refl _,
      ⟨finrank_euclideanSpace_fin, fun a u _ _ x => isEmptyElim x⟩⟩
  have : CompactSpace L.space :=
    isCompact_iff_compactSpace.1 (isCompact_space_of_finite_faces hLf)
  let f : E → L.space := fun x => if hx : x ∈ L.space then ⟨x, hx⟩ else Classical.arbitrary _
  have hf : ∀ {x} (hx : x ∈ L.space), f x = ⟨x, hx⟩ := fun hx => dif_pos hx
  obtain ⟨Wt, hWf, hWw⟩ := exists_weights (K := L) (f := f)
    ⟨mapsTo_univ _ _, fun x hx y hy e => by
      rw [hf hx, hf hy] at e
      exact congrArg Subtype.val e, fun p _ => ⟨p, p.2, hf p.2⟩⟩
    (fun s hs => IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.congr fun x hx => by
      simp [hf (L.convexHull_subset_space hs hx)]))
    (fun C _ => hLf.subset fun s hs => hs.1)
  have hlist : ∀ {u : Fin 4 → E}, Wt.IsListing u ↔ L.IsOrderedFace u := by
    intro u
    rw [IsListing, hWf]
    rfl
  have hfan : ∀ v, {v} ∈ Wt.faces → ∃ P, Wt.IsFanAt v (fanTriangles hW.1 v) (oW.fanPos v) P := by
    intro v hv
    have hS := oW.isOrientedSphere_fanTriangles hW (hWf ▸ hv)
    obtain ⟨P, hP, hone⟩ := hS.exists_isPositiveFan
    refine ⟨P, hS, hP, hone, fun u hu => ((mem_fanTriangles hW.1).1 hu).1, fun u hu => hWf ▸
      ((mem_fanTriangles hW.1).1 hu).2.2, fun s hs hvs => ?_⟩
    obtain ⟨-, t, ht, hst, htc, hfree⟩ := hWf ▸ hs
    refine ⟨t.erase v, (mem_fanTriangles hW.1).2 ⟨Finset.notMem_erase v t, ?_, ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem (hst hvs), htc]
    · rw [Finset.insert_erase (hst hvs), mem_boundary_iff_free htc]
      exact ⟨ht, hfree⟩
    · rwa [Finset.insert_erase (hst hvs)]
  obtain ⟨cs₀, P, hP⟩ := exists_vertexMaps_of_fans _ _ hfan
  have hpos : ∀ u, Wt.IsListing u → ∀ v ∈ Finset.univ.image u, (oW.boundaryPos u ↔
      0 < stdBasis.det fun i => P.pos v (u i.succ) - P.pos v (u 0)) := by
    intro u hu v hv
    have huL := hlist.1 hu
    obtain ⟨Q, hQ, hPQ⟩ := hP v (Wt.mono _ hu.2 _ (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))
    rw [hPQ]
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    by_cases hj : j = 0
    · subst hj
      have h := boundaryPos_iff_of_fan hW hQ.sphere hQ.fan huL rfl
      exact ⟨h.1, fun hp => by_contra fun hn => (h.2 hn).not_gt hp⟩
    have hu' : L.IsOrderedFace (u ∘ Equiv.swap 0 j) := ⟨huL.1.comp (Equiv.injective _), by
      rw [← Finset.image_image, Finset.image_univ_equiv]; exact huL.2⟩
    have h := boundaryPos_iff_of_fan hW hQ.sphere hQ.fan hu' (by simp)
    rw [boundaryPos_comp_swap huL hj, not_not,
      show (stdBasis.det fun i => fanValue Q (u j) ((u ∘ Equiv.swap 0 j) i.succ) -
          fanValue Q (u j) ((u ∘ Equiv.swap 0 j) 0)) = _ from
        stdBasis_det_sub_comp_swap (fun k => fanValue Q (u j) (u k)) hj, neg_pos, neg_lt_zero] at h
    exact ⟨h.2, fun hp => by_contra fun hn => (h.1 hn).not_gt hp⟩
  obtain ⟨cs, hcs, hvert, hchart⟩ := P.exists_smoothStructure fun _ => 1
  let := cs
  obtain ⟨o, ho⟩ := P.exists_listedOrientation oW.boundaryPos hpos
    (fun p => (hchart p).imp fun φ h => ⟨h.1, h.2.1, h.2.2.1⟩) hvert
  refine ⟨L.space, inferInstance, cs, hcs, o, Homeomorph.refl _, finrank_euclideanSpace_fin,
    fun a u hu ha x hx => ?_⟩
  have huW := hlist.2 hu
  set t := Finset.univ.image u
  have ht : t ∈ L.faces := hu.2
  have htu : (t : Set E) = range u := by simp [t]
  obtain ⟨A, hA, -⟩ := exists_affineWeights ht
  have hfx : f (x : E) = x := hf x.2
  obtain ⟨hwt, hxt⟩ := wt_eq_affineWeights hWw ht hA (y := (x : E)) (htu ▸ hx)
  rw [hfx] at hwt hxt
  obtain ⟨φ, hφ, hxφ, hreg, -⟩ := hchart x
  have hreg' : Wt.IsRegularAt (chartAt (EuclideanSpace ℝ (Fin 3)) x) x :=
    hreg.of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x)) hxφ (mem_chart_source _ x)
  obtain ⟨G, hG, -⟩ := exists_frame huW hxt hreg'
  obtain ⟨b, hb, hbo⟩ := ho x u huW hxt G hG
  obtain ⟨O, hO, hOeq⟩ : ∃ O ∈ 𝓝 (x : E), ∀ y : L.space, (y : E) ∈ O → y ∈ Wt.closedFace t →
      y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source ∧
        chartAt (EuclideanSpace ℝ (Fin 3)) x y = G (Wt.wt t y) := by
    have h := (eventually_nhdsWithin_iff.1 hG.eq).and
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).open_source.mem_nhds (mem_chart_source _ x))
    rw [nhds_subtype, eventually_comap] at h
    exact ⟨_, h, fun y hy hyt => ⟨(hy y rfl).2, (hy y rfl).1 hyt⟩⟩
  have hAc : Tendsto A (𝓝 (x : E)) (𝓝 (Wt.wt t x)) := hwt ▸ A.continuous.tendsto _
  refine ⟨G ∘ A, _, inter_mem hO (hAc.eventually hG.smooth), fun y hy =>
      ((show ContDiffAt ℝ ∞ G (A y) from hy.2).comp y
      A.contDiff.contDiffAt).contDiffWithinAt, fun y hy => ?_, b, fun i => ?_, ?_⟩
  · obtain ⟨hwy, hyt⟩ := wt_eq_affineWeights hWw ht hA (y := (y : E)) (htu ▸ hy.2)
    rw [hf y.2] at hwy hyt
    obtain ⟨h1, h2⟩ := hOeq y hy.1.1 hyt
    refine ⟨by simpa using h1, ?_⟩
    simp only [Function.comp_apply, Homeomorph.refl_apply, id_eq]
    rw [← hwy, ← h2]
    simp
  · have hvert' : ∀ z : Fin 4, ∀ k : t, A (u z) k = if (k : E) = u z then 1 else 0 := fun z k => by
      rw [hA (u z) (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem u
        (Finset.mem_univ z)))) k]
      have h := bary_eq (K := L) (t := {u z}) (L.down_closed ht (by simp [t])
        (Finset.singleton_nonempty _)) (w := fun _ => 1) (fun _ _ => zero_le_one) (by simp) (k : E)
      simpa using h
    have hedge : ∀ j : Fin 3, A.contLinear (u j.succ - u 0) = edge t u j := fun j => by
      rw [← vsub_eq_sub, A.contLinear_map_vsub]
      funext k
      simp [edge, hvert']
    refine (hb i).trans ?_
    rw [fderiv_comp _ (by
        rw [← hwt]; exact hG.smooth.self_of_nhds.differentiableAt (by simp)) A.differentiableAt,
      A.fderiv, ContinuousLinearMap.comp_apply, hedge, hwt]
  · exact hbo.trans (if_congr (boundaryPos_iff hu ha) rfl rfl)

end Geometry.SimplicialComplex.Orientation
