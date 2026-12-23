import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Piecewise affine coordinates on a closed star

A finite cone of simplices whose open star of the apex is a 3-manifold with boundary is doubled
along its base.  The double is a topological 3-manifold with boundary, so the link of the apex is
a sphere or a disc of triangles, and the closed star, shrunk to half of itself, has an injective
piecewise affine map to the closed half-space, which tells the boundary.

## Main results

* `Manifold3.exists_injOn_closedStar`
* `Manifold3.mem_manifoldBoundary_of_openFace`
-/

noncomputable section

open Set Filter Topology
open Geometry (SimplicialComplex)
open Canon

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : SimplicialComplex ℝ E}
  {v : E}

/-- Lifting of a vertex to the double: the apex goes to height `σ`, the others stay. -/
def poleLift (v : E) (σ : ℝ) (u : E) : E × ℝ := by
  classical exact (u, if u = v then σ else 0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem poleLift_fst (v : E) (σ : ℝ) (u : E) : (poleLift v σ u).1 = u := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem poleLift_injective (v : E) (σ : ℝ) : Function.Injective (poleLift v σ) :=
  fun _ _ h => congrArg Prod.fst h

/-- The hull of a lifted simplex is the graph over it of a multiple of the weight of the apex. -/
theorem mem_convexHull_poleLift {s : Finset E} (hs : s ∈ S.faces) {σ : ℝ} {x : E × ℝ} :
    x ∈ convexHull ℝ (poleLift v σ '' (s : Set E)) ↔
      x.1 ∈ convexHull ℝ (s : Set E) ∧ x.2 = σ * bary S v x.1 := by
  classical
  rw [← Finset.coe_image, Finset.mem_convexHull']
  have hsum : ∀ w : E → ℝ, ∑ u ∈ s, w u • poleLift v σ u =
      (∑ u ∈ s, w u • u, σ * if v ∈ s then w v else 0) := fun w => by
    refine Prod.ext (by simp [Prod.fst_sum, poleLift]) ?_
    simp [Prod.snd_sum, poleLift, mul_comm, mul_ite]
  constructor
  · rintro ⟨w, hw, hw1, rfl⟩
    rw [Finset.sum_image (poleLift_injective v σ).injOn] at hw1 ⊢
    rw [hsum fun u => w (poleLift v σ u)]
    refine ⟨Finset.mem_convexHull'.2 ⟨_, fun u hu => hw _ (Finset.mem_image_of_mem _ hu), hw1, rfl⟩,
      ?_⟩
    simp only [bary_eq hs (fun u hu => hw _ (Finset.mem_image_of_mem _ hu)) hw1 v]
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.1 h1
    refine ⟨fun p => w p.1, fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      exact hw u hu
    · rw [Finset.sum_image (poleLift_injective v σ).injOn]
      exact hw1
    · rw [Finset.sum_image (poleLift_injective v σ).injOn]
      simp only [poleLift_fst]
      rw [hsum]
      exact Prod.ext hwx (by rw [h2, ← hwx, bary_eq hs hw hw1])

/-- The double of a complex along the faces without the vertex `v`: two copies of each face, the
apex lifted to the heights one and minus one. -/
def suspension (S : SimplicialComplex ℝ E) (v : E) : SimplicialComplex ℝ (E × ℝ) where
  faces := by
    classical exact {F | ∃ s ∈ S.faces, ∃ σ ∈ ({1, -1} : Set ℝ), F = s.image (poleLift v σ)}
  isRelLowerSet_faces := by
    classical
    rintro _ ⟨s, hs, σ, hσ, rfl⟩
    refine ⟨(S.nonempty_of_mem_faces hs).image _, fun G hG hGne => ?_⟩
    have h : (s.filter fun u => poleLift v σ u ∈ G).image (poleLift v σ) = G := by
      ext p
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨u, hu, he⟩ => he ▸ hu.2, fun hp => ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hG hp)
      exact ⟨u, ⟨hu, hp⟩, rfl⟩
    exact ⟨_, S.down_closed hs (Finset.filter_subset _ _)
      (Finset.image_nonempty.1 (h.symm ▸ hGne)), σ, hσ, h.symm⟩
  indep := by
    classical
    rintro _ ⟨s, hs, σ, -, rfl⟩
    let g : (↑(s.image (poleLift v σ)) : Set (E × ℝ)) → s := fun p => ⟨p.1.1, by
      obtain ⟨u, hu, he⟩ := Finset.mem_image.1 (Finset.mem_coe.1 p.2)
      exact he ▸ hu⟩
    refine AffineIndependent.of_comp (LinearMap.fst ℝ E ℝ).toAffineMap ?_
    exact (S.indep hs).comp_embedding ⟨g, fun p p' h => by
      obtain ⟨u, -, hp⟩ := Finset.mem_image.1 (Finset.mem_coe.1 p.2)
      obtain ⟨u', -, hp'⟩ := Finset.mem_image.1 (Finset.mem_coe.1 p'.2)
      have h' : p.1.1 = p'.1.1 := congrArg Subtype.val h
      rw [← hp, ← hp'] at h'
      exact Subtype.ext (hp ▸ hp' ▸ congrArg (poleLift v σ) (h' : u = u'))⟩
  inter_subset_convexHull := by
    classical
    rintro _ _ ⟨s, hs, σ, hσ, rfl⟩ ⟨s', hs', σ', hσ', rfl⟩ x ⟨hx, hx'⟩
    rw [Finset.coe_image] at hx hx'
    obtain ⟨h1, h2⟩ := (mem_convexHull_poleLift hs).1 hx
    obtain ⟨h1', h2'⟩ := (mem_convexHull_poleLift hs').1 hx'
    -- a common simplex on which the two lifts agree
    obtain ⟨r, hr, hrs, hrs', hlift, hxr⟩ : ∃ r ∈ S.faces, r ⊆ s ∧ r ⊆ s' ∧
        (∀ u ∈ r, poleLift v σ u = poleLift v σ' u) ∧ x.1 ∈ convexHull ℝ (r : Set E) := by
      have hxc := S.inter_subset_convexHull hs hs' ⟨h1, h1'⟩
      rw [← Finset.coe_inter] at hxc
      obtain ⟨r₀, hr₀, hr₀ne, hxr₀⟩ := exists_mem_openFace hxc
      refine ⟨r₀, S.down_closed hs (hr₀.trans Finset.inter_subset_left) hr₀ne,
        hr₀.trans Finset.inter_subset_left, hr₀.trans Finset.inter_subset_right, fun u hu => ?_,
        openFace_subset_convexHull _ hxr₀⟩
      by_cases huv : u = v
      · obtain ⟨w, hw, hw1, hwx⟩ := hxr₀
        have hb : 0 < bary S v x.1 := by
          rw [← hwx, bary_eq_of_pos (S.down_closed hs (hr₀.trans Finset.inter_subset_left) hr₀ne)
            hw hw1, if_pos (huv ▸ hu)]
          exact hw v (huv ▸ hu)
        rw [mul_right_cancel₀ hb.ne' (h2.symm.trans h2')]
      · simp [poleLift, huv]
    refine convexHull_mono ?_ ((mem_convexHull_poleLift hr (σ := σ)).2 ⟨hxr, h2⟩)
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩ <;> rw [Finset.coe_image]
    · exact mem_image_of_mem _ (Finset.mem_coe.2 (hrs hu))
    · exact hlift u hu ▸ mem_image_of_mem _ (Finset.mem_coe.2 (hrs' hu))

theorem mem_space_suspension {x : E × ℝ} :
    x ∈ (suspension S v).space ↔ x.1 ∈ S.space ∧ |x.2| = bary S v x.1 := by
  classical
  simp only [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, σ, hσ, rfl⟩, hx⟩
    rw [Finset.coe_image, mem_convexHull_poleLift hs] at hx
    refine ⟨⟨s, hs, hx.1⟩, ?_⟩
    rw [hx.2, abs_mul, abs_of_nonneg ((bary_spec hs hx.1).1 v)]
    rcases hσ with rfl | rfl <;> simp
  · rintro ⟨⟨s, hs, hx⟩, hb⟩
    rcases le_or_gt 0 x.2 with h | h
    · exact ⟨_, ⟨s, hs, 1, by simp, rfl⟩, by
        rw [Finset.coe_image, mem_convexHull_poleLift hs, ← hb, abs_of_nonneg h, one_mul]
        exact ⟨hx, rfl⟩⟩
    · exact ⟨_, ⟨s, hs, -1, by simp, rfl⟩, by
        rw [Finset.coe_image, mem_convexHull_poleLift hs, ← hb, abs_of_neg h]
        exact ⟨hx, by ring⟩⟩

theorem finite_suspension (hS : S.faces.Finite) : (suspension S v).faces.Finite := by
  classical
  refine ((hS.image fun s => s.image (poleLift v 1)).union
    (hS.image fun s => s.image (poleLift v (-1)))).subset ?_
  rintro _ ⟨s, hs, σ, hσ, rfl⟩
  rcases hσ with rfl | rfl
  exacts [Or.inl ⟨s, hs, rfl⟩, Or.inr ⟨s, hs, rfl⟩]

/-- A point moved along its ray from the apex stays in the cone while its distance from the apex,
measured by the other weights, does not pass one. -/
theorem ray_mem_space (hcone : ∀ s ∈ S.faces, ∃ t ∈ S.faces, s ⊆ t ∧ v ∈ t)
    {a : E}
    (ha : a ∈ S.space) {c : ℝ} (hc : 0 ≤ c) (hc1 : c * (1 - bary S v a) ≤ 1) :
    v + c • (a - v) ∈ S.space ∧ 1 - bary S v (v + c • (a - v)) = c * (1 - bary S v a) := by
  classical
  obtain ⟨s, hs, has⟩ := SimplicialComplex.mem_space_iff.1 ha
  obtain ⟨t, hs', hst, hvt⟩ := hcone s hs
  obtain ⟨hw, -, hw1, hwa⟩ := bary_spec hs' (convexHull_mono (Finset.coe_subset.2 hst) has)
  let w : E → ℝ := fun u => c * bary S u a + if u = v then 1 - c else 0
  have h0 : ∀ u ∈ t, 0 ≤ w u := fun u _ => by
    simp only [w]
    split_ifs with h
    · subst h
      linarith
    · simpa using mul_nonneg hc (hw u)
  have h1 : ∑ u ∈ t, w u = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, Finset.sum_ite_eq' t, if_pos hvt]
    ring
  have hx : ∑ u ∈ t, w u • u = v + c • (a - v) := by
    simp only [w, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hwa, ite_smul,
      zero_smul, Finset.sum_ite_eq' t, if_pos hvt, sub_smul, one_smul, smul_sub]
    abel
  refine ⟨hx ▸ S.convexHull_subset_space hs' (Finset.mem_convexHull'.2 ⟨w, h0, h1, rfl⟩), ?_⟩
  rw [← hx, bary_eq hs' h0 h1, if_pos hvt]
  simp only [w, if_pos]
  ring

/-- Mutually inverse continuous maps between open parts of two spaces form a partial
homeomorphism. -/
theorem exists_openPartialHomeomorph_of_inverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {U : Set X} {U' : Set Y} (hU : IsOpen U)
    (hU' : IsOpen U') (f : U → U') (g : U' → U) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (x : U) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = U ∧ ∀ y : U, e y = f y := by
  let e : U ≃ₜ U' := ⟨⟨f, g, hgf, hfg⟩, hf, hg⟩
  let cU := (⟨U, hU⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe ⟨x⟩
  let cU' := (⟨U', hU'⟩ : TopologicalSpace.Opens Y).openPartialHomeomorphSubtypeCoe ⟨f x⟩
  refine ⟨(cU.symm.trans e.toOpenPartialHomeomorph).trans cU', ?_, fun y => ?_⟩
  · simp [cU, cU']
  · show cU' (e (cU.symm (cU y))) = f y
    rw [cU.left_inv (mem_univ _)]
    rfl

variable [FiniteDimensional ℝ E]

/-- Off the base a copy of the open star is carried onto the open star by the projection. -/
theorem exists_poleProjection (hS : S.faces.Finite) {σ : ℝ} (hσ1 : |σ| = 1)
    {x : (suspension S v).space} (hσx : 0 < σ * (x : E × ℝ).2) :
    ∃ e : OpenPartialHomeomorph (suspension S v).space S.space,
      e.source = {y : (suspension S v).space | 0 < σ * (y : E × ℝ).2} ∧
      ∀ y ∈ e.source, (e y : E) = (y : E × ℝ).1 := by
  classical
  have hβ : Continuous fun a : S.space => bary S v (a : E) := continuous_bary hS v
  have habs : ∀ y : (suspension S v).space, |(y : E × ℝ).2| = bary S v (y : E × ℝ).1 := fun y =>
    (mem_space_suspension.1 y.2).2
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ1, one_mul]
  let U : Set (suspension S v).space := {y | 0 < σ * (y : E × ℝ).2}
  let U' : Set S.space := {a | 0 < bary S v (a : E)}
  have hsign : ∀ y : U, bary S v (y.1 : E × ℝ).1 = σ * (y.1 : E × ℝ).2 := fun y => by
    rw [← habs y.1, ← abs_of_pos (show 0 < σ * (y.1 : E × ℝ).2 from y.2), abs_mul, hσ1, one_mul]
  obtain ⟨e, hes, hef⟩ := exists_openPartialHomeomorph_of_inverse (U := U) (U' := U')
    (isOpen_lt continuous_const (continuous_const.mul
      (continuous_snd.comp continuous_subtype_val))) (isOpen_lt continuous_const hβ)
    (fun y => ⟨⟨(y.1 : E × ℝ).1, (mem_space_suspension.1 y.1.2).1⟩,
      show 0 < bary S v (y.1 : E × ℝ).1 by rw [hsign y]; exact y.2⟩)
    (fun a => ⟨⟨((a.1 : E), σ * bary S v (a.1 : E)), mem_space_suspension.2 ⟨a.1.2, by
      rw [abs_mul, hσ1, one_mul, abs_of_pos a.2]⟩⟩, show 0 < σ * (σ * bary S v (a.1 : E)) by
      rw [← mul_assoc, hσσ, one_mul]; exact a.2⟩)
    (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      _).subtype_mk _)
    ((Continuous.subtype_mk ((continuous_subtype_val.comp continuous_subtype_val).prodMk
      (continuous_const.mul (hβ.comp continuous_subtype_val))) _).subtype_mk _)
    (fun y => Subtype.ext (Subtype.ext (Prod.ext rfl (by
      show σ * bary S v (y.1 : E × ℝ).1 = _
      rw [hsign y, ← mul_assoc, hσσ, one_mul]))))
    (fun a => rfl) ⟨x, hσx⟩
  exact ⟨e, hes, fun y hy => by rw [show e y = _ from hef ⟨y, hes.subset hy⟩]⟩

/-- The double of a cone whose open star is a manifold with boundary is one. -/
theorem isTopologicalManifoldWithBoundary_suspension (hS : S.faces.Finite)
    (hcone : ∀ s ∈ S.faces, ∃ t ∈ S.faces, s ⊆ t ∧ v ∈ t)
    (hman : ∀ a : S.space, 0 < bary S v (a : E) →
      ∃ e : OpenPartialHomeomorph S.space (EuclideanHalfSpace 3), a ∈ e.source) :
    IsTopologicalManifoldWithBoundary 3 (suspension S v).space := by
  classical
  set X := (suspension S v).space
  have hβ : Continuous fun a : S.space => bary S v (a : E) := continuous_bary hS v
  have hfst : ∀ x : X, (x : E × ℝ).1 ∈ S.space := fun x => (mem_space_suspension.1 x.2).1
  have habs : ∀ x : X, |(x : E × ℝ).2| = bary S v (x : E × ℝ).1 := fun x =>
    (mem_space_suspension.1 x.2).2
  have hheight : Continuous fun x : X => (x : E × ℝ).2 :=
    continuous_snd.comp continuous_subtype_val
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  have hpole : ∀ σ : ℝ, |σ| = 1 → 0 < σ * (x : E × ℝ).2 →
      ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 3), x ∈ e.source := by
    intro σ hσ1 hσx
    obtain ⟨e, hes, hef⟩ := exists_poleProjection hS hσ1 hσx
    have hxe : x ∈ e.source := hes.superset hσx
    obtain ⟨c, hc⟩ := hman (e x) (by
      rw [hef x hxe, ← habs x, abs_pos]
      exact fun h => by simp [h] at hσx)
    exact ⟨e.trans c, hxe, hc⟩
  rcases lt_trichotomy 0 (x : E × ℝ).2 with hx | hx | hx
  · exact hpole 1 (by simp) (by simpa using hx)
  rotate_left
  · exact hpole (-1) (by simp) (by simpa using hx)
  -- near the base
  let U : Set X := {y | |(y : E × ℝ).2| < 1}
  let U' : Set S.space := {a | 0 < bary S v (a : E) ∧ bary S v (a : E) < 1}
  set down : E × ℝ → ℝ := fun y => (1 + y.2) / 2 / (1 - |y.2|) with hdown
  have hto : ∀ y : U, v + down (y.1 : E × ℝ) • ((y.1 : E × ℝ).1 - v) ∈ S.space ∧
      bary S v (v + down (y.1 : E × ℝ) • ((y.1 : E × ℝ).1 - v)) = (1 - (y.1 : E × ℝ).2) / 2 := by
    intro y
    have hy : |(y.1 : E × ℝ).2| < 1 := y.2
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    have hval : down (y.1 : E × ℝ) * (1 - bary S v (y.1 : E × ℝ).1) =
        (1 + (y.1 : E × ℝ).2) / 2 := by
      rw [← habs y.1, hdown, div_mul_cancel₀ _ (by linarith)]
    obtain ⟨h3, h4⟩ := ray_mem_space hcone (hfst y.1) (c := down (y.1 : E × ℝ))
      (div_nonneg (by linarith) (by linarith)) (by linarith)
    exact ⟨h3, by linarith⟩
  set up : E → ℝ := fun a => (1 - |1 - 2 * bary S v a|) / (1 - bary S v a) with hup
  have hback : ∀ a : U', v + up (a.1 : E) • ((a.1 : E) - v) ∈ S.space ∧
      |1 - 2 * bary S v (a.1 : E)| = bary S v (v + up (a.1 : E) • ((a.1 : E) - v)) := by
    intro a
    obtain ⟨h1, h2⟩ := a.2
    have hle : |1 - 2 * bary S v (a.1 : E)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have hval : up (a.1 : E) * (1 - bary S v (a.1 : E)) = 1 - |1 - 2 * bary S v (a.1 : E)| := by
      rw [hup, div_mul_cancel₀ _ (by linarith)]
    obtain ⟨h3, h4⟩ := ray_mem_space hcone a.1.2 (c := up (a.1 : E))
      (div_nonneg (by linarith) (by linarith))
      (by linarith [abs_nonneg (1 - 2 * bary S v (a.1 : E))])
    exact ⟨h3, by linarith⟩
  have hUpos : ∀ y : U, 0 < 1 - |(y.1 : E × ℝ).2| := fun y => sub_pos.2 y.2
  suffices ∃ e : OpenPartialHomeomorph X S.space, x ∈ e.source ∧
      0 < bary S v (e x : E) by
    obtain ⟨e, hxe, hpos⟩ := this
    obtain ⟨c, hc⟩ := hman _ hpos
    exact ⟨e.trans c, hxe, hc⟩
  have hxU : x ∈ U := by simp [U, ← hx]
  refine Exists.elim (exists_openPartialHomeomorph_of_inverse (U := U) (U' := U')
    (isOpen_lt hheight.abs continuous_const)
    ((isOpen_lt continuous_const hβ).inter (isOpen_lt hβ continuous_const))
    (fun y => ⟨⟨_, (hto y).1⟩, by
      show 0 < bary S v (v + down (y.1 : E × ℝ) • _) ∧ bary S v (v + down (y.1 : E × ℝ) • _) < 1
      rw [(hto y).2]
      obtain ⟨h1, h2⟩ := abs_lt.1 (show |(y.1 : E × ℝ).2| < 1 from y.2)
      constructor <;> linarith⟩)
    (fun a => ⟨⟨(_, 1 - 2 * bary S v (a.1 : E)), mem_space_suspension.2 ⟨(hback a).1, (hback a).2⟩⟩,
      show |1 - 2 * bary S v (a.1 : E)| < 1 by
        obtain ⟨h1, h2⟩ := a.2
        exact abs_lt.2 ⟨by linarith, by linarith⟩⟩)
    ?_ ?_ ?_ ?_ ⟨x, hxU⟩) fun e he => ?_
  · refine (Continuous.subtype_mk ?_ _).subtype_mk _
    have hc : Continuous fun y : U => down (y.1 : E × ℝ) :=
      ((continuous_const.add (hheight.comp continuous_subtype_val)).div_const 2).div
        (continuous_const.sub (hheight.comp continuous_subtype_val).abs) fun y => (hUpos y).ne'
    exact continuous_const.add (hc.smul
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
        continuous_const))
  · refine (Continuous.subtype_mk ?_ _).subtype_mk _
    have hb : Continuous fun a : U' => bary S v (a.1 : E) := hβ.comp continuous_subtype_val
    have hc : Continuous fun a : U' => up (a.1 : E) :=
      (continuous_const.sub (continuous_const.sub (continuous_const.mul hb)).abs).div
        (continuous_const.sub hb) fun a => (sub_pos.2 a.2.2).ne'
    exact (continuous_const.add (hc.smul
      ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))).prodMk
      (continuous_const.sub (continuous_const.mul hb))
  · intro y
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · show v + up (v + down (y.1 : E × ℝ) • _) • (v + down (y.1 : E × ℝ) • _ - v) = _
      rw [add_sub_cancel_left, smul_smul]
      have h : up (v + down (y.1 : E × ℝ) • ((y.1 : E × ℝ).1 - v)) * down (y.1 : E × ℝ) = 1 := by
        obtain ⟨h1, h2⟩ := abs_lt.1 (show |(y.1 : E × ℝ).2| < 1 from y.2)
        simp only [hup, (hto y).2]
        rw [show 1 - 2 * ((1 - (y.1 : E × ℝ).2) / 2) = (y.1 : E × ℝ).2 by ring,
          show 1 - (1 - (y.1 : E × ℝ).2) / 2 = (1 + (y.1 : E × ℝ).2) / 2 by ring, hdown]
        have := (hUpos y).ne'
        have : (1 + (y.1 : E × ℝ).2) ≠ 0 := by linarith
        field_simp
      rw [h, one_smul, add_sub_cancel]
    · show 1 - 2 * bary S v (v + down (y.1 : E × ℝ) • _) = _
      rw [(hto y).2]
      ring
  · intro a
    refine Subtype.ext (Subtype.ext ?_)
    show v + down (v + up (a.1 : E) • _, 1 - 2 * bary S v (a.1 : E)) •
      (v + up (a.1 : E) • _ - v) = _
    rw [add_sub_cancel_left, smul_smul]
    have h : down (v + up (a.1 : E) • ((a.1 : E) - v), 1 - 2 * bary S v (a.1 : E)) *
        up (a.1 : E) = 1 := by
      obtain ⟨h1, h2⟩ := a.2
      simp only [hdown, hup]
      rw [show (1 + (1 - 2 * bary S v (a.1 : E))) / 2 = 1 - bary S v (a.1 : E) by ring]
      have h3 : 1 - |1 - 2 * bary S v (a.1 : E)| ≠ 0 :=
        (sub_pos.2 (abs_lt.2 ⟨by linarith, by linarith⟩)).ne'
      rw [div_mul_div_comm, mul_comm (1 - bary S v (a.1 : E)),
        div_self (mul_ne_zero h3 (sub_pos.2 h2).ne')]
    rw [h, one_smul, add_sub_cancel]
  · refine ⟨e, he.1.superset hxU, ?_⟩
    rw [show e x = _ from he.2 ⟨x, hxU⟩]
    show 0 < bary S v (v + down (x : E × ℝ) • _)
    rw [(hto ⟨x, hxU⟩).2, ← hx]
    norm_num

/-- A cone whose open star is a 3-manifold with boundary has a piecewise affine map to the closed
half-space injective on the whole cone, which goes to the bounding plane exactly at the points
that the shrinking to half towards the apex sends to boundary points. -/
theorem exists_injOn_closedStar (hS : S.faces.Finite)
    (hcone : ∀ s ∈ S.faces, ∃ t ∈ S.faces, s ⊆ t ∧ v ∈ t) (hv : {v} ∈ S.faces)
    (hman : ∀ a : S.space, 0 < bary S v (a : E) →
      ∃ e : OpenPartialHomeomorph S.space (EuclideanHalfSpace 3), a ∈ e.source) :
    ∃ c : E → EuclideanSpace ℝ (Fin 3), IsPiecewiseAffineOn c S.space ∧ InjOn c S.space ∧
      ∀ a ∈ S.space, ∀ b : S.space, (b : E) = v + (1 / 2 : ℝ) • (a - v) →
        0 ≤ c a 0 ∧ (c a 0 = 0 ↔ b ∈ manifoldBoundary 3 S.space) := by
  classical
  set K := suspension S v
  have hK : K.faces.Finite := finite_suspension hS
  have hM : IsTopologicalManifoldWithBoundary 3 K.space :=
    isTopologicalManifoldWithBoundary_suspension hS hcone hman
  set N := poleLift v 1 v with hN
  have hNK : {N} ∈ K.faces := ⟨{v}, hv, 1, by simp, by simp [hN]⟩
  have hLK : ∀ q ∈ linkTriangles hK N, q ∈ K.faces := fun q hq => by
    obtain ⟨-, h2, h3⟩ := (mem_linkTriangles hK).1 hq
    exact K.down_closed h2 (Finset.subset_insert N q) (Finset.card_pos.1 (by omega))
  have hne : ∀ q ∈ linkTriangles hK N,
      (⋃ q ∈ linkTriangles hK N, convexHull ℝ (q : Set (E × ℝ))).Nonempty := fun q hq => by
    obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces (hLK q hq)
    exact ⟨z, mem_biUnion hq (subset_convexHull ℝ _ hz)⟩
  have htop := fun s hs => exists_topFace_superset_of_manifold hK hM (r := s) hs
  -- a chart on the open star of the pole, as the link is a disc or a sphere
  obtain ⟨U, f, hf, hU⟩ : ∃ U f, IsPLChartOn 3 K.space U f ∧
      ∀ s ∈ K.faces, N ∈ s → openFace s ⊆ U := by
    rcases isDisc_linkTriangles_or_isSphere hK hM hNK with hd | ⟨hsurf, hconn, hb, hχ⟩
    · obtain ⟨φ, hφ, -⟩ := exists_bijOn_hemisphere hd hLK
      obtain ⟨e, he⟩ := hd.boundary_nonempty
      obtain ⟨-, q, hq, -⟩ := TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1
      exact exists_isPLChartOn_star hK htop 0 (P := fun y => 0 ≤ y 0) le_rfl
        (fun y r hr => by simp [mul_nonneg_iff_of_pos_left hr]) (fun y _ => by simp) hφ (hne q hq)
    · obtain ⟨φ, hφ⟩ := exists_bijOn_gaugeSphere hsurf hconn hb hχ hLK
      obtain ⟨q, hq⟩ := hconn.1
      exact exists_isPLChartOn_star (P := fun _ => True) hK htop
        (fun i => if i = 0 then 1 else 0) trivial (fun _ _ _ => Iff.rfl) (fun y hy => by
          simp only [true_iff, Pi.add_apply, if_pos]
          have h1 : |y 0| ≤ squareGauge y := le_add_of_nonneg_right (norm_nonneg _)
          linarith [neg_abs_le (y 0)])
        (by simpa only [and_true] using hφ) (hne q hq)
  -- the closed star shrunk to half of itself lies in the open star of the pole
  set ℓ : E → E × ℝ := fun a => (v + (1 / 2 : ℝ) • (a - v), (1 + bary S v a) / 2) with hℓ
  have hℓmem : ∀ a ∈ S.space, ℓ a ∈ K.space ∩ U := by
    intro a ha
    obtain ⟨s, hs, has⟩ := SimplicialComplex.mem_space_iff.1 ha
    have hnn := (bary_spec hs has).1 v
    obtain ⟨h1, h2⟩ := ray_mem_space hcone ha (c := 1 / 2) (by norm_num) (by linarith)
    have hb' : bary S v (v + (1 / 2 : ℝ) • (a - v)) = (1 + bary S v a) / 2 := by linarith
    have hmem : ℓ a ∈ K.space := mem_space_suspension.2
      ⟨h1, by rw [hb', abs_of_nonneg (show 0 ≤ (ℓ a).2 by simp only [hℓ]; linarith)]⟩
    obtain ⟨F, hF, hxF⟩ := exists_face_mem_openFace K hmem
    refine ⟨hmem, hU F hF ?_ hxF⟩
    obtain ⟨r, hr, σ, hσ, rfl⟩ := hF
    have hx := openFace_subset_convexHull _ hxF
    rw [Finset.coe_image, mem_convexHull_poleLift hr] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hpos : 0 < (ℓ a).2 := by simp only [hℓ]; linarith
    have hvr : v ∈ r := by
      by_contra h
      rw [(bary_spec hr hx1).2.1 v h, mul_zero] at hx2
      exact hpos.ne' hx2
    rcases hσ with rfl | rfl
    · exact Finset.mem_image_of_mem _ hvr
    · have := (bary_spec hr hx1).1 v
      linarith
  have hℓpa : IsPiecewiseAffineOn ℓ S.space := by
    refine (isPiecewiseAffineOn_vertexMap hS fun u =>
      (v + (1 / 2 : ℝ) • (u - v), (1 + if u = v then (1 : ℝ) else 0) / 2)).congr fun a ha => ?_
    obtain ⟨s, hs, has⟩ := SimplicialComplex.mem_space_iff.1 ha
    obtain ⟨-, hzero, hsum, hpt⟩ := bary_spec hs has
    rw [vertexMap_eq_sum hs has]
    refine Prod.ext ?_ ?_
    · simp only [hℓ, Prod.fst_sum, Prod.smul_fst, smul_add, smul_comm _ (1 / 2 : ℝ),
        Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hsum, hpt, one_smul]
    · simp only [hℓ, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_div, mul_add, mul_one,
        ← Finset.sum_div, Finset.sum_add_distrib, hsum, mul_ite, mul_zero, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [hzero v h]
  have hℓinj : InjOn ℓ S.space := fun a _ b _ h => by
    have h1 : v + (1 / 2 : ℝ) • (a - v) = v + (1 / 2 : ℝ) • (b - v) := congrArg Prod.fst h
    exact sub_left_injective (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (add_left_cancel h1))
  let e₃ : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  refine ⟨e₃ ∘ f ∘ ℓ, (isPiecewiseAffineOn_continuousAffineMap
      e₃.toContinuousLinearMap.toContinuousAffineMap univ).comp
      (hf.isPiecewiseAffineOn.comp hℓpa hℓmem) (mapsTo_univ _ _),
    fun a ha b hb h => hℓinj ha hb ?_, fun a ha b hb => ?_⟩
  · exact congrArg Subtype.val (hf.isEmbedding.injective
      (a₁ := ⟨ℓ a, hℓmem a ha⟩) (a₂ := ⟨ℓ b, hℓmem b hb⟩) (e₃.injective h))
  obtain ⟨χ, hχs, hχf⟩ := hf.exists_halfSpace_chart ⟨ℓ a, (hℓmem a ha).1⟩
  have hχ : (⟨ℓ a, (hℓmem a ha).1⟩ : K.space) ∈ χ.source := hχs.superset (hℓmem a ha).2
  have hval : e₃ (f (ℓ a)) 0 = (χ ⟨ℓ a, (hℓmem a ha).1⟩).val 0 :=
    (congrFun (hχf _ hχ) 0).symm
  have hpos : 0 < (1 : ℝ) * (ℓ a).2 := by
    obtain ⟨s, hs, has⟩ := SimplicialComplex.mem_space_iff.1 ha
    have := (bary_spec hs has).1 v
    simp only [hℓ]
    linarith
  obtain ⟨π, hπs, hπf⟩ := exists_poleProjection hS (x := ⟨ℓ a, (hℓmem a ha).1⟩) (by simp) hpos
  have hπ : (⟨ℓ a, (hℓmem a ha).1⟩ : K.space) ∈ π.source := hπs.superset hpos
  have hπa : π ⟨ℓ a, (hℓmem a ha).1⟩ = b := Subtype.ext ((hπf _ hπ).trans hb.symm)
  refine ⟨?_, ?_⟩
  · show 0 ≤ e₃ (f (ℓ a)) 0
    rw [hval]
    exact (χ ⟨ℓ a, (hℓmem a ha).1⟩).2
  · show e₃ (f (ℓ a)) 0 = 0 ↔ _
    rw [hval, ← mem_manifoldBoundary_halfSpace_iff,
      ← OpenPartialHomeomorph.mem_manifoldBoundary_iff χ hχ,
      OpenPartialHomeomorph.mem_manifoldBoundary_iff π hπ, hπa]

/-- In a cone whose open star is a 3-manifold with boundary, an open simplex at the apex with a
boundary point consists of boundary points. -/
theorem mem_manifoldBoundary_of_openFace (hS : S.faces.Finite)
    (hcone : ∀ s ∈ S.faces, ∃ t ∈ S.faces, s ⊆ t ∧ v ∈ t)
    (hman : ∀ a : S.space, 0 < bary S v (a : E) →
      ∃ e : OpenPartialHomeomorph S.space (EuclideanHalfSpace 3), a ∈ e.source)
    {r : Finset E} (hr : r ∈ S.faces) (hvr : v ∈ r) {a b : S.space} (ha : (a : E) ∈ openFace r)
    (hb : (b : E) ∈ openFace r) (h : a ∈ manifoldBoundary 3 S.space) :
    b ∈ manifoldBoundary 3 S.space := by
  classical
  set K := suspension S v
  have hK : K.faces.Finite := finite_suspension hS
  have hM := isTopologicalManifoldWithBoundary_suspension hS hcone hman
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hM
  set F := r.image (poleLift v 1)
  have hF : F ∈ K.faces := ⟨r, hr, 1, by simp, rfl⟩
  have key : ∀ c : S.space, (c : E) ∈ openFace r → ∃ y : K.space, (y : E × ℝ) ∈ openFace F ∧
      (y ∈ manifoldBoundary 3 K.space ↔ c ∈ manifoldBoundary 3 S.space) := by
    intro c hc
    obtain ⟨w, hw, hw1, hwc⟩ := id hc
    have hbc : bary S v (c : E) = w v := by
      rw [← hwc, bary_eq_of_pos hr hw hw1, if_pos hvr]
    have hmem : ((c : E), bary S v (c : E)) ∈ openFace F := by
      refine ⟨fun p => w p.1, fun p hp => ?_, ?_, ?_⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
        exact hw u hu
      · rw [Finset.sum_image (poleLift_injective v 1).injOn]
        exact hw1
      · rw [Finset.sum_image (poleLift_injective v 1).injOn]
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum, poleLift, hwc]
        · simp [Prod.snd_sum, poleLift, hvr, hbc]
    have hpos : 0 < (1 : ℝ) * bary S v (c : E) := by simpa [hbc] using hw v hvr
    let y : K.space := ⟨_, openFace_subset_space hF hmem⟩
    obtain ⟨π, hπs, hπf⟩ := exists_poleProjection hS (x := y) (by simp) hpos
    have hπ : y ∈ π.source := hπs.superset hpos
    refine ⟨y, hmem, ?_⟩
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff π hπ,
      show π y = c from Subtype.ext (hπf y hπ)]
  obtain ⟨ya, hya, hya'⟩ := key a ha
  obtain ⟨yb, hyb, hyb'⟩ := key b hb
  rw [← hyb', ← mem_plBoundary_iff_mem_manifoldBoundary hX,
    mem_plBoundary_iff_isBoundaryFace_topFaces hK hX hF hyb,
    ← mem_plBoundary_iff_isBoundaryFace_topFaces hK hX hF hya,
    mem_plBoundary_iff_mem_manifoldBoundary hX, hya']
  exact h

end Manifold3
