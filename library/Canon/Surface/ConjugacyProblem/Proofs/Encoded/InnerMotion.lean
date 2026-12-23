/-
Moving the inner triangles onto straight triangles.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.CutArcs

/-!
# The inner triangles made straight

For a homeomorphism `h` of a listed surface, the image of each open triangle is open and so holds
a straight triangle inside an open triangle.  Inside the image of the closed triangle a motion
takes the image of the inner triangle onto it.  These motions have disjoint supports.

## Main results

* `NormalSurfaces.Conjugacy.exists_small_triangle`: straight triangles in open sets.
* `NormalSurfaces.Conjugacy.exists_inner_motion`: the homeomorphism with straight inner
  triangles.
-/

open Set Metric Topology Homeomorph Canon

namespace NormalSurfaces.Conjugacy

/-- An open set around a point of an open face holds a straight simplex of the same size around
it, inside the open face. -/
theorem exists_small_triangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Finset E} (hf : AffineIndependent ℝ ((↑) : f → E)) {x : E} (hx : x ∈ openFace f)
    {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ s : Finset E, AffineIndependent ℝ ((↑) : s → E) ∧ s.card = f.card ∧
      convexHull ℝ (s : Set E) ⊆ openFace f ∩ U := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  have hev : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ v ∈ f, (1 - l) • x + l • v ∈ ball x r := by
    refine (Finset.eventually_all f).2 fun v _ => ?_
    refine ((by fun_prop : Continuous fun l : ℝ => (1 - l) • x + l • v).continuousAt).eventually
      ((isOpen_ball (x := x) (ε := r)).mem_nhds ?_)
    simpa using (mem_ball_self hr : x ∈ ball x r)
  obtain ⟨ε, hε, hlt⟩ := Metric.eventually_nhds_iff.1 hev
  set l := min (ε / 2) (1 / 2)
  have hl : 0 < l ∧ l < 1 ∧ l < ε := ⟨lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), (min_le_left _ _).trans_lt (by linarith)⟩
  have hinj : Function.Injective (AffineMap.homothety x l) := fun a b h => by
    simpa [AffineMap.homothety_apply, hl.1.ne'] using h
  refine ⟨f.image (AffineMap.homothety x l), ?_, Finset.card_image_of_injective f hinj, ?_⟩
  · refine ((hf.map' _ hinj).range.mono fun y hy => ?_)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨⟨v, hv⟩, rfl⟩
  · rw [Finset.coe_image, ← AffineMap.image_convexHull]
    rintro _ ⟨y, hy, rfl⟩
    have he : AffineMap.homothety x l y = (1 - (1 - l)) • y + (1 - l) • x := by
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module
    refine ⟨he ▸ combo_mem_openFace hy hx (by linarith [hl.2.1]) (by linarith [hl.1]), hball ?_⟩
    have hsub : AffineMap.homothety x l '' (f : Set E) ⊆ ball x r := by
      rintro _ ⟨v, hv, rfl⟩
      have := hlt (show dist l 0 < ε by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hl.1]
        exact hl.2.2) v hv
      convert this using 1
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module
    exact convexHull_min hsub (convex_ball x r)
      ((AffineMap.image_convexHull _ _).subset (mem_image_of_mem _ hy))

/-- A continuous map of the disc into an open embedded disc factors through it. -/
theorem exists_factor {X : Type*} [TopologicalSpace X] [T2Space X]
    {δ f : C((closedBall (0 : ℂ) 1), X)} (hδ : Function.Injective δ) (hf : Function.Injective f)
    (hsub : range f ⊆ δ '' {z | ‖(z : ℂ)‖ < 1}) :
    ∃ α : (closedBall (0 : ℂ) 1) → (closedBall (0 : ℂ) 1), Continuous α ∧ Function.Injective α ∧
      (∀ z, ‖(α z : ℂ)‖ < 1) ∧ ∀ z, δ (α z) = f z := by
  let e := (δ.continuous.isClosedEmbedding hδ).isEmbedding.toHomeomorph
  have hmem : ∀ z, f z ∈ range δ := fun z =>
    image_subset_range _ _ (hsub (mem_range_self z))
  have hα : ∀ z, δ (e.symm ⟨f z, hmem z⟩) = f z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨f z, hmem z⟩)
  refine ⟨fun z => e.symm ⟨f z, hmem z⟩, by fun_prop, fun a b h => hf ?_, fun z => ?_, hα⟩
  · rw [← hα a, ← hα b]
    exact congrArg δ h
  · obtain ⟨w, hw, he⟩ := hsub (mem_range_self z)
    show ‖(e.symm ⟨f z, hmem z⟩ : ℂ)‖ < 1
    rwa [show e.symm ⟨f z, hmem z⟩ = w from hδ ((hα z).trans he.symm)]

variable {c : ℕ × List (List ℕ)}
  (hM : TopManifold.IsTopologicalManifold 2 (listComplex c).space)
include hM

omit hM in
/-- The image of an open triangle is the open disc of a closed disc. -/
theorem exists_triangle_image_disc (h : (listComplex c).space ≃ₜ (listComplex c).space)
    (t : Triangle c) :
    ∃ δ : C((closedBall (0 : ℂ) 1), (listComplex c).space), Function.Injective δ ∧
      ∀ x : (listComplex c).space, x ∈ δ '' {z | ‖(z : ℂ)‖ < 1} ↔
        (h.symm x : Fin (c.1 + 1) → ℝ) ∈ openFace (t.1.map unitVertex) := by
  obtain ⟨η, hi, -, ho⟩ := exists_triangle_disc (K := listComplex c)
    ((listComplex c).indep t.2.mem_faces)
    (by rw [Finset.card_map, t.2.1]) ((listComplex c).convexHull_subset_space t.2.mem_faces)
  refine ⟨⟨h ∘ η, by fun_prop⟩, h.injective.comp hi, fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    show ((h.symm (h (η z)) : (listComplex c).space) : Fin (c.1 + 1) → ℝ) ∈ _
    rw [h.symm_apply_apply]
    exact ho.subset ⟨z, hz, rfl⟩
  · obtain ⟨z, hz, he⟩ := ho.superset hx
    exact ⟨z, hz, show h (η z) = x by rw [Subtype.ext he, h.apply_symm_apply]⟩

/-- The open disc of a closed disc holds a straight triangle inside an open triangle. -/
theorem exists_triangle_in_disc {δ : C((closedBall (0 : ℂ) 1), (listComplex c).space)}
    (hδ : Function.Injective δ) :
    ∃ s : Finset (Fin (c.1 + 1) → ℝ),
      AffineIndependent ℝ ((↑) : s → Fin (c.1 + 1) → ℝ) ∧ s.card = 3 ∧
      (∃ f ∈ topFaces (finite_faces_listComplex c) 2,
        convexHull ℝ (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ openFace f) ∧
      ∀ x : (listComplex c).space, (x : _ → ℝ) ∈ convexHull ℝ (s : Set (Fin (c.1 + 1) → ℝ)) →
        x ∈ δ '' {z | ‖(z : ℂ)‖ < 1} := by
  have hK := finite_faces_listComplex c
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_eq_image hM hδ
  obtain ⟨hx, hxU⟩ := hUe.superset ⟨⟨0, mem_closedBall_self zero_le_one⟩, by simp, rfl⟩
  obtain ⟨g, hg, hxg⟩ := exists_face_mem_openFace (listComplex c) hx
  obtain ⟨f, hf, hgf⟩ := exists_triangle_superset hK hM hg
  obtain ⟨hff, hfc⟩ := (mem_topFaces hK).1 hf
  obtain ⟨y, hy, hyU⟩ := exists_mem_openFace_inter
    (convexHull_mono (Finset.coe_subset.2 hgf) (openFace_subset_convexHull g hxg)) hU hxU
  obtain ⟨s, hs, hsc, hsub⟩ := exists_small_triangle ((listComplex c).indep hff) hy hU hyU
  refine ⟨s, hs, hsc.trans hfc, ⟨f, hf, hsub.trans inter_subset_left⟩, fun x hx => ?_⟩
  obtain ⟨z, hz, he⟩ := hUe.subset ⟨x.2, (hsub hx).2⟩
  exact ⟨z, hz, Subtype.ext he⟩

/-- A homeomorphism supported in an embedded open disc is isotopic to the identity through
homeomorphisms that fix the boundary sides. -/
theorem isotopicThrough_one_of_disc {G : Subgroup ((listComplex c).space ≃ₜ (listComplex c).space)}
    (hG : ∀ g : (listComplex c).space ≃ₜ (listComplex c).space,
      (∀ x : (listComplex c).space, (x : _ → ℝ) ∈ boundarySides c → g x = x) → g ∈ G)
    {δ : C((closedBall (0 : ℂ) 1), (listComplex c).space)} (hδ : Function.Injective δ)
    {g : (listComplex c).space ≃ₜ (listComplex c).space}
    (hg : ∀ x, x ∉ δ '' {z | ‖(z : ℂ)‖ < 1} → g x = x) : IsotopicThrough G g 1 :=
  (isCutOffDisc_of_injective hM hδ).isotopicThrough_one
    (fun g' hg' => hG g' fun x hx => hg' x fun ⟨z, hz, he⟩ =>
      (notMem_boundarySides_iff hM).2 ⟨δ, hδ, z, hz, he⟩ hx) hg

/-- **The inner triangles made straight**: a homeomorphism isotopic to `h`, relative to the
boundary, carries each inner triangle exactly onto a straight triangle inside an open triangle. -/
theorem exists_inner_motion (h : (listComplex c).space ≃ₜ (listComplex c).space)
    {G : Subgroup ((listComplex c).space ≃ₜ (listComplex c).space)}
    (hG : ∀ g : (listComplex c).space ≃ₜ (listComplex c).space,
      (∀ x : (listComplex c).space, (x : _ → ℝ) ∈ boundarySides c → g x = x) → g ∈ G) :
    ∃ (k : (listComplex c).space ≃ₜ (listComplex c).space)
      (Δ : Triangle c → Finset (Fin (c.1 + 1) → ℝ)),
      IsotopicThrough G (k * h⁻¹) 1 ∧ ∀ t : Triangle c,
        AffineIndependent ℝ ((↑) : Δ t → Fin (c.1 + 1) → ℝ) ∧ (Δ t).card = 3 ∧
        (∃ f ∈ topFaces (finite_faces_listComplex c) 2,
          convexHull ℝ (Δ t : Set (Fin (c.1 + 1) → ℝ)) ⊆ openFace f) ∧
        ∀ x : (listComplex c).space, (k x : _ → ℝ) ∈ convexHull ℝ (Δ t : Set (Fin (c.1 + 1) → ℝ)) ↔
          (x : _ → ℝ) ∈ innerTriangle c t.1 := by
  classical
  have hK := finite_faces_listComplex c
  choose δ hδ hδo using exists_triangle_image_disc h
  -- small straight triangles there
  choose Δ hΔi hΔc hΔf hΔsub using fun t => exists_triangle_in_disc hM (hδ t)
  -- the motions
  have hq : ∀ t : Triangle c, ∃ q : (listComplex c).space ≃ₜ (listComplex c).space,
      IsotopicThrough G q 1 ∧
      (∀ x, x ∉ δ t '' {z | ‖(z : ℂ)‖ < 1} → q x = x) ∧
      q '' (h '' {x | (x : Fin (c.1 + 1) → ℝ) ∈ innerTriangle c t.1}) =
        {x : (listComplex c).space |
          (x : Fin (c.1 + 1) → ℝ) ∈ convexHull ℝ (Δ t : Set (Fin (c.1 + 1) → ℝ))} := by
    intro t
    obtain ⟨b, hb, hbr, -⟩ := exists_inner_disc t.2
    obtain ⟨f, hf, hsub⟩ := hΔf t
    obtain ⟨d, hd, hdr, -⟩ := exists_triangle_disc (K := listComplex c) (hΔi t) (hΔc t)
      (hsub.trans (openFace_subset_space ((mem_topFaces hK).1 hf).1))
    have hbi : h '' {x | (x : Fin (c.1 + 1) → ℝ) ∈ innerTriangle c t.1} = range (h ∘ b) := by
      rw [range_comp]
      exact congrArg (h '' ·) (Set.ext fun x => (hbr x).symm)
    have hdi : {x : (listComplex c).space |
        (x : _ → ℝ) ∈ convexHull ℝ (Δ t : Set (Fin (c.1 + 1) → ℝ))} =
        range d := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, hz⟩ := hdr.superset hx
        exact ⟨z, Subtype.ext hz⟩
      · rintro ⟨z, rfl⟩
        exact hdr.subset (mem_range_self z)
    obtain ⟨α, hαc, hαi, hαb, hα⟩ := exists_factor (δ := δ t) (f := ⟨h ∘ b, by fun_prop⟩) (hδ t)
      (h.injective.comp hb) (by
        rintro _ ⟨z, rfl⟩
        refine (hδo t _).2 ?_
        show ((h.symm (h (b z)) : (listComplex c).space) : Fin (c.1 + 1) → ℝ) ∈ _
        rw [h.symm_apply_apply]
        obtain ⟨hK', h0, h6⟩ := (hbr _).1 (mem_range_self z)
        exact t.2.mem_openFace_iff.2
          ⟨fun i hi => by linarith [h6 i hi], h0, sum_eq_one hK' h0⟩)
    obtain ⟨β, hβc, hβi, hβb, hβ⟩ := exists_factor (δ := δ t) (hδ t) hd
      (range_subset_iff.2 fun z => hΔsub t _ (hdi.superset (mem_range_self z)))
    obtain ⟨q, -, himg, hfix⟩ := (isCutOffDisc_of_injective hM (hδ t)).exists_motion_disc
      hαc hαi hαb hβc hβi hβb
    refine ⟨q, isotopicThrough_one_of_disc hM hG (hδ t) hfix, hfix, ?_⟩
    rw [hbi, hdi, show h ∘ b = δ t ∘ α from funext fun z => (hα z).symm,
      show (d : (closedBall (0 : ℂ) 1) → (listComplex c).space) = δ t ∘ β from
        funext fun z => (hβ z).symm,
      range_comp, range_comp, himg]
  choose q hq1 hqfix hqimg using hq
  obtain ⟨g, hg, hgq, -⟩ := exists_combined_motion (U := fun t => δ t '' {z | ‖(z : ℂ)‖ < 1})
    (fun t t' hne => Set.disjoint_left.2 fun x hx hx' => hne (Subtype.ext (Finset.map_injective _
      (face_eq_of_mem_openFace t.2.mem_faces t'.2.mem_faces ((hδo t x).1 hx) ((hδo t' x).1 hx')))))
    hq1 hqfix
  refine ⟨g * h, Δ, ?_, fun t => ⟨hΔi t, hΔc t, hΔf t, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩⟩
  · rwa [mul_inv_cancel_right]
  · obtain ⟨_, ⟨x', hx', rfl⟩, he⟩ := (hqimg t).superset hx
    have hin : h x' ∈ δ t '' {z | ‖(z : ℂ)‖ < 1} := by
      by_contra hout
      have hfix := hqfix t _ hout
      exact hout (hfix ▸ he.symm ▸ hΔsub t _ hx)
    rw [← hgq t _ hin] at he
    rwa [← h.injective (g.injective he)]
  · have hin : h x ∈ δ t '' {z | ‖(z : ℂ)‖ < 1} := by
      refine (hδo t _).2 ?_
      rw [h.symm_apply_apply]
      exact t.2.mem_openFace_iff.2
        ⟨fun i hi => by linarith [hx.2.2 i hi], hx.2.1, sum_eq_one hx.1 hx.2.1⟩
    rw [Homeomorph.mul_apply, hgq t _ hin]
    exact (hqimg t).subset (mem_image_of_mem _ (mem_image_of_mem h hx))

end NormalSurfaces.Conjugacy
