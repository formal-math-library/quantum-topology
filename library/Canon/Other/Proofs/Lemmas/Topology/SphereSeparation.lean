import Canon.Other.Proofs.Lemmas.Topology.Plane.Separation
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Separation of the two-sphere

Janiszewski's theorem carried to the sphere by stereographic projection: two closed connected
subsets with disconnected intersection separate it. So the frontier of a connected open set with
connected complement is connected, and of two crossing segments only one has its ends joined off
the level of the crossing on its own side.

## Main statements

* `Canon.Sphere2.not_isPreconnected_compl_union`: Janiszewski on the sphere.
* `Canon.Sphere2.isPreconnected_frontier`: connected frontiers.
* `Canon.Sphere2.not_joined_of_cross`: a crossing is not joined on both sides.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A component of an open set is closed in it. -/
lemma closure_connectedComponentIn_inter_subset_of_isOpen [LocallyConnectedSpace X] {U : Set X}
    (hU : IsOpen U) (x : X) :
    closure (connectedComponentIn U x) ∩ U ⊆ connectedComponentIn U x := fun y ⟨hy, hyU⟩ => by
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy _ hU.connectedComponentIn
    (mem_connectedComponentIn hyU)
  rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hyU

/-- A connected open set stays connected without a closed set if one connected part of what is
left lies around every point taken away. -/
lemma isPreconnected_diff_of_nhds [LocallyConnectedSpace X] {O F G : Set X} (hO : IsOpen O)
    (hOc : IsPreconnected O) (hF : IsClosed F) (hG : IsPreconnected G) (hGs : G ⊆ O \ F)
    (h : ∀ x ∈ O ∩ F, ∃ N ∈ 𝓝 x, N \ F ⊆ G) : IsPreconnected (O \ F) := by
  rcases (O ∩ F).eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · rwa [sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 he)]
  have hd : IsOpen (O \ F) := hO.sdiff hF
  have key : ∀ x ∈ O \ F, (connectedComponentIn (O \ F) x ∩ G).Nonempty := fun x hx => by
    by_contra hne
    have hsub : O ⊆ connectedComponentIn (O \ F) x := by
      refine hOc.subset_of_closure_inter_subset hd.connectedComponentIn
        ⟨x, hx.1, mem_connectedComponentIn hx⟩ fun y ⟨hy, hyO⟩ => ?_
      by_cases hyF : y ∈ F
      · obtain ⟨N, hN, hNG⟩ := h y ⟨hyO, hyF⟩
        obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 hy N hN
        exact absurd ⟨z, hz', hNG ⟨hz, (connectedComponentIn_subset _ _ hz').2⟩⟩ hne
      · exact closure_connectedComponentIn_inter_subset_of_isOpen hd x ⟨hy, hyO, hyF⟩
    exact (connectedComponentIn_subset _ _ (hsub hy₀.1)).2 hy₀.2
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨a, ha, haG⟩ := key x hx
  obtain ⟨b, hb, hbG⟩ := key y hy
  refine ⟨connectedComponentIn (O \ F) x, connectedComponentIn_subset _ _,
    mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
  rw [connectedComponentIn_eq ha, connectedComponentIn_eq
    (hG.subset_connectedComponentIn haG hGs hbG), ← connectedComponentIn_eq hb]
  exact mem_connectedComponentIn hy

/-- A component of the complement of a set is not separated from it in a connected space. -/
lemma exists_mem_closure_connectedComponentIn_compl [PreconnectedSpace X] [LocallyConnectedSpace X]
    {V : Set X} (hV : V.Nonempty) {x : X} (hx : x ∈ Vᶜ) :
    ∃ z, z ∈ closure (connectedComponentIn Vᶜ x) ∧ z ∈ V ∨
      z ∈ connectedComponentIn Vᶜ x ∧ z ∈ closure V := by
  by_contra hne
  push Not at hne
  set C := connectedComponentIn Vᶜ x
  have hC : C ⊆ (closure V)ᶜ := fun z hz => (hne z).2 hz
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have ho : IsOpen C := by
    have e : connectedComponentIn (closure V)ᶜ x = C :=
      ((connectedComponentIn_mono x (compl_subset_compl.2 subset_closure)).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hC))
    exact e ▸ isClosed_closure.isOpen_compl.connectedComponentIn
  have hc : IsClosed C := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hxC) fun z hz => (hne z).1 hz)
  obtain ⟨v, hv⟩ := hV
  have : v ∈ C := by rw [IsClopen.eq_univ ⟨hc, ho⟩ ⟨x, hxC⟩]; exact mem_univ v
  exact connectedComponentIn_subset _ _ this hv

/-- A connected set with a component of its complement is connected. -/
lemma isPreconnected_union_connectedComponentIn_compl [PreconnectedSpace X]
    [LocallyConnectedSpace X] {V : Set X} (hV : IsPreconnected V) (x : X) :
    IsPreconnected (V ∪ connectedComponentIn Vᶜ x) := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [empty_union]
    exact isPreconnected_connectedComponentIn
  by_cases hx : x ∈ Vᶜ
  swap
  · rwa [connectedComponentIn_eq_empty hx, union_empty]
  obtain ⟨z, ⟨hzC, hzV⟩ | ⟨hzC, hzV⟩⟩ := exists_mem_closure_connectedComponentIn_compl hne hx
  · have h : IsPreconnected (insert z (connectedComponentIn Vᶜ x)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hzC subset_closure)
    have := hV.union z hzV (mem_insert z _) h
    rwa [union_insert, insert_eq_of_mem (mem_union_left _ hzV)] at this
  · have h : IsPreconnected (insert z V) :=
      hV.subset_closure (subset_insert _ _) (insert_subset hzV subset_closure)
    have := h.union z (mem_insert z _) hzC isPreconnected_connectedComponentIn
    rwa [insert_union, insert_eq_of_mem (mem_union_right _ hzC)] at this

/-- The complement of a component of the complement of a connected set is connected. -/
lemma isPreconnected_compl_connectedComponentIn_compl [PreconnectedSpace X]
    [LocallyConnectedSpace X] {V : Set X} (hV : IsPreconnected V) (hne : V.Nonempty) (x : X) :
    IsPreconnected (connectedComponentIn Vᶜ x)ᶜ := by
  obtain ⟨v, hv⟩ := hne
  refine isPreconnected_of_forall v fun y hy => ⟨V ∪ connectedComponentIn Vᶜ y,
    union_subset (fun z hz hzC => connectedComponentIn_subset _ _ hzC hz) fun z hz hzC =>
      hy ?_, Or.inl hv, ?_, isPreconnected_union_connectedComponentIn_compl hV y⟩
  · rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩)
  · by_cases h : y ∈ V
    exacts [Or.inl h, Or.inr (mem_connectedComponentIn h)]

/-- The unit sphere of space. -/
abbrev Sphere2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace Sphere2

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

instance : PathConnectedSpace Sphere2 :=
  isPathConnected_iff_pathConnectedSpace.1 <| isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one

instance : LocallyPathConnectedSpace Sphere2 :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) Sphere2

/-- The stereographic projection from `v` onto the complex line. -/
def complexChart (v : Sphere2) : OpenPartialHomeomorph Sphere2 ℂ :=
  (stereographic' 2 v).transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

/-- The chart from `v` misses only `v`. -/
lemma complexChart_source (v : Sphere2) : (complexChart v).source = {v}ᶜ := by
  simp [complexChart]

/-- The chart from `v` is onto the line. -/
lemma complexChart_target (v : Sphere2) : (complexChart v).target = univ := by
  simp [complexChart]

/-- A punctured ball of the complex line is connected. -/
lemma isPreconnected_ball_diff (c : ℂ) (r : ℝ) : IsPreconnected (ball c r \ {c}) := by
  have h : ball c r \ {c} =
      (fun p : ℝ × ℂ => c + p.1 • p.2) '' (Ioo 0 r ×ˢ sphere (0 : ℂ) 1) := by
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
      refine ⟨(‖x - c‖, ‖x - c‖⁻¹ • (x - c)), ⟨⟨hpos, mem_ball_iff_norm.1 hx⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · simp only [smul_inv_smul₀ hpos.ne', add_sub_cancel]
    · rintro ⟨⟨t, u⟩, ⟨⟨ht, htr⟩, hu⟩, rfl⟩
      have hn : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      refine ⟨by simpa [dist_eq_norm, norm_smul, hn, abs_of_pos ht] using htr, fun h => ?_⟩
      have : t • u = 0 := add_eq_left.1 h
      simp [ht.ne', norm_ne_zero_iff.1 (hn ▸ one_ne_zero : ‖u‖ ≠ 0)] at this
  rw [h]
  exact (isPreconnected_Ioo.prod
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1)).image _
    (by fun_prop)

/-- A connected open set of the sphere stays connected without one of its points. -/
theorem isPreconnected_diff_singleton {U : Set Sphere2} (hU : IsOpen U) (hUc : IsPreconnected U)
    (v : Sphere2) : IsPreconnected (U \ {v}) := by
  by_cases hv : v ∈ U
  swap
  · rwa [sdiff_singleton_eq_self hv]
  set e := complexChart (-v) with he
  have hvs : v ∈ e.source := by
    rw [he, complexChart_source]; exact ne_neg_of_mem_unit_sphere ℝ v
  have hnear : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e v) :=
    Filter.inter_mem (e.open_target.mem_nhds (e.map_source hvs))
      ((e.continuousAt_symm (e.map_source hvs)).preimage_mem_nhds
        (by rw [e.left_inv hvs]; exact hU.mem_nhds hv))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hnear
  refine isPreconnected_diff_of_nhds hU hUc isClosed_singleton
    (G := e.symm '' (ball (e v) r \ {e v})) ((isPreconnected_ball_diff _ _).image _
      (e.continuousOn_symm.mono fun x hx => (hrs hx.1).1)) ?_ ?_
  · rintro _ ⟨x, ⟨hx, hxv⟩, rfl⟩
    refine ⟨(hrs hx).2, fun h => hxv ?_⟩
    rw [mem_singleton_iff] at h ⊢
    rw [← e.right_inv (hrs hx).1, h]
  · rintro x ⟨-, rfl⟩
    refine ⟨e.source ∩ e ⁻¹' ball (e x) r, (e.continuousOn.isOpen_inter_preimage e.open_source
      isOpen_ball).mem_nhds ⟨hvs, mem_ball_self hr⟩, fun y ⟨⟨hys, hy⟩, hyx⟩ => ?_⟩
    exact ⟨e y, ⟨hy, fun h => hyx (e.injOn hys hvs h)⟩, e.left_inv hys⟩

/-- The complement of the image of a closed set under a stereographic projection from a point off
it. -/
theorem compl_image_complexChart {A : Set Sphere2} {v : Sphere2} (hv : v ∉ A) :
    (complexChart v '' A)ᶜ = complexChart v '' (Aᶜ \ {v}) := by
  set φ := complexChart v with hφ
  have hA : A ⊆ φ.source := fun x hx => by
    rw [hφ, complexChart_source]; exact fun h => hv ((mem_singleton_iff.1 h) ▸ hx)
  have hAv : Aᶜ \ {v} ⊆ φ.source := fun x hx => by
    rw [hφ, complexChart_source]; exact hx.2
  ext z
  obtain ⟨x, hx, rfl⟩ : z ∈ φ '' φ.source := by
    rw [φ.image_source_eq_target, hφ, complexChart_target]; trivial
  rw [mem_compl_iff, φ.injOn.mem_image_iff hA hx, φ.injOn.mem_image_iff hAv hx]
  have hxv : x ≠ v := by
    rw [hφ, complexChart_source] at hx; exact hx
  simp [hxv]

/-- **Janiszewski's theorem** on the sphere: closed connected sets whose intersection splits in
two closed parts separate it, if they do not cover it. -/
theorem not_isPreconnected_compl_union {A B P Q : Set Sphere2} (hA : IsClosed A) (hB : IsClosed B)
    (hP : IsClosed P) (hQ : IsClosed Q) (hI : A ∩ B = P ∪ Q) (hd : Disjoint P Q) {p q : Sphere2}
    (hp : p ∈ P) (hq : q ∈ Q) (hAc : IsPreconnected A) (hBc : IsPreconnected B) {v : Sphere2}
    (hv : v ∉ A ∪ B) : ¬ IsPreconnected (A ∪ B)ᶜ := by
  intro hc
  set U := (A ∪ B)ᶜ with hU
  have hUo : IsOpen U := (hA.union hB).isOpen_compl
  have hvU : v ∈ U := hv
  have hUv : IsPreconnected (U \ {v}) := isPreconnected_diff_singleton hUo hc v
  set φ := complexChart v with hφ
  have hs : ∀ {C : Set Sphere2}, C ⊆ A ∪ B → C ⊆ φ.source := fun hC => by
    rw [hφ, complexChart_source]
    exact fun x hx h => hv ((mem_singleton_iff.1 h) ▸ hC hx)
  have hcomp : ∀ {C : Set Sphere2}, IsClosed C → C ⊆ A ∪ B → IsCompact (φ '' C) :=
    fun hC hCs => hC.isCompact.image_of_continuousOn (φ.continuousOn.mono (hs hCs))
  have hsubA : A ⊆ A ∪ B := subset_union_left
  have hsubB : B ⊆ A ∪ B := subset_union_right
  have hinter : ∀ {C D : Set Sphere2}, C ⊆ A ∪ B → D ⊆ A ∪ B →
      φ '' (C ∩ D) = φ '' C ∩ φ '' D := fun hC hD =>
    φ.injOn.image_inter (hs hC) (hs hD)
  have hPA : P ⊆ A ∪ B := fun x hx => hsubA (hI.ge (Or.inl hx) : x ∈ A ∩ B).1
  have hQA : Q ⊆ A ∪ B := fun x hx => hsubA (hI.ge (Or.inr hx) : x ∈ A ∩ B).1
  refine Canon.not_isPreconnected_compl_union (hcomp hA hsubA) (hcomp hB hsubB)
    (hcomp hP hPA).isClosed (hcomp hQ hQA).isClosed
    (by rw [← hinter hsubA hsubB, hI, image_union]) ?_
    (mem_image_of_mem φ hp) (mem_image_of_mem φ hq)
    (hAc.image _ (φ.continuousOn.mono (hs hsubA))) subset_rfl
    (mem_image_of_mem φ (hI.ge (Or.inl hp) : p ∈ A ∩ B).1)
    (mem_image_of_mem φ (hI.ge (Or.inr hq) : q ∈ A ∩ B).1)
    (hBc.image _ (φ.continuousOn.mono (hs hsubB))) subset_rfl
    (mem_image_of_mem φ (hI.ge (Or.inl hp) : p ∈ A ∩ B).2)
    (mem_image_of_mem φ (hI.ge (Or.inr hq) : q ∈ A ∩ B).2) ?_
  · exact disjoint_image_image fun x hx y hy h => hd.ne_of_mem hx hy
      (φ.injOn (hs hPA hx) (hs hQA hy) h)
  · rw [← image_union]
    rw [compl_image_complexChart hv]
    exact hUv.image _ (φ.continuousOn.mono fun y hy => by
      rw [hφ, complexChart_source]; exact hy.2)

/-- Closed connected sets covering the sphere meet in a connected set. -/
theorem isPreconnected_inter {A B : Set Sphere2} (hA : IsClosed A) (hB : IsClosed B)
    (hAc : IsPreconnected A) (hBc : IsPreconnected B) (hcov : A ∪ B = univ) :
    IsPreconnected (A ∩ B) := by
  rcases (A \ B).eq_empty_or_nonempty with he | ⟨a, haA, haB⟩
  · rwa [inter_eq_left.2 (sdiff_eq_empty.1 he)]
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (hA.inter hB)]
  intro u w hu hw hcuw huw
  by_contra hne
  push Not at hne
  obtain ⟨⟨q, hqI, hqu⟩, ⟨p, hpI, hpw⟩⟩ := And.intro (not_subset.1 hne.1) (not_subset.1 hne.2)
  -- a small disc around `a`, off `B`
  set e := complexChart (-a) with he
  have has : a ∈ e.source := by rw [he, complexChart_source]; exact ne_neg_of_mem_unit_sphere ℝ a
  have hnear : e.target ∩ e.symm ⁻¹' Bᶜ ∈ 𝓝 (e a) :=
    Filter.inter_mem (e.open_target.mem_nhds (e.map_source has))
      ((e.continuousAt_symm (e.map_source has)).preimage_mem_nhds
        (by rw [e.left_inv has]; exact hB.isOpen_compl.mem_nhds haB))
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  set D := e.symm '' ball (e a) r with hD
  have hDo : IsOpen D := e.isOpen_image_symm_of_subset_target isOpen_ball
    fun x hx => (hrs (ball_subset_closedBall hx)).1
  have hcl : ∀ s, s ⊆ closedBall (e a) r → ContinuousOn e.symm s := fun s hs =>
    e.continuousOn_symm.mono fun x hx => (hrs (hs hx)).1
  have hDB : ∀ x ∈ e.symm '' closedBall (e a) r, x ∉ B := by
    rintro _ ⟨x, hx, rfl⟩; exact (hrs hx).2
  have hDA : e.symm '' closedBall (e a) r ⊆ A := fun x hx =>
    ((eq_univ_iff_forall.1 hcov x).resolve_right (hDB x hx))
  have haD : a ∈ D := ⟨e a, mem_ball_self hr, e.left_inv has⟩
  have hDbar : IsClosed (e.symm '' closedBall (e a) r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hcl _ subset_rfl)).isClosed
  set C := e.symm '' sphere (e a) r
  have hCA : C ⊆ A \ D := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hDA ⟨x, sphere_subset_closedBall hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have := e.symm.injOn (hrs (ball_subset_closedBall hy)).1
      (hrs (sphere_subset_closedBall hx)).1 hyx
    exact (sphere_disjoint_ball (x := e a) (ε := r)).ne_of_mem hx hy this.symm
  have hA'c : IsPreconnected (A \ D) := by
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed (hA.sdiff hDo)]
    intro u' w' hu' hw' hcov' hd'
    wlog hCu : C ⊆ u' generalizing u' w'
    · have hCc : IsPreconnected C :=
        (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _).image
        _ (hcl _ sphere_subset_closedBall)
      refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hCc u' w' hu' hw'
        (hCA.trans hcov') (by rw [disjoint_iff_inter_eq_empty.1 hd', inter_empty])).resolve_left
          hCu |> this w' u' hw' hu' (hcov'.trans (union_comm u' w').le) hd'.symm).symm
    have key := (hA.sdiff hDo)
    have hsplit : A ⊆ (u' ∪ e.symm '' closedBall (e a) r) ∪ (w' ∩ (A \ D)) := fun x hx => by
      by_cases hxD : x ∈ D
      · obtain ⟨y, hy, rfl⟩ := hxD
        exact .inl (.inr ⟨y, ball_subset_closedBall hy, rfl⟩)
      · exact (hcov' ⟨hx, hxD⟩).imp Or.inl fun h => ⟨h, hx, hxD⟩
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hAc) _ _ (hu'.union hDbar)
      (hw'.inter key) hsplit (by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨-, hx, hxw, -, hxD⟩
        refine hd'.ne_of_mem ?_ hxw rfl
        rcases hx with hx | ⟨y, hy, rfl⟩
        · exact hx
        · rcases (mem_closedBall.1 hy).lt_or_eq with h | h
          · exact absurd ⟨y, h, rfl⟩ hxD
          · exact hCu ⟨y, h, rfl⟩) with h | h
    · refine Or.inl fun x hx => ?_
      rcases h hx.1 with h' | ⟨y, hy, rfl⟩
      · exact h'
      · rcases (mem_closedBall.1 hy).lt_or_eq with h'' | h''
        · exact absurd ⟨y, h'', rfl⟩ hx.2
        · exact hCu ⟨y, h'', rfl⟩
    · exact absurd haD (h haA).2.2
  have hI : (A \ D) ∩ B = (u ∩ (A ∩ B)) ∪ (w ∩ (A ∩ B)) := by
    rw [← union_inter_distrib_right, inter_eq_right.2 hcuw]
    refine Set.ext fun x => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hDB _ ⟨y, ball_subset_closedBall hy, rfl⟩ h.2
  refine not_isPreconnected_compl_union (hA.sdiff hDo) hB (hu.inter (hA.inter hB))
    (hw.inter (hA.inter hB)) hI (huw.mono inter_subset_left inter_subset_left)
    ⟨(hcuw hpI).resolve_right hpw, hpI⟩ ⟨(hcuw hqI).resolve_left hqu, hqI⟩ hA'c hBc
    (v := a) (by rintro (h | h); exacts [h.2 haD, haB h]) ?_
  have e' : (A \ D ∪ B)ᶜ = D := by
    ext x
    refine ⟨fun h => by_contra fun hx => h ((eq_univ_iff_forall.1 hcov x).imp (⟨·, hx⟩) id),
      fun hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    rintro (h | h)
    exacts [h.2 ⟨y, hy, rfl⟩, hDB _ ⟨y, ball_subset_closedBall hy, rfl⟩ h]
  rw [e']
  exact (convex_ball _ _).isPreconnected.image _ (hcl _ ball_subset_closedBall)

/-- A connected open set with connected complement has connected frontier. -/
theorem isPreconnected_frontier {B : Set Sphere2} (hB : IsOpen B) (hc : IsPreconnected B)
    (hc' : IsPreconnected Bᶜ) : IsPreconnected (frontier B) := by
  rw [hB.frontier_eq, Set.sdiff_eq]
  exact isPreconnected_inter isClosed_closure hB.isClosed_compl hc.closure hc'
    (eq_univ_of_forall fun x => (em (x ∈ B)).imp (fun h => subset_closure h) id)

/-- Two crossing segments on the sphere, the height rising from the crossing along one and falling
along the other, do not both have their ends joined off the level of the crossing. -/
theorem not_joined_of_cross {h : Sphere2 → ℝ} (hh : Continuous h)
    (e : OpenPartialHomeomorph Sphere2 (ℝ × ℝ)) {σ : Sphere2} (hσ : σ ∈ e.source) (he : e σ = 0)
    {r : ℝ} (hr : 0 < r) (hball : closedBall (0 : ℝ × ℝ) r ⊆ e.target)
    (hup : ∀ x, x ≠ 0 → |x| ≤ r → h σ < h (e.symm (x, 0)))
    (hdown : ∀ y, y ≠ 0 → |y| ≤ r → h (e.symm (0, y)) < h σ)
    (hA : e.symm (-r, 0) ∈ connectedComponentIn {x | h σ < h x} (e.symm (r, 0)))
    (hD : e.symm (0, -r) ∈ connectedComponentIn {x | h x < h σ} (e.symm (0, r))) : False := by
  have hUo : IsOpen {x | h σ < h x} := isOpen_lt continuous_const hh
  have hLo : IsOpen {x | h x < h σ} := isOpen_lt hh continuous_const
  have hr' : |r| ≤ r := (abs_of_pos hr).le
  have hA0 : e.symm (r, 0) ∈ {x | h σ < h x} := hup r hr.ne' hr'
  have hD0 : e.symm (0, r) ∈ {x | h x < h σ} := hdown r hr.ne' hr'
  obtain ⟨γ, hγ⟩ := ((hUo.connectedComponentIn.isConnected_iff_isPathConnected).1
    (isConnected_connectedComponentIn_iff.2 hA0)).joinedIn _ (mem_connectedComponentIn hA0) _ hA
  obtain ⟨η, hη⟩ := ((hLo.connectedComponentIn.isConnected_iff_isPathConnected).1
    (isConnected_connectedComponentIn_iff.2 hD0)).joinedIn _ (mem_connectedComponentIn hD0) _ hD
  have hγ' : ∀ t, h σ < h (γ t) := fun t =>
    connectedComponentIn_subset {x | h σ < h x} _ (hγ t)
  have hη' : ∀ t, h (η t) < h σ := fun t =>
    connectedComponentIn_subset {x | h x < h σ} _ (hη t)
  have hK : IsClosed (range γ ∪ range η) :=
    ((isCompact_range γ.continuous).union (isCompact_range η.continuous)).isClosed
  have hσK : σ ∉ range γ ∪ range η := by
    rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    exacts [(hγ' t).ne (ht ▸ rfl), (hη' t).ne (ht ▸ rfl)]
  have h0t : (0 : ℝ × ℝ) ∈ e.target := hball (mem_closedBall_self hr.le)
  have hsym0 : e.symm (0 : ℝ × ℝ) = σ := by rw [← he, e.left_inv hσ]
  obtain ⟨δ₀, hδ₀, hδK⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((e.continuousAt_symm h0t).preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds (show e.symm 0 ∈ (range γ ∪ range η)ᶜ by rw [hsym0]; exact hσK)))
  set δ := min δ₀ r with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hr
  have hδr : δ ≤ r := min_le_right _ _
  have hmem : ∀ x y : ℝ, |x| ≤ r → |y| ≤ r → (x, y) ∈ e.target := fun x y hx hy =>
    hball (mem_closedBall_zero_iff.2 (max_le hx hy))
  have hoff : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ → e.symm (x, y) ∉ range γ ∪ range η :=
    fun x y hx hy => hδK (mem_closedBall_zero_iff.2 (max_le (hx.trans (min_le_left _ _))
      (hy.trans (min_le_left _ _))))
  have hinj : ∀ {p q : ℝ × ℝ}, p ∈ e.target → q ∈ e.target → e.symm p = e.symm q → p = q :=
    fun hp hq heq => e.symm.injOn hp hq heq
  have habs : ∀ {x : ℝ}, x ∈ Icc δ r ∪ Icc (-r) (-δ) → δ ≤ |x| ∧ |x| ≤ r := by
    rintro x (hx | hx)
    · rw [abs_of_pos (hδ.trans_le hx.1)]; exact hx
    · rw [abs_of_nonpos (by linarith [hx.2])]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  -- the path with the outer parts of the segment
  set hs : ℝ → Sphere2 := fun x => e.symm (x, 0)
  have hsc : ContinuousOn hs (Icc (-r) r) := e.continuousOn_symm.comp (by fun_prop)
    fun x hx => hmem x 0 (abs_le.2 hx) (by simpa using hr.le)
  set T := range γ ∪ hs '' (Icc δ r ∪ Icc (-r) (-δ)) with hT
  have hsub : Icc δ r ∪ Icc (-r) (-δ) ⊆ Icc (-r) r := fun x hx => abs_le.1 (habs hx).2
  have hTc : IsPreconnected T := by
    have h1 : IsPreconnected (range γ ∪ hs '' Icc δ r) :=
      (isPreconnected_range γ.continuous).union (e.symm (r, 0)) ⟨0, γ.source⟩
        ⟨r, right_mem_Icc.2 hδr, rfl⟩ (isPreconnected_Icc.image _
          (hsc.mono (subset_union_left.trans hsub)))
    rw [hT, image_union, ← union_assoc]
    exact h1.union (e.symm (-r, 0)) (Or.inl ⟨1, γ.target⟩) ⟨-r, left_mem_Icc.2 (by linarith), rfl⟩
      (isPreconnected_Icc.image _ (hsc.mono (subset_union_right.trans hsub)))
  have hTcl : IsClosed T := ((isCompact_range γ.continuous).union
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hsc.mono hsub))).isClosed
  have hTup : ∀ z ∈ T, h σ < h z := by
    rintro z (⟨t, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hγ' t
    · exact hup x (fun h0 => by simpa [h0] using (hδ.trans_le (habs hx).1)) (habs hx).2
  set Q := e.symm '' ball (0 : ℝ × ℝ) δ with hQ
  have hQt : ∀ p ∈ ball (0 : ℝ × ℝ) δ, p ∈ e.target ∧ |p.1| < δ ∧ |p.2| < δ := fun p hp => by
    have h := max_lt_iff.1 (mem_ball_zero_iff.1 hp)
    exact ⟨hmem p.1 p.2 (h.1.le.trans hδr) (h.2.le.trans hδr), h⟩
  have hQo : IsOpen Q := e.isOpen_image_symm_of_subset_target isOpen_ball fun p hp => (hQt p hp).1
  have hQc : IsPreconnected Q := (convex_ball _ _).isPreconnected.image _
    (e.continuousOn_symm.mono fun p hp => (hQt p hp).1)
  have hQT : Q ⊆ Tᶜ := by
    rintro _ ⟨p, hp, rfl⟩ (hg | ⟨x, hx, hxp⟩)
    · exact hoff p.1 p.2 (hQt p hp).2.1.le (hQt p hp).2.2.le (Or.inl hg)
    · have := hinj (hmem x 0 (habs hx).2 (by simpa using hr.le)) (hQt p hp).1 hxp
      subst this
      exact (habs hx).1.not_gt (hQt _ hp).2.1
  have hσQ : σ ∈ Q := ⟨0, mem_ball_self hδ, hsym0⟩
  set O := connectedComponentIn Tᶜ σ with hO
  have hQO : Q ⊆ O := hQc.subset_connectedComponentIn hσQ hQT
  have hOo : IsOpen O := hTcl.isOpen_compl.connectedComponentIn
  -- the inner part of the segment
  set S := hs '' Icc (-δ) δ with hS
  have hδsub : Icc (-δ) δ ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) hδr
  have hSc : IsClosed S := (isCompact_Icc.image_of_continuousOn (hsc.mono hδsub)).isClosed
  have hSup : ∀ z ∈ S, h σ ≤ h z := by
    rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact (congrArg h hsym0).ge
    · exact (hup x hx0 (abs_le.2 (hδsub hx))).le
  have hSO : ∀ x ∈ Ioo (-δ) δ, hs x ∈ O := fun x hx => hQO ⟨(x, 0),
    mem_ball_zero_iff.2 (max_lt (abs_lt.2 hx) (by simpa using hδ)), rfl⟩
  have hend : ∀ x ∈ ({δ, -δ} : Set ℝ), hs x ∈ Oᶜ := fun x hx h => by
    refine connectedComponentIn_subset _ _ h (Or.inr ⟨x, ?_, rfl⟩)
    rcases hx with rfl | rfl
    exacts [Or.inl (left_mem_Icc.2 hδr), Or.inr (right_mem_Icc.2 (by linarith))]
  have hI : S ∩ Oᶜ = {hs δ} ∪ {hs (-δ)} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hxO⟩
      rcases hx.1.eq_or_lt with rfl | h1
      · exact Or.inr rfl
      rcases hx.2.eq_or_lt with rfl | h2
      · exact Or.inl rfl
      · exact absurd (hSO x ⟨h1, h2⟩) hxO
    · rintro _ (rfl | rfl)
      exacts [⟨⟨δ, right_mem_Icc.2 (by linarith), rfl⟩, hend δ (Or.inl rfl)⟩,
        ⟨⟨-δ, left_mem_Icc.2 (by linarith), rfl⟩, hend (-δ) (Or.inr rfl)⟩]
  -- the two sides of the inner part, joined below the crossing
  set vs : ℝ → Sphere2 := fun y => e.symm (0, y)
  have hvc : ContinuousOn vs (Icc (-r) r) := e.continuousOn_symm.comp (by fun_prop)
    fun y hy => hmem 0 y (by simpa using hr.le) (abs_le.2 hy)
  set L := range η ∪ vs '' Icc (δ / 2) r ∪ vs '' Icc (-r) (-(δ / 2)) with hL
  have hLc : IsPreconnected L := by
    have h1 : IsPreconnected (range η ∪ vs '' Icc (δ / 2) r) :=
      (isPreconnected_range η.continuous).union (e.symm (0, r)) ⟨0, η.source⟩
        ⟨r, right_mem_Icc.2 (by linarith), rfl⟩ (isPreconnected_Icc.image _
          (hvc.mono (Icc_subset_Icc (by linarith) le_rfl)))
    exact h1.union (e.symm (0, -r)) (Or.inl ⟨1, η.target⟩)
      ⟨-r, left_mem_Icc.2 (by linarith), rfl⟩
      (isPreconnected_Icc.image _ (hvc.mono (Icc_subset_Icc le_rfl (by linarith))))
  have hLdown : ∀ z ∈ L, h z < h σ := by
    rintro z ((⟨t, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact hη' t
    · exact hdown y (by linarith [hy.1] : 0 < y).ne'
        (abs_le.2 ⟨by linarith [hy.1], hy.2⟩)
    · exact hdown y (by linarith [hy.2] : y < 0).ne
        (abs_le.2 ⟨hy.1, by linarith [hy.2]⟩)
  have hupper : vs (δ / 2) ∈ L := Or.inl (Or.inr ⟨_, left_mem_Icc.2 (by linarith), rfl⟩)
  have hlower : vs (-(δ / 2)) ∈ L := Or.inr ⟨_, right_mem_Icc.2 (by linarith), rfl⟩
  have hhalf : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
  have huO : vs (δ / 2) ∈ O := hQO ⟨(0, δ / 2),
    mem_ball_zero_iff.2 (max_lt (by simpa using hδ) hhalf), rfl⟩
  have hLO : L ⊆ O \ S := fun z hz => by
    refine ⟨?_, fun hzS => (hSup z hzS).not_gt (hLdown z hz)⟩
    rw [hO, connectedComponentIn_eq huO]
    exact hLc.subset_connectedComponentIn hupper
      (fun w hw hwT => (hTup w hwT).not_gt (hLdown w hw)) hz
  set G := connectedComponentIn (O \ S) (vs (δ / 2))
  have hside : ∀ J : Set ℝ, Convex ℝ J → J ⊆ Ioo (-δ) δ → (0 : ℝ) ∉ J → ∀ y ∈ J, vs y ∈ L →
      e.symm '' (Ioo (-δ) δ ×ˢ J) ⊆ G := fun J hJ hJs hJ0 y hy hyL => by
    have hball' : Ioo (-δ) δ ×ˢ J ⊆ ball (0 : ℝ × ℝ) δ := fun p hp =>
      mem_ball_zero_iff.2 (max_lt (abs_lt.2 hp.1) (abs_lt.2 (hJs hp.2)))
    have hp : IsPreconnected (e.symm '' (Ioo (-δ) δ ×ˢ J)) :=
      ((convex_Ioo _ _).prod hJ).isPreconnected.image _
        (e.continuousOn_symm.mono fun p hp => (hQt p (hball' hp)).1)
    have hyG : vs y ∈ G := hLc.subset_connectedComponentIn hupper hLO hyL
    rw [show G = connectedComponentIn (O \ S) (vs y) from connectedComponentIn_eq hyG]
    refine hp.subset_connectedComponentIn ⟨(0, y), ⟨⟨by linarith, hδ⟩, hy⟩, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hQO ⟨p, hball' hp, rfl⟩, fun ⟨x, hx, hxp⟩ => hJ0 ?_⟩
    have := hinj (hmem x 0 (abs_le.2 (hδsub hx)) (by simpa using hr.le)) (hQt p (hball' hp)).1 hxp
    subst this
    exact hp.2
  have hpre : IsPreconnected (O \ S) := by
    refine isPreconnected_diff_of_nhds (G := G) hOo isPreconnected_connectedComponentIn hSc
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) ?_
    rintro _ ⟨hxO, x, hx, rfl⟩
    have hx' : x ∈ Ioo (-δ) δ := by
      refine ⟨hx.1.lt_of_ne fun hh => ?_, hx.2.lt_of_ne fun hh => ?_⟩
      exacts [hend _ (Or.inr hh.symm) hxO, hend _ (Or.inl hh) hxO]
    refine ⟨Q, hQo.mem_nhds ⟨(x, 0), mem_ball_zero_iff.2
      (max_lt (abs_lt.2 hx') (by simpa using hδ)), rfl⟩, ?_⟩
    rintro _ ⟨⟨⟨a, b⟩, hp, rfl⟩, hpS⟩
    obtain ⟨-, ha, hb⟩ := hQt _ hp
    rw [abs_lt] at ha hb
    rcases lt_trichotomy b 0 with hb0 | rfl | hb0
    · exact hside (Ioo (-δ) 0) (convex_Ioo _ _) (Ioo_subset_Ioo le_rfl hδ.le)
        (fun h => h.2.false) (-(δ / 2)) ⟨by linarith, by linarith⟩ hlower
        ⟨(a, b), ⟨ha, hb.1, hb0⟩, rfl⟩
    · exact absurd ⟨a, ⟨ha.1.le, ha.2.le⟩, rfl⟩ hpS
    · exact hside (Ioo 0 δ) (convex_Ioo _ _) (Ioo_subset_Ioo (by linarith) le_rfl)
        (fun h => h.1.false) (δ / 2) ⟨by linarith, by linarith⟩ hupper
        ⟨(a, b), ⟨ha, hb0, hb.2⟩, rfl⟩
  have hne : Disjoint ({hs δ} : Set Sphere2) {hs (-δ)} := by
    rw [disjoint_singleton]
    intro heq
    have := congrArg Prod.fst (hinj (hmem δ 0 (abs_le.2 ⟨by linarith, hδr⟩) (by simpa using hr.le))
      (hmem (-δ) 0 (abs_le.2 ⟨by linarith, by linarith⟩) (by simpa using hr.le)) heq)
    simp at this
    linarith
  refine not_isPreconnected_compl_union hSc hOo.isClosed_compl isClosed_singleton
    isClosed_singleton hI hne rfl rfl (isPreconnected_Icc.image _ (hsc.mono hδsub))
    (isPreconnected_compl_connectedComponentIn_compl hTc ⟨_, Or.inl ⟨0, rfl⟩⟩ σ)
    (v := vs (δ / 2)) ?_ ?_
  · rintro (h | h)
    exacts [(hSup _ h).not_gt (hLdown _ hupper), h huO]
  · rwa [compl_union, compl_compl, inter_comm, ← Set.sdiff_eq]

end Sphere2

end Canon

end
