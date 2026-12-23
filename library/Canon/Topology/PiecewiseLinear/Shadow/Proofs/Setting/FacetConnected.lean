/-
Top simplices of connected combinatorial manifolds.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.SignedVolume
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LocalLinks
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Top simplices of connected combinatorial manifolds

In a combinatorial manifold with boundary each simplex lies in a top simplex, and, when the space
is connected, any two top simplices are joined by a chain of top simplices in which neighbours
share a facet.

## Main results

* `HandleCalculus.card_le_of_isCombinatorialManifoldWithBoundary`: the dimension.
* `HandleCalculus.exists_topFace`: each simplex lies in a top one.
* `HandleCalculus.reflTransGen_shareFacet`: chains of neighbours.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open StandardSimplex (verts affineIndependent_verts)

namespace HandleCalculus

/-- Two top simplices of a complex of dimension `d` share a facet. -/
def ShareFacet {E : Type*} [DecidableEq E] [AddCommGroup E] [Module ℝ E]
    (T : SimplicialComplex ℝ E) (d : ℕ) (s t : Finset E) : Prop :=
  s ∈ T.faces ∧ t ∈ T.faces ∧ s.card = d + 1 ∧ t.card = d + 1 ∧ (s ∩ t).card = d

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {m : ℕ} {T : SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] in
/-- A simplex covered by finitely many simplices has at most as many vertices as one of them. -/
theorem card_le_of_cover {C : Set (Finset E)} (hC : C.Finite) {k : ℕ}
    (hk : ∀ s ∈ C, s.card ≤ k) {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hcov : convexHull ℝ (s : Set E) ⊆ ⋃ t ∈ C, convexHull ℝ (t : Set E)) : s.card ≤ k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show s.card ≠ 0 by omega)
  let e := s.equivFinOfCardEq hj
  have hrange : Set.range (fun i ↦ (e.symm i : E)) = (s : Set E) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  obtain ⟨t, ht, htc, -⟩ := exists_common_simplex hC (n := j)
    (fun t ht ↦ (hk t ht).trans (by omega)) (p := fun i ↦ (e.symm i : E))
    (hs.comp_embedding e.symm.toEmbedding) (hrange.symm ▸ hcov)
  have := hk t ht
  omega

/-- Piecewise affine bijections keep the dimension. -/
theorem card_le_of_bijOn {K : SimplicialComplex ℝ F} (hT : T.faces.Finite) (hK : K.faces.Finite)
    {f : E → F} (hf : IsPiecewiseAffineBijOn f T.space K.space) {k : ℕ}
    (hk : ∀ s ∈ K.faces, s.card ≤ k) {s : Finset E} (hs : s ∈ T.faces) : s.card ≤ k := by
  obtain ⟨T₁, K₁, hT₁, -, hsubT, hsubK, hfaces, -⟩ :=
    GluingSpines.exists_common_subdivisions hT hK hf
  refine card_le_of_cover hT₁ (fun u hu ↦ ?_) (T.indep hs) ?_
  · have hinj : InjOn f u := hf.bijOn.injOn.mono fun x hx ↦
      hsubT.space_eq ▸ T₁.convexHull_subset_space hu (subset_convexHull ℝ _ hx)
    rw [← Finset.card_image_of_injOn hinj]
    have hu' : u.image f ∈ K₁.faces := hfaces ▸ mem_image_of_mem _ hu
    obtain ⟨t, ht, htsub⟩ := hsubK.exists_openFace_subset hu'
    exact (Canon.card_le_of_openFace_subset (K₁.indep hu') htsub).trans (hk t ht)
  · refine (T.convexHull_subset_space hs).trans (hsubT.space_eq ▸ fun x hx ↦ ?_)
    obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hx
    exact mem_iUnion₂.2 ⟨u, hu, hxu⟩

/-- Spheres and balls of dimension `m` have simplices of at most `m + 1` vertices. -/
theorem card_le_sphere_or_ball (hT : T.faces.Finite)
    (h : T.IsCombinatorialSphere m ∨ T.IsCombinatorialBall m) {s : Finset E} (hs : s ∈ T.faces) :
    s.card ≤ m + 1 := by
  rcases h with h | h
  · obtain ⟨f, hf⟩ := (isCombinatorialSphere_iff hT).1 h
    refine card_le_of_bijOn hT finite_properFaceComplex hf (fun t ht ↦ ?_) hs
    have := Finset.card_lt_card (ht.2.1.ssubset_of_ne ht.2.2)
    rw [card_verts] at this
    omega
  · obtain ⟨f, hf⟩ := (isCombinatorialBall_iff hT).1 h
    refine card_le_of_bijOn hT finite_faceComplex hf (fun t ht ↦ ?_) hs
    exact (Finset.card_le_card ht.2).trans_eq (card_verts m)

/-- A combinatorial manifold with boundary has simplices of at most `m + 2` vertices in
dimension `m + 1`. -/
theorem card_le_of_isCombinatorialManifoldWithBoundary
    (hT : T.IsCombinatorialManifoldWithBoundary (m + 1)) {s : Finset E} (hs : s ∈ T.faces) :
    s.card ≤ m + 2 := by
  obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hs
  have hvT : {v} ∈ T.faces :=
    T.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  rcases (s.erase v).eq_empty_or_nonempty with he | he
  · have := Finset.card_erase_of_mem hv
    rw [he, Finset.card_empty] at this
    omega
  · have hmem : s.erase v ∈ (T.link {v}).faces := by
      refine ⟨T.down_closed hs (Finset.erase_subset v s) he,
        Finset.disjoint_singleton_left.2 (Finset.notMem_erase v s), ?_⟩
      rwa [← Finset.insert_eq, Finset.insert_erase hv]
    have := card_le_sphere_or_ball (finite_link hT.1 {v}) (hT.2 v hvT) hmem
    have := Finset.card_erase_of_mem hv
    omega

omit [DecidableEq E] in
/-- The space of a sphere or ball is not empty. -/
theorem nonempty_sphere_or_ball (hT : T.faces.Finite)
    (h : T.IsCombinatorialSphere m ∨ T.IsCombinatorialBall m) : T.space.Nonempty := by
  have key : ∀ {S : Set (Fin (m + 1) → ℝ)} (f : E → Fin (m + 1) → ℝ),
      IsPiecewiseAffineBijOn f T.space S → S.Nonempty → T.space.Nonempty :=
    fun f hf ⟨y, hy⟩ ↦ (hf.bijOn.surjOn hy).imp fun x hx ↦ hx.1
  rcases h with h | h
  · obtain ⟨f, hf⟩ := (isCombinatorialSphere_iff hT).1 h
    obtain ⟨q, hq⟩ := exists_bijOn_sphereModel m
    exact key _ (hq.comp hf) (by simp)
  · obtain ⟨f, hf⟩ := (isCombinatorialBall_iff hT).1 h
    obtain ⟨q, hq⟩ := exists_bijOn_ballModel m
    exact key _ (hq.comp hf) (inter_sphere_nonempty (.inr rfl))

/-- **Each simplex lies in a top one.** -/
theorem exists_topFace (hT : T.IsCombinatorialManifoldWithBoundary (m + 1)) {s : Finset E}
    (hs : s ∈ T.faces) : ∃ t ∈ T.faces, s ⊆ t ∧ t.card = m + 2 := by
  induction hd : m + 2 - s.card generalizing s with
  | zero =>
    exact ⟨s, hs, subset_rfl,
      le_antisymm (card_le_of_isCombinatorialManifoldWithBoundary hT hs) (by omega)⟩
  | succ j ih =>
    obtain ⟨x, hx⟩ := nonempty_sphere_or_ball (finite_link hT.1 s)
      (isCombinatorialSphere_or_ball_link_face hT hs (k := j) (by omega))
    obtain ⟨r, hr, -⟩ := mem_space_iff.1 hx
    obtain ⟨w, hw⟩ := (T.link s).nonempty_of_mem_faces hr
    have hws : w ∉ s := Finset.disjoint_right.1 hr.2.1 hw
    have hins : insert w s ∈ T.faces := T.down_closed hr.2.2
      (Finset.insert_subset (Finset.mem_union_right _ hw) Finset.subset_union_left)
      (Finset.insert_nonempty _ _)
    obtain ⟨t, ht, hsub, htc⟩ := ih hins (by rw [Finset.card_insert_of_notMem hws]; omega)
    exact ⟨t, ht, (Finset.subset_insert w s).trans hsub, htc⟩

omit [DecidableEq E] in
/-- Spheres and balls of positive dimension are connected. -/
theorem isPreconnected_space_sphere_or_ball (hT : T.faces.Finite)
    (h : T.IsCombinatorialSphere (m + 1) ∨ T.IsCombinatorialBall (m + 1)) :
    IsPreconnected T.space := by
  have key : ∀ {S : Set (Fin (m + 1 + 1) → ℝ)} (f : E → Fin (m + 1 + 1) → ℝ),
      IsPiecewiseAffineBijOn f T.space S → IsPreconnected S → IsPreconnected T.space := by
    intro S f hf hS
    obtain ⟨g, hg, -⟩ := exists_symm_space hT hf
    rw [← hg.bijOn.image_eq]
    exact hS.image g hg.isPiecewiseAffineOn.1
  rcases h with h | h
  · obtain ⟨f, hf⟩ := (isCombinatorialSphere_iff hT).1 h
    obtain ⟨q, hq⟩ := exists_bijOn_sphereModel (m + 1)
    refine key _ (hq.comp hf) ?_
    have hrank : 1 < Module.rank ℝ (Fin (m + 1 + 1) → ℝ) := by
      rw [rank_fun', Fintype.card_fin]
      exact_mod_cast (show 1 < m + 1 + 1 by omega)
    simpa using (isConnected_sphere hrank (0 : Fin (m + 1 + 1) → ℝ) zero_le_one).isPreconnected
  · obtain ⟨f, hf⟩ := (isCombinatorialBall_iff hT).1 h
    obtain ⟨g, hg, -⟩ := exists_symm_space hT hf
    rw [← hg.bijOn.image_eq, space_faceComplex]
    exact (convex_convexHull ℝ _).isPreconnected.image g
      (space_faceComplex (hs := affineIndependent_verts (m + 1)) ▸ hg.isPiecewiseAffineOn.1)

omit [FiniteDimensional ℝ E] in
/-- Chains of neighbours at a vertex, when those in its link are chained. -/
private theorem reflTransGen_vertex {v : E} {d : ℕ} {s t : Finset E}
    (h : Relation.ReflTransGen (ShareFacet (T.link {v}) d) s t) :
    Relation.ReflTransGen (ShareFacet T (d + 1)) (insert v s) (insert v t) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    refine ih.tail ?_
    obtain ⟨⟨ha, hva, hau⟩, ⟨hb, hvb, hbu⟩, hac, hbc, hc⟩ := hab
    rw [Finset.disjoint_singleton_left] at hva hvb
    refine ⟨by rwa [Finset.insert_eq], by rwa [Finset.insert_eq], ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hva, hac]
    · rw [Finset.card_insert_of_notMem hvb, hbc]
    · rw [← Finset.insert_inter_distrib, Finset.card_insert_of_notMem
        (fun hv ↦ hva (Finset.mem_inter.1 hv).1), hc]

/-- From chains at each vertex to chains in a connected space. -/
private theorem reflTransGen_of_local {T : SimplicialComplex ℝ E} {m : ℕ} (hT : T.IsCombinatorialManifoldWithBoundary (m + 1))
    (hconn : IsPreconnected T.space) {s t : Finset E} (hs : s ∈ T.faces) (hsc : s.card = m + 2)
    (ht : t ∈ T.faces) (htc : t.card = m + 2)
    (hloc : ∀ (v : E) (a b : Finset E), a ∈ T.faces → a.card = m + 2 → b ∈ T.faces →
      b.card = m + 2 → v ∈ a → v ∈ b → Relation.ReflTransGen (ShareFacet T (m + 1)) a b) :
    Relation.ReflTransGen (ShareFacet T (m + 1)) s t := by
  by_contra hst
  set P := {r ∈ T.faces | r.card = m + 2 ∧ Relation.ReflTransGen (ShareFacet T (m + 1)) s r}
  set Q := {r ∈ T.faces | r.card = m + 2 ∧ ¬ Relation.ReflTransGen (ShareFacet T (m + 1)) s r}
  have hclosed : ∀ {R : Set (Finset E)}, R ⊆ T.faces →
      IsClosed (⋃ r ∈ R, convexHull ℝ (r : Set E)) := fun hR ↦
    (hT.1.subset hR).isClosed_biUnion fun r _ ↦ r.finite_toSet.isClosed_convexHull ℝ
  have hcov : T.space ⊆ (⋃ r ∈ P, convexHull ℝ (r : Set E)) ∪
      ⋃ r ∈ Q, convexHull ℝ (r : Set E) := fun x hx ↦ by
    obtain ⟨r, hr, hxr⟩ := mem_space_iff.1 hx
    obtain ⟨r', hr', hsub, hc⟩ := exists_topFace hT hr
    have hx' := convexHull_mono (Finset.coe_subset.2 hsub) hxr
    by_cases h : Relation.ReflTransGen (ShareFacet T (m + 1)) s r'
    · exact .inl (mem_iUnion₂.2 ⟨r', ⟨hr', hc, h⟩, hx'⟩)
    · exact .inr (mem_iUnion₂.2 ⟨r', ⟨hr', hc, h⟩, hx'⟩)
  obtain ⟨x, hx, hy, hz⟩ := isPreconnected_closed_iff.1 hconn _ _
    (hclosed fun r hr ↦ hr.1) (hclosed fun r hr ↦ hr.1) hcov
    (by
      obtain ⟨y, hy⟩ := T.nonempty_of_mem_faces hs
      have hy' := subset_convexHull ℝ (s : Set E) hy
      exact ⟨y, T.convexHull_subset_space hs hy', mem_iUnion₂.2 ⟨s, ⟨hs, hsc, .refl⟩, hy'⟩⟩)
    (by
      obtain ⟨y, hy⟩ := T.nonempty_of_mem_faces ht
      have hy' := subset_convexHull ℝ (t : Set E) hy
      exact ⟨y, T.convexHull_subset_space ht hy', mem_iUnion₂.2 ⟨t, ⟨ht, htc, hst⟩, hy'⟩⟩)
  obtain ⟨a, ⟨ha, hac, hsa⟩, hxa⟩ := mem_iUnion₂.1 hy
  obtain ⟨b, ⟨hb, hbc, hsb⟩, hxb⟩ := mem_iUnion₂.1 hz
  obtain ⟨v, hva, hvb⟩ :=
    convexHull_nonempty_iff.1 ⟨x, T.inter_subset_convexHull ha hb ⟨hxa, hxb⟩⟩
  exact hsb (hsa.trans (hloc v a b ha hac hb hbc hva hvb))

/-- **Top simplices of a connected manifold are chained through facets.** -/
theorem reflTransGen_shareFacet (hT : T.IsCombinatorialManifoldWithBoundary (m + 1))
    (hconn : IsPreconnected T.space) {s t : Finset E} (hs : s ∈ T.faces) (hsc : s.card = m + 2)
    (ht : t ∈ T.faces) (htc : t.card = m + 2) :
    Relation.ReflTransGen (ShareFacet T (m + 1)) s t := by
  induction m generalizing T s t with
  | zero =>
    exact reflTransGen_of_local hT hconn hs hsc ht htc fun v a b ha hac hb hbc hva hvb ↦ by
      by_cases hab : a = b
      · exact hab ▸ .refl
      refine .single ⟨ha, hb, hac, hbc, le_antisymm ?_ (Finset.card_pos.2 ⟨v, by simp [hva, hvb]⟩)⟩
      by_contra h2
      push Not at h2
      have h := Finset.eq_of_subset_of_card_le (s := a ∩ b) (t := a) Finset.inter_subset_left
        (by omega)
      exact hab (Finset.eq_of_subset_of_card_le (h ▸ Finset.inter_subset_right) (by omega))
  | succ m ih =>
    exact reflTransGen_of_local hT hconn hs hsc ht htc fun v a b ha hac hb hbc hva hvb ↦ by
      have hvT : {v} ∈ T.faces :=
        T.down_closed ha (Finset.singleton_subset_iff.2 hva) (Finset.singleton_nonempty v)
      have hlink : ∀ r ∈ T.faces, v ∈ r → r.card = m + 3 → r.erase v ∈ (T.link {v}).faces := by
        intro r hr hvr hrc
        refine ⟨T.down_closed hr (Finset.erase_subset v r) ?_,
          Finset.disjoint_singleton_left.2 (Finset.notMem_erase v r),
          by rwa [← Finset.insert_eq, Finset.insert_erase hvr]⟩
        exact Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hvr]; omega)
      have hfin := finite_link hT.1 {v}
      have hball := hT.2 v hvT
      have h := reflTransGen_vertex (ih
        (isCombinatorialManifoldWithBoundary_sphere_or_ball hfin hball)
        (isPreconnected_space_sphere_or_ball hfin hball)
        (hlink a ha hva hac) (by rw [Finset.card_erase_of_mem hva]; omega)
        (hlink b hb hvb hbc) (by rw [Finset.card_erase_of_mem hvb]; omega))
      rwa [Finset.insert_erase hva, Finset.insert_erase hvb] at h
end HandleCalculus
