/-
Tests for boundary patterns of 3-manifolds and the homeomorphisms that respect them.
-/
import Canon.Lemmas.FockGoncharov.TrivalentVertex
import Canon.Lemmas.Links3.Manifold3.SolidTorusCurves
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Published3.Manifold3.PatternHomeomorphic

/-!
# Tests for `Published3.IsBoundaryPattern` and `Published3.PatternHomeomorphic`

* Examples of patterns: none; one simple closed curve; disjoint patterns together; the longitudes
  and the meridian of a solid torus; three arcs with common ends in its boundary.
* Non-examples: a point, an arc, the core of a solid torus, which does not lie in the boundary, and
  a meridian with a longitude, which cross.
* Homeomorphisms take patterns to patterns.
* Manifolds with empty patterns are homeomorphic exactly when the manifolds are.
* The relation is reflexive, symmetric and transitive.
* A solid torus with a longitude is homeomorphic to the same with another longitude, but not to the
  solid torus with a meridian; a manifold with a curve is not homeomorphic to one without.
-/

namespace Published3.PatternHomeomorphicSanity

open Metric Set TopManifold FockGoncharov.IsMarkedTrivalentGraph

section Pattern

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Example. The pattern may be empty. -/
theorem isBoundaryPattern_empty (hM : IsTopologicalManifold 3 M) :
    IsBoundaryPattern (∅ : Set M) :=
  ⟨hM, empty_subset _, 0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- Example. A simple closed curve in the boundary. -/
theorem isBoundaryPattern_curve (hM : IsTopologicalManifold 3 M) {c : Set M}
    (hc : Surface.IsSimpleClosedCurve c) (hb : c ⊆ boundary 3 M) : IsBoundaryPattern c :=
  ⟨hM, hb, 1, fun _ => c, fun _ => Or.inl hc, fun i j h => (h (Subsingleton.elim i j)).elim,
    (iUnion_const c).symm⟩

/-- Property. Two disjoint patterns together are a pattern. -/
theorem isBoundaryPattern_union {P Q : Set M} (hP : IsBoundaryPattern P) (hQ : IsBoundaryPattern Q)
    (h : Disjoint P Q) : IsBoundaryPattern (P ∪ Q) := by
  obtain ⟨hM, hPb, m, c, hc, hcd, rfl⟩ := hP
  obtain ⟨-, hQb, n, d, hd, hdd, rfl⟩ := hQ
  have h' : ∀ i j, Disjoint (c i) (d j) := fun i j =>
    h.mono (subset_iUnion c i) (subset_iUnion d j)
  have h1 : ∀ i, Surface.IsSimpleClosedCurve (Sum.elim c d i) ∨
      IsTrivalentGraph (Sum.elim c d i) := Sum.rec hc hd
  have h2 : Pairwise fun i j => Disjoint (Sum.elim c d i) (Sum.elim c d j) := by
    rintro (i | i) (j | j) hij
    exacts [hcd fun e => hij (congrArg _ e), h' i j, (h' j i).symm,
      hdd fun e => hij (congrArg _ e)]
  refine ⟨hM, union_subset hPb hQb, m + n, fun i => Sum.elim c d (finSumFinEquiv.symm i),
    fun i => h1 _, fun i j hij => h2 (finSumFinEquiv.symm.injective.ne hij), ?_⟩
  rw [finSumFinEquiv.symm.surjective.iUnion_comp (Sum.elim c d), iUnion_sum]
  rfl

/-- Property. Homeomorphisms take patterns to patterns. -/
theorem isBoundaryPattern_image {P : Set M} (hP : IsBoundaryPattern P) (h : M ≃ₜ N) :
    IsBoundaryPattern (h '' P) := by
  obtain ⟨hM, hPb, n, c, hc, hcd, rfl⟩ := hP
  refine ⟨hM.of_homeomorph h, (image_mono hPb).trans (image_boundary (n := 3) h).subset, n,
    fun i => h '' c i, fun i => ?_,
    fun i j hij => (disjoint_image_iff h.injective).2 (hcd hij), image_iUnion⟩
  refine (hc i).imp ?_ ?_
  · rintro ⟨γ, hγ, hr⟩
    exact ⟨h ∘ γ, h.isEmbedding.comp hγ, (range_comp h γ).trans (congrArg _ hr)⟩
  · rintro ⟨V, m, edge, hG, hv, hs⟩
    have hend : ∀ d, edgeEnd (fun j => (h : C(M, N)).comp (edge j)) d = h (edgeEnd edge d) :=
      fun _ => rfl
    refine ⟨V.map h.toEquiv.toEmbedding, m, fun j => (h : C(M, N)).comp (edge j),
      ⟨fun d => Finset.mem_map_of_mem _ (hG.1 d),
        fun i j s t h0 h1 hst => hG.2 i j s t h0 h1 (h.injective hst)⟩, ?_, ?_⟩
    · simp only [Finset.mem_map, forall_exists_index, and_imp, valence, hend]
      rintro _ v hvV rfl
      rw [← hv v hvV, valence]
      exact congrArg _ (ext fun d => h.injective.eq_iff)
    · change h '' c i = _
      rw [hs, support, support, image_union, image_iUnion, Finset.coe_map]
      exact congrArg _ (iUnion_congr fun j => (range_comp h (edge j)).symm)

private theorem nonempty_of_support {n : ℕ} {V : Finset M} {edge : Fin n → C(unitInterval, M)}
    (hG : IsGraphOn V edge) (h : (support V edge).Nonempty) : V.Nonempty := by
  obtain ⟨x, hx | hx⟩ := h
  · exact ⟨x, hx⟩
  · exact ⟨_, hG.1 ((mem_iUnion.1 hx).choose, false)⟩

/-- Non-example. A point or an arc is no pattern: around a vertex a trivalent graph does not fit
into the line. -/
theorem not_isBoundaryPattern_of_injOn {P : Set M} (hP : P.Nonempty) {f : M → ℝ}
    (hf : ContinuousOn f P) (hinj : InjOn f P) : ¬ IsBoundaryPattern P := by
  rintro ⟨-, -, n, c, hc, -, rfl⟩
  obtain ⟨i, hi⟩ := nonempty_iUnion.1 hP
  have hsub := subset_iUnion c i
  rcases hc i with ⟨γ, hγ, hr⟩ | ⟨V, m, edge, hG, hv, hs⟩
  · have hmem : ∀ z, γ z ∈ ⋃ i, c i := fun z => hsub (hr.subset (mem_range_self z))
    exact Circle.not_injective_of_continuous_real (hf.comp_continuous hγ.continuous hmem)
      fun z w h => hγ.injective (hinj (hmem z) (hmem w) h)
  · obtain ⟨v, hvV⟩ := nonempty_of_support hG (hs ▸ hi)
    rw [hs] at hsub
    exact hG.not_injOn_of_valence (hv v hvV) Filter.univ_mem (hf.mono (by simpa using hsub))
      (hinj.mono (by simpa using hsub))

end Pattern

section SolidTorus

/-- Example. The curves that run once along the boundary of the solid torus. -/
theorem isBoundaryPattern_longitude {φ : Circle → closedBall (0 : ℂ) 1} (hφ : Continuous φ)
    (h : ∀ w, ‖(φ w : ℂ)‖ = 1) :
    IsBoundaryPattern {p : closedBall (0 : ℂ) 1 × Circle | p.1 = φ p.2} :=
  isBoundaryPattern_curve isTopologicalManifold_solidTorus (isSimpleClosedCurve_graph hφ)
    fun p hp => by
      rw [boundary_solidTorus]
      exact (congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) hp).trans (h _)

/-- Example. The boundary circle of a disc `D² × {1}` of the solid torus. -/
theorem isBoundaryPattern_meridian :
    IsBoundaryPattern {p : closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1 ∧ p.2 = 1} :=
  isBoundaryPattern_curve isTopologicalManifold_solidTorus isSimpleClosedCurve_meridian
    fun p hp => by
      rw [boundary_solidTorus]
      exact hp.1

/-- Non-example. The core of the solid torus is a simple closed curve, but it does not lie in the
boundary. -/
theorem not_isBoundaryPattern_core :
    ¬ IsBoundaryPattern {p : closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ) = 0} := by
  rintro ⟨-, h, -⟩
  have := h (a := (⟨0, by simp⟩, 1)) rfl
  simp [boundary_solidTorus] at this

/-- Three arcs of the boundary of the solid torus from `(1, 1)` to `(exp i, 1)`. -/
noncomputable def arc (k : Fin 3) : C(unitInterval, closedBall (0 : ℂ) 1 × Circle) where
  toFun t := (⟨Circle.exp t, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
    Circle.exp (k * (t * (1 - t))))

/-- The arcs are simple and meet only in their ends. -/
private theorem arc_eq {j k : Fin 3} {s t : unitInterval} (h : arc j s = arc k t) :
    s = t ∧ (j = k ∨ s = 0 ∨ s = 1) := by
  have h1 : Circle.exp s = Circle.exp t := Circle.ext (congrArg (fun p => (p.1 : ℂ)) h)
  obtain rfl : s = t := Subtype.ext
    (Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.two_le_pi]) s.2 t.2 h1)
  have h2 : ∀ k : Fin 3, (k * (s * (1 - s)) : ℝ) ∈ Icc (0 : ℝ) 1 := fun k => by
    have hk : (k : ℝ) ≤ 2 := by exact_mod_cast k.is_le
    have hs := mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)
    refine ⟨mul_nonneg (by positivity) hs, ?_⟩
    nlinarith [sq_nonneg (s - 1 / 2 : ℝ)]
  have h3 := Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.two_le_pi]) (h2 j) (h2 k)
    (congrArg Prod.snd h)
  refine ⟨rfl, ?_⟩
  rcases mul_eq_mul_right_iff.1 h3 with h3 | h3
  · exact Or.inl (Fin.ext (by exact_mod_cast h3))
  · rcases mul_eq_zero.1 h3 with h3 | h3
    · exact Or.inr (Or.inl (Subtype.ext h3))
    · exact Or.inr (Or.inr (Subtype.ext (sub_eq_zero.1 h3).symm))

/-- Example. The three arcs form a trivalent graph. -/
theorem isBoundaryPattern_arcs : IsBoundaryPattern (⋃ k, range (arc k)) := by
  have h0 : ∀ k b, arc k (cond b 1 0) = arc 0 (cond b 1 0) := fun k b => by
    cases b <;> simp [arc]
  let V : Bool ↪ closedBall (0 : ℂ) 1 × Circle :=
    ⟨fun b => arc 0 (cond b 1 0), fun b b' h => by
      have := (arc_eq h).1
      revert this
      cases b <;> cases b' <;> simp⟩
  refine ⟨isTopologicalManifold_solidTorus, iUnion_subset fun k => ?_, 1, fun _ => _, fun _ =>
    Or.inr ⟨Finset.univ.map V, 3, arc, ⟨fun d => ?_, fun j k s t h0 h1 h => ?_⟩, ?_, ?_⟩,
    fun i j h => (h (Subsingleton.elim i j)).elim, (iUnion_const _).symm⟩
  · rintro _ ⟨t, rfl⟩
    rw [boundary_solidTorus]
    exact Circle.norm_coe _
  · exact Finset.mem_map.2 ⟨d.2, Finset.mem_univ _, (h0 d.1 d.2).symm⟩
  · obtain ⟨hst, hjk | hs | hs⟩ := arc_eq h
    exacts [⟨hjk, hst⟩, (h0 hs).elim, (h1 hs).elim]
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ b rfl
    have : {d | edgeEnd arc d = V b} = (fun k => (k, b)) '' univ := by
      ext ⟨k, b'⟩
      simp [edgeEnd, h0, show ∀ b, arc 0 (cond b 1 0) = V b from fun _ => rfl, eq_comm]
    rw [valence, this, ncard_image_of_injective _ fun j k h => congrArg Prod.fst h, ncard_univ,
      Nat.card_fin]
  · refine (union_eq_right.2 fun v hv => ?_).symm
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hv
    exact mem_iUnion.2 ⟨0, mem_range_self _⟩

/-- The circle without the point `1` fits into the line. -/
private theorem continuousOn_arg_neg : ContinuousOn (fun z : ℂ => (-z).arg) {z | ‖z‖ = 1 ∧ z ≠ 1} ∧
    InjOn (fun z : ℂ => (-z).arg) {z | ‖z‖ = 1 ∧ z ≠ 1} := by
  constructor
  · refine fun z hz => (Complex.continuousAt_arg ?_).comp_continuousWithinAt
      continuous_neg.continuousWithinAt
    by_contra h
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_pos, neg_ne_zero] at h
    push Not at h
    have h1 : (z.re : ℂ) = z := Complex.ext rfl h.2.symm
    have h2 : z.re = 1 := by rw [← Real.norm_of_nonneg h.1, ← Complex.norm_real, h1, hz.1]
    exact hz.2 (Complex.ext h2 h.2)
  · exact fun z hz w hw h => neg_injective (Complex.ext_norm_arg (by simp [hz.1, hw.1]) h)

/-- Non-example. A meridian and a longitude of the solid torus cross.  In no other point three edges
could meet, and one vertex alone has an even valence. -/
theorem not_isBoundaryPattern_crossing : ¬ IsBoundaryPattern
    ({p : closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ) = 1} ∪ {p | ‖(p.1 : ℂ)‖ = 1 ∧ p.2 = 1}) := by
  rintro ⟨-, -, n, c, hc, hcd, hP⟩
  let v : closedBall (0 : ℂ) 1 × Circle := (⟨1, by simp⟩, 1)
  have hsub := fun i => (subset_iUnion c i).trans hP.superset
  -- every nonempty piece is a simple closed curve
  have h1 : ∀ i, (c i).Nonempty → Surface.IsSimpleClosedCurve (c i) := fun i hi => by
    refine (hc i).resolve_right ?_
    rintro ⟨V, m, edge, hG, hv, hs⟩
    have hV : ∀ u ∈ V, u = v := fun u hu => by
      by_contra huv
      by_cases h : u.2 = 1
      · have hU : {p : closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ) ≠ 1} ∈ nhds u :=
          (isOpen_ne.preimage (by fun_prop)).mem_nhds
            fun h' => huv (Prod.ext (Subtype.ext h') h)
        have hU' : ∀ p ∈ support V edge ∩ {p | (p.1 : ℂ) ≠ 1}, ‖(p.1 : ℂ)‖ = 1 ∧ p.2 = 1 :=
          fun p hp => (hsub i (hs.superset hp.1)).resolve_left hp.2
        refine hG.not_injOn_of_valence (hv u hu) hU (f := fun p => (-(p.1 : ℂ)).arg)
          (continuousOn_arg_neg.1.comp (by fun_prop) fun p hp => ⟨(hU' p hp).1, hp.2⟩) ?_
        exact fun p hp q hq h => Prod.ext (Subtype.ext (continuousOn_arg_neg.2
          ⟨(hU' p hp).1, hp.2⟩ ⟨(hU' q hq).1, hq.2⟩ h)) ((hU' p hp).2.trans (hU' q hq).2.symm)
      · have hU : {p : closedBall (0 : ℂ) 1 × Circle | p.2 ≠ 1} ∈ nhds u :=
          (isOpen_ne.preimage continuous_snd).mem_nhds h
        have hU' : ∀ p ∈ support V edge ∩ {p | p.2 ≠ 1}, (p.1 : ℂ) = 1 :=
          fun p hp => (hsub i (hs.superset hp.1)).resolve_right fun h => hp.2 h.2
        have hne : ∀ w : Circle, w ≠ 1 → ‖(w : ℂ)‖ = 1 ∧ (w : ℂ) ≠ 1 :=
          fun w hw => ⟨w.norm_coe, fun h => hw (Circle.ext h)⟩
        refine hG.not_injOn_of_valence (hv u hu) hU (f := fun p => (-(p.2 : ℂ)).arg)
          (continuousOn_arg_neg.1.comp (by fun_prop) fun p hp => hne p.2 hp.2) ?_
        exact fun p hp q hq h => Prod.ext (Subtype.ext ((hU' p hp).trans (hU' q hq).symm))
          (Circle.ext (continuousOn_arg_neg.2 (hne p.2 hp.2) (hne q.2 hq.2) h))
    obtain ⟨u, hu⟩ := nonempty_of_support hG (hs ▸ hi)
    have h2 := hv u hu
    rw [valence, show {d | edgeEnd edge d = u} = univ from
      eq_univ_of_forall fun d => (hV _ (hG.1 d)).trans (hV u hu).symm, ncard_univ] at h2
    simp at h2
    omega
  have hcl : ∀ i, IsClosed (c i) := fun i => by
    rcases (c i).eq_empty_or_nonempty with h | h
    exacts [h ▸ isClosed_empty, (h1 i h).isCompact.isClosed]
  -- so the meridian and the longitude are in one simple closed curve
  have h2 : ∀ {C : Set (closedBall (0 : ℂ) 1 × Circle)}, Surface.IsSimpleClosedCurve C →
      C ⊆ ⋃ i, c i → ∃ i, C ⊆ c i := fun hC h =>
    TangleB.exists_subset_of_isPreconnected hC.isConnected.isPreconnected hC.isConnected.nonempty
      hcl (fun _ _ h => hcd h) h
  obtain ⟨i, hi⟩ := h2 (isSimpleClosedCurve_graph (φ := fun _ => ⟨1, by simp⟩) continuous_const)
    fun p hp => hP.subset (Or.inl (congrArg Subtype.val hp))
  obtain ⟨j, hj⟩ := h2 isSimpleClosedCurve_meridian (subset_union_right.trans hP.subset)
  have hvi : v ∈ c i := hi rfl
  have hvj : v ∈ c j := hj ⟨by simp [v], rfl⟩
  obtain rfl : i = j := by
    by_contra h
    exact disjoint_left.1 (hcd h) hvi hvj
  -- which the common point would cut in two
  let f (p : closedBall (0 : ℂ) 1 × Circle) : ℝ := ‖(p.2 : ℂ) - 1‖ - ‖(p.1 : ℂ) - 1‖
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have hm : ((⟨-1, by simp⟩, 1) : closedBall (0 : ℂ) 1 × Circle) ∈ c i \ {v} :=
    ⟨hj ⟨by simp, rfl⟩, fun h => hne (congrArg (fun p => (p.1 : ℂ)) h)⟩
  have hl : ((⟨1, by simp⟩, -1) : closedBall (0 : ℂ) 1 × Circle) ∈ c i \ {v} :=
    ⟨hi rfl, fun h => hne (congrArg (fun p => (p.2 : ℂ)) h)⟩
  have hc' := ((h1 i ⟨v, hvi⟩).isConnected_diff_singleton hvi).isPreconnected
  obtain ⟨p, ⟨hp, hpv⟩, hfp⟩ := (hc'.image f (by fun_prop)).ordConnected.out
    (mem_image_of_mem f hm) (mem_image_of_mem f hl)
    (show (0 : ℝ) ∈ Icc _ _ by constructor <;> norm_num [f])
  refine hpv ?_
  rcases hsub i hp with h | h
  · have : (p.1 : ℂ) = 1 := h
    simp only [f, this, sub_self, norm_zero, sub_zero, norm_eq_zero, sub_eq_zero] at hfp
    exact Prod.ext (Subtype.ext this) (Circle.ext hfp)
  · simp only [f, h.2, Circle.coe_one, sub_self, norm_zero, zero_sub, neg_eq_zero, norm_eq_zero,
      sub_eq_zero] at hfp
    exact Prod.ext (Subtype.ext hfp) h.2

end SolidTorus

section Homeomorphic

variable {M N L : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
  {P : {P : Set M // IsBoundaryPattern P}} {Q : {Q : Set N // IsBoundaryPattern Q}}
  {R : {R : Set L // IsBoundaryPattern R}}

/-- Property. Every manifold with a pattern is homeomorphic to itself. -/
theorem refl (P : {P : Set M // IsBoundaryPattern P}) : PatternHomeomorphic P P :=
  ⟨Homeomorph.refl M, image_id _⟩

/-- Property. The relation is symmetric. -/
theorem symm (h : PatternHomeomorphic P Q) : PatternHomeomorphic Q P := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, by rw [← hf, f.image_symm, f.preimage_image]⟩

/-- Property. Homeomorphisms can be composed. -/
theorem trans (h : PatternHomeomorphic P Q) (h' : PatternHomeomorphic Q R) :
    PatternHomeomorphic P R := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f.trans g, by rw [← hg, ← hf, ← image_comp]; rfl⟩

/-- Property. With empty patterns the manifolds only need to be homeomorphic. -/
theorem empty_iff (hM : IsBoundaryPattern (∅ : Set M)) (hN : IsBoundaryPattern (∅ : Set N)) :
    PatternHomeomorphic ⟨∅, hM⟩ ⟨∅, hN⟩ ↔ Nonempty (M ≃ₜ N) :=
  ⟨fun ⟨h, _⟩ => ⟨h⟩, fun ⟨h⟩ => ⟨h, image_empty h⟩⟩

/-- Example. The solid torus with the longitude `{1} × S¹` is homeomorphic to the solid torus with
the longitude that turns once around the core: the homeomorphism `(z, w) ↦ (w z, w)` takes one to
the other. -/
theorem longitude (hP : IsBoundaryPattern {p : closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ) = 1})
    (hQ : IsBoundaryPattern {p : closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ) = p.2}) :
    PatternHomeomorphic ⟨_, hP⟩ ⟨_, hQ⟩ := by
  have hmem : ∀ (w : Circle) (z : closedBall (0 : ℂ) 1), (w : ℂ) * z ∈ closedBall (0 : ℂ) 1 :=
    fun w z => by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 z.2
  refine ⟨{ toFun := fun p => (⟨p.2 * p.1, hmem p.2 p.1⟩, p.2)
            invFun := fun p => (⟨(p.2⁻¹ : Circle) * p.1, hmem p.2⁻¹ p.1⟩, p.2)
            left_inv := fun p => Prod.ext (Subtype.ext (by simp)) rfl
            right_inv := fun p => Prod.ext (Subtype.ext (by simp)) rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (congrArg ((q.2 : ℂ) * ·) hq).trans (mul_one _)
  · intro hp
    refine ⟨(⟨1, by simp⟩, p.2), rfl, Prod.ext (Subtype.ext ?_) rfl⟩
    exact (mul_one _).trans hp.symm

/-- Non-example. The solid torus with a longitude is not homeomorphic to the solid torus with a
meridian, which bounds a disc. -/
theorem not_meridian (hP : IsBoundaryPattern {p : closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ) = 1})
    (hQ : IsBoundaryPattern {p : closedBall (0 : ℂ) 1 × Circle | ‖(p.1 : ℂ)‖ = 1 ∧ p.2 = 1}) :
    ¬ PatternHomeomorphic ⟨_, hP⟩ ⟨_, hQ⟩ := by
  rintro ⟨h, hPQ⟩
  have h1 : ∀ w : Circle, (h (⟨1, by simp⟩, w)).2 = 1 := fun w => (hPQ.subset ⟨_, rfl, rfl⟩).2
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  refine Circle.not_nullhomotopic_of_comp_eq_id ⟨fun w => (h (⟨1, by simp⟩, w)).1, by fun_prop⟩
    ⟨fun z => (h.symm (z, 1)).2, by fun_prop⟩ (fun w => ?_)
    (Circle.nullhomotopic_of_contractibleSpace _)
  have h2 : ((h (⟨1, by simp⟩, w)).1, (1 : Circle)) = h (⟨1, by simp⟩, w) :=
    Prod.ext rfl (h1 w).symm
  exact congrArg Prod.snd ((congrArg h.symm h2).trans (h.symm_apply_apply _))

/-- Non-example. A manifold with a curve is not homeomorphic to one without. -/
theorem not_empty (hM : IsBoundaryPattern (∅ : Set M)) (hQ : (Q : Set N).Nonempty) :
    ¬ PatternHomeomorphic ⟨∅, hM⟩ Q := by
  rintro ⟨h, hPQ⟩
  exact hQ.ne_empty (hPQ.symm.trans (image_empty h))

end Homeomorphic

end Published3.PatternHomeomorphicSanity
