/-
A shadow with orientations of all regions over a signed complex.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.ConvexPieces
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.Descent
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.DirectedTrees
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopModel
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SignedBlocks
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SimpleTriangulation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Assembly
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Models
import Canon.Topology.PiecewiseLinear.Shadow.Embedding

/-!
# Shadows with oriented regions

Over a signed complex the trees in the three-cells are directed, so that in each four-cell a loop
model is drawn over the directed graph of the vertex.  Their oriented pieces fit together: in the
top facets the two models on a tree grow with opposite directions of it.

## Main results

* `HandleCalculus.Shadow.BlockDecomposition.exists_orientedShadow`: the shadow of the blocks.
* `HandleCalculus.Shadow.exists_orientableShadow`: the shadow of a manifold that collapses onto a
  complex of dimension at most two, in finite dimension.
* `Geometry.SimplicialComplex.exists_shadow_regionOrientation`: the shadow of a manifold with a
  shadow, in any normed space.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Function Filter Topology Geometry Geometry.SimplicialComplex SpineModel
open Canon (IsPiecewiseAffineOn)
open Canon.Link (planeCross)
open Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {W N : Set E}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A parameter on a segment read off through an embedding is monotone. -/
theorem strictAntiOn_of_segment {C : Set (ℝ × ℝ)} (hC : IsCompact C) {f : ℝ × ℝ → E}
    (hf : ContinuousOn f C) (hinj : InjOn f C) {u v : ℝ × ℝ} (hu : u ∈ C) (hv : v ∈ C)
    (hlt : v.1 < u.1)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ C, z.2 = 1 ∧ f z = f u + t • (f v - f u)) :
    StrictAntiOn (fun t : ℝ => (invFunOn f C (f u + t • (f v - f u))).1) (Icc 0 1) := by
  have hleft : LeftInvOn (invFunOn f C) f C := hinj.leftInvOn_invFunOn
  have hmaps : MapsTo (fun t : ℝ => f u + t • (f v - f u)) (Icc 0 1) (f '' C) := fun t ht => by
    obtain ⟨z, hz, -, e⟩ := hseg t ht
    exact ⟨z, hz, e⟩
  refine ContinuousOn.strictAntiOn_of_injOn_Icc zero_le_one ?_ ?_ ?_
  · simp only [zero_smul, add_zero, one_smul, add_sub_cancel, hleft hu, hleft hv]
    exact hlt.le
  · exact continuous_fst.comp_continuousOn
      ((Jordan.continuousOn_invFunOn hC hf hinj).comp (Continuous.continuousOn (by fun_prop)) hmaps)
  · intro t ht t' ht' e
    obtain ⟨z, hz, hz2, ez⟩ := hseg t ht
    obtain ⟨z', hz', hz2', ez'⟩ := hseg t' ht'
    simp only [← ez, ← ez', hleft hz, hleft hz'] at e
    obtain rfl : z = z' := Prod.ext e (hz2.trans hz2'.symm)
    have hne : f v - f u ≠ 0 := sub_ne_zero.2 fun h => hlt.ne (congrArg Prod.fst (hinj hv hu h))
    exact smul_left_injective ℝ hne (add_left_cancel (ez.symm.trans ez'))

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Two of infinitely many parameters lie in one of finitely many sets that cover them. -/
theorem exists_lt_mem_same {α : Type*} (𝒜 : Finset α) (S : α → Set ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a ∈ 𝒜, t ∈ S a) :
    ∃ a ∈ 𝒜, ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, t < t' ∧ t ∈ S a ∧ t' ∈ S a := by
  obtain ⟨a, ha, hinf⟩ : ∃ a ∈ 𝒜, (Icc (0 : ℝ) 1 ∩ S a).Infinite := by
    by_contra hcon
    push Not at hcon
    refine Icc_infinite (α := ℝ) zero_lt_one ((𝒜.finite_toSet.biUnion fun a ha =>
      hcon a ha).subset fun t ht => ?_)
    obtain ⟨a, ha, hta⟩ := h t ht
    exact mem_biUnion ha ⟨ht, hta⟩
  obtain ⟨t, ht⟩ := hinf.nonempty
  obtain ⟨t', ht'⟩ := (hinf.sdiff (finite_singleton t)).nonempty
  rcases lt_trichotomy t t' with hlt | rfl | hlt
  · exact ⟨a, ha, t, ht.1, t', ht'.1.1, hlt, ht.2, ht'.1.2⟩
  · exact absurd rfl ht'.2
  · exact ⟨a, ha, t', ht'.1.1, t, ht.1, hlt, ht'.1.2, ht.2⟩

namespace BlockDecomposition

/-- Over a signed complex a block decomposition has a polyhedron with a model chart without
boundary at each point, onto which the union of the cells collapses, with orientations of all
regions. -/
theorem exists_orientedShadow (B : BlockDecomposition W N) {K : SimplicialComplex ℝ E}
    (hcore : IsSignedCore K) (hK : ∀ s, s ∈ K.faces ↔ s ∈ B.simplices) :
    ∃ (X : Set E) (S : SimplicialComplex ℝ E), X.Nonempty ∧ X ⊆ N ∧ IsCompactPolyhedron X ∧
      (∀ x ∈ X, ∃ m ∈ closedModels, IsLocalModel X W m x) ∧ PolyhedronCollapses N X ∧
      S.faces.Finite ∧ S.space = X ∧ Nonempty S.RegionOrientation := by
  classical
  obtain ⟨O⟩ := hcore.orientable
  -- charts of the discs and trees
  have hdisc : ∀ t : Finset E, t ∈ B.simplices → t.card = 3 → ∃ ψ : (Fin 2 → ℝ) → E,
      (IsPLEmbeddingOn (Icc (-1) 1) ψ ∧ ψ '' Icc (-1) 1 = B.cell t) ∧
        (⋃ x ∈ t, B.cell {x}) ∈ 𝓝[W] (ψ 0) := fun t ht hc => by
    obtain ⟨ψ, hψ, himg, -, hn⟩ := B.exists_chart t ht 2 (by omega)
    exact ⟨ψ, ⟨hψ, himg⟩, hn 0 zero_mem_square fun i => by simp⟩
  choose! ψ hψ hψn using hdisc
  have htree : ∀ e : Finset E, e ∈ B.simplices → e.card = 2 →
      ∃ T, B.IsEdgeTree ψ e T := fun e he hc => B.exists_edgeTree ψ hψ he hc
  choose! T hT using htree
  obtain ⟨F, hF⟩ := exists_treeFlows hK hψ hT hcore (O := O)
  -- the models
  have hpiece : ∀ v : E, ({v} : Finset E) ∈ B.simplices → ∃ (φ : (Fin 4 → ℝ) → E)
      (Y : Set (Fin 4 → ℝ)) (ι : Type) (_ : Finite ι) (C : ι → Set (ℝ × ℝ))
      (G : ι → ℝ × ℝ → Fin 4 → ℝ) (𝒜 : Finset (Set (Fin 3 → ℝ) × ((Fin 3 → ℝ) → ℝ))),
      (IsPLEmbeddingOn (Icc (-1) 1) φ ∧ φ '' Icc (-1) 1 = B.cell {v} ∧
        ∀ t ∈ B.simplices, ({v} : Finset E) ⊂ t → B.cell t ⊆ φ '' openTop) ∧
      Y ⊆ Icc (-1) 1 ∧ IsOrientedPieces Y 𝒜 C G ∧
      B.IsVertexPiece T φ v (φ '' Y) ∧
      (∀ x ∈ φ '' Y, x ∉ B.vertexWall v →
        ∃ m ∈ closedModels, IsLocalModel (φ '' Y) (B.cell {v}) m x) ∧
      ∀ e : B.EdgesAt v, ∀ a ∈ F e v, (facetCoord φ '' a.1,
        a.2 ∘ fun p : Fin 3 → ℝ => φ (Fin.snoc p 1)) ∈ 𝒜 := fun v hv => by
    obtain ⟨φ, hφ, himg, htop, hn⟩ := B.exists_vertexChart v hv
    obtain ⟨G, hG, hGs, hGint, hG2, hG3⟩ := exists_facetComplex hT (v := v) hφ htop
    have : Finite (B.EdgesAt v) := Finite.of_injective
      (fun e : B.EdgesAt v => (⟨e.1, e.2.1⟩ : ↥B.simplices))
      fun _ _ h => Subtype.ext (congrArg Subtype.val h :)
    let _ : Fintype (B.EdgesAt v) := Fintype.ofFinite _
    set Γ := B.vertexGraph T v
    have hΓtop : Γ ⊆ φ '' openTop :=
      (vertexGraph_subset_wall hT v).trans (vertexWall_subset_openTop htop)
    have hflow := isFlow_vertexFlow hK hψ hT (fun a b hab h => (hF a b hab h).1) v
    have hleft : LeftInvOn (fun p : Fin 3 → ℝ => φ (Fin.snoc p 1)) (facetCoord φ) Γ := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := hΓtop hy
      show φ (Fin.snoc (facetCoord φ (φ p)) 1) = φ p
      rw [facetCoord_apply hφ.1 hp.1, snoc_init_openTop hp]
    have h𝒜 := hflow.image (empty_subset _) (((isPiecewiseAffineOn_facetCoord hφ).mono
      (hΓtop.trans (image_mono (sep_subset _ _)))).1) hleft
    rw [image_empty, ← hGs] at h𝒜
    have hne : G.space.Nonempty := by
      obtain ⟨t, ht, h3, hvt⟩ := hcore.exists_triangle {v} ((hK _).2 hv)
      obtain ⟨e, het⟩ := B.exists_edgeAt ((hK t).1 ht) h3 (Finset.singleton_subset_iff.1 hvt)
      rw [hGs]
      exact ⟨_, mem_image_of_mem _ (mem_iUnion.2 ⟨e,
        (((hT e e.2.1 e.2.2.1).inter_cell t ((hK t).1 ht) het).symm.subset (mem_singleton _)).1⟩)⟩
    have hval : ∀ x, {x} ∈ G.faces → 2 ≤ {s ∈ G.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
        {s ∈ G.faces | s.card = 2 ∧ x ∈ s}.ncard ≤ 3 := fun x hx => by
      obtain ⟨D, hD, hc, -, h3⟩ := hG3 x hx
      exact ⟨hc ▸ h𝒜.two_le_card (G.convexHull_subset_space hx (subset_convexHull ℝ _ (by simp)))
        (notMem_empty x) hD, h3⟩
    obtain ⟨Y, ι, hι, C, P, hY, hYne, hYC, hYint, ⟨d, hd, hYd⟩, hYm, hYc, hP⟩ :=
      exists_loopModel hG hne hG2 hval hGint h𝒜
    rw [hGs] at hYd hYc
    refine ⟨φ, Y, ι, hι, C, P, _, ⟨hφ, himg, htop⟩, hYC, hP,
      isVertexPiece_image hT hψ hφ himg htop hn hY hYne hYC hYint hd hYd
        (fun x hx h3 => (hYm x hx h3).imp fun m hm => ⟨closedModels_subset hm.1, hm.2⟩) hYc,
      ?_, fun e a ha => Finset.mem_image.2 ⟨a, Finset.mem_biUnion.2 ⟨e, Finset.mem_univ e, ha⟩,
        rfl⟩⟩
    rintro _ ⟨p, hp, rfl⟩ hpw
    have h3 : p 3 < 1 := by
      have h31 : p 3 ≤ 1 := (hYC hp).2 3
      refine h31.lt_of_ne fun h => hpw ?_
      have hmem : Fin.init p ∈ facetCoord φ '' Γ :=
        (hYd p (hYC hp) (by rw [h]; linarith)).1 hp
      obtain ⟨y, hy, hyp⟩ := hmem
      refine vertexGraph_subset_wall hT v ?_
      convert hy using 1
      rw [← hleft hy]
      show φ p = φ (Fin.snoc (facetCoord φ y) 1)
      rw [hyp, ← h]
      exact congrArg φ (Fin.snoc_init_self p).symm
    obtain ⟨m, hm, hmY⟩ := hYm p hp h3
    exact ⟨m, hm, himg ▸ hmY.image hφ hYC (hYC hp)⟩
  choose! φ Y ι hι C P 𝒜 hφ hYC hP hZ hZc harcs using hpiece
  set Z : E → Set E := fun v => φ v '' Y v
  -- the pieces, in the cells
  set J := Σ v : B.Vertices, ι v.1
  have : ∀ v : B.Vertices, Finite (ι v.1) := fun v => hι v.1 v.2
  let c : J → Set (ℝ × ℝ) := fun i => C i.1.1 i.2
  let f : J → ℝ × ℝ → E := fun i => φ i.1.1 ∘ P i.1.1 i.2
  have hsubY : ∀ i : J, P i.1.1 i.2 '' c i ⊆ Y i.1.1 := fun i =>
    (subset_iUnion (fun k => P i.1.1 k '' C i.1.1 k) i.2).trans (hP i.1.1 i.1.2).iUnion_eq.subset
  have hmaps : ∀ i : J, MapsTo (P i.1.1 i.2) (c i) (Icc (-1) 1) := fun i u hu =>
    hYC i.1.1 i.1.2 (hsubY i (mem_image_of_mem _ hu))
  have hfinj : ∀ i : J, InjOn (f i) (c i) := fun i =>
    (hφ i.1.1 i.1.2).1.1.comp ((hP i.1.1 i.1.2).embedded i.2).2 (hmaps i)
  have hfPA : ∀ i : J, IsPiecewiseAffineOn (f i) (c i) := fun i =>
    (isPiecewiseAffineOn_of_isPLEmbeddingOn (hφ i.1.1 i.1.2).1).comp
      ((hP i.1.1 i.1.2).embedded i.2).1 (hmaps i)
  have hfZ : ∀ i : J, ∀ u ∈ c i, f i u ∈ Z i.1.1 := fun i u hu =>
    mem_image_of_mem _ (hsubY i (mem_image_of_mem _ hu))
  -- a point in two cells is at the top
  have htopmem : ∀ i : J, ∀ w : B.Vertices, w ≠ i.1 → ∀ u ∈ c i, f i u ∈ B.cell {w.1} →
      u.2 = 1 ∧ ({i.1.1, w.1} : Finset E) ∈ B.simplices ∧ f i u ∈ T {i.1.1, w.1} := by
    intro i w hw u hu huw
    obtain ⟨e, hwe, hxe⟩ := B.exists_edge_of_mem w.2 i.1.2 (fun h => hw (Subtype.ext h))
      huw ((hZ i.1.1 i.1.2).subset (hfZ i u hu))
    have hee : e.1 = {i.1.1, w.1} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hwe, e.2.2.2])
      (by rw [e.2.2.1, Finset.card_pair fun h => hw (Subtype.ext h.symm)])).symm
    refine ⟨?_, hee ▸ e.2.1, hee ▸ ((hZ i.1.1 i.1.2).inter_cell e).subset ⟨hfZ i u hu, hxe⟩⟩
    obtain ⟨p, hp, he⟩ := vertexWall_subset_openTop (hφ i.1.1 i.1.2).2.2 (mem_iUnion.2 ⟨e, hxe⟩)
    rw [← ((hP i.1.1 i.1.2).top i.2 u hu).2,
      ← (hφ i.1.1 i.1.2).1.1 hp.1 (hmaps i hu) he]
    exact hp.2.1
  have hdisj : ∀ i j : J, i ≠ j → Disjoint (f i '' interior (c i)) (f j '' c j) := by
    rintro ⟨v, i⟩ ⟨w, j⟩ hij
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', e⟩
    by_cases hvw : w = v
    · subst hvw
      refine disjoint_left.1 ((hP w.1 w.2).disjoint i j fun h => hij (by rw [h]))
        (mem_image_of_mem _ hu) ⟨u', hu', ?_⟩
      exact (hφ w.1 w.2).1.1 (hmaps ⟨w, j⟩ hu') (hmaps ⟨w, i⟩ (interior_subset hu)) e
    · obtain ⟨h1, -, -⟩ := htopmem ⟨v, i⟩ w hvw u (interior_subset hu)
        (e ▸ (hZ w.1 w.2).subset (hfZ ⟨w, j⟩ u' hu'))
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u hu
      have hm : ((u.1, u.2 + r / 2) : ℝ × ℝ) ∈ c ⟨v, i⟩ := interior_subset (hball (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self]
        simp [abs_of_pos hr, hr]))
      linarith [((hP v.1 v.2).top i _ hm).1]
  have hseam : ∀ i j : J, i ≠ j → ∀ u ∈ c i, ∀ v ∈ c i, ∀ u' ∈ c j, ∀ v' ∈ c j,
      f i u = f j u' → f i v = f j v' → u ≠ v →
      openSegment ℝ (f i u) (f i v) ⊆ f i '' c i ∩ f j '' c j →
      (∀ k, k ≠ i → k ≠ j → Disjoint (openSegment ℝ (f i u) (f i v)) (f k '' c k)) →
      (∀ z ∈ c i, 0 ≤ planeCross (v - u) (z - u)) →
        ∀ z ∈ c j, planeCross (v' - u') (z - u') ≤ 0 := by
    intro i j hij u hu u₁ hu₁ u' hu' u₁' hu₁' e e₁ hne hseg hk hside
    have hclosure : segment ℝ (f i u) (f i u₁) ⊆ closure (openSegment ℝ (f i u) (f i u₁)) := by
      rw [closure_openSegment]
    by_cases hvw : j.1 = i.1
    · -- two pieces of one model
      obtain ⟨w, i⟩ := i
      obtain ⟨v, j⟩ := j
      subst hvw
      set φi := invFunOn (φ v.1) (Icc (-1) 1)
      have hleft : LeftInvOn φi (φ v.1) (Icc (-1) 1) := (hφ v.1 v.2).1.1.leftInvOn_invFunOn
      have hcont : ContinuousOn φi (φ v.1 '' Icc (-1) 1) :=
        Jordan.continuousOn_invFunOn isCompact_Icc (hφ v.1 v.2).1.continuousOn (hφ v.1 v.2).1.1
      have hback : ∀ k : ι v.1, φi '' (f ⟨v, k⟩ '' c ⟨v, k⟩) = P v.1 k '' c ⟨v, k⟩ := fun k => by
        rw [image_image]
        exact image_congr fun z hz => hleft (hmaps ⟨v, k⟩ hz)
      set I := openSegment ℝ (f ⟨v, i⟩ u) (f ⟨v, i⟩ u₁)
      have hIsub : I ⊆ φ v.1 '' Icc (-1) 1 := fun x hx => by
        obtain ⟨z, hz, rfl⟩ := (hseg hx).1
        exact mem_image_of_mem _ (hmaps ⟨v, i⟩ hz)
      have hPeq : ∀ {k : ι v.1} {z : ℝ × ℝ}, z ∈ c ⟨v, k⟩ → ∀ {l : ι v.1} {z' : ℝ × ℝ},
          z' ∈ c ⟨v, l⟩ → f ⟨v, k⟩ z = f ⟨v, l⟩ z' → P v.1 k z = P v.1 l z' :=
        fun hz _ _ hz' h => (hφ v.1 v.2).1.1 (hmaps ⟨v, _⟩ hz) (hmaps ⟨v, _⟩ hz') h
      have hend : ∀ z ∈ c ⟨v, i⟩, f ⟨v, i⟩ z ∈ closure I → P v.1 i z ∈ closure (φi '' I) := by
        intro z hz hzI
        rw [← hleft (hmaps ⟨v, i⟩ hz)]
        exact ((hcont _ (mem_image_of_mem _ (hmaps ⟨v, i⟩ hz))).mono hIsub).mem_closure_image hzI
      refine (hP v.1 v.2).seam i j (fun h => hij (by rw [h])) u hu u₁ hu₁ u' hu' u₁' hu₁'
        (hPeq hu hu' e) (hPeq hu₁ hu₁' e₁) hne (φi '' I)
        ((convex_openSegment _ _).isPreconnected.image _ (hcont.mono hIsub)) ?_
        (hend u hu (hclosure (left_mem_segment ℝ _ _)))
        (hend u₁ hu₁ (hclosure (right_mem_segment ℝ _ _)))
        (fun k hki hkj => ?_) hside
      · exact fun x hx => ⟨hback i ▸ image_mono (hseg.trans inter_subset_left) hx,
          hback j ▸ image_mono (hseg.trans inter_subset_right) hx⟩
      · rw [disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hze⟩
        refine disjoint_left.1 (hk ⟨v, k⟩ (fun h => hki (eq_of_heq (Sigma.mk.inj h).2))
          (fun h => hkj (eq_of_heq (Sigma.mk.inj h).2))) hx ⟨z, hz, ?_⟩
        obtain ⟨y, hy, rfl⟩ := hIsub hx
        rw [hleft hy] at hze
        exact congrArg (φ v.1) hze
    -- pieces of two models: a segment in the tree between
    have hboth : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ c i, ∃ z' ∈ c j,
        f i z = f i u + t • (f i u₁ - f i u) ∧ f j z' = f i u + t • (f i u₁ - f i u) := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | h0
      · exact ⟨u, hu, u', hu', by simp, by simp [e]⟩
      rcases ht.2.eq_or_lt with rfl | h1
      · exact ⟨u₁, hu₁, u₁', hu₁', by simp, by simp [e₁]⟩
      obtain ⟨⟨z, hz, hze⟩, z', hz', hze'⟩ := hseg (show f i u + t • (f i u₁ - f i u) ∈
        openSegment ℝ (f i u) (f i u₁) by
          rw [openSegment_eq_image']
          exact ⟨t, ⟨h0, h1⟩, rfl⟩)
      exact ⟨z, hz, z', hz', hze, hze'⟩
    have hat : ∀ z ∈ c i, ∀ z' ∈ c j, f i z = f j z' → z.2 = 1 ∧ z'.2 = 1 ∧
        ({i.1.1, j.1.1} : Finset E) ∈ B.simplices ∧ f i z ∈ T {i.1.1, j.1.1} := by
      intro z hz z' hz' h
      obtain ⟨a1, a2, a3⟩ := htopmem i j.1 hvw z hz (h ▸ (hZ _ j.1.2).subset (hfZ j z' hz'))
      exact ⟨a1, (htopmem j i.1 (Ne.symm hvw) z' hz' (h ▸ (hZ _ i.1.2).subset (hfZ i z hz))).1,
        a2, a3⟩
    obtain ⟨t1, t1', he, -⟩ := hat u hu u' hu' e
    obtain ⟨t2, t2', -, -⟩ := hat u₁ hu₁ u₁' hu₁' e₁
    have hcross : ∀ {a b z : ℝ × ℝ}, a.2 = 1 → b.2 = 1 →
        planeCross (b - a) (z - a) = (b.1 - a.1) * (z.2 - 1) := fun ha hb => by
      simp [planeCross, ha, hb]
    obtain ⟨z₀, hz₀⟩ := ((hP i.1.1 i.1.2).polygon i.2).2.2
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hz₀
    have hdown : ((z₀.1, z₀.2 - r / 2) : ℝ × ℝ) ∈ c i := interior_subset (hball (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self]
      simp [abs_of_pos hr, hr]))
    have hlt : u₁.1 < u.1 := by
      have h1 := hside _ hdown
      rw [hcross t1 t2] at h1
      have h2 := ((hP i.1.1 i.1.2).top i.2 z₀ (interior_subset hz₀)).1
      rcases lt_trichotomy u₁.1 u.1 with h | h | h
      · exact h
      · exact absurd (Prod.ext h.symm (t1.trans t2.symm)) hne
      · nlinarith
    suffices hge : u'.1 ≤ u₁'.1 by
      intro z hz
      rw [hcross t1' t2']
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hge)
        (sub_nonpos.2 ((hP j.1.1 j.1.2).top j.2 z hz).1)
    by_contra hge
    rw [not_le] at hge
    set y : ℝ → E := fun t => f i u + t • (f i u₁ - f i u) with hy
    have hyj : ∀ t, f j u' + t • (f j u₁' - f j u') = y t := fun t => by rw [← e, ← e₁]
    have hCi := Canon.GluingSpines.isCompact_of_isCompactPolyhedron
      ((hP i.1.1 i.1.2).polygon i.2).1
    have hCj := Canon.GluingSpines.isCompact_of_isCompactPolyhedron
      ((hP j.1.1 j.1.2).polygon j.2).1
    have hanti := strictAntiOn_of_segment hCi (hfPA i).1 (hfinj i) hu hu₁ hlt fun t ht => by
      obtain ⟨z, hz, z', hz', hze, hze'⟩ := hboth t ht
      exact ⟨z, hz, (hat z hz z' hz' (hze.trans hze'.symm)).1, hze⟩
    have hanti' := strictAntiOn_of_segment hCj (hfPA j).1 (hfinj j) hu' hu₁' hge fun t ht => by
      obtain ⟨z, hz, z', hz', hze, hze'⟩ := hboth t ht
      exact ⟨z', hz', (hat z hz z' hz' (hze.trans hze'.symm)).2.1, hze'.trans (hyj t).symm⟩
    simp only [hyj] at hanti'
    obtain ⟨hflow, hrev⟩ := hF i.1.1 j.1.1 (fun h => hvw (Subtype.ext h.symm)) he
    obtain ⟨a, ha, t, ht, t', ht', htt, hta, hta'⟩ := exists_lt_mem_same
      (F {i.1.1, j.1.1} i.1.1) (fun a => {t | y t ∈ a.1}) fun t ht => by
        obtain ⟨z, hz, z', hz', hze, hze'⟩ := hboth t ht
        refine hflow.exists_mem ?_
        have h := (hat z hz z' hz' (hze.trans hze'.symm)).2.2.2
        rw [hze] at h
        exact h
    -- growth of a model along an arc of the tree
    have hgrow : ∀ (k : J) (e : B.EdgesAt k.1.1) (b : Set E × (E → ℝ)), b ∈ F e.1 k.1.1 →
        ∀ z ∈ c k, ∀ z' ∈ c k, z.2 = 1 → z'.2 = 1 → f k z ∈ b.1 → f k z' ∈ b.1 → z.1 < z'.1 →
          b.2 (f k z) < b.2 (f k z') := by
      intro k ek b hb z hz z' hz' h1 h1' hzb hzb' hlt'
      have hsnoc : ∀ z ∈ c k, z.2 = 1 →
          φ k.1.1 (Fin.snoc (Fin.init (P k.1.1 k.2 z)) 1) = f k z := fun z hz h1 => by
        rw [← (((hP k.1.1 k.1.2).top k.2 z hz).2).2 h1]
        exact congrArg (φ k.1.1) (Fin.snoc_init_self _)
      have hin : ∀ z ∈ c k, f k z ∈ b.1 → (Fin.init (P k.1.1 k.2 z) : Fin 3 → ℝ) ∈
          facetCoord (φ k.1.1) '' b.1 := fun z hz hzb =>
        ⟨_, hzb, facetCoord_apply (hφ k.1.1 k.1.2).1.1 (hmaps k hz)⟩
      have := (hP k.1.1 k.1.2).grows k.2 z hz z' hz' h1 h1' hlt' _ (harcs k.1.1 k.1.2 ek b hb)
        (hin z hz hzb) (hin z' hz' hzb')
      simp only [comp_apply, hsnoc z hz h1, hsnoc z' hz' h1'] at this
      exact this
    obtain ⟨z, hz, z', hz', hze, hze'⟩ := hboth t ht
    obtain ⟨w, hw, w', hw', hwe, hwe'⟩ := hboth t' ht'
    obtain ⟨a1, a1', -, -⟩ := hat z hz z' hz' (hze.trans hze'.symm)
    obtain ⟨b1, b1', -, -⟩ := hat w hw w' hw' (hwe.trans hwe'.symm)
    have hli := (hfinj i).leftInvOn_invFunOn
    have hlj := (hfinj j).leftInvOn_invFunOn
    have hwz : w.1 < z.1 := by
      have := hanti ht ht' htt
      change (invFunOn (f i) (c i) (y t')).1 < (invFunOn (f i) (c i) (y t)).1 at this
      simp only [y] at this
      rwa [← hwe, ← hze, hli hw, hli hz] at this
    have hwz' : w'.1 < z'.1 := by
      have := hanti' ht ht' htt
      change (invFunOn (f j) (c j) (y t')).1 < (invFunOn (f j) (c j) (y t)).1 at this
      simp only [y] at this
      rwa [← hwe', ← hze', hlj hw', hlj hz'] at this
    have hpair : ({j.1.1, i.1.1} : Finset E) = {i.1.1, j.1.1} := Finset.pair_comm _ _
    have hcard : ({i.1.1, j.1.1} : Finset E).card = 2 :=
      Finset.card_pair fun h => hvw (Subtype.ext h.symm)
    have h1 := hgrow i ⟨_, he, hcard, by simp⟩ a ha w hw z hz b1 a1 (hwe ▸ hta') (hze ▸ hta) hwz
    have h2 := hgrow j ⟨_, he, hcard, by simp⟩ (a.1, fun x => 1 - a.2 x)
      (by
        show _ ∈ F ({i.1.1, j.1.1} : Finset E) j.1.1
        rw [hrev, reverseArcs]
        exact Finset.mem_image_of_mem _ ha) w' hw' z' hz' b1' a1' (hwe' ▸ hta') (hze' ▸ hta) hwz'
    rw [hwe, hze] at h1
    simp only [hwe', hze'] at h2
    linarith
  obtain ⟨S, hS, hSs, hSo⟩ := exists_regionOrientation_of_convexPieces
    (fun i : J => ((hP i.1.1 i.1.2).polygon i.2).1)
    (fun i => ((hP i.1.1 i.1.2).polygon i.2).2.1) (fun i => ((hP i.1.1 i.1.2).polygon i.2).2.2)
    hfPA hfinj hdisj hseam
  have hUnion : ⋃ i : J, f i '' c i = B.pieceUnion Z := by
    rw [iUnion_sigma]
    refine iUnion_congr fun v => ?_
    show (⋃ k, (φ v.1 ∘ P v.1 k) '' C v.1 k) = φ v.1 '' Y v.1
    simp only [image_comp, ← image_iUnion, (hP v.1 v.2).iUnion_eq]
  refine ⟨B.pieceUnion Z, S, nonempty_pieceUnion hZ, pieceUnion_subset hZ,
    isCompactPolyhedron_pieceUnion hZ, fun x hx => ?_,
    polyhedronCollapses_pieceUnion hZ hT hψ, hS, hSs.trans hUnion, hSo⟩
  refine exists_isLocalModel_pieceUnion hZ hT hψ subset_rfl hZc
    (Or.inr fun e he hc => ?_) hφ hψn hx
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
  exact ⟨_, _, (hF a b hab he).1⟩

end BlockDecomposition

/-- In finite dimension a four-manifold that collapses onto a complex of dimension at most two has
a shadow with orientations of all regions. -/
theorem exists_orientableShadow {W X₀ : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hX₀ : X₀.faces.Finite)
    (hne : X₀.space.Nonempty) (hX₀3 : ∀ s ∈ X₀.faces, s.card ≤ 3)
    (hWX : PolyhedronCollapses W.space X₀.space) :
    ∃ (X : Set E) (T : SimplicialComplex ℝ E), IsFlatSimpleSubpolyhedron X W.space ∧
      PolyhedronCollapses W.space X ∧ T.faces.Finite ∧ T.space = X ∧
        Nonempty T.RegionOrientation := by
  obtain ⟨N, B, K, hcore, hK, hWN⟩ := exists_signed_blockDecomposition hW hX₀ hne hX₀3 hWX
  obtain ⟨X, S, hne, hXN, hX, hmodel, hNX, hS, hSs, hSo⟩ := B.exists_orientedShadow hcore hK
  refine ⟨X, S, ⟨⟨hne, hX, fun x hx => ?_⟩, fun x hx => ?_⟩, polyhedronCollapses_trans hWN hNX,
    hS, hSs, hSo⟩
  · obtain ⟨m, hm, hloc⟩ := hmodel x hx
    have hk := hloc.isPLPointOfKind (isCompactPolyhedron_models (closedModels_subset hm)).1
      (isCompactPolyhedron_models (closedModels_subset hm)).2 (hXN.trans B.subset)
    rcases hm with rfl | rfl | rfl
    exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)]
  · obtain ⟨m, hm, g, hg, h0, hsub, hn, hiff⟩ := hmodel x hx
    refine ⟨g, m, hm, hg, h0, hsub, hn, fun p hp => ?_⟩
    rw [hiff p hp]
    simp [and_comm]

end HandleCalculus.Shadow

namespace Geometry.SimplicialComplex

open HandleCalculus.Shadow

/-- **Shadows with orientable regions.**  A compact oriented PL four-manifold that has a shadow
has one in which all regions are orientable.

Route: the manifold collapses, through a house on each triangle of the shadow, to a complex in which
every edge lies in two triangles of opposite signs or in more, so that the trees over the edges of
this complex are directed; the directed graph of each vertex bounds a model without boundary,
obtained by bending one of its arcs into a loop round the projection, and the signs of the pieces of
the models give the orientation (`HandleCalculus.Shadow.exists_orientableShadow`).  The general
normed space is reduced to the span of the vertices. -/
theorem exists_shadow_regionOrientation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (W : SimplicialComplex ℝ E) (oW : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : ∃ X, IsFlatSimpleSubpolyhedron X W.space ∧ PolyhedronCollapses W.space X) :
    ∃ (X : Set E) (T : SimplicialComplex ℝ E), IsFlatSimpleSubpolyhedron X W.space ∧
      PolyhedronCollapses W.space X ∧ T.faces.Finite ∧ T.space = X ∧
        Nonempty T.RegionOrientation :=
  exists_orientableShadow_of_finiteDimensional (fun _ hW _ h h' => by
    obtain ⟨K, hK, rfl⟩ := h.1.2.1
    exact exists_orientableShadow hW hK h.1.1 (fun _ => card_le_three h.1) h') W oW hW hX

end Geometry.SimplicialComplex
