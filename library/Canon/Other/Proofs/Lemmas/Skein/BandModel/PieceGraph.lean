import Canon.Other.Proofs.Lemmas.Skein.BandModel.Bars

/-!
# A band graph for finitely many short paths

Finitely many paths, each inside a simply connected piece with a plane chart, are homotopic to
paths along the edges of one band graph, after connecting their ends to vertices inside small
pieces.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

/-- Points can be chosen injectively in finitely many infinite sets. -/
theorem exists_injective_mem {X : Type*} {n : ℕ} (s : Fin n → Set X) (h : ∀ i, (s i).Infinite) :
    ∃ y : Fin n → X, Injective y ∧ ∀ i, y i ∈ s i := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨y, hy, hys⟩ := ih (fun i => s i.castSucc) fun i => h _
    obtain ⟨x, hx, hxy⟩ := ((h (Fin.last n)).sdiff (finite_range y)).nonempty
    exact ⟨Fin.snoc y x, Fin.snoc_injective_iff.2 ⟨hy, hxy⟩,
      Fin.lastCases (by simpa using hx) fun i => by simpa using hys i⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- A piece: a simply connected open set with a plane chart onto all its interior points. -/
structure IsPiece (o : ManifoldOrientation I F) (W : Set F) (φ : OpenPartialHomeomorph Plane F) :
    Prop where
  isOpen : IsOpen W
  simplyConnected : IsSimplyConnected W
  isPlaneChart : IsPlaneChart o φ
  target_subset : φ.target ⊆ W
  source_nonempty : φ.source.Nonempty
  inter_interior_subset : W ∩ I.interior F ⊆ φ.target

/-- Every neighbourhood of every point contains a piece around that point. -/
theorem exists_isPiece (o : ManifoldOrientation I F) (hE : finrank ℝ E = 2) {x : F} {O : Set F}
    (hO : O ∈ 𝓝 x) :
    ∃ (W : Set F) (φ : OpenPartialHomeomorph Plane F), IsPiece o W φ ∧ x ∈ W ∧ W ⊆ O := by
  obtain ⟨W, φ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_cell o hE x hO
  exact ⟨W, φ, ⟨h1, h4, h5, h6, h7, h8⟩, h2, h3⟩

/-- Finitely many paths in pieces follow, after connecting their ends to vertices, the edges of
one band graph. -/
theorem exists_bandGraph_of_pieces [T2Space F] (hE : finrank ℝ E = 2) (P : Finset F) {κ : Type*}
    [Finite κ] (a b : κ → P) (α : ∀ i, Path (a i : F) (b i)) (W : κ → Set F)
    (φ : κ → OpenPartialHomeomorph Plane F) (hW : ∀ i, IsPiece o (W i) (φ i))
    (hα : ∀ i, range (α i) ⊆ W i) :
    ∃ (G : BandData F) (vz : P → Fin G.numVertices)
      (δ : ∀ p : P, Path (p : F) (G.center (vz p))), IsBandGraph o G ∧
      ∀ i, ∃ γ : Path (G.center (vz (a i))) (G.center (vz (b i))),
        G.Follows γ ∧ γ.Homotopic ((δ (a i)).symm.trans ((α i).trans (δ (b i)))) := by
  classical
  have haW : ∀ i, (a i : F) ∈ W i := fun i => hα i ⟨0, (α i).source⟩
  have hbW : ∀ i, (b i : F) ∈ W i := fun i => hα i ⟨1, (α i).target⟩
  -- small pieces at the junctions
  have hO : ∀ p : P, (⋂ i, if (p : F) ∈ W i then W i else univ) ∈ 𝓝 (p : F) := fun p =>
    iInter_mem.2 fun i => by
      split_ifs with h
      · exact (hW i).isOpen.mem_nhds h
      · exact univ_mem
  choose V χ hV hpV hVO using fun p : P => exists_isPiece o hE (hO p)
  have hVW : ∀ (p : P) i, (p : F) ∈ W i → V p ⊆ W i := fun p i h =>
    (hVO p).trans ((iInter_subset _ i).trans (by simp [h]))
  obtain ⟨nP, ⟨eP⟩⟩ := Finite.exists_equiv_fin P
  have hinf : ∀ j, (χ (eP.symm j)).target.Infinite := fun j => by
    set ψ := χ (eP.symm j)
    rw [← ψ.image_source_eq_target]
    obtain ⟨x, hx⟩ := (hV (eP.symm j)).source_nonempty
    exact (infinite_of_mem_nhds x (IsOpen.mem_nhds ψ.open_source hx)).image ψ.injOn
  obtain ⟨y', hy', hy'mem⟩ := exists_injective_mem _ hinf
  set y : P → F := fun p => y' (eP p)
  have hy : Injective y := hy'.comp eP.injective
  have hymem : ∀ p, y p ∈ (χ p).target := fun p => by simpa [y] using hy'mem (eP p)
  have hyφ : ∀ (p : P) i, (p : F) ∈ W i → y p ∈ (φ i).target := fun p i h =>
    (hW i).inter_interior_subset
      ⟨hVW p i h ((hV p).target_subset (hymem p)), (hV p).isPlaneChart.target_subset (hymem p)⟩
  -- segments for the pieces with distinct ends
  let K := {i : κ // a i ≠ b i}
  choose S hSφ hSlo hShi hS0 hS1 using fun i : K =>
    exists_segment_between (hW i.1).isPlaneChart
      ((φ i.1).map_target (hyφ _ _ (haW i.1))) ((φ i.1).map_target (hyφ _ _ (hbW i.1)))
      (fun h => i.2 (hy ((φ i.1).symm.injOn (hyφ _ _ (haW i.1)) (hyφ _ _ (hbW i.1)) h)))
  replace hS0 : ∀ i : K, (S i).point 0 = y (a i.1) := fun i =>
    (hS0 i).trans ((φ i.1).right_inv (hyφ _ _ (haW i.1)))
  replace hS1 : ∀ i : K, (S i).point 1 = y (b i.1) := fun i =>
    (hS1 i).trans ((φ i.1).right_inv (hyφ _ _ (hbW i.1)))
  have hI0 : ∀ i : K, (0 : ℝ) ∈ Ioo (S i).lo (S i).hi := fun i =>
    ⟨hSlo i, by linarith [hShi i]⟩
  have hI1 : ∀ i : K, (1 : ℝ) ∈ Ioo (S i).lo (S i).hi := fun i =>
    ⟨by linarith [hSlo i], hShi i⟩
  -- transversal bars at the junctions
  have hdir : ∀ p : P, ∃ d : Plane, area d crossVec ≠ 0 ∧
      (∀ i : K, a i.1 = p → area d (velocityIn (χ p) (S i) 0) ≠ 0) ∧
      ∀ i : K, b i.1 = p → area d (velocityIn (χ p) (S i) 1) ≠ 0 := fun p => by
    obtain ⟨d, hd, hd'⟩ := exists_direction
      (ws := (fun i : K => velocityIn (χ p) (S i) 0) '' {i | a i.1 = p} ∪
        (fun i : K => velocityIn (χ p) (S i) 1) '' {i | b i.1 = p})
      (Set.toFinite _) (by
        rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · refine velocityIn_ne (hV p).isPlaneChart _
              ((S i).line_mem 0 (Ioo_subset_Icc_self (hI0 i))) ?_
          have hi : a i.1 = p := hi
          rw [hS0, hi]; exact hymem p
        · refine velocityIn_ne (hV p).isPlaneChart _
              ((S i).line_mem 1 (Ioo_subset_Icc_self (hI1 i))) ?_
          have hi : b i.1 = p := hi
          rw [hS1, hi]; exact hymem p)
    exact ⟨d, hd, fun i hi => hd' _ (.inl ⟨i, hi, rfl⟩), fun i hi => hd' _ (.inr ⟨i, hi, rfl⟩)⟩
  choose d hd hdA hdB using hdir
  choose A hAφ hAdir hAlo hAhi hA0 using fun p =>
    exists_segment_through (hV p).isPlaneChart ((χ p).map_target (hymem p))
      (d := d p) (fun h => hd p (by simp [h, area]))
  choose B hBφ hBdir hBlo hBhi hB0 using fun p =>
    exists_segment_through (hV p).isPlaneChart ((χ p).map_target (hymem p))
      (d := crossVec) (by simp [crossVec])
  replace hA0 : ∀ p, (A p).point 0 = y p := fun p => (hA0 p).trans ((χ p).right_inv (hymem p))
  replace hB0 : ∀ p, (B p).point 0 = y p := fun p => (hB0 p).trans ((χ p).right_inv (hymem p))
  -- meetings that survive small translations
  have hmeet : ∀ (p : P) (T : Segment o) (t : ℝ), t ∈ Ioo T.lo T.hi → T.point t = y p →
      area (d p) (velocityIn (χ p) T t) ≠ 0 →
      ∀ᶠ u : Plane × Plane in 𝓝 0, ∃ q ∈ Ioo (A p).lo (A p).hi ×ˢ Ioo T.lo T.hi,
        (A p).chart ((A p).start + u.1 + q.1 • (A p).dir) =
          T.chart (T.start + u.2 + q.2 • T.dir) := fun p T t ht hty hv => by
    have hmem : ((0 : ℝ), t) ∈ (A p).meetings T :=
      ⟨⟨⟨(hAlo p).le, (hAhi p).le⟩, Ioo_subset_Icc_self ht⟩, (hA0 p).trans hty.symm⟩
    exact (A p).eventually_exists_meeting T hmem
      (surjective_crossMap hmem (by rw [hAdir, hAφ]; exact hv)) ⟨⟨hAlo p, hAhi p⟩, ht⟩
  have hBvel : ∀ p, velocityIn (χ p) (B p) 0 = crossVec := fun p => by
    have hsrc : (B p).line 0 ∈ (B p).chart.source :=
      (B p).line_mem 0 ⟨(hBlo p).le, (hBhi p).le⟩
    rw [velocityIn, hBdir]
    simp only [hBφ] at hsrc ⊢
    have hev : (χ p).symm ∘ χ p =ᶠ[𝓝 ((B p).line 0)] id :=
      mem_of_superset ((χ p).open_source.mem_nhds hsrc) fun q hq => (χ p).left_inv hq
    rw [hev.fderiv_eq, fderiv_id]
    rfl
  have hevent := ((eventually_all.2 fun i : K =>
      (hmeet (a i.1) (S i) 0 (hI0 i) (hS0 i) (hdA _ i rfl)).and
        (hmeet (b i.1) (S i) 1 (hI1 i) (hS1 i) (hdB _ i rfl))).and
    (eventually_all.2 fun p =>
      hmeet p (B p) 0 ⟨hBlo p, hBhi p⟩ (hB0 p) (by rw [hBvel]; exact hd p)))
  rw [show (0 : Plane × Plane) = ((0 : Plane), (0 : Plane)) from rfl, nhds_prod_eq,
    Filter.Eventually, Filter.mem_prod_self_iff] at hevent
  obtain ⟨U, hU, hsub⟩ := hevent
  have hgood := fun x (hx : x ∈ U) y (hy : y ∈ U) => hsub (Set.mk_mem_prod hx hy)
  -- general position
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (K ⊕ (P × Bool))
  let fam : K ⊕ (P × Bool) → Segment o := Sum.elim S fun x => bif x.2 then A x.1 else B x.1
  obtain ⟨v, hv, hvU, htr, htri⟩ := exists_generalPosition (fun j => fam (e.symm j)) hU
  let N : Network o := ⟨n, fun j => (fam (e.symm j)).shift (v j) (hv j), htr, htri⟩
  obtain ⟨G, vq, hG, hc, hfol⟩ := N.exists_bandGraph
  have hseg : ∀ x : K ⊕ (P × Bool),
      (N.seg (e x)).lo = (fam x).lo ∧ (N.seg (e x)).hi = (fam x).hi ∧
        (N.seg (e x)).chart = (fam x).chart ∧
        ∀ s, (N.seg (e x)).point s = (fam x).chart ((fam x).start + v (e x) + s • (fam x).dir) := by
    intro x
    show (fam (e.symm (e x))).lo = _ ∧ (fam (e.symm (e x))).hi = _ ∧
      (fam (e.symm (e x))).chart = _ ∧ ∀ s,
        (fam (e.symm (e x))).chart ((fam (e.symm (e x))).start + v (e x) +
          s • (fam (e.symm (e x))).dir) = _
    rw [e.symm_apply_apply]
    exact ⟨rfl, rfl, rfl, fun s => rfl⟩
  have hcross : ∀ (x z : K ⊕ (P × Bool)), x ≠ z →
      (∃ q ∈ Ioo (fam x).lo (fam x).hi ×ˢ Ioo (fam z).lo (fam z).hi,
        (fam x).chart ((fam x).start + v (e x) + q.1 • (fam x).dir) =
          (fam z).chart ((fam z).start + v (e z) + q.2 • (fam z).dir)) →
      ∃ (c : N.crossings) (r s : ℝ), N.Passes (e x) c r ∧ N.Passes (e z) c s := by
    rintro x z hxz ⟨q, hq, heq⟩
    obtain ⟨hl, hh, -, hp⟩ := hseg x
    obtain ⟨hl', hh', -, hp'⟩ := hseg z
    have h1 : N.Passes (e x) ((N.seg (e x)).point q.1) q.1 :=
      ⟨by rw [hl, hh]; exact Ioo_subset_Icc_self hq.1, rfl⟩
    have h2 : N.Passes (e z) ((N.seg (e x)).point q.1) q.2 :=
      ⟨by rw [hl', hh']; exact Ioo_subset_Icc_self hq.2, by rw [hp, hp', heq]⟩
    exact ⟨⟨_, N.mem_crossings h1 h2 (e.injective.ne hxz)⟩, q.1, q.2, h1, h2⟩
  choose z rz tz hzA hzB using fun p : P => hcross (.inr (p, true)) (.inr (p, false)) (by simp)
    ((hgood _ (hvU _) _ (hvU _)).2 p)
  choose qa ra sa hqaA hqaS using fun i : K => hcross (.inr (a i.1, true)) (.inl i) (by simp)
    (((hgood _ (hvU _) _ (hvU _)).1 i).1)
  choose qb rb sb hqbA hqbS using fun i : K => hcross (.inr (b i.1, true)) (.inl i) (by simp)
    (((hgood _ (hvU _) _ (hvU _)).1 i).2)
  have hbarV : ∀ p, ∀ s ∈ Icc (N.seg (e (.inr (p, true)))).lo (N.seg (e (.inr (p, true)))).hi,
      (N.seg (e (.inr (p, true)))).point s ∈ V p := fun p s hs => by
    refine (hV p).target_subset ?_
    have hh := (N.seg (e (.inr (p, true)))).chart.map_source ((N.seg _).line_mem s hs)
    rw [Segment.point, Segment.line, (hseg _).2.2.1,
      show (fam (.inr (p, true))).chart = χ p from hAφ p]
    rwa [(hseg _).2.2.1, show (fam (.inr (p, true))).chart = χ p from hAφ p] at hh
  have hzV : ∀ p, G.center (vq (z p)) ∈ V p := fun p => by
    rw [hc, ← (hzA p).2]; exact hbarV p _ (hzA p).1
  let δ : ∀ p : P, Path (p : F) (G.center (vq (z p))) := fun p =>
    ((hV p).simplyConnected.isPathConnected.joinedIn _ (hpV p) _ (hzV p)).somePath
  have hδ : ∀ p, range (δ p) ⊆ V p := fun p => range_subset_iff.2
    ((hV p).simplyConnected.isPathConnected.joinedIn _ (hpV p) _ (hzV p)).somePath_mem
  refine ⟨G, fun p => vq (z p), δ, hG, fun i => ?_⟩
  suffices h : ∃ γ : Path (G.center (vq (z (a i)))) (G.center (vq (z (b i)))),
      G.Follows γ ∧ range γ ⊆ W i by
    obtain ⟨γ, hγ, hγW⟩ := h
    refine ⟨γ, hγ, homotopic_of_range_subset (hW i).simplyConnected hγW ?_⟩
    simp only [Path.trans_range, Path.symm_range, union_subset_iff]
    exact ⟨(hδ _).trans (hVW _ _ (haW i)), hα i, (hδ _).trans (hVW _ _ (hbW i))⟩
  by_cases hi : a i = b i
  · have key : ∀ p p' : P, p = p' → G.center (vq (z p)) ∈ W i →
        ∃ γ : Path (G.center (vq (z p))) (G.center (vq (z p'))), G.Follows γ ∧ range γ ⊆ W i := by
      rintro p _ rfl h
      exact ⟨Path.refl _, .refl _ (Path.Homotopic.refl _), by simpa using h⟩
    exact key _ _ hi (hVW _ _ (haW i) (hzV _))
  set j : K := ⟨i, hi⟩
  have follow : ∀ (x : K ⊕ (P × Bool)) (q q' : N.crossings) (r r' : ℝ),
      N.Passes (e x) q r → N.Passes (e x) q' r' →
      ∃ γ : Path (G.center (vq q)) (G.center (vq q')),
        G.Follows γ ∧ range γ ⊆ (fam x).chart.target := fun x q q' r r' h h' => by
    obtain ⟨γ, hγ, hγr⟩ := (N.seg (e x)).exists_path h.1 h'.1 (h.2.trans (hc q).symm)
      (h'.2.trans (hc q').symm)
    exact ⟨γ, hfol _ q q' r r' h h' γ hγ, (hseg x).2.2.1 ▸ hγr⟩
  obtain ⟨γ₁, hγ₁, hr₁⟩ := follow _ _ _ _ _ (hzA (a i)) (hqaA j)
  obtain ⟨γ₂, hγ₂, hr₂⟩ := follow _ _ _ _ _ (hqaS j) (hqbS j)
  obtain ⟨γ₃, hγ₃, hr₃⟩ := follow _ _ _ _ _ (hqbA j) (hzA (b i))
  refine ⟨(γ₁.trans γ₂).trans γ₃,
    .trans (.trans hγ₁ hγ₂ (Path.Homotopic.refl _)) hγ₃ (Path.Homotopic.refl _), ?_⟩
  simp only [Path.trans_range, union_subset_iff]
  refine ⟨⟨hr₁.trans ?_, hr₂.trans ?_⟩, hr₃.trans ?_⟩
  · rw [show (fam (.inr (a i, true))).chart = χ (a i) from hAφ _]
    exact (hV _).target_subset.trans (hVW _ _ (haW i))
  · rw [show (fam (.inl j)).chart = φ i from hSφ j]
    exact (hW i).target_subset
  · rw [show (fam (.inr (b i, true))).chart = χ (b i) from hAφ _]
    exact (hV _).target_subset.trans (hVW _ _ (hbW i))

end Canon.Skein.BandModel
