import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlideTangle
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets

/-!
# Slabs exist at transversal levels, and almost all levels are transversal

Around the finitely many crossings of a transversal line there are gates, so that a thin slab is
good for the tangle and for all nearby members of a family. By Sard's theorem on the line, almost
every level of a band is transversal.
-/

noncomputable section

open Set Filter Bundle Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ : Strands F n m}

/-- Every parameter of a strand is, up to the period, one in the unit interval. -/
lemma exists_sameTime_mem_Icc {c : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times c) :
    ∃ s₀ ∈ Icc (0 : ℝ) 1, SameTime c s₀ c s := by
  rcases c with i | i
  · exact ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl, ⌊s⌋,
      (Int.fract_add_floor s).symm, fun h => by simp at h⟩
  · exact ⟨s, hs, .refl _ _⟩

/-- The unit interval consists of times of every strand. -/
lemma Icc_subset_times (c : Fin n ⊕ Fin m) : Icc (0 : ℝ) 1 ⊆ times c := by
  cases c
  exacts [subset_univ _, subset_rfl]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- One point of the tangle has one parameter up to the period. -/
lemma SameTime.trans {c₁ c₂ c₃ : Fin n ⊕ Fin m} {s₁ s₂ s₃ : ℝ} (h : SameTime c₁ s₁ c₂ s₂)
    (h' : SameTime c₂ s₂ c₃ s₃) : SameTime c₁ s₁ c₃ s₃ := by
  obtain ⟨rfl, k, rfl, hk⟩ := h
  obtain ⟨rfl, k', rfl, hk'⟩ := h'
  exact ⟨rfl, k + k', by push_cast; ring, fun h => by rw [hk h, hk' h, add_zero]⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Being one point of the tangle is symmetric. -/
lemma SameTime.symm {c₁ c₂ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ} (h : SameTime c₁ s₁ c₂ s₂) :
    SameTime c₂ s₂ c₁ s₁ := by
  obtain ⟨rfl, k, rfl, hk⟩ := h
  exact ⟨rfl, -k, by push_cast; ring, fun h => by rw [hk h, neg_zero]⟩

/-- Equal parameters have equal velocities in the coordinates. -/
lemma IsTangle.coordVelocity_eq (hT : IsTangle γ) (b : LevelBand F) {c c' : Fin n ⊕ Fin m}
    {s s' : ℝ} (h : SameTime c s c' s') :
    coordVelocity b (γ c') s' = coordVelocity b (γ c) s := by
  obtain ⟨rfl, k, rfl, hk⟩ := h
  rcases c with i | i
  · have hp : (fun u => (b.coords (γ (.inl i) (u + k))).1) = fun u => (b.coords (γ (.inl i) u)).1 :=
      funext fun u => by
        rw [show γ (.inl i) (u + k) = γ (.inl i) u by
          simpa using (hT.loops.periodic i).int_mul k u]
    unfold coordVelocity
    rw [← deriv_comp_add_const (f := fun u => (b.coords (γ (.inl i) u)).1), hp]
  · simp [hk rfl]

/-- A function with non-zero derivative along the second variable separates nearby second
variables. -/
lemma eventually_injective_slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X × ℝ → ℝ} {z : X × ℝ} (hf : ContDiffAt ℝ ∞ f z) (h : fderiv ℝ f z (0, 1) ≠ 0) :
    ∀ᶠ q : X × ℝ × ℝ in 𝓝 (z.1, z.2, z.2),
      f (q.1, q.2.1) = f (q.1, q.2.2) → q.2.1 = q.2.2 := by
  have hs := hf.hasStrictFDerivAt (by simp)
  have hpair : Continuous fun q : X × ℝ × ℝ => ((q.1, q.2.1), (q.1, q.2.2)) := by fun_prop
  have hc : (0 : ℝ) < |fderiv ℝ f z (0, 1)| / 2 := by positivity
  filter_upwards [(hpair.tendsto' (z.1, z.2, z.2) (z, z) rfl).eventually
    (hs.isLittleO.def hc)] with q hq he
  simp only [he, sub_self, zero_sub, norm_neg] at hq
  rw [show ((q.1, q.2.1) - (q.1, q.2.2) : X × ℝ) = (q.2.1 - q.2.2) • ((0 : X), (1 : ℝ)) by simp,
    map_smul, norm_smul, norm_smul] at hq
  simp only [Prod.norm_mk, norm_zero, norm_one, Real.norm_eq_abs] at hq
  by_contra hne
  have : 0 < |q.2.1 - q.2.2| := abs_pos.2 (sub_ne_zero.2 hne)
  rw [max_eq_right zero_le_one, mul_one] at hq
  nlinarith [mul_pos this hc]

section Family

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
  {G : Fin n ⊕ Fin m → X × ℝ → FramedPoint F} {x₀ : X} {b : LevelBand F} {r : ℝ}

/-- A point off the line stays out of the thin strips. -/
lemma eventually_notMem_strip
    (hG : ∀ c, ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ (G c) (U ×ˢ times c))
    (h0 : x₀ ∈ U) {c : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times c)
    (h : (G c (x₀, s)).proj.1 ∉ b.strip r r) :
    ∀ᶠ q : (X × ℝ) × ℝ in 𝓝 ((x₀, 0), s), (q.1.1, q.2) ∈ U ×ˢ times c →
      (G c (q.1.1, q.2)).proj.1 ∉ b.strip (r - |q.1.2|) (r + |q.1.2|) := by
  set f : (X × ℝ) × ℝ → F := fun q => (G c (q.1.1, q.2)).proj.1
  set S : Set ((X × ℝ) × ℝ) := (fun q => (q.1.1, q.2)) ⁻¹' (U ×ˢ times c)
  have hg : ContinuousWithinAt (fun z => (G c z).proj.1) (U ×ˢ times c) (x₀, s) :=
    continuous_fst.continuousAt.comp_continuousWithinAt
      ((FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt
        (hG c (x₀, s) ⟨h0, hs⟩).continuousWithinAt)
  have hf : ContinuousWithinAt f S ((x₀, 0), s) :=
    hg.comp (x := ((x₀, (0 : ℝ)), s)) (f := fun q : (X × ℝ) × ℝ => (q.1.1, q.2))
      (show Continuous fun q : (X × ℝ) × ℝ => (q.1.1, q.2) by fun_prop).continuousWithinAt
      (mapsTo_preimage _ _)
  have hη : ∀ δ > (0 : ℝ), ∀ᶠ q in 𝓝[S] (((x₀, 0), s) : (X × ℝ) × ℝ), |q.1.2| < δ :=
    fun δ hδ => mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hδ))
  refine eventually_nhdsWithin_iff.1 ?_
  by_cases hr : (G c (x₀, s)).proj.1 ∈ b.strip (r - 1) (r + 1)
  · obtain ⟨hrange, -⟩ := b.mem_strip.1 hr
    have hne : b.level (G c (x₀, s)).proj.1 ≠ r := fun e => h (b.mem_strip.2 ⟨hrange, by simp [e]⟩)
    have hd : ContinuousWithinAt (fun q => b.level (f q)) S ((x₀, 0), s) := by
      have h1 : ContinuousAt b.level (G c (x₀, s)).proj.1 := by
        obtain ⟨p, hp⟩ := hrange
        exact continuous_fst.continuousAt.comp
          (hp ▸ contMDiffAt_invFun b.contMDiff b.isOpenEmbedding
            (b.bijective_mfderiv p)).continuousAt
      exact h1.comp_continuousWithinAt (f := f) (x := ((x₀, (0 : ℝ)), s)) hf
    have hpos : 0 < |b.level (G c (x₀, s)).proj.1 - r| := abs_pos.2 (sub_ne_zero.2 hne)
    filter_upwards [hη _ (half_pos hpos), hd.preimage_mem_nhdsWithin
      (Metric.ball_mem_nhds _ (half_pos hpos))] with q hq hd hm
    obtain ⟨h₁, h₂⟩ := (b.mem_strip.1 hm).2
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, f] at hd
    have := abs_sub_abs_le_abs_sub (b.level (G c (x₀, s)).proj.1 - r)
      (b.level (G c (q.1.1, q.2)).proj.1 - r)
    rw [sub_sub_sub_cancel_right, abs_sub_comm _ (b.level (G c (q.1.1, q.2)).proj.1)] at this
    have h3 : |b.level (G c (q.1.1, q.2)).proj.1 - r| ≤ |q.1.2| :=
      abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · filter_upwards [hη 1 one_pos,
      hf.preimage_mem_nhdsWithin ((b.isClosed_strip _ _).isOpen_compl.mem_nhds hr)] with q hq hf hm
    exact hf (b.strip_mono (by linarith) (by linarith) hm)

/-- Finitely many points of the unit interval lie over a transversal line. -/
lemma finite_crossings (hT : IsTangle γ) (hr : IsTransverseAt b r γ) :
    {z : (Fin n ⊕ Fin m) × ℝ | z.2 ∈ Icc 0 1 ∧ (γ z.1 z.2).proj.1 ∈ b.strip r r}.Finite := by
  suffices h : ∀ c, {s : ℝ | s ∈ Icc 0 1 ∧ (γ c s).proj.1 ∈ b.strip r r}.Finite by
    exact ((finite_univ (α := Fin n ⊕ Fin m)).biUnion fun c _ =>
      (h c).image (Prod.mk c)).subset fun z hz =>
      mem_biUnion (mem_univ z.1) ⟨z.2, hz, rfl⟩
  intro c
  have hcont : ContinuousOn (fun s => (γ c s).proj.1) (Icc 0 1) := fun s hs =>
    ((continuous_fst.continuousAt.comp_continuousWithinAt
      ((FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt
        ((hT.contMDiffOn_family c (0, s) ⟨trivial, Icc_subset_times c hs⟩).continuousWithinAt.comp
          (f := fun s : ℝ => ((0 : ℝ), s)) (s := Icc 0 1) (by fun_prop)
          fun u hu => ⟨trivial, Icc_subset_times c hu⟩)))).congr (fun _ _ => rfl) rfl
  set Z := {s : ℝ | s ∈ Icc 0 1 ∧ (γ c s).proj.1 ∈ b.strip r r}
  have hZ : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc (b.isClosed_strip r r))
      inter_subset_left
  have hiso : ∀ s ∈ Z, {s' | s' ∈ Z → s' = s} ∈ 𝓝 s := by
    rintro s ⟨hs, hm⟩
    have hrange := b.strip_subset_range _ _ hm
    have hi := hT.mem_innerTimes (Icc_subset_times c hs) (b.isInteriorPoint hrange)
    have hd := (b.contDiffAt_coords_comp (hT.contMDiffAt hi) hrange).fst.fst
    have h₁ : deriv (fun u => (b.coords (γ c u)).1.1) s ≠ 0 := by
      rw [(show HasDerivAt (fun u => (b.coords (γ c u)).1.1) (coordVelocity b (γ c) s).1 s from
        (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
          ((b.contDiffAt_coords_comp (hT.contMDiffAt hi) hrange).fst.differentiableAt
            (by simp)).hasDerivAt).deriv]
      exact hr c s (Icc_subset_times c hs) hm
    filter_upwards [eventually_nhdsWithin_iff.1
      ((hd.differentiableAt (by simp)).hasDerivAt.eventually_ne (c := r) h₁)] with s' hs' hZ'
    by_contra hne
    refine hs' hne ?_
    have e : ∀ x, (γ c x).proj.1 ∈ b.strip r r → (b.coords (γ c x)).1.1 = r := fun x hx =>
      le_antisymm (b.mem_strip.1 hx).2.2 (b.mem_strip.1 hx).2.1
    exact e _ hZ'.2
  obtain ⟨t, -, ht⟩ := hZ.elim_nhds_subcover _ hiso
  exact t.finite_toSet.subset fun s hs => by
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 (ht hs)
    exact hi' hs ▸ hi

/-- At a transversal line the framing has a non-zero part across the strand. -/
lemma residual_coords_ne_zero (hT : IsTangle γ) (hr : IsTransverseAt b r γ) {c : Fin n ⊕ Fin m}
    {s : ℝ} (hs : s ∈ times c) (hm : (γ c s).proj.1 ∈ b.strip r r) :
    residual (coordVelocity b (γ c) s).1 (coordVelocity b (γ c) s).2 (b.coords (γ c s)).2 ≠ 0 := by
  have hrange := b.strip_subset_range _ _ hm
  have hi := hT.mem_innerTimes hs (b.isInteriorPoint hrange)
  exact residual_ne_zero (hr c s hs hm)
    ((b.linearIndependent_curve_iff (hT.contMDiffAt hi) hrange).2 (hT.independent hi))

/-- Two points of a line with the same place are one point of the tangle. -/
lemma sameTime_of_place_eq (hT : IsTangle γ) {c c' : Fin n ⊕ Fin m} {s s' : ℝ} (hs : s ∈ times c)
    (hs' : s' ∈ times c') (hm : (γ c s).proj.1 ∈ b.strip r r)
    (hm' : (γ c' s').proj.1 ∈ b.strip r r)
    (he : (b.coords (γ c s)).1.2 = (b.coords (γ c' s')).1.2) : SameTime c s c' s' := by
  refine hT.sameTime_of_proj_eq hs hs' ?_
  rw [← b.thick_thickInv (b.strip_subset_range _ _ hm),
    ← b.thick_thickInv (b.strip_subset_range _ _ hm')]
  refine congrArg b.thick (Prod.ext ?_ he)
  exact (le_antisymm (b.mem_strip.1 hm).2.2 (b.mem_strip.1 hm).2.1).trans
    (le_antisymm (b.mem_strip.1 hm').2.2 (b.mem_strip.1 hm').2.1).symm

/-- Around the crossings of a transversal line there are gates, as small as given neighbourhoods
of the places, whose thin slabs are good. -/
lemma exists_gates (hT : IsTangle γ) (hr : IsTransverseAt b r γ) {W : ℂ → Set ℂ}
    (hW : ∀ c, ∀ s ∈ times c, (γ c s).proj.1 ∈ b.strip r r →
      W (b.coords (γ c s)).1.2 ∈ 𝓝 (b.coords (γ c s)).1.2) :
    ∃ D : Slab F, D.band = b ∧ D.centre = r ∧ (∀ j, ∃ c, ∃ s ∈ times c,
      (γ c s).proj.1 ∈ b.strip r r ∧ D.gate j ⊆ W (b.coords (γ c s)).1.2) ∧ ∀ c, ∀ s ∈ times c,
      (γ c s).proj.1 ∈ b.strip r r → ∃ j, D.gate j ∈ 𝓝 (b.coords (γ c s)).1.2 ∧
        (coordVelocity b (γ c) s).1 ≠ 0 ∧ residual (coordVelocity b (γ c) s).1
          (coordVelocity b (γ c) s).2 (b.coords (γ c s)).2 / D.branch j ∈ Complex.slitPlane ∧
        ∀ c', ∀ s' ∈ times c', (γ c' s').proj.1 ∈ b.strip r r →
          (b.coords (γ c' s')).1.2 ∈ D.gate j → SameTime c s c' s' := by
  classical
  set Z := (finite_crossings (b := b) (r := r) hT hr).toFinset
  set Q : Finset ℂ := Z.image fun z => (b.coords (γ z.1 z.2)).1.2
  let e := Q.equivFin
  set P : Fin Q.card → ℂ := fun j => e.symm j
  have hP : Injective P := Subtype.val_injective.comp e.symm.injective
  have hrep : ∀ j, ∃ c, ∃ s ∈ Icc (0 : ℝ) 1, (γ c s).proj.1 ∈ b.strip r r ∧
      (b.coords (γ c s)).1.2 = P j := fun j => by
    obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 (e.symm j).2
    simp only [Z, Finite.mem_toFinset, mem_ofPred_eq] at hz
    exact ⟨z.1, z.2, hz.1, hz.2, hz'⟩
  choose c₁ s₁ hs₁ hm₁ hP₁ using hrep
  have hH : IsOpen {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage Complex.continuous_im
  have hPH : ∀ j, (P j).im ∈ Ioo (0 : ℝ) 1 := fun j => by
    rw [← hP₁ j]
    exact hT.height_mem (Icc_subset_times _ (hs₁ j))
  obtain ⟨δ, hδ, hδH, hδW, hδd⟩ : ∃ δ > (0 : ℝ),
      (∀ j, Metric.ball (P j) δ ⊆ {z | z.im ∈ Ioo (0 : ℝ) 1}) ∧
      (∀ j, Metric.ball (P j) δ ⊆ W (P j)) ∧
      ∀ i j, i ≠ j → δ + δ ≤ dist (P i) (P j) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, Metric.ball (P j) δ ⊆ {z | z.im ∈ Ioo (0 : ℝ) 1} :=
      eventually_all.2 fun j => by
        obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hH _ (hPH j)
        exact mem_of_superset (Ioo_mem_nhdsGT hε) fun δ hd =>
          (Metric.ball_subset_ball hd.2.le).trans h
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → δ + δ ≤ dist (P i) (P j) :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases h : i = j
        · exact .of_forall fun _ hne => absurd h hne
        · exact mem_of_superset (Ioo_mem_nhdsGT (half_pos (dist_pos.2 (hP.ne h))))
            fun δ hd _ => by linarith [hd.2]
    have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, Metric.ball (P j) δ ⊆ W (P j) :=
      eventually_all.2 fun j => by
        obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1
          (hP₁ j ▸ hW (c₁ j) (s₁ j) (Icc_subset_times _ (hs₁ j)) (hm₁ j))
        exact mem_of_superset (Ioo_mem_nhdsGT hε) fun δ hd =>
          (Metric.ball_subset_ball hd.2.le).trans h
    obtain ⟨δ, hδ, h⟩ := ((eventually_mem_nhdsWithin).and (h1.and (h3.and h2))).exists
    exact ⟨δ, hδ, h⟩
  obtain ⟨ε, hε, hεne⟩ : ∃ ε ∈ Ioo (0 : ℝ) (δ / (Q.card + 1)),
      ∀ i j : Fin Q.card, i ≠ j → (P i).im + ε * (i + 1) ≠ (P j).im + ε * (j + 1) := by
    obtain ⟨ε, hε, hn⟩ := ((Ioo_infinite (show (0 : ℝ) < δ / (Q.card + 1) by positivity)).sdiff
      (Set.finite_range fun p : Fin Q.card × Fin Q.card =>
        ((P p.1).im - (P p.2).im) / ((p.2 : ℝ) - p.1))).nonempty
    refine ⟨ε, hε, fun i j hij he => hn ⟨(i, j), ?_⟩⟩
    have : ((j : ℝ) - i) ≠ 0 :=
      sub_ne_zero.2 (Nat.cast_injective.ne (Fin.val_injective.ne hij.symm))
    field_simp
    linarith
  let D : Slab F :=
    { band := b
      centre := r
      width := 1
      width_pos := one_pos
      numGates := Q.card
      gate := fun j => Metric.ball (P j) δ
      target := fun j => ⟨(P j).re, (P j).im + ε * (j + 1)⟩
      branch := fun j => residual (coordVelocity b (γ (c₁ j)) (s₁ j)).1
        (coordVelocity b (γ (c₁ j)) (s₁ j)).2 (b.coords (γ (c₁ j) (s₁ j))).2
      isOpen_gate := fun j => Metric.isOpen_ball
      convex_gate := fun j => convex_ball _ _
      disjoint_gate := fun i j h => Metric.ball_disjoint_ball (hδd i j h)
      target_mem := fun j => by
        rw [Metric.mem_ball, Complex.dist_eq_re_im]
        simp only [sub_self, add_sub_cancel_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add]
        rw [Real.sqrt_sq (by have := hε.1; positivity)]
        calc ε * ((j : ℝ) + 1) ≤ ε * (Q.card + 1) := by
              have : ((j : ℕ) : ℝ) ≤ Q.card := Nat.cast_le.2 j.2.le
              nlinarith [hε.1]
          _ < δ := (lt_div_iff₀ (by positivity)).1 hε.2
      height_mem := fun j z hz => hδH j hz
      branch_ne := fun j => residual_coords_ne_zero hT hr (Icc_subset_times _ (hs₁ j)) (hm₁ j)
      target_injective := fun i j h => by_contra fun hne => hεne i j hne h }
  refine ⟨D, rfl, rfl, fun j => ⟨c₁ j, s₁ j, Icc_subset_times _ (hs₁ j), hm₁ j,
    by rw [hP₁ j]; exact hδW j⟩, fun c s hs hm => ?_⟩
  obtain ⟨s₀, hs₀, hst⟩ := exists_sameTime_mem_Icc hs
  have he := hT.eq_of_sameTime hst
  have hv := hT.coordVelocity_eq b hst
  have hQ : (b.coords (γ c s₀)).1.2 ∈ Q := Finset.mem_image.2 ⟨(c, s₀), by
    simp only [Z, Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨hs₀, he ▸ hm⟩, rfl⟩
  set j := e ⟨_, hQ⟩ with hj
  have hPj : P j = (b.coords (γ c s)).1.2 := by simp [P, hj, he]
  have hsame : SameTime (c₁ j) (s₁ j) c s := sameTime_of_place_eq hT
    (Icc_subset_times _ (hs₁ j)) hs (hm₁ j) hm ((hP₁ j).trans hPj)
  refine ⟨j, Metric.isOpen_ball.mem_nhds (hPj ▸ Metric.mem_ball_self hδ), hr c s hs hm, ?_,
    fun c' s' hs' hm' hin => ?_⟩
  · rw [hT.coordVelocity_eq b hsame, hT.eq_of_sameTime hsame,
      div_self (residual_coords_ne_zero hT hr (Icc_subset_times _ (hs₁ j)) (hm₁ j))]
    exact Complex.one_mem_slitPlane
  · obtain ⟨t₀, ht₀, htt⟩ := exists_sameTime_mem_Icc hs'
    have hQ' : (b.coords (γ c' t₀)).1.2 ∈ Q := Finset.mem_image.2 ⟨(c', t₀), by
      simp only [Z, Finite.mem_toFinset, mem_ofPred_eq]
      exact ⟨ht₀, hT.eq_of_sameTime htt ▸ hm'⟩, rfl⟩
    have hij : e ⟨_, hQ'⟩ = j := by_contra fun hne =>
      (D.disjoint_gate hne).notMem_of_mem_left (a := (b.coords (γ c' s')).1.2)
        (by simp [D, P, hT.eq_of_sameTime htt, hδ]) hin
    exact sameTime_of_place_eq hT hs hs' hm hm' (hPj.symm.trans (by
      rw [← hij]; simp [P, hT.eq_of_sameTime htt]))

/-- At a transversal level there is a thin slab with gates as small as given neighbourhoods of the
places, that is good for the tangle and for the nearby members of a family through it. -/
theorem exists_slab_subset (hU : IsOpen U)
    (hG : ∀ c, ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ (G c) (U ×ˢ times c))
    (hT : ∀ x ∈ U, IsTangle fun c u => G c (x, u)) (h0 : x₀ ∈ U)
    (hr : IsTransverseAt b r fun c u => G c (x₀, u)) {ε : ℝ} (hε : 0 < ε) {W : ℂ → Set ℂ}
    (hW : ∀ c, ∀ s ∈ times c, (G c (x₀, s)).proj.1 ∈ b.strip r r →
      W (b.coords (G c (x₀, s))).1.2 ∈ 𝓝 (b.coords (G c (x₀, s))).1.2) :
    ∃ D : Slab F, D.band = b ∧ D.centre = r ∧ D.width ≤ ε ∧
      (∀ j, ∃ c, ∃ s ∈ times c, (G c (x₀, s)).proj.1 ∈ b.strip r r ∧
        D.gate j ⊆ W (b.coords (G c (x₀, s))).1.2) ∧
      ∀ᶠ x in 𝓝 x₀, D.IsGood fun c u => G c (x, u) := by
  obtain ⟨D, rfl, rfl, hsub, hD⟩ := exists_gates (hT x₀ h0) hr hW
  have hI : ∀ c, ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ (G c)
      (U ×ˢ innerTimes c) := fun c =>
    (hG c).mono (prod_mono subset_rfl (innerTimes_subset_times c))
  have hline : ∀ c, ∀ s ∈ times c, (G c (x₀, s)).proj.1 ∈ D.band.strip D.centre D.centre →
      s ∈ innerTimes c := fun c s hs h => (hT x₀ h0).mem_innerTimes hs
    (D.band.isInteriorPoint (D.band.strip_subset_range _ _ h))
  have hcov : ∀ c, ∀ᶠ p : X × ℝ in 𝓝 (x₀, 0), ∀ s ∈ Icc (0 : ℝ) 1, p.1 ∈ U →
      (G c (p.1, s)).proj.1 ∈ D.band.strip (D.centre - |p.2|) (D.centre + |p.2|) →
      ∃ j, D.Passes j (D.band.coords (G c (p.1, s)))
        (coordVelocity D.band (fun u => G c (p.1, u)) s) := by
    intro c
    refine (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun p s => s ∈ Icc (0 : ℝ) 1 → p.1 ∈ U →
        (G c (p.1, s)).proj.1 ∈ D.band.strip (D.centre - |p.2|) (D.centre + |p.2|) →
        ∃ j, D.Passes j (D.band.coords (G c (p.1, s)))
          (coordVelocity D.band (fun u => G c (p.1, u)) s)) fun s hs => ?_).mono
      fun p h s hs => h s hs hs
    by_cases hm : (G c (x₀, s)).proj.1 ∈ D.band.strip D.centre D.centre
    · obtain ⟨j, hgate, hx, hW, -⟩ := hD c s (Icc_subset_times c hs) hm
      have hreg : Pairwise (Disjoint on fun _ : Unit => D.region) :=
        fun a b h => absurd (Subsingleton.elim a b) h
      have hev := eventually_slide_eq_slidBy (D := fun _ : Unit => D) hreg hU (isOpen_innerTimes c)
        (hI c) (fun _ _ => (0 : ℝ)) (z := (x₀, s)) (k := ()) (j := j)
        ⟨h0, hline c s (Icc_subset_times c hs) hm⟩ (D.line_subset_region hm)
        ⟨mem_of_mem_nhds hgate, hx, hW⟩
      exact ((show Continuous fun q : (X × ℝ) × ℝ => (q.1.1, q.2) by fun_prop).tendsto'
        ((x₀, 0), s) (x₀, s) rfl |>.eventually hev).mono fun q hq _ _ _ => ⟨j, hq.2.2⟩
    · exact (eventually_notMem_strip hG h0 (Icc_subset_times c hs) hm).mono
        fun q hq hsI hqU hmem => absurd hmem (hq ⟨hqU, Icc_subset_times c hsI⟩)
  have hsep : ∀ c c', ∀ᶠ p : X × ℝ in 𝓝 (x₀, 0), ∀ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 ∈ U →
      ∀ j, (G c (p.1, t.1)).proj.1 ∈ D.band.strip (D.centre - |p.2|) (D.centre + |p.2|) →
      (G c' (p.1, t.2)).proj.1 ∈ D.band.strip (D.centre - |p.2|) (D.centre + |p.2|) →
      (D.band.coords (G c (p.1, t.1))).1.2 ∈ D.gate j →
      (D.band.coords (G c' (p.1, t.2))).1.2 ∈ D.gate j →
      D.band.level (G c (p.1, t.1)).proj.1 = D.band.level (G c' (p.1, t.2)).proj.1 →
      SameTime c t.1 c' t.2 := by
    intro c c'
    refine ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun p (t : ℝ × ℝ) => t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → p.1 ∈ U →
        ∀ j, (G c (p.1, t.1)).proj.1 ∈ D.band.strip (D.centre - |p.2|) (D.centre + |p.2|) →
        (G c' (p.1, t.2)).proj.1 ∈ D.band.strip (D.centre - |p.2|) (D.centre + |p.2|) →
        (D.band.coords (G c (p.1, t.1))).1.2 ∈ D.gate j →
        (D.band.coords (G c' (p.1, t.2))).1.2 ∈ D.gate j →
        D.band.level (G c (p.1, t.1)).proj.1 = D.band.level (G c' (p.1, t.2)).proj.1 →
        SameTime c t.1 c' t.2) fun t ht => ?_).mono fun p h t ht => h t ht ht
    by_cases hm : (G c (x₀, t.1)).proj.1 ∈ D.band.strip D.centre D.centre ∧
        (G c' (x₀, t.2)).proj.1 ∈ D.band.strip D.centre D.centre
    · obtain ⟨hm₁, hm₂⟩ := hm
      obtain ⟨j₁, hg₁, hx₁, -, hu₁⟩ := hD c t.1 (Icc_subset_times c ht.1) hm₁
      obtain ⟨j₂, hg₂, -, -, -⟩ := hD c' t.2 (Icc_subset_times c' ht.2) hm₂
      have hi₁ := hline c _ (Icc_subset_times c ht.1) hm₁
      have hi₂ := hline c' _ (Icc_subset_times c' ht.2) hm₂
      have hd₁ := D.band.contDiffAt_coords_comp
        ((hI c).contMDiffAt ((hU.prod (isOpen_innerTimes c)).mem_nhds (x := (x₀, t.1)) ⟨h0, hi₁⟩))
        (D.band.strip_subset_range _ _ hm₁)
      have hd₂ := D.band.contDiffAt_coords_comp
        ((hI c').contMDiffAt ((hU.prod (isOpen_innerTimes c')).mem_nhds (x := (x₀, t.2)) ⟨h0, hi₂⟩))
        (D.band.strip_subset_range _ _ hm₂)
      have hev₁ : ∀ᶠ q : (X × ℝ) × ℝ × ℝ in 𝓝 ((x₀, 0), t),
          (D.band.coords (G c (q.1.1, q.2.1))).1.2 ∈ D.gate j₁ ∧
          (D.band.coords (G c' (q.1.1, q.2.2))).1.2 ∈ D.gate j₂ :=
        ((show Continuous fun q : (X × ℝ) × ℝ × ℝ => (q.1.1, q.2.1) by fun_prop).tendsto'
          ((x₀, 0), t) (x₀, t.1) rfl |>.eventually
            (hd₁.continuousAt.fst.snd.eventually_mem hg₁)).and
        ((show Continuous fun q : (X × ℝ) × ℝ × ℝ => (q.1.1, q.2.2) by fun_prop).tendsto'
          ((x₀, 0), t) (x₀, t.2) rfl |>.eventually (hd₂.continuousAt.fst.snd.eventually_mem hg₂))
      by_cases hj : j₁ = j₂
      · subst hj
        obtain ⟨rfl, k, hk, hk'⟩ := hu₁ c' t.2 (Icc_subset_times c' ht.2) hm₂ (mem_of_mem_nhds hg₂)
        have hf : fderiv ℝ (fun q => (D.band.coords (G c q)).1.1) (x₀, t.1) (0, 1) ≠ 0 := by
          rw [(show HasFDerivAt (fun q => (D.band.coords (G c q)).1.1) _ (x₀, t.1) from
            (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp (x₀, t.1)
              (hd₁.fst.differentiableAt (by simp)).hasFDerivAt).fderiv,
            ContinuousLinearMap.comp_apply, ← coordVelocity_slice (G := G c) D.band
              ((hI c).contMDiffAt ((hU.prod (isOpen_innerTimes c)).mem_nhds (x := (x₀, t.1))
                ⟨h0, hi₁⟩)) (D.band.strip_subset_range _ _ hm₁)]
          exact hx₁
        have hinj := (show Continuous fun q : (X × ℝ) × ℝ × ℝ => (q.1.1, q.2.1, q.2.2 - k) by
          fun_prop).tendsto' ((x₀, 0), t) (x₀, t.1, t.1) (by simp [hk]) |>.eventually
            (eventually_injective_slice hd₁.fst.fst hf)
        filter_upwards [hinj] with q hq hqt hqU j _ _ _ _ hlev
        have hsh : SameTime c (q.2.2 - k) c q.2.2 := ⟨rfl, k, by ring, hk'⟩
        have he := (hT _ hqU).eq_of_sameTime hsh
        have : q.2.1 = q.2.2 - k := hq (hlev.trans (congrArg (fun p => D.band.level p.proj.1) he))
        exact ⟨rfl, k, by linarith, hk'⟩
      · filter_upwards [hev₁] with q hq hqt hqU j _ _ hj₁ hj₂ _
        exact absurd ((D.gate_unique hq.1 hj₁).trans (D.gate_unique hq.2 hj₂).symm) hj
    · rcases not_and_or.1 hm with hm | hm
      · filter_upwards [(show Continuous fun q : (X × ℝ) × ℝ × ℝ => (q.1, q.2.1) by
          fun_prop).tendsto' ((x₀, 0), t) ((x₀, 0), t.1) rfl |>.eventually
            (eventually_notMem_strip hG h0 (Icc_subset_times c ht.1) hm)] with q hq hqt hqU j h₁
        exact absurd h₁ (hq ⟨hqU, Icc_subset_times c hqt.1⟩)
      · filter_upwards [(show Continuous fun q : (X × ℝ) × ℝ × ℝ => (q.1, q.2.2) by
          fun_prop).tendsto' ((x₀, 0), t) ((x₀, 0), t.2) rfl |>.eventually
            (eventually_notMem_strip hG h0 (Icc_subset_times c' ht.2) hm)] with q hq hqt hqU j _ h₂
        exact absurd h₂ (hq ⟨hqU, Icc_subset_times c' hqt.2⟩)
  have hall := (eventually_all.2 hcov).and (eventually_all.2 fun c => eventually_all.2 (hsep c))
  rw [nhds_prod_eq] at hall
  obtain ⟨pX, hX, pη, hη, hp⟩ := eventually_prod_iff.1 hall
  obtain ⟨η, hpη, hη0, hηε⟩ : ∃ η, pη η ∧ 0 < η ∧ η ≤ ε :=
    ((hη.filter_mono nhdsWithin_le_nhds).and
      ((eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
        (eventually_le_nhds hε)))).exists (f := 𝓝[>] (0 : ℝ))
  let D' : Slab F := { D with width := η, width_pos := hη0 }
  refine ⟨D', rfl, rfl, hηε, hsub, ?_⟩
  filter_upwards [hX, hU.mem_nhds h0] with x hx hxU
  have h := hp hx hpη
  simp only [abs_of_pos hη0] at h
  refine ⟨fun c s hs hm => ?_, fun c c' s hs s' hs' j hm hm' hj hj' hlev => ?_⟩
  · obtain ⟨s₀, hs₀, hst⟩ := exists_sameTime_mem_Icc hs
    have he : G c (x, s) = G c (x, s₀) := (hT x hxU).eq_of_sameTime hst
    obtain ⟨j, hj⟩ := h.1 c s₀ hs₀ hxU (show (G c (x, s₀)).proj.1 ∈ _ from he ▸ hm)
    refine ⟨j, ?_⟩
    rw [(hT x hxU).coordVelocity_eq _ hst]
    exact he ▸ hj
  · obtain ⟨s₀, hs₀, hst⟩ := exists_sameTime_mem_Icc hs
    obtain ⟨t₀, ht₀, htt⟩ := exists_sameTime_mem_Icc hs'
    have he : G c (x, s) = G c (x, s₀) := (hT x hxU).eq_of_sameTime hst
    have he' : G c' (x, s') = G c' (x, t₀) := (hT x hxU).eq_of_sameTime htt
    simp only [he, he'] at hm hm' hj hj' hlev
    exact hst.symm.trans ((h.2 c c' (s₀, t₀) ⟨hs₀, ht₀⟩ hxU j hm hm' hj hj' hlev).trans htt)

/-- At a transversal level there is a thin slab that is good for the tangle and for the nearby
members of a family through it. -/
theorem exists_slab (hU : IsOpen U)
    (hG : ∀ c, ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ (G c) (U ×ˢ times c))
    (hT : ∀ x ∈ U, IsTangle fun c u => G c (x, u)) (h0 : x₀ ∈ U)
    (hr : IsTransverseAt b r fun c u => G c (x₀, u)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Slab F, D.band = b ∧ D.centre = r ∧ D.width ≤ ε ∧
      ∀ᶠ x in 𝓝 x₀, D.IsGood fun c u => G c (x, u) :=
  let ⟨D, h₁, h₂, h₃, _, h₄⟩ := exists_slab_subset hU hG hT h0 hr hε (W := fun _ => univ)
    fun _ _ _ _ => univ_mem
  ⟨D, h₁, h₂, h₃, h₄⟩

end Family

/-- Almost every level is transversal, so every open set of levels has one. -/
theorem exists_isTransverseAt (hT : IsTangle γ) (b : LevelBand F) {V : Set ℝ} (hV : IsOpen V)
    (hne : V.Nonempty) : ∃ r ∈ V, IsTransverseAt b r γ := by
  set f : Fin n ⊕ Fin m → ℝ → ℝ := fun c s => (b.coords (γ c s)).1.1
  set bad : Fin n ⊕ Fin m → Set ℝ := fun c => {s | s ∈ innerTimes c ∧ (γ c s).proj.1 ∈ b.range ∧
    (coordVelocity b (γ c) s).1 = 0}
  have hd : ∀ c, ∀ s ∈ bad c, HasDerivAt (f c) 0 s := fun c s hs =>
    (show HasDerivAt (f c) (coordVelocity b (γ c) s).1 s from
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
        ((b.contDiffAt_coords_comp (hT.contMDiffAt hs.1) hs.2.1).fst.differentiableAt
          (by simp)).hasDerivAt).congr_deriv hs.2.2
  have hnull : volume (⋃ c, f c '' bad c) = 0 := measure_iUnion_null fun c =>
    null_image_of_not_surjective volume le_rfl (f c) (fun s hs => (hd c s hs).differentiableAt)
      fun s hs hsurj => by
        obtain ⟨v, hv⟩ := hsurj 1
        simp [(hd c s hs).hasFDerivAt.fderiv] at hv
  obtain ⟨r, hrV, hr⟩ := exists_mem_notMem_of_null volume hV hne hnull
  refine ⟨r, hrV, fun c s hs hm e => hr (mem_iUnion.2 ⟨c, s, ?_, ?_⟩)⟩
  · exact ⟨hT.mem_innerTimes hs (b.isInteriorPoint (b.strip_subset_range _ _ hm)),
      b.strip_subset_range _ _ hm, e⟩
  · obtain ⟨h₁, h₂⟩ := (b.mem_strip.1 hm).2
    exact le_antisymm h₂ h₁

end Canon.Skein
