import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Basic
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# The monotone union of open cells

Brown's theorem: a space in which every compact set lies in an open cell is itself a cell. A chart
of one cell is changed outside a given ball so that a larger ball covers a given compact set:
the compact set is squeezed in a larger cell, and the squeeze is conjugated by a homeomorphism
that moves the given ball into the part which the squeeze fixes.

## Main results

* `Canon.nonempty_homeomorph_of_compact_subset_cell`: Brown's monotone union theorem.
* `Canon.IsBallExhausted.nonempty_homeomorph`: a boundaryless space exhausted by balls is a cell.
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A homeomorphism that fixes every point outside a set maps the set into itself. -/
private theorem mem_of_fixed_compl {X : Type*} [TopologicalSpace X] (ψ : X ≃ₜ X) {A : Set X}
    (h : ∀ y ∉ A, ψ y = y) {y : X} (hy : y ∈ A) : ψ y ∈ A :=
  by_contra fun hn => hn (by rw [ψ.injective (h _ hn)]; exact hy)

/-- If every compact set lies in an open cell, a cell can be changed outside a given ball so that
the ball of twice the radius covers a given compact set. -/
theorem exists_cell_stretch (hcell : ∀ C : Set M, IsCompact C →
      ∃ g : E → M, IsOpenEmbedding g ∧ C ⊆ range g)
    {f : E → M} (hf : IsOpenEmbedding f) {r : ℝ} (hr : 0 < r) {C : Set M} (hC : IsCompact C) :
    ∃ f' : E → M, IsOpenEmbedding f' ∧ EqOn f' f (closedBall 0 r) ∧
      C ⊆ f' '' closedBall 0 (2 * r) := by
  set B := f '' closedBall (0 : E) (2 * r) with hB
  have hBc : IsCompact B := (isCompact_closedBall _ _).image hf.continuous
  obtain ⟨g, hg, hsub⟩ := hcell _ (hC.union hBc)
  obtain ⟨p, hp⟩ : f 0 ∈ range g :=
    hsub (Or.inr (mem_image_of_mem f (mem_closedBall_self (by linarith))))
  -- a small ball of `g` inside the big ball of `f`, and one of `f` inside half of it
  obtain ⟨ρ, hρ, hρB⟩ : ∃ ρ > 0, g '' closedBall p ρ ⊆ B := by
    have : g ⁻¹' B ∈ 𝓝 p := hg.continuous.continuousAt.preimage_mem_nhds (hp ▸
      hf.isOpenMap.image_mem_nhds (closedBall_mem_nhds 0 (by linarith)))
    obtain ⟨ρ, hρ, h⟩ := nhds_basis_closedBall.mem_iff.1 this
    exact ⟨ρ, hρ, image_subset_iff.2 h⟩
  obtain ⟨ε, hε, hεr, hεg⟩ : ∃ ε > 0, ε < r ∧ f '' closedBall 0 ε ⊆ g '' ball p (ρ / 2) := by
    have : f ⁻¹' (g '' ball p (ρ / 2)) ∈ 𝓝 0 := hf.continuous.continuousAt.preimage_mem_nhds
      (hp ▸ hg.isOpenMap.image_mem_nhds (ball_mem_nhds p (half_pos hρ)))
    obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.1 this
    exact ⟨min ε (r / 2), lt_min hε (half_pos hr), (min_le_right _ _).trans_lt (half_lt_self hr),
      image_subset_iff.2 ((closedBall_subset_closedBall (min_le_left _ _)).trans h)⟩
  obtain ⟨a, -, ha, har⟩ := exists_squeeze (0 : E) hε hεr
  obtain ⟨s, hs, hsB⟩ := exists_homeomorph_extend hf a (isCompact_closedBall 0 (2 * r))
    fun x hx => ha x (by simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 hx)).le)
  obtain ⟨R, hR, hCR⟩ : ∃ R, ρ < R ∧ C ∪ B ⊆ g '' closedBall p R := by
    obtain ⟨R, hR⟩ := (hg.isInducing.isCompact_preimage' (hC.union hBc) hsub).isBounded
      |>.subset_closedBall p
    refine ⟨max R (ρ + 1), (lt_add_one ρ).trans_le (le_max_right _ _), fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := hsub hy
    exact mem_image_of_mem g (closedBall_subset_closedBall (le_max_left _ _) (hR hy))
  obtain ⟨b, hbfix, hb, hbR⟩ := exists_squeeze p hρ hR
  obtain ⟨G, hG, -⟩ := exists_homeomorph_extend hg b (isCompact_closedBall p (2 * R))
    fun x hx => hb x (by
      rw [mem_closedBall, dist_eq_norm, not_le] at hx
      exact hx.le)
  have hsB' : ∀ y ∉ B, s.symm y = y := fun y hy => by
    rw [s.symm_apply_eq, hsB y hy]
  let θ : M ≃ₜ M := (s.trans G.symm).trans s.symm
  refine ⟨θ ∘ f, θ.isOpenEmbedding.comp hf, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, hzx⟩ := hεg (mem_image_of_mem f (har x hx))
    change s.symm (G.symm (s (f x))) = f x
    rw [s.symm_apply_eq, G.symm_apply_eq, hs, ← hzx, hG, hbfix z hz]
  · have hsy : s y ∈ C ∪ B := by
      by_cases hyB : y ∈ B
      · exact Or.inr (mem_of_fixed_compl s hsB hyB)
      · exact Or.inl (by rwa [hsB y hyB])
    obtain ⟨z, hz, hzy⟩ := hCR hsy
    have hGs : G (s y) ∈ B := hρB ⟨b z, hbR z hz, by rw [← hzy, hG]⟩
    obtain ⟨x, hx, hxy⟩ := mem_of_fixed_compl s.symm hsB' hGs
    refine ⟨x, hx, ?_⟩
    change s.symm (G.symm (s (f x))) = y
    rw [hxy, s.apply_symm_apply, G.symm_apply_apply, s.symm_apply_apply]

/-- Brown's monotone union theorem: a σ-compact Hausdorff space in which every compact set lies in
an open cell is homeomorphic to the cell. -/
theorem nonempty_homeomorph_of_compact_subset_cell [SigmaCompactSpace M]
    (hcell : ∀ C : Set M, IsCompact C → ∃ g : E → M, IsOpenEmbedding g ∧ C ⊆ range g) :
    Nonempty (E ≃ₜ M) := by
  obtain ⟨f₀, hf₀, -⟩ := hcell ∅ isCompact_empty
  choose next hnext hnexteq hnextcov using
    fun (f : {f : E → M // IsOpenEmbedding f}) (n : ℕ) =>
      exists_cell_stretch hcell f.2 (r := (2 : ℝ) ^ n) (by positivity)
        (isCompact_compactCovering M n)
  let F : ℕ → {f : E → M // IsOpenEmbedding f} :=
    Nat.rec ⟨f₀, hf₀⟩ fun n f => ⟨next f n, hnext f n⟩
  have hF : ∀ m n, n ≤ m → EqOn (F m).1 (F n).1 (closedBall 0 (2 ^ n)) := by
    intro m n hnm
    induction m, hnm using Nat.le_induction with
    | base => exact eqOn_refl _ _
    | succ m hm ih =>
      exact fun x hx => (hnexteq (F m) m (closedBall_subset_closedBall
        (pow_le_pow_right₀ one_le_two hm) hx)).trans (ih hx)
  choose N hN using fun x : E => pow_unbounded_of_one_lt ‖x‖ (one_lt_two (α := ℝ))
  let H : E → M := fun x => (F (N x)).1 x
  have hH : ∀ n, EqOn H (F n).1 (closedBall 0 (2 ^ n)) := fun n x hx => by
    rcases le_total n (N x) with h | h
    · exact hF _ _ h hx
    · exact (hF _ _ h (mem_closedBall_zero_iff.2 (hN x).le)).symm
  have hloc : ∀ x, H =ᶠ[𝓝 x] (F (N x)).1 := fun x =>
    eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hN x)))
      fun y hy => hH _ (ball_subset_closedBall hy)
  have hcont : Continuous H := continuous_iff_continuousAt.2 fun x =>
    (F (N x)).2.continuous.continuousAt.congr (hloc x).symm
  have hopen : IsOpenMap H := isOpenMap_iff_nhds_le.2 fun x => by
    rw [map_congr (hloc x)]
    exact (F (N x)).2.isOpenMap.nhds_le x
  have hinj : Function.Injective H := fun x y hxy => by
    rcases le_total (N x) (N y) with h | h
    · have hx : x ∈ closedBall (0 : E) (2 ^ N y) := mem_closedBall_zero_iff.2
        ((hN x).le.trans (pow_le_pow_right₀ one_le_two h))
      exact (F (N y)).2.injective (((hH _ hx).symm.trans hxy))
    · have hy : y ∈ closedBall (0 : E) (2 ^ N x) := mem_closedBall_zero_iff.2
        ((hN y).le.trans (pow_le_pow_right₀ one_le_two h))
      exact (F (N x)).2.injective (hxy.trans (hH _ hy))
  have hsurj : Function.Surjective H := fun y => by
    obtain ⟨n, hn⟩ := exists_mem_compactCovering y
    obtain ⟨x, hx, rfl⟩ := hnextcov (F n) n hn
    exact ⟨x, hH (n + 1) (by rwa [pow_succ'])⟩
  exact ⟨(Equiv.ofBijective H ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen⟩

/-- A σ-compact boundaryless `n`-manifold exhausted by closed `n`-balls is homeomorphic to
`n`-space. -/
theorem IsBallExhausted.nonempty_homeomorph [SigmaCompactSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (h : IsBallExhausted n (univ : Set M)) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ₜ M) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hW : ∀ x : M, ∃ (O : Set M) (ψ : M → EuclideanSpace ℝ (Fin n)),
      IsOpen O ∧ x ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O := fun x =>
    ⟨_, chartAt _ x, (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source, mem_chart_source _ x,
      (chartAt _ x).continuousOn, (chartAt _ x).injOn⟩
  refine nonempty_homeomorph_of_compact_subset_cell fun C hC => ?_
  obtain ⟨C', hC', hCC'⟩ := exists_compact_superset hC
  obtain ⟨b, hb, -, hsub⟩ := h C' (subset_univ _) hC'
  -- the inside of the ball is the interior of its image
  have hint : interior (range b) = b '' {v | ‖v.1‖ < 1} := by
    refine Subset.antisymm (fun y hy => ?_) fun y => ?_
    · let inv : M → EuclideanSpace ℝ (Fin n) := Function.extend b Subtype.val 0
      have hinv : ∀ v, inv (b v) = v.1 := hb.injective.extend_apply _ _
      have hinvc : ContinuousOn inv (range b) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (continuous_subtype_val.comp hb.toHomeomorph.symm.continuous).congr fun w => ?_
        obtain ⟨w, v, rfl⟩ := w
        exact ((congrArg Subtype.val (hb.toHomeomorph.symm_apply_eq.2 rfl)).trans (hinv v).symm)
      obtain ⟨v, rfl⟩ := interior_subset hy
      set e := chartAt (EuclideanSpace ℝ (Fin n)) (b v)
      set Ω := e.target ∩ e.symm ⁻¹' interior (range b)
      have hΩ : IsOpen Ω := e.isOpen_inter_preimage_symm isOpen_interior
      have hmem : ∀ z ∈ Ω, inv (e.symm z) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        fun z hz => by
          obtain ⟨u, hu⟩ := interior_subset hz.2
          rw [← hu, hinv]
          exact u.2
      have hinj : InjOn (inv ∘ e.symm) Ω := fun z hz z' hz' hzz => by
        obtain ⟨u, hu⟩ := interior_subset hz.2
        obtain ⟨u', hu'⟩ := interior_subset hz'.2
        simp only [Function.comp_apply, ← hu, ← hu', hinv] at hzz
        exact e.symm.injOn hz.1 hz'.1 (by rw [← hu, ← hu', Subtype.ext hzz])
      have hopen := isOpen_image_of_continuousOn_injOn hΩ
        (hinvc.comp (e.continuousOn_symm.mono inter_subset_left) fun z hz => interior_subset hz.2)
        hinj
      have hv : v.1 ∈ (inv ∘ e.symm) '' Ω :=
        ⟨e (b v), ⟨e.map_source (mem_chart_source _ _), by
          rwa [mem_preimage, e.left_inv (mem_chart_source _ _)]⟩,
          by rw [Function.comp_apply, e.left_inv (mem_chart_source _ _), hinv]⟩
      refine ⟨v, ?_, rfl⟩
      rw [mem_ofPred_eq, ← mem_ball_zero_iff, ← interior_closedBall (0 : EuclideanSpace ℝ (Fin n))
        one_ne_zero]
      refine interior_mono ?_ (hopen.interior_eq.symm ▸ hv)
      rintro _ ⟨z, hz, rfl⟩
      exact hmem z hz
    · rintro ⟨v, hv, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (mem_nhds_of_ball_image hW hb Subset.rfl v hv)
  let i : EuclideanSpace ℝ (Fin n) → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    inclusion ball_subset_closedBall ∘ Homeomorph.unitBall
  have hi : range i = {v | ‖v.1‖ < 1} := by
    rw [range_comp, Homeomorph.unitBall.surjective.range_eq, image_univ, range_inclusion]
    simp
  have hrange : range (b ∘ i) = interior (range b) := by rw [range_comp, hi, hint]
  exact ⟨b ∘ i, ⟨hb.comp ((IsEmbedding.inclusion _).comp Homeomorph.unitBall.isEmbedding),
    hrange ▸ isOpen_interior⟩, hrange ▸ hCC'.trans (interior_mono hsub)⟩

end Canon
