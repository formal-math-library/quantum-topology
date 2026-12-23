import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CoreExterior
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.CompactPiece
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.StandardMoves
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Parallels

/-!
# Moving links and balls off the core of a tube

A parallel of the core close to it that avoids given links is carried onto the core by a move
supported in the tube. So links, and balls that carry skein relations between them, are moved off
the core by isotopies; the complement of the core carries all skeins of the manifold.
-/

noncomputable section

open Set Function Metric Module Bundle
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ)

include ho in
omit [T2Space M] [I.Boundaryless] in
/-- A manifold with an oriented tube is three-dimensional. -/
lemma finrank_eq_three_of_tube : finrank ℝ E = 3 := by
  rw [← (LinearEquiv.ofBijective _ (ho (1, 0)).bijective).finrank_eq]
  simp [Complex.finrank_real_complex]

include hτ hi ho in
/-- A short parallel is carried onto the core by an orientation preserving self-map which moves
every link to an isotopic one and carries only that parallel to the core. -/
theorem exists_shift {c : ℂ} (hc : ‖c‖ < shiftBound) :
    ∃ (g : M → M) (hs : ContMDiff I I ∞ g) (hgi : Injective g)
      (hgo : IsOrientationPreserving o o g),
      (∀ x, g x ∉ coreComplement τ → ∃ u, τ (u, c) = x) ∧
      ∀ L : FramedLink I M, (L.map hs hgi hgo.injective_mfderiv).IsIsotopic L := by
  have hb := fun p => (ho p).bijective
  set σ : ℝ → ℂ := fun s => Real.smoothTransition s • c
  have hσ : ∀ s, ‖σ s‖ < shiftBound := fun s => by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
    exact (mul_le_of_le_one_left (norm_nonneg c) (Real.smoothTransition.le_one s)).trans_lt hc
  have hg : IsTubeMove fun s => shiftFun (σ s) :=
    isTubeMove_shiftFun (Real.smoothTransition.contDiff.smul contDiff_const) hσ
  have h0 : ∀ q, shiftFun (σ 0) q = q := fun q => by
    simp [σ, Real.smoothTransition.zero, shiftFun_zero]
  refine ⟨tubeMove τ (shiftFun (σ 1)), contMDiff_tubeMove_member hτ hi hb hg 1,
    tubeMove_injective hi hg 1, isOrientationPreserving_tubeMove hτ hi hb hg h0 o,
    fun x hx => ?_, fun L => .symm _ _ (isIsotopic_map_tubeMove hτ hi hb hg h0 L)⟩
  rw [mem_coreComplement hτ.continuous, not_not] at hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  refine ⟨Circle.exp θ, tubeMove_injective hi hg 1 ((tubeMove_apply hi hg 1 (θ, c)).trans ?_)⟩
  refine Eq.trans ?_ hu
  simp only [σ, Real.smoothTransition.one, one_smul]
  rw [shiftFun_of_norm_le c (hc.le.trans (shiftBound_le_half.trans (by norm_num)))]
  simp [cover]

include hτ hi ho in
/-- Every link is isotopic to one off the core. -/
theorem exists_map_isIsotopic (L : FramedLink I M) :
    ∃ L' : FramedLink I (coreComplement τ),
      (L'.map contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv).IsIsotopic L :=
            by
  have : Nonempty (coreComplement τ) :=
    ⟨⟨τ (1, 1), apply_mem_coreComplement hτ.continuous hi one_ne_zero⟩⟩
  obtain ⟨c, hc, hcL⟩ := exists_parallel_notMem hτ hi (fun p => (ho p).bijective)
    (fun _ : Unit => L) isOpen_ball ((nonempty_ball (x := (0 : ℂ))).2 shiftBound_pos)
  rw [mem_ball_zero_iff] at hc
  obtain ⟨g, hs, hgi, hgo, hg, hiso⟩ := exists_shift hτ hi ho hc
  obtain ⟨L', hL'⟩ := FramedLink.exists_map_eq_of_image_subset contMDiff_subtype_val
    Subtype.val_injective
    (fun p => ((o.isOrientationPreserving_restrict (coreComplement τ)) p).bijective)
    (L.map hs hgi hgo.injective_mfderiv) (by
      rw [Subtype.range_coe, FramedLink.image_map]
      rintro _ ⟨x, hx, rfl⟩
      by_contra h
      obtain ⟨u, rfl⟩ := hg x h
      exact hcL () u hx)
  exact ⟨L', hL' ▸ hiso L⟩

include hτ hi ho in
/-- A ball that carries a local relation and three links are moved together off the core. -/
theorem exists_moved_model {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Skein.IsPositiveEmbedding o φ) (L : Fin 3 → FramedLink I M) :
    ∃ (χ : EuclideanSpace ℝ (Fin 3) → coreComplement τ) (g : M → M) (hs : ContMDiff I I ∞ g)
      (hgi : Injective g) (hgo : IsOrientationPreserving o o g)
      (P : Fin 3 → FramedLink I (coreComplement τ)),
      Skein.IsPositiveEmbedding (o.restrict (coreComplement τ)) χ ∧
      (∀ j, (P j).map contMDiff_subtype_val Subtype.val_injective
          (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv =
        (L j).map hs hgi hgo.injective_mfderiv) ∧
      (∀ K : FramedLink I M, (K.map hs hgi hgo.injective_mfderiv).IsIsotopic K) ∧
      ∀ (K : Set (TangentBundle I M)) (S : Set (EuclideanSpace ℝ (Fin 3))) j,
        Skein.AgreesWith φ K S (L j) →
        Skein.AgreesWith χ (tangentMap I I Subtype.val ⁻¹' (tangentMap I I g '' K)) S (P j) := by
  have hb := fun p => (ho p).bijective
  have : Nonempty (coreComplement τ) :=
    ⟨⟨τ (1, 1), apply_mem_coreComplement hτ.continuous hi one_ne_zero⟩⟩
  obtain ⟨ψ, hψ, hbox, hloc, hψball⟩ := hφ.exists_range_subset_closedBall
  -- a parallel that misses the centre
  obtain ⟨c₁, hc₁, hc₁0⟩ : ∃ c₁ ∈ ball (0 : ℂ) shiftBound, ∀ u, τ (u, c₁) ≠ φ 0 := by
    by_cases h : ∃ u, τ (u, 0) = φ 0
    · obtain ⟨u₀, hu₀⟩ := h
      refine ⟨(shiftBound / 2 : ℝ), ?_, fun u hu => ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg
          (by linarith [shiftBound_pos])]
        linarith [shiftBound_pos]
      · have := congrArg Prod.snd (hi (hu.trans hu₀.symm))
        simp [shiftBound_pos.ne'] at this
    · exact ⟨0, mem_ball_self shiftBound_pos, fun u hu => h ⟨u, hu⟩⟩
  -- squeeze the ball off it
  have hclosed : IsClosed (range fun u : Circle => τ (u, c₁)) :=
    (isCompact_range (hτ.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  obtain ⟨k, hks, hki, hko, hkball, hkiso⟩ := hφ.exists_squeeze
    (hclosed.isOpen_compl.mem_nhds (show φ 0 ∉ range fun u : Circle => τ (u, c₁) from
      fun ⟨u, hu⟩ => hc₁0 u hu))
  -- shift a nearby parallel that misses the squeezed links
  set B := k '' (φ '' closedBall 0 6)
  have hB : IsClosed B :=
    (((isCompact_closedBall _ _).image hφ.1.continuous).image hks.continuous).isClosed
  obtain ⟨U, hU, hUo, hcU⟩ := _root_.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := c₁)
      (P := fun c (u : Circle) => τ (u, c) ∉ B) fun u _ =>
        ((hτ.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt).preimage_mem_nhds
          (hB.isOpen_compl.mem_nhds fun h => hkball h ⟨u, rfl⟩))
  obtain ⟨c, ⟨hcb, hcU'⟩, hcL⟩ := exists_parallel_notMem hτ hi hb
    (fun j => (L j).map hks hki hko.injective_mfderiv) (isOpen_ball.inter hUo)
    ⟨c₁, hc₁, hcU⟩
  obtain ⟨g, hgs, hgi, hgo, hg, hgiso⟩ := exists_shift hτ hi ho (mem_ball_zero_iff.1 hcb)
  have hgk : IsOrientationPreserving o o (g ∘ k) := fun x =>
    PreservesOrientationAt.comp (hgo _) (hko x) (hgs.mdifferentiableAt (by simp))
      (hks.mdifferentiableAt (by simp))
  have hrange : range (Subtype.val : coreComplement τ → M) = (coreComplement τ : Set M) :=
    Subtype.range_coe
  have hvb := fun p => ((o.isOrientationPreserving_restrict (coreComplement τ)) p).bijective
  obtain ⟨χ, hχs, hχ⟩ := exists_lift_map (j := (Subtype.val : coreComplement τ → M))
    contMDiff_subtype_val Subtype.val_injective hvb ((hgs.comp hks).comp hψ.2.1) (by
      rw [hrange]
      rintro _ ⟨q, rfl⟩
      by_contra h
      obtain ⟨u, hu⟩ := hg _ h
      exact hU c hcU' u (mem_univ u) (hu ▸ ⟨_, hψball ⟨q, rfl⟩, rfl⟩))
  choose P hP using fun j => FramedLink.exists_map_eq_of_image_subset
    (j := (Subtype.val : coreComplement τ → M)) contMDiff_subtype_val Subtype.val_injective hvb
    ((L j).map (hgs.comp hks) (hgi.comp hki) hgk.injective_mfderiv) (by
      rw [hrange, FramedLink.image_map]
      rintro _ ⟨z, hz, rfl⟩
      by_contra h
      obtain ⟨u, hu⟩ := hg _ h
      refine hcL j u ?_
      rw [hu, FramedLink.image_map]
      exact ⟨z, hz, rfl⟩)
  refine ⟨χ, g ∘ k, hgs.comp hks, hgi.comp hki, hgk, P,
    Skein.IsPositiveEmbedding.of_comp (by rw [hχ]; exact hψ.comp (hgs.comp hks) (hgi.comp hki) hgk)
      hχs contMDiff_subtype_val Subtype.val_injective (o.isOrientationPreserving_restrict _),
    hP, fun K => ?_, fun K S j h => ?_⟩
  · refine .trans _ ((K.map hks hki hko.injective_mfderiv).map hgs hgi hgo.injective_mfderiv) _
      (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _ (hgiso _) (hkiso K))
    rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map,
      tangentMap_comp (hgs.mdifferentiable (by simp)) (hks.mdifferentiable (by simp)), image_comp]
  · have := Skein.AgreesWith.map_union (f := g ∘ k) (C := ∅)
      (show Skein.AgreesWith ψ K S (L j) from
        ⟨by rw [hbox]; exact h.1, by rw [hloc]; exact h.2⟩)
      hψ.2.1 (hgs.comp hks) (hgi.comp hki) (by simp)
      (L' := (L j).map (hgs.comp hks) (hgi.comp hki) hgk.injective_mfderiv)
      (by rw [FramedLink.support_map, union_empty])
    rw [union_empty, ← hP j, ← hχ] at this
    exact Skein.AgreesWith.of_map this hχs contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict _).injective_mfderiv ((P j).support_map _ _ _)

variable {R : Type*} [CommRing R] {A : Rˣ}

include hτ hi ho in
/-- The skein module of the complement of the core maps onto that of the manifold. -/
theorem surjective_map_coreComplement :
    Surjective (SkeinModule.map R A (o := o.restrict (coreComplement τ)) (o' := o)
      (f := (Subtype.val : coreComplement τ → M)) contMDiff_subtype_val
        Subtype.val_injective (o.isOrientationPreserving_restrict _)) := fun x => by
  induction x using SkeinModule.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hmk r L =>
    obtain ⟨L', hL'⟩ := exists_map_isIsotopic hτ hi ho L
    exact ⟨r • SkeinModule.mk _ R A L', by
      rw [map_smul, SkeinModule.map_mk, SkeinModule.mk_eq_mk_of_isIsotopic hL']⟩
  | hadd x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

end Canon.SolidTorus

end
