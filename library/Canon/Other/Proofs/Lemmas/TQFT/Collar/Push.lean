import Canon.Other.Proofs.Lemmas.Analysis.Compression
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveImmersion
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.TQFT.BHMV.Collar

/-!
# Pushing away from the boundary through a collar

Through a collar of the boundary of an open set of space a compression of the
heights extends to a family of self-embeddings of the open set that starts at the identity, moves
no point towards the boundary and ends below any given height.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.IsBoundaryCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

omit [I.Boundaryless] in
lemma bijective_mfderiv_val_comp (h : IsBoundaryCollar oP oU c) (x : F × openUnitInterval) :
    Bijective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ c) x) := by
  rw [mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (h.contMDiff.mdifferentiableAt (by simp))]
  exact (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) U (c x)).comp
    (h.isOrientationPreserving x).bijective

omit [I.Boundaryless] in
/-- The part of a collar from a height upwards is closed. -/
lemma isClosed_image_Ici (h : IsBoundaryCollar oP oU c) [CompactSpace F] (a : openUnitInterval) :
    IsClosed (c '' (univ ×ˢ Ici a)) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_)
  have := U.isOpen.locallyCompactSpace
  obtain ⟨K, hKn, -, hKc⟩ := local_compact_nhds (x := q) (Filter.univ_mem)
  obtain ⟨t, ht⟩ := h.exists_disjoint K hKc
  have hI : IsCompact (Icc a t) := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := (a : ℝ)) (b := (t : ℝ)) using 1
    ext u
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv,
      fun hu => ⟨⟨u, lt_of_lt_of_le a.2.1 hu.1, lt_of_le_of_lt hu.2 t.2.2⟩, hu, rfl⟩⟩
  have hcl : IsClosed (c '' (univ ×ˢ Icc a t)) :=
    ((isCompact_univ.prod hI).image h.contMDiff.continuous).isClosed
  filter_upwards [hKn, hcl.isOpen_compl.mem_nhds fun h' =>
    hq (image_mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self) h')] with p hp hp'
  rintro ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩
  rcases le_or_gt u t with hut | hut
  · exact hp' ⟨(x, u), ⟨mem_univ _, hu, hut⟩, rfl⟩
  · exact Set.disjoint_left.1 ht hp ⟨(x, u), ⟨mem_univ _, hut⟩, rfl⟩

/-- Through a collar a compression of the heights gives a family of self-embeddings of the open
set, from the identity to one whose range lies below the height `a`, that moves no point up. -/
theorem exists_push (h : IsBoundaryCollar oP oU c) [CompactSpace F] (a : openUnitInterval) :
    ∃ g : ℝ → U → U, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × U => g p.1 p.2) ∧
      (∀ s, Injective (g s)) ∧ (∀ s p, Injective (mfderiv (𝓡 3) (𝓡 3) (g s) p)) ∧ g 0 = id ∧
      IsOrientationPreserving oU oU (g 1) ∧ Disjoint (range (g 1)) (c '' (univ ×ˢ Ici a)) ∧
      (∀ s p, p ∉ range c → g s p = p) ∧ ∀ s x t, ∃ t' ≤ t, g s (c (x, t)) = c (x, t') := by
  obtain ⟨φ, δ, hφ, hδ, hfix, hle, hd, hlt, hpos⟩ := exists_compression a.2.1
  let σ := Real.smoothTransition
  let ψ : ℝ → ℝ → ℝ := fun s t => (1 - σ s) * t + σ s * φ t
  have hψ : ∀ s (t : openUnitInterval), ψ s t ∈ Ioo (0 : ℝ) 1 := fun s t => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    have := hpos _ t.2.1
    have := hle (t : ℝ)
    constructor
    · rcases h1.lt_or_eq with h1' | h1'
      · exact add_pos_of_pos_of_nonneg (mul_pos (by simpa [σ] using h1') t.2.1)
          (mul_nonneg h0 (hpos _ t.2.1).le)
      · simpa [ψ, σ, h1'] using hpos _ t.2.1
    · nlinarith [t.2.2]
  have hψle : ∀ s t, ψ s t ≤ t := fun s t => by
    have := mul_le_mul_of_nonneg_left (hle t) (Real.smoothTransition.nonneg s)
    simp only [ψ, σ]; linarith
  have hψsmooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ p.1 p.2) := by
    have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    fun_prop
  have hψd : ∀ s t, HasDerivAt (ψ s) (1 - σ s + σ s * deriv φ t) t := fun s t => by
    exact (((hasDerivAt_id t).const_mul (1 - σ s)).add
      ((hφ.differentiable (by simp) t).hasDerivAt.const_mul (σ s))).congr_deriv (by simp)
  have hψd0 : ∀ s t, 0 < 1 - σ s + σ s * deriv φ t := fun s t => by
    rcases (Real.smoothTransition.le_one s).lt_or_eq with h1 | h1
    · exact add_pos_of_pos_of_nonneg (by simpa [σ] using h1)
        (mul_nonneg (Real.smoothTransition.nonneg s) (hd t).le)
    · simpa [σ, h1] using hd t
  let η : ℝ → openUnitInterval → openUnitInterval := fun s t => ⟨ψ s t, hψ s t⟩
  have hηfix : ∀ s (t : openUnitInterval), (t : ℝ) ≤ δ → η s t = t := fun s t ht =>
    Subtype.ext (by simp only [η, ψ, hfix _ ht]; ring)
  have hηinj : ∀ s, Injective (η s) := fun s u v huv => Subtype.ext
    ((strictMono_of_hasDerivAt_pos (hψd s) (hψd0 s)).injective (congrArg Subtype.val huv))
  classical
  let g : ℝ → U → U := fun s => extend c (fun x => c (x.1, η s x.2)) id
  have hgc : ∀ s x, g s (c x) = c (x.1, η s x.2) := fun s x => h.injective.extend_apply _ _ x
  have hgn : ∀ s p, p ∉ range c → g s p = p := fun s p hp => extend_apply' _ _ _ hp
  have hginj : ∀ s, Injective (g s) := fun s p q hpq => by
    by_cases hp : p ∈ range c <;> by_cases hq : q ∈ range c
    · obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      rw [hgc, hgc] at hpq
      have := Prod.mk.inj (h.injective hpq)
      exact congrArg c (Prod.ext this.1 (hηinj s this.2))
    · obtain ⟨x, rfl⟩ := hp
      rw [hgc, hgn s q hq] at hpq
      exact absurd ⟨_, hpq⟩ hq
    · obtain ⟨y, rfl⟩ := hq
      rw [hgc, hgn s p hp] at hpq
      exact absurd ⟨_, hpq.symm⟩ hp
    · rwa [hgn s p hp, hgn s q hq] at hpq
  obtain ⟨d, hd'⟩ : ∃ d : openUnitInterval, (d : ℝ) ≤ δ :=
    ⟨⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      min_le_left _ _⟩
  set W := (c '' (univ ×ˢ Ici d))ᶜ with hW
  have hWo : IsOpen W := (h.isClosed_image_Ici d).isOpen_compl
  have hgW : ∀ s, ∀ p ∈ W, g s p = p := fun s p hp => by
    by_cases hpc : p ∈ range c
    · obtain ⟨⟨x, t⟩, rfl⟩ := hpc
      rw [hgc, hηfix s t]
      by_contra ht
      exact hp ⟨(x, t), ⟨mem_univ _, show d ≤ t from (hd'.trans (not_le.1 ht).le)⟩, rfl⟩
    · exact hgn s p hpc
  have hcover : ∀ p, p ∈ W ∨ p ∈ range c := fun p => by
    by_cases hp : p ∈ W
    · exact Or.inl hp
    · exact Or.inr (image_subset_range _ _ (notMem_compl_iff.1 hp))
  have hη : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      (fun p : ℝ × (F × openUnitInterval) => (p.2.1, η p.1 p.2.2)) :=
    (contMDiff_fst.comp contMDiff_snd).prodMk (Skein.contMDiff_iff_val.2
      (hψsmooth.contMDiff.comp (contMDiff_fst.prodMk_space
        (contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_snd)))))
  have hgs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × U => g p.1 p.2) := by
    rintro ⟨s, p⟩
    rcases hcover p with hp | ⟨x, rfl⟩
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hWo.preimage continuous_snd).mem_nhds (show (s, p).2 ∈ W from hp)] with q hq
      exact hgW q.1 q.2 hq
    · have : Nonempty (F × openUnitInterval) := ⟨x⟩
      have hl : LeftInverse (invFun (Subtype.val ∘ c)) (Subtype.val ∘ c) :=
        leftInverse_invFun (Subtype.val_injective.comp h.injective)
      have hinv := (map_nhds_and_contMDiffAt_of_leftInverse
        (contMDiff_subtype_val.comp h.contMDiff) x (h.bijective_mfderiv_val_comp x)).2 _ hl
      have hu : ContMDiffAt (𝓡 3) (I.prod 𝓘(ℝ)) ∞
          (fun q : U => invFun (Subtype.val ∘ c) q) (c x) :=
        hinv.comp (c x) (contMDiff_subtype_val (c x))
      refine (((h.contMDiff.comp hη).contMDiffAt).comp (s, c x)
        (contMDiffAt_fst.prodMk (hu.comp (s, c x) contMDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [(h.isOpenEmbedding.isOpen_range.preimage continuous_snd).mem_nhds
        (show (s, c x).2 ∈ range c from mem_range_self x)] with q hq
      obtain ⟨y, hy⟩ := hq
      simp only [comp_apply]
      rw [show invFun (Subtype.val ∘ c) (q.2 : EuclideanSpace ℝ (Fin 3)) = y from
        (congrArg (invFun (Subtype.val ∘ c)) (congrArg Subtype.val hy.symm)).trans (hl y),
        ← hy, hgc]
  have hgd : ∀ s p, Injective (mfderiv (𝓡 3) (𝓡 3) (g s) p) := fun s p => by
    rcases hcover p with hp | ⟨x, rfl⟩
    · rw [(show g s =ᶠ[𝓝 p] id from eventually_of_mem (hWo.mem_nhds hp) (hgW s)).mfderiv_eq,
        mfderiv_id]
      exact injective_id
    · have hgsd : MDifferentiableAt (𝓡 3) (𝓡 3) (g s) (c x) :=
        ((hgs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)) _
      have hηs : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
          (Prod.map id (η s) : F × openUnitInterval → _) :=
        hη.comp (contMDiff_const.prodMk contMDiff_id)
      have e := mfderiv_comp x hgsd (h.contMDiff.mdifferentiableAt (by simp))
      rw [show g s ∘ c = c ∘ Prod.map id (η s) from funext (hgc s),
        mfderiv_comp x (h.contMDiff.mdifferentiableAt (by simp))
          (hηs.mdifferentiableAt (by simp))] at e
      refine (Injective.of_comp_iff' (f := mfderiv (𝓡 3) (𝓡 3) (g s) (c x))
        (h.isOrientationPreserving x).bijective).1 ?_
      intro v w hvw
      have hvw' := (congrArg (fun T => T v) e).trans
        (hvw.trans (congrArg (fun T => T w) e).symm)
      replace hvw := h.injective_mfderiv _ hvw'
      clear hvw'
      have hηd : ∀ t, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (η s) t := fun t =>
        (Skein.contMDiff_iff_val.2 (hψsmooth.contMDiff.comp
          (contMDiff_const.prodMk_space contMDiff_subtype_val))).mdifferentiableAt (n :=
              ∞) (by simp)
      rw [mfderiv_prodMap mdifferentiableAt_id (hηd _), mfderiv_id] at hvw
      refine Prod.ext (congrArg (Prod.fst : E × ℝ → E) hvw :) ?_
      have h2 := congrArg (Prod.snd : E × ℝ → ℝ) hvw
      have ev := mfderiv_comp x.2 (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
        (hηd x.2)
      rw [show (Subtype.val : openUnitInterval → ℝ) ∘ η s = ψ s ∘ Subtype.val from rfl,
        mfderiv_comp x.2 (hψd s _).differentiableAt.mdifferentiableAt
          (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)),
        mfderiv_opens_val, mfderiv_opens_val, mfderiv_eq_fderiv] at ev
      have hv := congrArg (fun T => T v.2) ev
      have hw := congrArg (fun T => T w.2) ev
      have h3 : fderiv ℝ (ψ s) x.2 v.2 = fderiv ℝ (ψ s) x.2 w.2 := hv.trans (h2.trans hw.symm)
      rw [(hψd s (x.2 : ℝ)).hasFDerivAt.fderiv] at h3
      simpa [(hψd0 s (x.2 : ℝ)).ne'] using h3
  have hg0 : g 0 = id := funext fun p => by
    by_cases hp : p ∈ range c
    · obtain ⟨x, rfl⟩ := hp
      rw [hgc]
      exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [η, ψ, σ])))
    · exact hgn 0 p hp
  refine ⟨g, hgs, hginj, hgd, hg0, fun p => ?_, Set.disjoint_left.2 ?_, hgn,
    fun s x t => ⟨η s t, hψle s t, hgc s (x, t)⟩⟩
  · refine preservesOrientation_family (f := fun q : ℝ × U => g q.1 q.2)
      (fun t => (hgs (t, p)).of_le (by simp)) (fun t => ⟨hgd t p, ?_⟩) _ oU ?_
    · exact (LinearMap.injective_iff_surjective
        (f := (differential (𝓡 3) (𝓡 3) (g t) p).toLinearMap)).1 (hgd t p)
    · rw [show (fun z => g (0, z).1 (0, z).2) = id from hg0, show g (0 : ℝ) p = p from
        congrFun hg0 p]
      exact isOrientationPreserving_id oU p
  · rintro _ ⟨p, rfl⟩ ⟨⟨y, u⟩, ⟨-, hu⟩, he⟩
    by_cases hp : p ∈ range c
    · obtain ⟨⟨x, t⟩, rfl⟩ := hp
      rw [hgc] at he
      have h2 : (u : ℝ) = ψ 1 t := congrArg Subtype.val (Prod.mk.inj (h.injective he)).2
      have h3 : φ t < a := hlt _ t.2.2.le
      have hu' : (a : ℝ) ≤ u := hu
      simp [ψ, σ] at h2
      linarith
    · rw [hgn 1 p hp] at he
      exact hp ⟨_, he⟩

end Canon.IsBoundaryCollar
