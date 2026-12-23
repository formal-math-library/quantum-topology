import Canon.Other.Proofs.Lemmas.Skein.Encircling.Stack
import Canon.Other.Proofs.Lemmas.Skein.Threading.Union
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading

/-!
# A coloured loop round straight strands

A polynomial threaded along a loop round straight strands in a box is a combination of stacks of
loops, so up to links that meet some level in two points fewer it multiplies the class of the
strands by its value at the factor of one loop.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- A band may be added to a link that misses its middle: narrow parallel longitudes of it beside
the link are parallel copies. -/
lemma FramedLink.exists_union_band [FiniteDimensional ℝ E] [I.Boundaryless] (L : FramedLink I M)
    {b : ℝ × ℝ → M} {δ : ℝ}
    (hb : IsSmoothBand I b δ) (hd : ∀ t, b (t, 0) ∉ L.image) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∃ (J : FramedLink I M) (i₀ : Fin J.numComponents),
      ∀ (k : ℕ) (x : Fin k → ℝ), Injective x → (∀ j, |x j| < ε) →
        ∃ N : FramedLink I M, N.support = L.support ∪ ⋃ j, range (bandLongitude I b (x j)) ∧
          J.IsParallelCopies (update (fun _ => 1) i₀ k) N := by
  obtain ⟨e, δ₁, hδ₁, he, hed, hL⟩ := L.exists_bands
  -- near its middle each band of the link misses the new band
  have hfar : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      e c (q.1, p.1) ≠ b (q.2, p.2) := by
    refine Filter.eventually_all.2 fun c => ?_
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q _ => ?_
    refine (isOpen_ne_fun ((he c).smooth.continuous.comp (by fun_prop))
      (hb.smooth.continuous.comp (by fun_prop))).mem_nhds fun h => hd q.2 ?_
    refine FramedLink.mem_image.2 ⟨c, q.1, ?_⟩
    rw [hL]
    exact h
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hfar
  set ε := min (η / 2) (min δ₁ δ)
  have hε : 0 < ε := lt_min (half_pos hη) (lt_min hδ₁ hb.width_pos)
  have hε1 : ε ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hne : ∀ c t t' s s', |s| ≤ ε → |s'| ≤ ε → e c (t, s) ≠ b (t', s') := fun c t t' s s' hs hs'
      => by
    have h := hball (y := (s, s')) (by
      rw [dist_zero_right]
      exact (norm_prod_le_iff.2 ⟨hs.trans (min_le_left _ _), hs'.trans (min_le_left _ _)⟩).trans_lt
        (half_lt_self hη)) c (Int.fract t, Int.fract t')
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Int.fract_nonneg t', (Int.fract_lt_one t').le⟩
    have h1 : e c (Int.fract t, s) = e c (t, s) := by
      have := ((he c).periodic s).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one, Int.self_sub_floor] at this
    have h2 : b (Int.fract t', s') = b (t', s') := by
      have := (hb.periodic s').sub_int_mul_eq ⌊t'⌋ (x := t')
      rwa [mul_one, Int.self_sub_floor] at this
    simpa only [h1, h2] using h
  let eu : Fin (L.numComponents + 1) → ℝ × ℝ → M := Fin.snoc e b
  have heu : ∀ c, IsSmoothBand I (eu c) ε := fun c => by
    induction c using Fin.lastCases with
    | last =>
      simp only [eu, Fin.snoc_last]
      exact hb.mono hε hε2
    | cast c =>
      simp only [eu, Fin.snoc_castSucc]
      exact (he c).mono hε hε1
  have hed' : ∀ c c' t t' s s', |s| ≤ ε → |s'| ≤ ε → eu c (t, s) = eu c' (t', s') → c = c' := by
    intro c c' t t' s s' hs hs' h
    induction c using Fin.lastCases with
    | last => induction c' using Fin.lastCases with
      | last => rfl
      | cast c' =>
        simp only [eu, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h.symm (hne c' t' t s' s hs' hs)
    | cast c => induction c' using Fin.lastCases with
      | last =>
        simp only [eu, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h (hne c t t' s s' hs hs')
      | cast c' =>
        simp only [eu, Fin.snoc_castSucc] at h
        rw [hed c c' t t' s s' (hs.trans hε1) (hs'.trans hε1) h]
  let J : FramedLink I M := ⟨L.numComponents + 1, fun c t => bandLongitude I (eu c) 0 t,
    isFramedLinkBand_bandLongitude heu hed' (κ := id) (x := fun _ => (0 : ℝ)) (fun _ _ h _ => h)
      fun _ => by simpa using hε⟩
  refine ⟨ε, hε, hε2, J, Fin.last L.numComponents, fun k x hx hxε => ?_⟩
  set m : Fin (L.numComponents + 1) → ℕ := update (fun _ => 1) (Fin.last L.numComponents) k
    with hm
  have hml : m (Fin.last L.numComponents) = k := update_self ..
  have hmc : ∀ c : Fin L.numComponents, m c.castSucc = 1 := fun c => by
    rw [hm, update_of_ne c.castSucc_ne_last]
  let ht : ∀ c, Fin (m c) → ℝ := Fin.lastCases (fun i => x (Fin.cast hml i)) fun _ _ => 0
  have htl : ∀ i, ht (Fin.last L.numComponents) i = x (Fin.cast hml i) := fun i => by simp [ht]
  have htc : ∀ (c : Fin L.numComponents) i, ht c.castSucc i = 0 := fun c i => by simp [ht]
  have hinj : ∀ c, Injective (ht c) := fun c => by
    induction c using Fin.lastCases with
    | last => exact fun i i' h => Fin.cast_injective hml (hx (by simpa only [htl] using h))
    | cast c => exact fun i i' _ => Fin.ext (by
        have := hmc c
        have := i.2
        have := i'.2
        omega)
  have hlt : ∀ c i, |ht c i| < ε := fun c => by
    induction c using Fin.lastCases with
    | last => exact fun i => by simpa only [htl] using hxε _
    | cast c => exact fun i => by simpa only [htc, abs_zero] using hε
  let σ := (finSigmaFinEquiv (n := m)).symm
  have hσ : ∀ j j', (σ j).1 = (σ j').1 → ht (σ j).1 (σ j).2 = ht (σ j').1 (σ j').2 → j = j' := by
    intro j j' hc h
    refine σ.injective ?_
    revert hc h
    generalize σ j = p
    generalize σ j' = p'
    intro hc h
    obtain ⟨c, i⟩ := p
    obtain ⟨c', i'⟩ := p'
    obtain rfl : c = c' := hc
    exact Sigma.ext rfl (heq_of_eq (hinj c h))
  refine ⟨⟨∑ c, m c, fun j t => bandLongitude I (eu (σ j).1) (ht (σ j).1 (σ j).2) t,
    isFramedLinkBand_bandLongitude heu hed' hσ fun j => hlt _ _⟩, ?_,
    eu, ε, heu, hed', fun _ _ => rfl, σ, fun j => ht (σ j).1 (σ j).2, hσ, fun j => hlt _ _,
    fun _ _ => rfl⟩
  show (⋃ j, range fun t => bandLongitude I (eu (σ j).1) (ht (σ j).1 (σ j).2) t) = _
  rw [σ.surjective.iUnion_comp fun p => range fun t => bandLongitude I (eu p.1) (ht p.1 p.2) t]
  have hLband : ∀ (c : Fin L.numComponents) i,
      (range fun t => bandLongitude I (eu c.castSucc) (ht c.castSucc i) t) = range (L.band c) :=
    fun c i => by rw [htc]; simp only [eu, Fin.snoc_castSucc, ← hL]
  have hbband : ∀ i, (range fun t => bandLongitude I (eu (Fin.last L.numComponents))
      (ht (Fin.last L.numComponents) i) t) = range (bandLongitude I b (x (Fin.cast hml i))) :=
    fun i => by simp only [htl, eu, Fin.snoc_last]
  refine Subset.antisymm (iUnion_subset fun p => ?_) (union_subset (iUnion_subset fun c => ?_)
    (iUnion_subset fun j => ?_))
  · obtain ⟨c, i⟩ := p
    induction c using Fin.lastCases with
    | last =>
      rw [hbband]
      exact subset_union_of_subset_right
          (subset_iUnion (fun j => range (bandLongitude I b (x j))) _) _
    | cast c =>
      rw [hLband]
      exact subset_union_of_subset_left (subset_iUnion (fun c => range (L.band c)) c) _
  · refine subset_iUnion_of_subset ⟨c.castSucc, Fin.cast (hmc c).symm 0⟩ ?_
    rw [hLband]
  · refine subset_iUnion_of_subset ⟨Fin.last _, Fin.cast hml.symm j⟩ ?_
    rw [hbband]
    simp

namespace Skein.Encircling

open LineKink (Space framed axis)

/-- The band of circles of radius `3/4` about the middle level of the box. -/
def levelBand (φ : Space → M) (p : ℝ × ℝ) : M :=
  φ (graphPt (polarPt (3 / 4) (2 * Real.pi * p.1)) p.2)

variable [FiniteDimensional ℝ E] {φ : Space → M} {o : ManifoldOrientation I M}
  {R : Type*} [CommRing R] {C : Set (TangentBundle I M)} {L₀ : FramedLink I M} {X : Finset ℝ}

omit [T2Space M] in
/-- The level band is an embedded band, whose longitudes are the circles framed along the
axis. -/
lemma isSmoothBand_levelBand (hφ : IsPositiveEmbedding o φ) :
    IsSmoothBand I (levelBand φ) (1 / 2) ∧
      ∀ s, range (bandLongitude I (levelBand φ) s) = framed I φ '' axisMeridian s := by
  set g : ℝ × ℝ → Space := fun p => graphPt (polarPt (3 / 4) (2 * Real.pi * p.1)) p.2
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * p.1 := contDiff_const.mul contDiff_fst
  have hg : ContDiff ℝ ∞ g := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiff_const.mul hθ.cos, contDiff_snd, (contDiff_const.mul hθ.sin).neg]
  have hd : ∀ p v : ℝ × ℝ, fderiv ℝ g p v =
      !₂[-(3 / 4 * (2 * Real.pi) * Real.sin (2 * Real.pi * p.1) * v.1), v.2,
        -(3 / 4 * (2 * Real.pi) * Real.cos (2 * Real.pi * p.1) * v.1)] := fun p v => by
    have hl : HasDerivAt (fun u : ℝ => p + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h := (hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    refine h.unique (LineKink.hasDerivAt_of_coords fun j => ?_)
    have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * (p + u • v).1) (2 * Real.pi * v.1) 0 :=
      ((hasFDerivAt_fst (p := p)).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).const_mul _
    have h2 : HasDerivAt (fun u : ℝ => (p + u • v).2) v.2 0 :=
      (hasFDerivAt_snd (p := p)).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    fin_cases j
    · exact (h1.cos.const_mul (3 / 4)).congr_deriv (by simp; ring)
    · exact h2
    · exact (h1.sin.const_mul (3 / 4)).neg.congr_deriv (by simp; ring)
  have hmd : ∀ p, mfderiv 𝓘(ℝ, ℝ × ℝ) I (levelBand φ) p =
      (mfderiv (𝓡 3) I φ (g p)).comp (fderiv ℝ g p) := fun p => by
    refine (mfderiv_comp p (hφ.2.1.mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (n := ∞) (by simp))).trans ?_
    exact congrArg _ mfderiv_eq_fderiv
  refine ⟨⟨by norm_num, hφ.2.1.comp hg.contMDiff,
    fun s t => by simp [levelBand, mul_add, polarPt_add_two_pi],
    fun t t' s s' _ _ h => ?_, fun t s _ => ?_⟩, fun s => ?_⟩
  · have e := hφ.1.injective h
    obtain ⟨-, hc, hs⟩ := polarPt_inj (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (0 : ℝ) < 3 / 4)
      (Prod.ext (congrArg (fun p : Space => p 0) e) (congrArg (fun p : Space => p 2) e))
    refine ⟨congrArg (fun p : Space => p 1) e, ?_⟩
    have h1 : Real.cos (2 * Real.pi * t' - 2 * Real.pi * t) = 1 := by
      rw [Real.cos_sub, ← hc, ← hs]; linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h1
    exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -hk)⟩
  · rw [hmd]
    refine (hφ.bijective_mfderiv _).injective.comp
      ((injective_iff_map_eq_zero _).2 fun (v : ℝ × ℝ) hv => ?_)
    have hv' : fderiv ℝ g (t, s) v = 0 := hv
    rw [hd] at hv'
    have e0 := congrArg (fun p : Space => p 0) hv'
    have e1 := congrArg (fun p : Space => p 1) hv'
    have e2 := congrArg (fun p : Space => p 2) hv'
    simp at e0 e1 e2
    refine Prod.ext ?_ e1
    by_contra hne
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp [e0.resolve_right hne, e2.resolve_right hne] at this
  · have hb : ∀ t, bandLongitude I (levelBand φ) s t =
        framed I φ (graphPt (polarPt (3 / 4) (2 * Real.pi * t)) s, graphPt 0 1) := fun t => by
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      show mfderiv 𝓘(ℝ, ℝ × ℝ) I (levelBand φ) (t, s) ((0, 1) : ℝ × ℝ) = _
      rw [hmd]
      have e : fderiv ℝ g (t, s) ((0, 1) : ℝ × ℝ) = graphPt 0 1 := by
        rw [hd]; ext i; fin_cases i <;> simp
      exact congrArg (mfderiv (𝓡 3) I φ (g (t, s))) e
    rw [funext hb, axisMeridian, ← range_comp]
    exact Surjective.range_comp (fun t => ⟨t / (2 * Real.pi),
      mul_div_cancel₀ t Real.two_pi_pos.ne'⟩)
      (fun θ => framed I φ (graphPt (polarPt (3 / 4) θ) s, graphPt 0 1))

/-- A polynomial threaded along a loop round straight strands is the combination by its
coefficients of links that hold the strands with as many loops framed along the axis. -/
theorem exists_threadEach_eq_sum [I.Boundaryless] [Nontrivial R] (hφ : IsPositiveEmbedding o φ)
    (A : Rˣ) {Y : Finset ℝ} (hY : ∀ y ∈ Y, |y| < 3 / 4) (h₀ : HoldsInBox φ C (lineSet Y) L₀)
    (P : Polynomial R) :
    ∃ (J : FramedLink I M) (i : Fin J.numComponents) (Q : Fin J.numComponents → Polynomial R)
      (T : ℕ → Finset ℝ) (N : ℕ → FramedLink I M), Q i = P ∧
      (∀ k, (T k).card = k ∧ (∀ τ ∈ T k, |τ| < 3 / 4) ∧
        HoldsInBox φ C (lineSet Y ∪ ⋃ τ ∈ T k, axisMeridian τ) (N k)) ∧
      SkeinModule.threadEach o A J Q =
        ∑ k ∈ P.support, P.coeff k • SkeinModule.mk o R A (N k) := by
  obtain ⟨hb, hlong⟩ := isSmoothBand_levelBand hφ
  have hmiss : ∀ t, levelBand φ (t, 0) ∉ L₀.image := fun t ⟨z, hz, e⟩ => by
    obtain ⟨v, ⟨hx, hz0, -⟩, -⟩ := h₀.mem_of_proj hφ.1.injective hz
      (graphPt_polarPt_mem (by norm_num : |(0 : ℝ)| < 1) _) e
    simp only [graphPt_zero, graphPt_two, polarPt] at hx hz0
    have := abs_lt.1 (hY _ hx)
    rcases Real.sin_eq_zero_iff_cos_eq.1 (by linarith : Real.sin (2 * Real.pi * t) = 0)
      with hc | hc <;> rw [hc] at this <;> linarith [this.1, this.2]
  obtain ⟨ε, hε, hε', J, i₀, hcopies⟩ := L₀.exists_union_band hb hmiss
  -- the heights of the copies
  set x : ℕ → ℝ := fun j => ε / (j + 2)
  have hxinj : Injective x := fun a b h => by
    simp only [x] at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    exact Nat.cast_injective (R := ℝ) (by nlinarith)
  have hxε : ∀ j, |x j| < ε := fun j => by
    rw [abs_of_pos (by positivity)]
    exact div_lt_self hε (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  choose N hN hNc using fun k => hcopies k (fun j => x j)
    (fun a b h => Fin.ext (hxinj h)) fun j => hxε _
  have hhold : ∀ k,
      HoldsInBox φ C (lineSet Y ∪ ⋃ τ ∈ (Finset.range k).image x, axisMeridian τ) (N k) := by
    refine fun k => ⟨h₀.1, ?_⟩
    rw [hN, h₀.2, union_assoc]
    refine congrArg (C ∪ ·) ?_
    simp only [hlong, ← image_iUnion, ← image_union]
    refine congrArg (framed I φ '' ·) (ext fun q => ?_)
    constructor
    · rintro (hq | hq)
      · exact ⟨.inl hq.1, hq.2⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
        refine ⟨.inr (mem_iUnion₂.2 ⟨x j, Finset.mem_image_of_mem x
          (Finset.mem_range.2 j.2), t, rfl⟩), graphPt_polarPt_mem ?_ _⟩
        linarith [hxε j]
    · rintro ⟨hq | hq, hb⟩
      · exact .inl ⟨hq, hb⟩
      · obtain ⟨τ, hτ, hq⟩ := mem_iUnion₂.1 hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hτ
        exact .inr (mem_iUnion.2 ⟨⟨j, Finset.mem_range.1 hj⟩, hq⟩)
  classical
  set Q : Fin J.numComponents → Polynomial R := update (fun _ => Polynomial.X) i₀ P with hQ
  refine ⟨J, i₀, Q, _, N, update_self .., fun k => ⟨?_, fun τ hτ => ?_, hhold k⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hxinj, Finset.card_range]
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hτ
    linarith [hxε j]
  have hi : ∀ i ∈ Fintype.piFinset fun c => (Q c).support, i = update (fun _ => 1) i₀ (i i₀) :=
    fun i hi => funext fun c => by
      rcases eq_or_ne c i₀ with rfl | hc
      · rw [update_self]
      · have := Fintype.mem_piFinset.1 hi c
        rw [hQ, update_of_ne hc, Polynomial.support_X, Finset.mem_singleton] at this
        rw [update_of_ne hc, this]
  rw [SkeinModule.threadEach_eq_sum (K := J) Q (L := fun i => N (i i₀))
    fun i h => by
      have h' := hNc (i i₀)
      rwa [← hi i h] at h']
  refine Finset.sum_nbij' (fun i => i i₀) (fun k => update (fun _ => 1) i₀ k) (fun i h => ?_)
    (fun k hk => Fintype.mem_piFinset.2 fun c => ?_) (fun i h => (hi i h).symm)
    (fun k _ => update_self ..) fun i h => ?_
  · simpa [hQ] using Fintype.mem_piFinset.1 h i₀
  · rcases eq_or_ne c i₀ with rfl | hc
    · rw [hQ, update_self, update_self]; exact hk
    · rw [hQ, update_of_ne hc, update_of_ne hc, Polynomial.support_X]
      exact Finset.mem_singleton_self 1
  · refine congrArg (· • _) (Finset.prod_eq_single i₀ (fun c _ hc => ?_) (by simp) |>.trans ?_)
    · rw [hi i h, hQ, update_of_ne hc, update_of_ne hc, Polynomial.coeff_X_one]
    · rw [hQ, update_self]

/-- **A coloured loop.** Some link with a polynomial on one component and the variable on the
others threads to the value of the polynomial at the factor of one loop times straight strands, up
to links that meet some level in two points fewer. -/
theorem exists_threadEach_stack [I.Boundaryless] [Nontrivial R] (hφ : IsPositiveEmbedding o φ)
    (A : Rˣ)
    (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0) (h₀ : HoldsInBox φ C (lineSet (insert 0 X)) L₀)
    {n : ℕ} (hn : n = X.card + 1) (P : Polynomial R) :
    ∃ (J : FramedLink I M) (i : Fin J.numComponents) (Q : Fin J.numComponents → Polynomial R),
      Q i = P ∧ SkeinModule.threadEach o A J Q -
        P.eval (-(A : R) ^ (2 * n + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2)) •
          SkeinModule.mk o R A L₀ ∈ fewerSpan o R A φ C n := by
  have hY : ∀ y ∈ insert 0 X, |y| < 3 / 4 := fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [by norm_num, abs_lt.2 ⟨by linarith [(hX y hy).1], by linarith [(hX y hy).2]⟩]
  obtain ⟨J, i, Q, T, N, hQ, hN, hsum⟩ := exists_threadEach_eq_sum hφ A hY h₀ P
  refine ⟨J, i, Q, hQ, ?_⟩
  rw [hsum, Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨hc, hT, hk⟩ := hN k
  have h := mk_stack_sub_smul_mem (R := R) hφ A hX hT hk h₀ hn
  rw [hc] at h
  rw [mul_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ h

end Skein.Encircling

end Canon
