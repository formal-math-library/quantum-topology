/-
A born unknot is isotopic to a small one about any point of its domain.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.TubeSystem
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Planar

/-!
# Small born unknots

After a birth of a pair of indices two and three a tube isotopy narrows all tubes and then shrinks
the new one about any point of its domain.  The framed cores of the old tubes are kept.

## Main results

* `HandleCalculus.exists_isTubeIsotopy_small_unknot`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Cerf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A tube composed with a map of the cylinder which fixes the zero normal vectors and is the
identity to first order there has the same framed core. -/
theorem mfderiv_comp_narrowed {T : ℝ × ℂ → M} (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T)
    {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (h0 : g 0 = 0)
    (h1 : HasFDerivAt g (ContinuousLinearMap.id ℝ ℂ) 0) (s : ℝ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (fun q : ℝ × ℂ => T (q.1, g q.2)) (s, 0) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (s, 0) := by
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, g q.2) :=
    contDiff_fst.prodMk (hg.comp contDiff_snd)
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, g q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (s, 0) := by
    have := (hasFDerivAt_id (𝕜 := ℝ) s).prodMap (p := ((s, 0) : ℝ × ℂ)) h1
    exact this.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  rw [show (fun q : ℝ × ℂ => T (q.1, g q.2)) = T ∘ fun q : ℝ × ℂ => (q.1, g q.2) from rfl,
    mfderiv_comp (s, (0 : ℂ)) (hT.mdifferentiableAt (by simp))
      ((contMDiff_prod_of_contDiff hG).mdifferentiableAt (by simp)),
    mfderiv_prod_eq_fderiv, h2.fderiv]
  show (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (s, g 0)).comp _ = _
  rw [h0]
  exact ContinuousLinearMap.comp_id _

omit [IsManifold (𝓡 4) ∞ M] in
/-- Narrowed planar tubes, scaled and moved, give an immersed tube in the image of a domain. -/
theorem injective_mfderiv_planar {Φ : ℂ × ℝ → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ unknotDomain)
    (hΦd : ∀ p ∈ unknotDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p))
    {c : ℝ} (hc : c ≠ 0) (b : ℂ × ℝ)
    (hmem : ∀ x : ℝ × ℂ, c • planarTube x.1 (squash x.2) + b ∈ unknotDomain)
    (hsq : ∀ w, Injective (fderiv ℝ squash w)) (p : ℝ × ℂ) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4)
      (fun x : ℝ × ℂ => Φ (c • planarTube x.1 (squash x.2) + b)) p) := by
  set P : ℝ × ℂ → ℂ × ℝ := fun x => c • planarTube x.1 (squash x.2) + b
  have hP : ContDiff ℝ ∞ P :=
    ((contDiff_planarTube.comp (contDiff_fst.prodMk (contDiff_squash.comp contDiff_snd))).const_smul
      c).add contDiff_const
  have hopen : IsOpen unknotDomain :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  rw [show (fun x : ℝ × ℂ => Φ (c • planarTube x.1 (squash x.2) + b)) = Φ ∘ P from rfl,
    mfderiv_comp p (((hΦ _ (hmem p)).contMDiffAt (hopen.mem_nhds (hmem p))).mdifferentiableAt
      (by simp)) ((contMDiff_cylinder hP).mdifferentiableAt (by simp))]
  refine (hΦd _ (hmem p)).comp ?_
  have e1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℝ) P p = fderiv ℝ P p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  have h2 : HasFDerivAt (fun x : ℝ × ℂ => planarTube x.1 (squash x.2))
      ((fderiv ℝ (fun x : ℝ × ℂ => planarTube x.1 x.2) (p.1, squash p.2)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ squash p.2))) p :=
    HasFDerivAt.comp (g := fun x : ℝ × ℂ => planarTube x.1 x.2)
      (f := fun x : ℝ × ℂ => (x.1, squash x.2)) p
      (contDiff_planarTube.differentiable (by simp) (p.1, squash p.2)).hasFDerivAt
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMap (p := p)
        (contDiff_squash.differentiable (by simp) p.2).hasFDerivAt)
  have h3 : HasFDerivAt P _ p := (h2.const_smul c).add_const b
  rw [e1, h3.fderiv]
  exact (smul_right_injective (ℂ × ℝ) hc).comp
    ((injective_fderiv_planarTube (norm_squash_lt_one _).le).comp
      ((injective_id (α := ℝ)).prodMap (hsq p.2)))

omit [IsManifold (𝓡 4) ∞ M] in
/-- A tube system with one tube replaced by a tube that misses the others. -/
theorem isTubeSystem_update {m : ℕ} {S : Set M} {T : Fin m → ℝ × ℂ → M} (hT : IsTubeSystem S T)
    (n : Fin m) {P : ℝ × ℂ → M} (hP : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ P)
    (hper : ∀ t w, P (t + 2 * Real.pi, w) = P (t, w))
    (hd : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) P p))
    (hinj : ∀ s t w w', P (s, w) = P (t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdis : ∀ i, i ≠ n → ∀ p p', T i p ≠ P p') (hmem : ∀ p, P p ∈ S) :
    IsTubeSystem S (update T n P) where
  contMDiff i := by rcases eq_or_ne i n with rfl | hi <;> simp [hT.contMDiff, *]
  periodic i t w := by rcases eq_or_ne i n with rfl | hi <;> simp [hT.periodic, *]
  mfderiv_injective i p := by
    rcases eq_or_ne i n with rfl | hi
    · rw [update_self]; exact hd p
    · rw [update_of_ne hi]; exact hT.mfderiv_injective i p
  injective i j s t w w' he := by
    rcases eq_or_ne i n with rfl | hi
    · rcases eq_or_ne j i with rfl | hj
      · rw [update_self] at he
        exact ⟨rfl, hinj s t w w' he⟩
      · rw [update_self, update_of_ne hj] at he
        exact absurd he.symm (hdis j hj _ _)
    · rcases eq_or_ne j n with rfl | hj
      · rw [update_self, update_of_ne hi] at he
        exact absurd he (hdis i hi _ _)
      · rw [update_of_ne hi, update_of_ne hj] at he
        exact hT.injective i j s t w w' he
  mem i p := by rcases eq_or_ne i n with rfl | hi <;> simp [hT.mem, *]

omit [IsManifold (𝓡 4) ∞ M] in
/-- **Small born unknots.** After the birth of a pair of indices two and three a tube isotopy
narrows every tube and carries the new one into the planar tube scaled by `ε` about the point `q`
of the domain; the framed cores of the other tubes are those from before the birth. -/
theorem exists_isTubeIsotopy_small_unknot {N N' : Cerf.Node M} (hN' : N'.IsRegular)
    (h : N.IsBirthTwoThree N') :
    ∃ (e : Fin N.count ⊕ Unit ≃ Fin N'.count) (Φ : ℂ × ℝ → M),
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ unknotDomain ∧ InjOn Φ unknotDomain ∧
      (∀ p ∈ unknotDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p)) ∧
      MapsTo Φ unknotDomain N.level ∧
      (∀ k, Disjoint (Φ '' unknotDomain) (N.closedTube k)) ∧
      ∀ (q : ℂ × ℝ) (ε : ℝ), 0 < ε →
        (∀ p ∈ unknotDomain, q + ε • p ∈ unknotDomain) →
        ∃ T : Fin N'.count → ℝ × ℂ → M, IsTubeSystem N'.level T ∧
          N'.IsTubeIsotopy (N'.withTube T) ∧
          (∀ k s, T (e (.inl k)) (s, 0) = N.tube k (s, 0) ∧
            mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T (e (.inl k))) (s, 0) =
              mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (N.tube k) (s, 0)) ∧
          ∀ s w, T (e (.inr ())) (s, w) = Φ (q + ε • planarTube s (squash w)) := by
  obtain ⟨hlow, hlev, e, Φ, hΦ, hΦi, hΦd, hΦl, hdis, hold, hnew⟩ := h
  refine ⟨e, Φ, hΦ, hΦi, hΦd, hΦl, hdis, fun q ε hε hq => ?_⟩
  obtain ⟨g, hg, hginj, hgd, hg0, hg1, hgz, hgD⟩ := exists_narrowing
  have hga : ∀ a, ContDiff ℝ ∞ (g a) := fun a => hg.comp (contDiff_const.prodMk contDiff_id)
  have hT₀ := hN'.isTubeSystem
  -- the two stages of the new tube
  set σ := Real.smoothTransition
  set n := e (.inr ())
  let A : ℝ → ℂ × ℝ → ℂ × ℝ := fun u p => (1 - σ (3 * u - 2)) • p + σ (3 * u - 2) • (q + ε • p)
  have hA : ∀ u, ∀ p ∈ unknotDomain, A u p ∈ unknotDomain := fun u p hp => by
    have hconv : Convex ℝ unknotDomain := by
      have : unknotDomain = ball (0 : ℂ) 4 ×ˢ ball (0 : ℝ) 1 := by
        ext p
        simp [unknotDomain, Real.norm_eq_abs]
      rw [this]
      exact (convex_ball _ _).prod (convex_ball _ _)
    exact hconv hp (hq p hp) (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)
  have hA' : ∀ u, ∃ c : ℝ, 0 < c ∧ ∀ p, A u p = c • p + σ (3 * u - 2) • q := fun u => by
    refine ⟨1 - σ (3 * u - 2) + σ (3 * u - 2) * ε, ?_, fun p => ?_⟩
    · rcases eq_or_lt_of_le (Real.smoothTransition.le_one (3 * u - 2)) with h1 | h1
      · have : σ (3 * u - 2) = 1 := h1
        rw [this]; linarith
      · have : 0 ≤ σ (3 * u - 2) * ε := mul_nonneg (Real.smoothTransition.nonneg _) hε.le
        have : σ (3 * u - 2) < 1 := h1
        linarith
    · simp only [A]
      module
  let P : ℝ → ℝ × ℂ → ℂ × ℝ := fun u p => A u (planarTube p.1 (squash p.2))
  have hPmem : ∀ u p, P u p ∈ unknotDomain := fun u p =>
    hA u _ (planarTube_mem_unknotDomain (norm_squash_lt_one _).le _)
  have hPs : ContDiff ℝ ∞ (uncurry P) := by
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => planarTube x.2.1 (squash x.2.2) :=
      contDiff_planarTube.comp ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_squash.comp (contDiff_snd.comp contDiff_snd)))
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => σ (3 * x.1 - 2) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    exact ((contDiff_const.sub h2).smul h1).add (h2.smul (contDiff_const.add (h1.const_smul ε)))
  let H : ℝ → Fin N'.count → ℝ × ℂ → M := fun u i p =>
    if i = n ∧ 1 / 2 ≤ u then Φ (P u p) else N'.tube i (p.1, g (3 * u) p.2)
  -- the stages agree in between
  have hmid : ∀ u, 1 / 3 ≤ u → u ≤ 2 / 3 → ∀ p,
      Φ (P u p) = N'.tube n (p.1, g (3 * u) p.2) := fun u h1 h2 p => by
    have hσ : σ (3 * u - 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hg1 _ (by linarith), hnew p.1 _ (norm_squash_lt_one _).le]
    simp [P, A, hσ]
  have hH1 : ∀ u i, u ≤ 2 / 3 → ∀ p, H u i p = N'.tube i (p.1, g (3 * u) p.2) := fun u i hu p => by
    simp only [H]
    split_ifs with hc
    · obtain ⟨rfl, hc⟩ := hc
      exact hmid u (by linarith) hu p
    · rfl
  have hH2 : ∀ u, 1 / 3 ≤ u → ∀ p, H u n p = Φ (P u p) := fun u hu p => by
    simp only [H]
    split_ifs with hc
    · rfl
    · exact (hmid u hu (by
        simp only [true_and, not_le] at hc
        linarith) p).symm
  have hH3 : ∀ u i, i ≠ n → ∀ p, H u i p = N'.tube i (p.1, g (3 * u) p.2) := fun u i hi p => by
    simp [H, hi]
  -- the first stage
  have hsys₁ : ∀ u, IsTubeSystem N'.level fun i p => N'.tube i (p.1, g (3 * u) p.2) := fun u =>
    hT₀.comp_normal (hga _) (hginj _) (hgd _)
  have hlev' : N'.level = N.level := hlev
  -- the second stage of the new tube
  have hsys₂ : ∀ u, 1 / 2 ≤ u → IsTubeSystem N'.level (H u) := fun u hu => by
    obtain ⟨c, hc, hAc⟩ := hA' u
    have hP : ContDiff ℝ ∞ (uncurry P ∘ fun x : ℝ × ℂ => (u, x)) :=
      hPs.comp (contDiff_const.prodMk contDiff_id)
    have hPinj : ∀ s t w w', P u (s, w) = P u (t, w') →
        w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t w w' he => by
      simp only [P, hAc, add_left_inj] at he
      obtain ⟨h1, h2⟩ := planarTube_eq_imp (norm_squash_lt_one w).le (norm_squash_lt_one w').le
        (smul_right_injective (ℂ × ℝ) hc.ne' he)
      exact ⟨by rw [← unsquash_squash w, h1, unsquash_squash], h2⟩
    have hnot : ∀ i, i ≠ n → ∀ s w t w', N'.tube i (s, g (3 * u) w) ≠ Φ (P u (t, w')) := by
      intro i hi s w t w' he
      obtain ⟨k | k, rfl⟩ := e.surjective i
      · refine disjoint_left.1 (hdis k) (mem_image_of_mem Φ (hPmem u (t, w'))) ?_
        rw [← he, hold k]
        refine mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
        rw [hg1 _ (by linarith)]
        exact (norm_squash_lt_one w).le
      · exact hi rfl
    have hPM : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℝ) ∞ (P u) := contMDiff_cylinder hP
    have e0 : H u = update (fun i p => N'.tube i (p.1, g (3 * u) p.2)) n fun x : ℝ × ℂ =>
        Φ (c • planarTube x.1 (squash x.2) + σ (3 * u - 2) • q) := funext fun i => funext fun p => by
      rcases eq_or_ne i n with rfl | hi
      · rw [hH2 u (by linarith), update_self]
        exact congrArg Φ (hAc _)
      · rw [hH3 u i hi, update_of_ne hi]
    have e2 : (fun x : ℝ × ℂ => Φ (c • planarTube x.1 (squash x.2) + σ (3 * u - 2) • q)) =
        fun p => Φ (P u p) := funext fun x => congrArg Φ (hAc _).symm
    rw [e0]
    refine isTubeSystem_update (hsys₁ u) n ?_ (fun t w => ?_)
      (injective_mfderiv_planar hΦ hΦd hc.ne' _ (fun x => hAc _ ▸ hPmem u x)
        fun w => hg1 1 le_rfl ▸ hgd 1 w) (fun s t w w' he => ?_) (fun i hi p p' => ?_) fun p => ?_
    · rw [e2]
      exact hΦ.comp_contMDiff hPM (hPmem u)
    · simp only [planarTube, Circle.exp_add_two_pi]
    · rw [show ∀ x, Φ (c • planarTube x.1 (squash x.2) + σ (3 * u - 2) • q) = Φ (P u x) from
          congrFun e2, congrFun e2] at he
      exact hPinj s t w w' (hΦi (hPmem u _) (hPmem u _) he)
    · rw [congrFun e2]
      exact hnot i hi p.1 p.2 p'.1 p'.2
    · rw [congrFun e2]
      exact hlev'.symm ▸ hΦl (hPmem u p)
  have hsys : ∀ u, IsTubeSystem N'.level (H u) := fun u => by
    rcases le_total (1 / 2) u with hu | hu
    · exact hsys₂ u hu
    · rw [show H u = fun i p => N'.tube i (p.1, g (3 * u) p.2) from
        funext fun i => funext fun p => hH1 u i (by linarith) p]
      exact hsys₁ u
  refine ⟨H 1, hsys 1, ⟨rfl, rfl, Equiv.refl _, H, fun i => ?_, hsys, ?_, fun i => rfl⟩,
    fun k s => ?_, fun s w => ?_⟩
  · have hfirst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
        fun x : ℝ × ℝ × ℂ => N'.tube i (x.2.1, g (3 * x.1) x.2.2) :=
      (hT₀.contMDiff i).comp ((contMDiff_fst.comp contMDiff_snd).prodMk
        (hg.contMDiff.comp (((contDiff_const.mul contDiff_id).contMDiff.comp
          contMDiff_fst).prodMk_space (contMDiff_snd.comp contMDiff_snd))))
    rcases eq_or_ne i n with rfl | hi
    · intro x
      rcases lt_or_ge x.1 (2 / 3) with hx | hx
      · exact hfirst.contMDiffAt.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
            (show x.1 < 2 / 3 from hx)] with y hy
          exact hH1 y.1 n (le_of_lt hy) y.2)
      · have hPc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ × ℝ) ∞
            fun y : ℝ × ℝ × ℂ => P y.1 y.2 :=
          hPs.contMDiff.comp (contMDiff_fst.prodMk_space
            ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd)))
        exact (hΦ.comp_contMDiff hPc fun y : ℝ × ℝ × ℂ => hPmem y.1 y.2).contMDiffAt.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
            (show (1 / 3 : ℝ) < x.1 by linarith)] with y hy
          exact hH2 y.1 (le_of_lt hy) y.2)
    · exact hfirst.congr fun x => hH3 x.1 i hi x.2
  · funext i p
    rw [hH1 0 i (by norm_num) p, mul_zero, hg0 0 le_rfl]
    rfl
  · have hi : e (.inl k) ≠ n := e.injective.ne (by simp)
    have he : H 1 (e (.inl k)) = fun p : ℝ × ℂ => N.tube k (p.1, g (3 * 1) p.2) := funext fun p => by
      rw [hH3 1 _ hi p, hold k]
    refine ⟨by rw [he]; simp [hgz], ?_⟩
    rw [he]
    exact mfderiv_comp_narrowed (hold k ▸ hT₀.contMDiff (e (.inl k))) (hga _) (hgz _) (hgD _) s
  · rw [hH2 1 (by norm_num)]
    simp only [P, A]
    rw [show σ (3 * 1 - 2) = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
    simp

end HandleCalculus

end
