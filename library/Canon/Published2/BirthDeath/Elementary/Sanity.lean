import Canon.Lemmas.Links2.Morse.ElementaryDeath
import Canon.Lemmas.Links2.Morse.UnfoldingFamily
import Canon.Published2.BirthDeath.Elementary
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Tests for elementary paths of death

Multiplied by a cut-off function, the parameter of the standard family gives an elementary path of
death.  In every such path the first function has two critical points more than the last one, they
are non-degenerate, and their indices are `k` and `k + 1`.  At the time `0` the path has a
birth–death point.  A constant path is not elementary.
-/

namespace Published2.BirthDeath.ElementarySanity

open Filter Metric Set Topology
open scoped Manifold ContDiff

/-- The standard family with a cut-off is an elementary path of death. -/
theorem exists_isElementaryDeath {n k : ℕ} (hk : k ≤ n) :
    ∃ (a b : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      IsElementaryDeath (𝓡 (n + 1)) n k a b F ∧ F 0 = unfolding n k 0 := by
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set F : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun s x => unfolding n k (s * β x) x with hF
  have h0 : F 0 = unfolding n k 0 := by simp [hF]
  have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => F q.1 q.2 :=
    contDiff_unfolding.comp
      ((contDiff_fst.mul (β.contDiff.comp contDiff_snd)).prodMk contDiff_snd)
  have h2 : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => fderiv ℝ (F q.1) q.2 :=
    (ContDiff.fderiv (n := 0) (m := ∞) (f := fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => F q.1)
      (h1.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)).continuous
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 \
      ball 0 (1 / 4), fderiv ℝ (F s) x ≠ 0 := by
    refine ((isCompact_closedBall 0 1).diff isOpen_ball).eventually_forall_of_forall_eventually
      fun x hx => h2.continuousAt.eventually_ne fun h4 => hx.2 ?_
    have h5 : Differentiable ℝ (F 0) :=
      (h1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have h6 := Manifold.isCriticalPoint_iff_fderiv.2 ⟨h5 x, h4⟩
    rw [h0, isCriticalPoint_unfolding_zero_iff] at h6
    simp [h6]
  obtain ⟨ε, hε, h4⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h3
  have hs (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) (h : IsOpen s) :
      ∃ φ : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) ∞, φ.toPartialEquiv = PartialEquiv.ofSet s :=
    ⟨⟨PartialEquiv.ofSet s, h, h, contMDiffOn_id, contMDiffOn_id⟩, rfl⟩
  obtain ⟨φ, hφ⟩ := hs _ (isOpen_ball (x := 0) (ε := 1 / 4))
  obtain ⟨ψ, hψ⟩ := hs _ isOpen_univ
  refine ⟨-ε, ε, F, ⟨hk, by linarith, hε, ?_, φ, ψ, ?_⟩, h0⟩
  · refine ContMDiff.contMDiffOn ?_
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact h1
  · simp only [PartialDiffeomorph.symm_toPartialEquiv, hφ, hψ, PartialEquiv.ofSet_symm,
      PartialEquiv.ofSet_coe, PartialEquiv.ofSet_target, PartialEquiv.ofSet_source, image_id]
    refine ⟨mem_ball_self (by norm_num), subset_univ _, ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num)), fun s hs => ⟨fun x hx => ?_, fun x hx => ?_,
      fun x hx hc => ?_⟩⟩
    · have h5 : β x = 0 := β.zero_of_le_dist (le_trans (by norm_num [β]) (not_le.1 hx).le)
      simp [hF, h5]
    · have h5 : β x = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hx)
      simp [hF, h5, unfolding]
    · by_contra h5
      exact h4 (by simpa [Real.dist_eq, abs_le] using hs) x ⟨hx, h5⟩
        (Manifold.isCriticalPoint_iff_fderiv.1 hc).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n k : ℕ} {a b : ℝ} {F : ℝ → M → ℝ}

/-- The path has a birth–death point at the time `0`. -/
theorem exists_isBirthDeathPoint (h : IsElementaryDeath I n k a b F) :
    ∃ p, IsBirthDeathPoint I F 0 p := by
  obtain ⟨-, ha, hb, -, φ, ψ, h0, -, -, h1⟩ := h
  have h2 : φ.symm 0 ∈ φ.source := φ.symm.map_source h0
  refine ⟨φ.symm 0, isBirthDeathPoint_of_unfolding (n := n) (k := k) h2
    (φ.right_inv h0) ?_⟩
  filter_upwards [prod_mem_nhds (Icc_mem_nhds ha hb) (φ.open_source.mem_nhds h2)] with q hq
  rw [sub_zero]
  exact (h1 _ hq.1).2.1 _ hq.2

/-- The first function has two critical points that the last one has not, of the indices `k` and
`k + 1`; the other critical points are the same. -/
theorem exists_isCriticalPoint_iff [T2Space M] (h : IsElementaryDeath I n k a b F) :
    ∃ x y, Manifold.IsNondegenerateCriticalPointB I (F a) x ∧ Manifold.morseIndexB I (F a) x = k ∧
      Manifold.IsNondegenerateCriticalPointB I (F a) y ∧ Manifold.morseIndexB I (F a) y = k + 1 ∧
      ¬ Manifold.IsCriticalPoint I (F b) x ∧ ¬ Manifold.IsCriticalPoint I (F b) y ∧
      ∀ z, Manifold.IsCriticalPoint I (F a) z ↔
        Manifold.IsCriticalPoint I (F b) z ∨ z = x ∨ z = y := by
  obtain ⟨hk, ha, hb, hF, φ, ψ, h0, h1, h2, h3⟩ := h
  have has : a ∈ Icc a b := ⟨le_rfl, ha.le.trans hb.le⟩
  have hbs : b ∈ Icc a b := ⟨ha.le.trans hb.le, le_rfl⟩
  set r := √(-a / 3) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hra : -(3 * r ^ 2) = a := by
    rw [hr, Real.sq_sqrt (by linarith)]
    ring
  have hp (t : ℝ) (ht : t ^ 2 = r ^ 2) : EuclideanSpace.single 0 t ∈ φ.target :=
    single_mem_target hb hF h0 h1 h2 (fun s hs => (h3 s hs).2.1) (fun s hs => (h3 s hs).2.2)
      (by rw [ht, hra])
  have hc (s : ℝ) (hs : s ∈ Icc a b) (x : M) (hx : x ∈ φ.source) :
      Manifold.IsCriticalPoint I (F s) x ↔
        Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k s) (φ x) :=
    isCriticalPoint_iff_unfolding hx (h3 s hs).2.1
  have hB (x : M) (hx : x ∈ φ.source) : ¬ Manifold.IsCriticalPoint I (F b) x := fun h =>
    not_isCriticalPoint_unfolding hb _ ((hc b hbs x hx).1 h)
  have hg : ContDiff ℝ ∞ (unfolding n k a) :=
    contDiff_unfolding.comp (contDiff_const.prodMk contDiff_id)
  have hn (t : ℝ) (ht : t ^ 2 = r ^ 2) (m : ℕ)
      (hm : Manifold.morseIndexB (𝓡 (n + 1)) (unfolding n k a) (EuclideanSpace.single 0 t) = m) :
      Manifold.IsNondegenerateCriticalPointB I (F a) (φ.symm (EuclideanSpace.single 0 t)) ∧
        Manifold.morseIndexB I (F a) (φ.symm (EuclideanSpace.single 0 t)) = m := by
    have h4 : φ.symm (EuclideanSpace.single 0 t) ∈ φ.source := φ.symm.map_source (hp t ht)
    have h5 : φ (φ.symm (EuclideanSpace.single 0 t)) = EuclideanSpace.single 0 t :=
      φ.right_inv (hp t ht)
    have h6 := eventually_of_mem (φ.open_source.mem_nhds h4) (h3 a has).2.1
    have h7 : Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k a)
        (EuclideanSpace.single 0 t) := by
      rw [← hra, ← ht]
      exact isCriticalPoint_unfolding_neg_iff.2 (Or.inl rfl)
    rw [← h5] at hm h7
    have h8 : ContDiffAt ℝ 2 (fun y => F 0 (φ.symm 0) + unfolding n k a y)
        (φ (φ.symm (EuclideanSpace.single 0 t))) :=
      (contDiff_const.add (hg.of_le (by norm_cast))).contDiffAt
    exact ⟨Morse.isNondegenerateCriticalPointB_coord h4 h8 h6
      ((Morse.isNondegenerateCriticalPointB_const_add_iff _).2
        (isNondegenerateCriticalPointB_unfolding ha.ne h7)),
      (Morse.morseIndexB_coord h4 h8 h6 ((Morse.isCriticalPoint_const_add_iff _).2 h7)).trans
        ((Morse.morseIndexB_const_add _ _).trans hm)⟩
  have hx := hn r rfl k (morseIndexB_unfolding hk a hr0)
  have hy := hn (-r) (neg_sq r) (k + 1) (morseIndexB_unfolding_neg hk a hr0)
  have hs (t : ℝ) (ht : t ^ 2 = r ^ 2) : φ.symm (EuclideanSpace.single 0 t) ∈ φ.source :=
    φ.symm.map_source (hp t ht)
  refine ⟨_, _, hx.1, hx.2, hy.1, hy.2, hB _ (hs r rfl), hB _ (hs (-r) (neg_sq r)), fun z => ?_⟩
  by_cases hz : z ∈ ψ.symm '' closedBall 0 1
  · refine ⟨fun h => Or.inr ?_, ?_⟩
    · have h4 := (h3 a has).2.2 z hz h
      have h5 := (hc a has z h4).1 h
      rw [← hra, isCriticalPoint_unfolding_neg_iff] at h5
      have h6 : φ.symm (φ z) = z := φ.left_inv h4
      exact h5.imp (fun h => by rw [← h, h6]) fun h => by rw [← h, h6]
    · rintro (h | rfl | rfl)
      · exact (hB z ((h3 b hbs).2.2 z hz h) h).elim
      · exact hx.1.2.1
      · exact hy.1.2.1
  · have h4 : IsClosed (ψ.symm '' closedBall 0 1) :=
      ((isCompact_closedBall 0 1).image_of_continuousOn
        (ψ.symm.contMDiffOn.continuousOn.mono h1)).isClosed
    have h5 : F a =ᶠ[𝓝 z] F b := eventually_of_mem (h4.isOpen_compl.mem_nhds hz) fun y hy =>
      ((h3 a has).1 y hy).trans ((h3 b hbs).1 y hy).symm
    rw [or_iff_left]
    · exact and_congr h5.mdifferentiableAt_iff (by rw [h5.mfderiv_eq]; exact Iff.rfl)
    · rintro (rfl | rfl)
      · exact hz (h2 (hs r rfl))
      · exact hz (h2 (hs (-r) (neg_sq r)))

/-- In a constant path nothing dies. -/
theorem not_isElementaryDeath_const [T2Space M] (f : M → ℝ) :
    ¬ IsElementaryDeath I n k a b fun _ => f := fun h =>
  let ⟨_, _, hx, _, _, _, hx', _⟩ := exists_isCriticalPoint_iff h
  hx' hx.2.1

end Published2.BirthDeath.ElementarySanity
