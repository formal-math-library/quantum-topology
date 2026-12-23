/-
Every chain has a chain neighbourhood.
-/
import Canon.Surface.Wajnryb.Proofs.ChainsRetract
import Canon.Surface.Wajnryb.Proofs.ChainsBasic

/-!
# Chain neighbourhoods exist

## Main results

* `Surface.IsCurveChain.exists_isChainNeighbourhood`: every chain of `2 g` curves, `g ≥ 2`, on a
  closed oriented surface has a chain neighbourhood.
-/

noncomputable section

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A surface has charts with values in the complex plane. -/
theorem hasPlaneCharts_surface : Canon.HasPlaneCharts S := fun x => by
  refine ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  simp [mem_chart_source]

variable [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {c : ℕ → Set S} {n : ℕ}

namespace ChainPlumbing

variable (P : ChainPlumbing o c n) {δ : ℝ}

/-- The union of the first three strips meets the fourth curve in the middle of its square. -/
theorem bandSet_inter_four (hn : 4 ≤ n) (hδ : δ < P.width) :
    P.bandSet δ ∩ c 4 = (fun u : ℝ => P.strip 4 u) '' Icc (-δ) δ := by
  have hw := P.width_pos
  rw [← P.range_core 4 (by norm_num) hn]
  ext x
  simp only [bandSet, mem_inter_iff, mem_iUnion, mem_image, mem_range, exists_prop]
  constructor
  · rintro ⟨⟨i, hi, p, hp, hpx⟩, s, rfl⟩
    replace hp : |p.im| ≤ δ := hp
    rw [Finset.mem_Icc] at hi
    obtain ⟨h4, z, a, b, -, -, rfl, hs⟩ :=
      P.overlap i 4 hi.1 (by omega) hn p s (hp.trans_lt hδ) (by simpa using hw) hpx
    refine ⟨z.re, abs_le.1 (by simpa using hp), ?_⟩
    obtain ⟨hs1, hs2⟩ := Complex.ext_iff.1 hs
    simp at hs1 hs2
    rw [← P.periodic 4 (z.re : ℂ) b]
    congr 1
    exact Complex.ext (by simp [hs1]) (by simp)
  · rintro ⟨u, hu, rfl⟩
    have hu' : |u| ≤ δ := abs_le.2 hu
    refine ⟨⟨3, by simp, 1 / 2 + Complex.I * u, ?_, ?_⟩, u, rfl⟩
    · show |(1 / 2 + Complex.I * (u : ℂ)).im| ≤ δ
      simpa using hu'
    · rw [← P.cross 3 (by norm_num) hn u (by simpa using hu'.trans_lt hδ) (by simpa using hw)]

/-- The fourth curve leaves the third only at their crossing. -/
theorem strip_four_mem_three (hn : 4 ≤ n) {z : ℂ} (hr : |z.re| < P.width)
    (hz : |z.im| < P.width) : P.strip 4 z ∈ c 3 ↔ z.re = 0 := by
  rw [← P.range_core 3 (by norm_num) (by omega)]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨-, w, a, b, -, -, hp, hq⟩ :=
      P.overlap 3 4 (by norm_num) (by norm_num) hn s z (by simpa using P.width_pos) hz hs
    obtain ⟨-, hp2⟩ := Complex.ext_iff.1 hp
    obtain ⟨hq1, -⟩ := Complex.ext_iff.1 hq
    simp at hp2 hq1
    rw [← hp2, zero_add] at hq1
    have hb : |(b : ℝ)| < 1 := by rw [← hq1]; linarith [P.width_le]
    obtain rfl : b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
    simpa using hq1
  · intro h
    refine ⟨1 / 2 - z.im, ?_⟩
    show P.strip 3 _ = _
    rw [P.cross 3 (by norm_num) hn z hr hz]
    congr 1
    exact Complex.ext (by simp; ring) (by simp [h])

/-- A square of the fourth strip is an open chart. -/
theorem isOpenEmbedding_square (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    IsOpenEmbedding fun p : ℝ × ℝ =>
      P.strip 4 ⟨x₀ + (planeShrink ε p).1, (planeShrink ε p).2⟩ := by
  have hco : ∀ p, |(planeShrink ε p).1| < ε ∧ |(planeShrink ε p).2| < ε := fun p => by
    have h := planeShrink_mem_ball hε p
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at h
    simpa [Real.norm_eq_abs] using h
  let A : ℝ × ℝ → ℂ := fun p => ⟨x₀ + (planeShrink ε p).1, (planeShrink ε p).2⟩
  have hA : IsOpenEmbedding A := by
    have h := ((Homeomorph.addLeft ((x₀, 0) : ℝ × ℝ)).trans
      Complex.equivRealProdCLM.symm.toHomeomorph).isOpenEmbedding.comp
      (isOpenEmbedding_planeShrink hε)
    convert h using 1
    funext p
    exact Complex.ext (by simp [A]) (by simp [A])
  refine .of_continuous_injective_isOpenMap ((P.continuous 4).comp hA.continuous) ?_ ?_
  · intro p q h
    obtain ⟨k, hk⟩ := P.injective_mod 4 (A p) (A q)
      (le_of_lt ((hco p).2.trans_le (by linarith))) (le_of_lt ((hco q).2.trans_le (by linarith))) h
    refine (hA.injective ?_).symm
    obtain ⟨h1, -⟩ := Complex.ext_iff.1 hk
    simp [A] at h1
    have hb : |(k : ℝ)| < 1 := abs_lt.2
      ⟨by linarith [abs_lt.1 (hco p).1, abs_lt.1 (hco q).1],
        by linarith [abs_lt.1 (hco p).1, abs_lt.1 (hco q).1]⟩
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
    simpa using hk
  · intro U hU
    show IsOpen ((P.strip 4 ∘ A) '' U)
    rw [image_comp]
    refine P.isOpen_image hasPlaneCharts_surface 4 (hA.isOpenMap _ hU) ?_
    rintro _ ⟨p, -, rfl⟩
    exact (hco p).2.trans_le (by linarith)

/-- A circle in the frontier of the first three strips which contains the piece of height `y` of
the third strip, `|y| = δ`, and does not reach the other end of the arc on the fourth curve
crosses that curve once. -/
theorem crossOnce_circle (hn : 4 ≤ n) (hδ0 : 0 < δ) (hδ : 2 * δ < P.width)
    {C : Set S} (hC : C ⊆ P.bandSet δ) (hCf : Disjoint C (interior (P.bandSet δ))) {y : ℝ}
    (hy : y = δ ∨ y = -δ) (hedge : P.edge 3 y δ (1 - δ) ⊆ C)
    (hother : P.strip 4 (-y : ℝ) ∉ C) : CrossOnce C (c 4) := by
  have hw := P.width_le
  have hδ' : δ < P.width := by linarith
  have hyabs : |y| = δ := by rcases hy with rfl | rfl <;> simp [abs_of_pos hδ0]
  set φ : ℝ × ℝ → S := fun p =>
    P.strip 4 ⟨y + (planeShrink (δ / 2) p).1, (planeShrink (δ / 2) p).2⟩
  have hco : ∀ p, |(planeShrink (δ / 2) p).1| < δ / 2 ∧ |(planeShrink (δ / 2) p).2| < δ / 2 :=
    fun p => by
      have h := planeShrink_mem_ball (half_pos hδ0) p
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at h
      simpa [Real.norm_eq_abs] using h
  have hφ0 : φ (0, 0) = P.strip 4 (y : ℝ) := by
    simp only [φ, show ((0, 0) : ℝ × ℝ) = 0 from rfl, planeShrink_zero]
    congr 1
    exact Complex.ext (by simp) (by simp)
  have hmemC : ∀ a b : ℝ, |a| < δ / 2 → |b| < δ / 2 → (P.strip 4 ⟨y + a, b⟩ ∈ C ↔ a = 0) := by
    intro a b ha hb
    have hya : |y + a| < P.width := (abs_add_le y a).trans_lt (by linarith)
    have hbw : |b| < P.width := by linarith
    have e : P.strip 4 ⟨y + a, b⟩ = P.strip 3 ⟨1 / 2 - b, y + a⟩ := by
      rw [P.cross 3 (by norm_num) hn ⟨y + a, b⟩ hya hbw]
      congr 1
      exact Complex.ext (by simp [sub_eq_add_neg]) (by simp)
    rw [e]
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    constructor
    · intro h
      have hya' : |y + a| = δ := by
        refine le_antisymm ?_ (not_lt.1 fun hlt => disjoint_left.1 hCf h
          (P.strip_mem_interior_bandSet (by linarith) (by simp) hlt))
        -- no point of the bands has a greater height here
        have hN := hC h
        simp only [bandSet, mem_iUnion, mem_image, exists_prop] at hN
        obtain ⟨i, hi, p, hp, hpe⟩ := hN
        replace hp : |p.im| ≤ δ := hp
        rw [Finset.mem_Icc] at hi
        rcases (show i ≤ 3 from hi.2).eq_or_lt with rfl | hlt
        · obtain ⟨k, hk⟩ := P.injective_mod 3 _ _ (by linarith)
            (show |(⟨1 / 2 - b, y + a⟩ : ℂ).im| ≤ 1 by simp only; linarith) hpe
          have hk2 : y + a = p.im := by simpa using congrArg Complex.im hk
          rwa [hk2]
        · exfalso
          obtain ⟨-, z, k, l, hzr, -, -, hq⟩ := P.overlap i 3 hi.1 hlt (by omega) p
            ⟨1 / 2 - b, y + a⟩ (hp.trans_lt hδ') hya hpe
          obtain ⟨hq1, -⟩ := Complex.ext_iff.1 hq
          simp at hq1
          obtain ⟨hz1, hz2⟩ := abs_lt.1 hzr
          have h1 : (0 : ℝ) < l := by linarith
          have h2 : (l : ℝ) < 1 := by linarith
          norm_cast at h1 h2
          omega
      obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
      rcases (abs_eq hδ0.le).1 hya' with h' | h' <;> rcases hy with rfl | rfl <;> linarith
    · rintro rfl
      exact hedge ⟨1 / 2 - b, ⟨by linarith, by linarith⟩, by simp⟩
  have hmem4 : ∀ a b : ℝ, |b| < δ / 2 → (P.strip 4 ⟨y + a, b⟩ ∈ c 4 ↔ b = 0) := by
    intro a b hb
    rw [← P.range_core 4 (by norm_num) hn]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨k, hk⟩ := P.injective_mod 4 s ⟨y + a, b⟩ (by simp)
        (show |(⟨y + a, b⟩ : ℂ).im| ≤ 1 by simp only; linarith) hs
      simpa using congrArg Complex.im hk
    · rintro rfl
      exact ⟨y + a, rfl⟩
  refine CrossOnce.symm ⟨φ, P.isOpenEmbedding_square y (half_pos hδ0) (by linarith), ?_, ?_, ?_⟩
  · rw [inter_comm, hφ0]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, ?_⟩)
    · rintro x ⟨hx, hx4⟩
      obtain ⟨u, hu, rfl⟩ :=
        (P.bandSet_inter_four hn hδ').subset ⟨hC hx, hx4⟩
      rcases (abs_le.2 hu).lt_or_eq with hlt | heq
      · refine absurd (?_ : P.strip 4 (u : ℂ) ∈ interior (P.bandSet δ)) (disjoint_left.1 hCf hx)
        rw [P.cross 3 (by norm_num) hn u (by simpa using hlt.trans hδ') (by simpa using P.width_pos)]
        exact P.strip_mem_interior_bandSet (by linarith) (by simp) (by simpa using hlt)
      · rcases abs_eq_abs.1 (heq.trans hyabs.symm) with rfl | rfl
        · rfl
        · exact absurd hx hother
    · have h := (hmemC 0 0 (by simp; linarith) (by simp; linarith)).2 rfl
      rw [add_zero] at h
      exact h
    · rw [← P.range_core 4 (by norm_num) hn]
      exact ⟨y, rfl⟩
  · ext p
    rw [mem_preimage, mem_ofPred_eq, ← planeShrink_snd_eq_zero (half_pos hδ0) p]
    exact hmem4 _ _ (hco p).2
  · ext p
    rw [mem_preimage, mem_ofPred_eq, ← planeShrink_fst_eq_zero (half_pos hδ0) p]
    exact hmemC _ _ (hco p).1 (hco p).2

/-- The arc on the fourth curve crosses the third curve once. -/
theorem crossOnce_three_arc (hn : 4 ≤ n) (hδ0 : 0 < δ) (hδ : δ < P.width) :
    CrossOnce (c 3) (P.bandSet δ ∩ c 4) := by
  have hw := P.width_le
  refine CrossOnce.symm ?_
  rw [P.bandSet_inter_four hn hδ]
  set φ : ℝ × ℝ → S := fun p =>
    P.strip 4 ⟨0 + (planeShrink δ p).1, (planeShrink δ p).2⟩
  have hco : ∀ p, |(planeShrink δ p).1| < δ ∧ |(planeShrink δ p).2| < δ := fun p => by
    have h := planeShrink_mem_ball hδ0 p
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at h
    simpa [Real.norm_eq_abs] using h
  have hφ0 : φ (0, 0) = P.strip 4 ((0 : ℝ) : ℂ) := by
    simp only [φ, show ((0, 0) : ℝ × ℝ) = 0 from rfl, planeShrink_zero]
    congr 1
    exact Complex.ext (by simp) (by simp)
  refine ⟨φ, P.isOpenEmbedding_square 0 hδ0 (by linarith), ?_, ?_, ?_⟩
  · rw [hφ0]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, ⟨by linarith, hδ0.le⟩, rfl⟩, ?_⟩)
    · rintro _ ⟨⟨u, hu, rfl⟩, h3⟩
      have := (P.strip_four_mem_three hn (by simpa using (abs_le.2 hu).trans_lt hδ)
        (by simpa using P.width_pos)).1 h3
      simp only [Complex.ofReal_re] at this
      simp [this]
    · exact (P.strip_four_mem_three hn (by simpa using P.width_pos) (by simpa using P.width_pos)).2
        (by simp)
  · ext p
    rw [mem_preimage, mem_ofPred_eq, ← planeShrink_snd_eq_zero hδ0 p]
    obtain ⟨h1, h2⟩ := hco p
    constructor
    · rintro ⟨u, hu, hpu⟩
      obtain ⟨k, hk⟩ := P.injective_mod 4 (u : ℂ)
        ⟨0 + (planeShrink δ p).1, (planeShrink δ p).2⟩ (by simp)
        (show |(planeShrink δ p).2| ≤ 1 by linarith) hpu
      simpa using congrArg Complex.im hk
    · intro h
      refine ⟨(planeShrink δ p).1, abs_le.1 h1.le, ?_⟩
      simp only [φ, h, zero_add]
      rfl
  · ext p
    rw [mem_preimage, mem_ofPred_eq, ← planeShrink_fst_eq_zero hδ0 p]
    obtain ⟨h1, h2⟩ := hco p
    have := P.strip_four_mem_three hn
      (z := ⟨0 + (planeShrink δ p).1, (planeShrink δ p).2⟩)
      (by simpa using h1.trans hδ) (h2.trans hδ)
    simpa [φ] using this

/-- The three strips, thin enough, are a chain neighbourhood. -/
theorem isChainNeighbourhood_bandSet [T2Space S] {g : ℕ} {c' : ℕ → Set S}
    (P : ChainPlumbing o c (2 * g)) (hg : 2 ≤ g) {m : ℕ} (hm : 3 ≤ m)
    (hδm : δ = 1 / (4 * ((m : ℝ) + 1))) (hδ : 2 * δ < P.width)
    (h0 : c' 0 = P.nearCircle δ) (hc' : ∀ i, i ≠ 0 → c' i = c i)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) :
    IsWajnrybNeighbourhood g c' (P.farCircle δ) (P.bandSet δ) := by
  have hn : 3 ≤ 2 * g := by omega
  have hn4 : 4 ≤ 2 * g := by omega
  have hδ0 : 0 < δ := hδm ▸ by positivity
  have hw := P.width_le
  have hδ' : δ < P.width := by linarith
  obtain ⟨hcomp, hfr, hcl⟩ := frontier_bandSet (P := P) hn hm hδm hδ'
  obtain ⟨hs0, hsd, hdisj⟩ := isSimpleClosedCurve_circles (P := P) hn hm hδm hδ'
  have hsub : P.nearCircle δ ∪ P.farCircle δ ⊆ P.bandSet δ :=
    hfr ▸ hcomp.isClosed.frontier_subset
  have hint : ∀ {C}, C ⊆ P.nearCircle δ ∪ P.farCircle δ → Disjoint C (interior (P.bandSet δ)) :=
    fun {C} hC => (disjoint_interior_frontier.symm.mono_left (hfr ▸ hC))
  have hK : c 1 ∪ c 2 ∪ c 3 ⊆ interior (P.bandSet δ) := by
    rw [← P.range_core 1 le_rfl (by omega), ← P.range_core 2 (by norm_num) (by omega),
      ← P.range_core 3 (by norm_num) hn]
    rintro _ ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩) <;>
      exact P.strip_mem_interior_bandSet (by linarith) (by simp) (by simpa using hδ0)
  have hnear : P.strip 4 (-δ : ℝ) ∈ P.nearCircle δ := by
    rw [P.cross 3 (by norm_num) hn4 _ (by simpa [abs_of_pos hδ0] using hδ')
      (by simpa using P.width_pos)]
    refine .inl (.inr ⟨1 / 2, ⟨by linarith, by linarith⟩, ?_⟩)
    exact congrArg (P.strip 3) (Complex.ext (by simp) (by simp))
  have hfar : P.strip 4 (δ : ℝ) ∈ P.farCircle δ := by
    rw [P.cross 3 (by norm_num) hn4 _ (by simpa [abs_of_pos hδ0] using hδ')
      (by simpa using P.width_pos)]
    refine .inl (.inr ⟨1 / 2, ⟨by linarith, by linarith⟩, ?_⟩)
    exact congrArg (P.strip 3) (Complex.ext (by simp) (by simp))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ∀ k : Fin 3, ![c' 1, c' 2, c' 3] k = c (k + 1) := fun k => by
      fin_cases k <;> exact hc' _ (Nat.succ_ne_zero _)
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · rw [key]; exact hc.isSimpleClosedCurve ⟨i, by omega⟩
    · rw [key, key]; exact hc.crossOnce ⟨i, by omega⟩ ⟨j, by omega⟩ hij
    · rw [key, key]; exact hc.disjoint ⟨i, by omega⟩ ⟨j, by omega⟩ hij
  · rw [hc' 1 one_ne_zero, hc' 2 (by norm_num), hc' 3 (by norm_num)]
    refine ⟨hcomp, hK, hcl, ⟨2, ![P.nearCircle δ, P.farCircle δ], ?_, ?_, ?_⟩,
      P.isDeformationRetract_bandSet hn hδ0.le hδ',
      fun x _ => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
    · intro i; fin_cases i; exacts [hs0, hsd]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact hdisj
        | exact hdisj.symm
    · rw [hfr]
      ext x
      simp [Fin.exists_fin_two]
  · exact isOfType_bandSet (P := P) hn hm hδm hδ'
  · rw [h0]; exact hs0
  · exact hsd
  · rw [h0]; exact hdisj
  · rw [h0]; exact hfr
  · intro i h5 hi
    rw [hc' i (by omega), ← P.range_core i (by omega) hi]
    refine disjoint_left.2 fun x hx hxi => ?_
    obtain ⟨s, rfl⟩ := hxi
    simp only [bandSet, mem_iUnion, mem_image, exists_prop] at hx
    obtain ⟨j, hj, p, hp, hpe⟩ := hx
    rw [Finset.mem_Icc] at hj
    have := (P.overlap j i hj.1 (by omega) hi p s
      (lt_of_le_of_lt (show |p.im| ≤ δ from hp) hδ') (by simpa using P.width_pos) hpe).1
    omega
  · rw [hc' 4 (by norm_num), P.bandSet_inter_four hn4 hδ']
    have hcont : Continuous fun t : unitInterval => P.strip 4 ((-δ + 2 * δ * t : ℝ) : ℂ) :=
      (P.continuous 4).comp (by fun_prop)
    have hinj : Injective fun t : unitInterval => P.strip 4 ((-δ + 2 * δ * t : ℝ) : ℂ) := by
      intro s t h
      obtain ⟨k, hk⟩ := P.injective_mod 4 _ _ (by simp) (by simp) h
      have hk1 : -δ + 2 * δ * (t : ℝ) = -δ + 2 * δ * s + k := by
        simpa using congrArg Complex.re hk
      have hb : |(k : ℝ)| < 1 :=
        abs_lt.2 ⟨by nlinarith [s.2.2, t.2.1], by nlinarith [s.2.1, t.2.2]⟩
      obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
      exact Subtype.ext (mul_left_cancel₀ (by positivity : 2 * δ ≠ 0)
        (by rw [Int.cast_zero, add_zero] at hk1; linarith)).symm
    refine ⟨((hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr ?_)).symm⟩
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨(u + δ) / (2 * δ), div_nonneg (by linarith [hu.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hu.2])⟩, ?_⟩
      show P.strip 4 _ = P.strip 4 _
      congr 2
      field_simp
      ring
  · rw [hc' 3 (by norm_num), hc' 4 (by norm_num)]
    exact P.crossOnce_three_arc hn4 hδ0 hδ'
  · rw [h0, hc' 4 (by norm_num)]
    refine P.crossOnce_circle hn4 hδ0 hδ (subset_union_left.trans hsub) (hint subset_union_left)
      (.inr rfl) (subset_union_right.trans subset_union_left) ?_
    rw [neg_neg]
    exact disjoint_right.1 hdisj hfar
  · rw [hc' 4 (by norm_num)]
    exact P.crossOnce_circle hn4 hδ0 hδ (subset_union_right.trans hsub) (hint subset_union_right)
      (.inl rfl) (subset_union_right.trans subset_union_left) (disjoint_left.1 hdisj hnear)

end ChainPlumbing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- **Chain neighbourhoods exist.**  Every chain of `2 g` curves on a closed oriented surface of
genus `g ≥ 2` becomes, for some choice of the curve `c 0`, one with a chain neighbourhood. -/
theorem IsCurveChain.exists_isChainNeighbourhood (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    {c : ℕ → Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) :
    ∃ (c' : ℕ → Set S) (d N : Set S),
      (∀ i, i ≠ 0 → c' i = c i) ∧ IsWajnrybNeighbourhood g c' d N := by
  have := Sg.isOfType.compactSpace
  obtain ⟨P⟩ := hc.exists_chainPlumbing Sg.orientation (by omega)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / P.width)
  set m' := max m 3
  have hδ : 2 * (1 / (4 * ((m' : ℝ) + 1))) < P.width := by
    have h1 : (m : ℝ) ≤ m' := by exact_mod_cast le_max_left m 3
    have h2 : 1 < m * P.width := (div_lt_iff₀ P.width_pos).1 hm
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith [P.width_pos]
  refine ⟨Function.update c 0 (P.nearCircle _), P.farCircle _, P.bandSet _,
    fun i hi => Function.update_of_ne hi _ _, P.isChainNeighbourhood_bandSet hg (le_max_right m 3)
      rfl hδ (Function.update_self _ _ _) (fun i hi => Function.update_of_ne hi _ _) hc⟩

end Surface
