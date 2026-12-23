/-
Tests for closed curves with a rectangular diagram.
-/
import Canon.Grid.Link
import Canon.Lemmas.Links3.Knot.RectangularLoop
import Canon.Published3.Knot.RectangularCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for `Published3.IsRectangularCurve`

Every closed chain of alternating vertical and horizontal arcs on different lines is the rectangular
diagram of a curve, and the components of the link of a grid diagram have rectangular diagrams.  A
constant curve, the round circle, a curve with bent vertical arcs and a curve that runs through its
diagram twice are excluded.
-/

namespace Published3.RectangularCurveSanity

open Set

variable {n : ℕ}

/-- Every closed chain of alternating vertical and horizontal arcs, no two of them on the same line,
is the rectangular diagram of a curve. -/
theorem isRectangularCurve_rectangularLoop (hn : 1 < n) {s t : ZMod n → ℝ}
    (hs : Function.Injective s) (ht : Function.Injective t) :
    IsRectangularCurve s t (fun m => m / (n / Real.pi))
      (rectangularLoop (n / Real.pi) 0 s t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he : 0 < n / Real.pi := div_pos hn0 Real.pi_pos
  have : Fact (1 < n) := ⟨hn⟩
  refine ⟨hs, ht, continuous_rectangularLoop, periodic_rectangularLoop ?_, fun a b hab => ?_,
    fun m => ?_,
    fun k => ⟨fun u hu => ?_, rectangularLoop_vertical_monotone he (ht.ne (by simp))⟩,
    fun k => ⟨fun u hu => ?_, rectangularLoop_horizontal_monotone he (hs.ne (by simp))⟩,
    fun j k h1 h2 u hu v hv _ h => rectangularLoop_over he ht h1 h2 hu hv h⟩
  · field_simp
  · gcongr
  · push_cast
    field_simp
  · rw [rectangularLoop_vertical he hu]
    simp
  · rw [rectangularLoop_horizontal he hu]
    simp

theorem next_zpow_eq_iff {N : ℕ} (G : Grid.Diagram N) (i : Fin N) (a b : ℤ) :
    (G.next ^ a) i = (G.next ^ b) i ↔
      (a : ZMod (Function.minimalPeriod G.next i)) = b := by
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub, sub_eq_add_neg, add_comm]
  refine Iff.trans ?_ (MulAction.zpow_smul_eq_iff_period_dvd (j := -a + b) (g := G.next) (a := i))
  rw [zpow_add, mul_smul, zpow_neg, inv_smul_eq_iff]
  rfl

/-- The components of the link of a grid diagram have rectangular diagrams: the vertical arcs run
through the middles of the columns and the horizontal ones through the middles of the rows. -/
theorem isRectangularCurve_of_isGridCurve {N : ℕ} (G : Grid.Diagram N) (i : Fin N)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c) (hp : Function.Periodic c (2 * Real.pi))
    (h : G.IsGridCurve i c) (hn : Function.minimalPeriod G.next i = n) {s t : ZMod n → ℝ}
    (hs : ∀ q : ℤ, s q = ((G.next ^ q) i : ℕ) + 1 / 2)
    (ht : ∀ q : ℤ, t q = (G.O ((G.next ^ q) i) : ℕ) + 1 / 2) :
    IsRectangularCurve s t (fun m => m * (Real.pi / n)) c := by
  have hi : ∀ j : Fin 3, Continuous fun u => c u j := fun j => by fun_prop
  have hn0 : 0 < n := hn ▸
    Function.minimalPeriod_pos_of_mem_periodicPts (G.next.injective.mem_periodicPts i)
  have hn1 : n ≠ 1 := by
    rintro rfl
    have : G.next i = i := Function.minimalPeriod_eq_one_iff_isFixedPt.1 hn
    rw [Grid.Diagram.next, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at this
    exact G.O_ne_X i this
  have hs' : Function.Injective s := fun a b hab => by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    rw [hs, hs, add_left_inj, Nat.cast_inj] at hab
    exact hn ▸ (next_zpow_eq_iff G i a b).1 (Fin.ext hab)
  have ht' : Function.Injective t := fun a b hab => by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    rw [ht, ht, add_left_inj, Nat.cast_inj] at hab
    exact hn ▸ (next_zpow_eq_iff G i a b).1 (G.O.injective (Fin.ext hab))
  simp only [Grid.Diagram.IsGridCurve, hn] at h
  have hnn : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpp : 0 < Real.pi / n := div_pos Real.pi_pos hnn
  have hrun : ∀ (j : Fin 3) (a b e : ℝ), a < b →
      (∀ u ∈ Ioo a b, 0 < e * deriv (fun v => c v j) u) →
      StrictMonoOn (fun u => c u j) (Icc a b) ∨ StrictAntiOn (fun u => c u j) (Icc a b) := by
    intro j a b e hab he
    have he0 : e ≠ 0 := by
      rintro rfl
      have := he ((a + b) / 2) ⟨by linarith, by linarith⟩
      simp at this
    rcases he0.lt_or_gt with h0 | h0
    · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Icc a b) (hi j).continuousOn
        fun u hu => ?_)
      rw [interior_Icc] at hu
      by_contra! h1
      exact (he u hu).not_ge (mul_nonpos_of_nonpos_of_nonneg h0.le h1)
    · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Icc a b) (hi j).continuousOn
        fun u hu => ?_)
      rw [interior_Icc] at hu
      exact (pos_iff_pos_of_mul_pos (he u hu)).1 h0
  have hτ : StrictMono fun m : ℤ => (m : ℝ) * (Real.pi / n) := fun a b hab => by
    dsimp only
    gcongr
  generalize hT : (fun m : ℤ => (m : ℝ) * (Real.pi / n)) = τ at hτ ⊢
  have hT' : ∀ m : ℤ, (m : ℝ) * (Real.pi / n) = τ m := fun m => congrFun hT m
  have h' : ∀ k : ℤ, (∀ u ∈ Icc (τ (2 * k)) (τ (2 * k + 1)), c u 0 = s k) ∧
      (∀ u ∈ Ioo (τ (2 * k)) (τ (2 * k + 1)), 0 < (((G.O ((G.next ^ k) i) : ℕ) : ℝ) -
        (G.X ((G.next ^ k) i) : ℕ)) * deriv (fun v => c v 1) u ∧ 0 < c u 2) ∧
      (∀ u ∈ Icc (τ (2 * k + 1)) (τ (2 * k + 2)), c u 1 = t k) ∧
      ∀ u ∈ Ioo (τ (2 * k + 1)) (τ (2 * k + 2)), 0 < ((((G.next ^ (k + 1)) i : ℕ) : ℝ) -
        ((G.next ^ k) i : ℕ)) * deriv (fun v => c v 0) u ∧ c u 2 < 0 := fun k => by
    have := h k
    simp only [← hT', hs, ht]
    push_cast
    exact this
  refine ⟨hs', ht', hc, hp, hτ, fun m => ?_,
    fun k => ⟨(h' k).1, hrun 1 _ _ _ (hτ (by omega)) fun u hu => ((h' k).2.1 u hu).1⟩,
    fun k => ⟨(h' k).2.2.1, hrun 0 _ _ _ (hτ (by omega)) fun u hu => ((h' k).2.2.2 u hu).1⟩,
    fun j k h1 h2 u hu v hv h3 h4 => ?_⟩
  · rw [← hT', ← hT']
    push_cast
    field_simp
  · have hu1 : u ≠ τ (2 * j) := by
      rintro rfl
      have := (h' (j - 1)).2.2.1 (τ (2 * j)) ⟨hτ.monotone (by omega), hτ.monotone (by omega)⟩
      rw [h4, (h' k).2.2.1 v hv] at this
      refine h2 ?_
      rw [ht' this]
      push_cast
      ring
    have hu2 : u ≠ τ (2 * j + 1) := by
      rintro rfl
      have := (h' j).2.2.1 (τ (2 * j + 1)) ⟨le_rfl, hτ.monotone (by omega)⟩
      rw [h4, (h' k).2.2.1 v hv] at this
      exact h1 (ht' this).symm
    have hv1 : v ≠ τ (2 * k + 1) := by
      rintro rfl
      have := (h' k).1 (τ (2 * k + 1)) ⟨hτ.monotone (by omega), le_rfl⟩
      rw [← h3, (h' j).1 u hu] at this
      exact h1 (hs' this)
    have hv2 : v ≠ τ (2 * k + 2) := by
      rintro rfl
      have := (h' (k + 1)).1 (τ (2 * k + 2)) ⟨hτ.monotone (by omega), hτ.monotone (by omega)⟩
      rw [← h3, (h' j).1 u hu] at this
      refine h2 ?_
      rw [hs' this]
      push_cast
      ring
    exact ((h' k).2.2.2 v ⟨lt_of_le_of_ne hv.1 hv1.symm, lt_of_le_of_ne hv.2 hv2⟩).2.trans
      ((h' j).2.1 u ⟨lt_of_le_of_ne hu.1 hu1.symm, lt_of_le_of_ne hu.2 hu2⟩).2

/-- A rectangular diagram has at least two vertical and two horizontal arcs. -/
theorem one_lt_of_isRectangularCurve {s t : ZMod n → ℝ} {τ : ℤ → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRectangularCurve s t τ c) : 1 < n := by
  rcases n with - | - | n
  · simpa using h.corner_add 0
  · have h0 : τ (2 * 0) < τ (2 * 0 + 1) := h.strictMono (by omega)
    have h1 : c (τ (2 * 0)) 1 = t ((-1 : ℤ) : ZMod 1) :=
      (h.horizontal (-1)).1 _ ⟨h.strictMono.monotone (by omega), h.strictMono.monotone (by omega)⟩
    have h2 : c (τ (2 * 0 + 1)) 1 = t ((0 : ℤ) : ZMod 1) :=
      (h.horizontal 0).1 _ ⟨le_rfl, h.strictMono.monotone (by omega)⟩
    have h3 : c (τ (2 * 0)) 1 = c (τ (2 * 0 + 1)) 1 := by
      rw [h1, h2]
      exact congrArg t (Subsingleton.elim (α := Fin 1) _ _)
    rcases (h.vertical 0).2 with hm | hm
    · exact absurd h3 (hm (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0).ne
    · exact absurd h3 (hm (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0).ne'
  · omega

/-- A curve with a rectangular diagram is simple. -/
theorem injOn_of_isRectangularCurve {s t : ZMod n → ℝ} {τ : ℤ → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRectangularCurve s t τ c) :
    InjOn c (Ico (τ 0) (τ 0 + 2 * Real.pi)) := by
  have hper : τ (2 * n) = τ 0 + 2 * Real.pi := by simpa using h.corner_add 0
  rw [← hper]
  have harc : ∀ u ∈ Ico (τ 0) (τ (2 * n)), ∃ k : ℤ, 0 ≤ k ∧ k < n ∧
      (u ∈ Ico (τ (2 * k)) (τ (2 * k + 1)) ∨ u ∈ Ico (τ (2 * k + 1)) (τ (2 * k + 2))) := by
    intro u hu
    obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd (P := fun m => τ m ≤ u)
      ⟨2 * n, fun m hm => (h.strictMono.lt_iff_lt.1 (hm.trans_lt hu.2)).le⟩ ⟨0, hu.1⟩
    have h0 : 0 ≤ m := hmax 0 hu.1
    have h1 : m < 2 * n := h.strictMono.lt_iff_lt.1 (hm.trans_lt hu.2)
    have h2 : u < τ (m + 1) := by
      by_contra! h3
      have := hmax _ h3
      omega
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
    · exact ⟨k, by omega, by omega, .inl ⟨hm, h2⟩⟩
    · exact ⟨k, by omega, by omega, .inr ⟨hm, by rwa [add_assoc] at h2⟩⟩
  have hmod : ∀ j k : ℤ, 0 ≤ j → j < n → 0 ≤ k → k < n → (j : ZMod n) = k → j = k := by
    intro j k hj hj' hk hk' hjk
    have := (ZMod.intCast_eq_intCast_iff' j k n).1 hjk
    rwa [Int.emod_eq_of_lt hj hj', Int.emod_eq_of_lt hk hk'] at this
  have hv : ∀ k, InjOn (fun u => c u 1) (Icc (τ (2 * k)) (τ (2 * k + 1))) := fun k =>
    (h.vertical k).2.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hh : ∀ k, InjOn (fun u => c u 0) (Icc (τ (2 * k + 1)) (τ (2 * k + 2))) := fun k =>
    (h.horizontal k).2.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hne : ∀ j k u v, u ∈ Ico (τ (2 * j)) (τ (2 * j + 1)) →
      v ∈ Ico (τ (2 * k + 1)) (τ (2 * k + 2)) → c u ≠ c v := by
    intro j k u v hu hv' huv
    have hu' := Ico_subset_Icc_self hu
    have hv'' := Ico_subset_Icc_self hv'
    have h0 : c u 0 = c v 0 := by rw [huv]
    have h1 : c u 1 = c v 1 := by rw [huv]
    by_cases e1 : (j : ZMod n) = k
    · have h2 : c (τ (2 * j + 1)) 1 = t j :=
        (h.horizontal j).1 _ ⟨le_rfl, h.strictMono.monotone (by omega)⟩
      have h3 : c u 1 = t j := by rw [h1, (h.horizontal k).1 v hv'', e1]
      exact hu.2.ne (hv j hu' (right_mem_Icc.2 (h.strictMono.monotone (by omega)))
        (h3.trans h2.symm))
    by_cases e2 : (j : ZMod n) = k + 1
    · have h2 : c (τ (2 * k + 2)) 0 = s ((k + 1 : ℤ) : ZMod n) := by
        refine (h.vertical (k + 1)).1 _ ⟨?_, ?_⟩ <;> exact h.strictMono.monotone (by omega)
      have h3 : c v 0 = s ((k + 1 : ℤ) : ZMod n) := by
        rw [← h0, (h.vertical j).1 u hu', e2]
        push_cast
        rfl
      exact hv'.2.ne (hh k hv'' (right_mem_Icc.2 (h.strictMono.monotone (by omega)))
        (h3.trans h2.symm))
    · have := h.over j k e1 e2 u hu' v hv'' h0 h1
      rw [huv] at this
      exact lt_irrefl _ this
  intro u hu v hv' huv
  obtain ⟨j, hj, hj', hu' | hu'⟩ := harc u hu <;> obtain ⟨k, hk, hk', hv'' | hv''⟩ := harc v hv'
  · have h0 : s j = s k := by
      rw [← (h.vertical j).1 u (Ico_subset_Icc_self hu'),
        ← (h.vertical k).1 v (Ico_subset_Icc_self hv''), huv]
    obtain rfl := hmod j k hj hj' hk hk' (h.injective_vertical h0)
    exact hv j (Ico_subset_Icc_self hu') (Ico_subset_Icc_self hv'') (by simp only [huv])
  · exact absurd huv (hne j k u v hu' hv'')
  · exact absurd huv.symm (hne k j v u hv'' hu')
  · have h0 : t j = t k := by
      rw [← (h.horizontal j).1 u (Ico_subset_Icc_self hu'),
        ← (h.horizontal k).1 v (Ico_subset_Icc_self hv''), huv]
    obtain rfl := hmod j k hj hj' hk hk' (h.injective_horizontal h0)
    exact hh j (Ico_subset_Icc_self hu') (Ico_subset_Icc_self hv'') (by simp only [huv])

/-- The round circle has no rectangular diagram. -/
theorem not_isRectangularCurve_circle (s t : ZMod n → ℝ) (τ : ℤ → ℝ) :
    ¬ IsRectangularCurve s t τ fun u => !₂[Real.cos u, Real.sin u, 0] := by
  intro h
  have h0 : ∀ u ∈ Icc (τ (2 * 0)) (τ (2 * 0 + 1)), Real.cos u = s (0 : ℤ) := fun u hu => by
    simpa using (h.vertical 0).1 u hu
  have hs : ∀ u ∈ Ioo (τ (2 * 0)) (τ (2 * 0 + 1)), Real.sin u = 0 := fun u hu => by
    have : Real.cos =ᶠ[nhds u] fun _ => s (0 : ℤ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv => h0 v (Ioo_subset_Icc_self hv)
    simpa using this.deriv_eq
  obtain ⟨u, hu⟩ := exists_between (h.strictMono (show (2 * 0 : ℤ) < 2 * 0 + 1 by omega))
  have : Real.sin =ᶠ[nhds u] fun _ => 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) hs
  have h1 : Real.cos u = 0 := by simpa using this.deriv_eq
  simpa [h1, hs u hu] using Real.sin_sq_add_cos_sq u

/-- A constant curve has no rectangular diagram. -/
theorem not_isRectangularCurve_const (s t : ZMod n → ℝ) (τ : ℤ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ¬ IsRectangularCurve s t τ fun _ => x := by
  intro h
  have h0 : τ (2 * 0) < τ (2 * 0 + 1) := h.strictMono (by omega)
  rcases (h.vertical 0).2 with hm | hm
  · exact lt_irrefl _ (hm (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0)
  · exact lt_irrefl _ (hm (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0)

/-- A curve with straight horizontal arcs and bent vertical arcs has no rectangular diagram. -/
theorem not_isRectangularCurve_bent (s t : ZMod n → ℝ) :
    ¬ IsRectangularCurve s t (fun m => m / (n / Real.pi))
      (rectangularLoop (n / Real.pi) 1 s t) := by
  intro h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans (one_lt_of_isRectangularCurve h))
  have he : 0 < n / Real.pi := div_pos hn0 Real.pi_pos
  have hu : 1 / 2 / (n / Real.pi) ∈ Icc (((2 * 0 : ℤ) : ℝ) / (n / Real.pi))
      (((2 * 0 + 1 : ℤ) : ℝ) / (n / Real.pi)) := by
    constructor <;> gcongr <;> norm_num
  have h1 := (h.vertical 0).1 _ hu
  rw [rectangularLoop_vertical he hu, div_mul_cancel₀ _ he.ne'] at h1
  norm_num at h1

/-- A curve that runs through its diagram twice in its period is not drawn by it once. -/
theorem not_isRectangularCurve_twice (s t : ZMod n → ℝ) :
    ¬ IsRectangularCurve s t (fun m => m / (2 * n / Real.pi))
      (rectangularLoop (2 * n / Real.pi) 0 s t) := by
  intro h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans (one_lt_of_isRectangularCurve h))
  have h1 := h.corner_add 0
  push_cast at h1
  field_simp at h1
  norm_num at h1
  simp [h1] at hn0

end Published3.RectangularCurveSanity
