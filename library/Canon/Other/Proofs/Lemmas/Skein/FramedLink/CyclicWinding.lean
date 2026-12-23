import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicPieces
import Canon.Other.Proofs.Lemmas.Skein.Grading

/-!
# The winding of a link closed up from pieces

When every piece of a cyclic family has a chosen angle under a map to the circle, the parity of
the total winding of the link that they close up to is that of the sum of the jumps of the angles
from each piece to its successor.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace IsPieceFamily

variable {ι : Type*} [Finite ι] {succ : Equiv.Perm ι} {P : ι → ℝ × ℝ → TangentBundle I M}
  (h : IsPieceFamily succ P) (s : ℝ) {q : M → Circle} (hq : Continuous q) {θ : ι → ℝ → ℝ}
  (hθ : ∀ x, ContinuousOn (θ x) (Icc 0 1))
  (hl : ∀ x, ∀ τ ∈ Icc (0 : ℝ) 1, Circle.exp (θ x τ) = q (P x (s, τ)).proj)
  {n : ι → ℤ} (hn : ∀ x, θ x 1 = θ (succ x) 0 + n x * (2 * π))
include h hq hθ hl hn

/-- The winding of a loop through pieces is the sum of the jumps along it. -/
theorem loopSign_loop (r : ι) :
    loopSign (fun t => q (loop succ P r (s, t)).proj) =
      ∏ m ∈ Finset.range (minimalPeriod succ r), (n ((succ ^ m) r)).negOnePow := by
  set k := minimalPeriod succ r with hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (minimalPeriod_pos succ r).ne'
  have hc : Continuous fun t => q (loop succ P r (s, t)).proj :=
    hq.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp
      ((h.contMDiff_loop r).continuous.comp (Continuous.prodMk_right s)))
  obtain ⟨Θ, K, hΘ, hlΘ, hK⟩ := exists_angle hc fun t =>
    congrArg (fun v : TangentBundle I M => q v.proj) (periodic_loop (P := P) r s t)
  set x : ℕ → ι := fun m => (succ ^ m) r with hx
  have hconst : ∀ m : ℕ, ∀ τ ∈ Icc (0 : ℝ) 1,
      Θ (((m : ℝ) + τ) / k) - θ (x m) τ = Θ ((m : ℝ) / k) - θ (x m) 0 := by
    intro m τ hτ
    have hloop : ∀ τ' ∈ Icc (0 : ℝ) 1,
        Circle.exp (Θ (((m : ℝ) + τ') / k)) = Circle.exp (θ (x m) τ') := by
      intro τ' hτ'
      rw [hlΘ, hl _ _ hτ']
      simp only [loop, ← hk, mul_div_cancel₀ _ hk0]
      rcases hτ'.2.lt_or_eq with h1 | rfl
      · rw [Int.fract_natCast_add, Int.fract_eq_self.2 ⟨hτ'.1, h1⟩, Int.floor_natCast_add,
          Int.floor_eq_zero_iff.2 ⟨hτ'.1, h1⟩, add_zero, zpow_natCast]
      · have := h.next (x m) s 0 (by norm_num)
        rw [add_zero] at this
        rw [this, Int.fract_natCast_add, Int.fract_one, Int.floor_natCast_add, Int.floor_one,
          ← Nat.cast_one, ← Nat.cast_add, zpow_natCast, pow_succ']
        rfl
    let c : ℝ → ℝ := fun u =>
      Θ (((m : ℝ) + projIcc 0 1 zero_le_one u) / k) - θ (x m) (projIcc 0 1 zero_le_one u)
    have hcc : Continuous c := by
      refine (hΘ.comp (by fun_prop)).sub ?_
      exact (continuousOn_iff_continuous_domRestrict.1 (hθ _)).comp continuous_projIcc
    have := eq_of_forall_mem_two_pi_multiples hcc (fun u => by
      obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (hloop _ (projIcc 0 1 zero_le_one u).2)
      exact ⟨j, by simp only [c]; linarith⟩) τ 0
    simpa [c, projIcc_of_mem _ hτ] using this
  have hsum : ∀ m : ℕ, Θ ((m : ℝ) / k) - θ (x m) 0 =
      Θ 0 - θ r 0 + (∑ j ∈ Finset.range m, (n (x j) : ℝ)) * (2 * π) := by
    intro m
    induction m with
    | zero => simp [x]
    | succ m ih =>
      have := hconst m 1 (by simp)
      rw [hn, show succ (x m) = x (m + 1) by simp [x, pow_succ']] at this
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  have hper : x k = r := by
    simp only [x, Equiv.Perm.coe_pow]
    exact isPeriodicPt_minimalPeriod succ r
  have hK' : K = ∑ j ∈ Finset.range k, n (x j) := by
    have := hsum k
    rw [hper, div_self hk0, ← zero_add (1 : ℝ), hK 0] at this
    have hKR : (K : ℝ) = ∑ j ∈ Finset.range k, (n (x j) : ℝ) :=
      mul_right_cancel₀ two_pi_pos.ne' (by linarith)
    exact_mod_cast hKR
  rw [loopSign_eq_negOnePow (hasLogShift_of_angle hΘ hlΘ hK), hK']
  induction Finset.range k using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, Finset.prod_cons, Int.negOnePow_add, ih]

/-- The winding sign of a link through pieces is the parity of the sum of all jumps. -/
theorem windingSign_eq_prod [Fintype ι] [T2Space M] {L : FramedLink I M}
    (hL : L.support = ⋃ p, (fun τ => P p (s, τ)) '' Icc 0 1) :
    L.windingSign q = ∏ x, (n x).negOnePow := by
  classical
  obtain ⟨N, r, -, hb, hsupp⟩ := h.exists_representatives
  set L₀ : FramedLink I M := ⟨N, _, hb s⟩
  rw [FramedLink.windingSign_eq_of_isIsotopic hq
    (FramedLink.isIsotopic_of_support_eq (L := L) (L' := L₀) (hL.trans (hsupp s).symm))]
  show ∏ i : Fin N, loopSign (fun t => q (loop succ P (r i) (s, t)).proj) = _
  simp_rw [h.loopSign_loop s hq hθ hl hn, ← Fin.prod_univ_eq_prod_range,
    ← Fintype.prod_sigma']
  let f : (Σ i : Fin N, Fin (minimalPeriod succ (r i))) → ι := fun a => (succ ^ (a.2 : ℕ)) (r a.1)
  refine Fintype.prod_bijective f ⟨fun a b hab => ?_, fun y => ?_⟩ _ _ fun a => rfl
  · obtain ⟨i, m⟩ := a
    obtain ⟨j, m'⟩ := b
    have key : ∀ a : Σ i : Fin N, Fin (minimalPeriod succ (r i)),
        L₀.band a.1 (((a.2 : ℝ) + 1 / 2) / (minimalPeriod succ (r a.1) : ℝ)) =
          P (f a) (s, 1 / 2) := fun a => by
      show loop succ P (r a.1) (s, _) = _
      have hne : (minimalPeriod succ (r a.1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (minimalPeriod_pos succ (r a.1)).ne'
      simp only [loop, mul_div_cancel₀ _ hne]
      rw [Int.fract_natCast_add, Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩,
        Int.floor_natCast_add, Int.floor_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩, add_zero,
        zpow_natCast]
    obtain ⟨hij, z, hz⟩ := L₀.isFramedLinkBand.injective i j _ _ (congrArg Bundle.TotalSpace.proj
      ((key ⟨i, m⟩).trans (hab ▸ (key ⟨j, m'⟩).symm)))
    obtain rfl : i = j := hij
    have hk : (0 : ℝ) < minimalPeriod succ (r i) := Nat.cast_pos.2 (minimalPeriod_pos succ (r i))
    rw [div_eq_iff hk.ne', add_mul, div_mul_cancel₀ _ hk.ne'] at hz
    have hz' : ((m' : ℕ) : ℤ) = (m : ℕ) + z * minimalPeriod succ (r i) := by
      have : ((m' : ℕ) : ℝ) = (m : ℕ) + z * minimalPeriod succ (r i) := by linarith
      exact_mod_cast this
    have h1 := m.2
    have h2 := m'.2
    obtain rfl : z = 0 := by
      by_contra hz0
      rcases lt_or_gt_of_ne hz0 with hlt | hlt <;> nlinarith
    simp only [zero_mul, add_zero, Nat.cast_inj] at hz'
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hz'.symm))
  · have hy : P y (s, 1 / 2) ∈ L₀.support := by
      show P y (s, 1 / 2) ∈ ⋃ i, range fun t => loop succ P (r i) (s, t)
      rw [hsupp s]; exact mem_iUnion.2 ⟨y, 1 / 2, by norm_num, rfl⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hy
    set k := minimalPeriod succ (r i)
    obtain ⟨hxy, -⟩ := h.injective s _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (1 / 2)
      ⟨by norm_num, by norm_num⟩ (congrArg Bundle.TotalSpace.proj ht)
    refine ⟨⟨i, ⟨(⌊(k : ℝ) * t⌋ % (k : ℤ)).toNat, ?_⟩⟩, ?_⟩
    · have hk : (0 : ℤ) < k := by exact_mod_cast minimalPeriod_pos succ (r i)
      have := Int.emod_nonneg ⌊(k : ℝ) * t⌋ hk.ne'
      have := Int.emod_lt_of_pos ⌊(k : ℝ) * t⌋ hk
      omega
    · refine Eq.trans ?_ hxy
      show (succ ^ _) (r i) = _
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by
        exact_mod_cast (minimalPeriod_pos succ (r i)).ne'))]
      exact MulAction.zpow_smul_mod_minimalPeriod (a := succ) (b := r i) _

end IsPieceFamily

end Canon
