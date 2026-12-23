import Canon.Other.Proofs.Lemmas.Braid.SeifertModel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LatticeReciprocity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.WeilKernel

/-!
# The vector of a chain

The alternating exponential is moved along a chain by multiplication with the twists to the
framings followed by the Fourier transform over the residues. One step takes the kernel of
`(p, q)` to that of `(c p - q, p)` by the reciprocity of Gauss sums, so a chain gives the kernel of
the first column of its matrix up to a constant, a power of `√r` and `exp (πi κ / r)`.

## Main definitions

* `Canon.chainVector`

## Main results

* `Canon.exists_chainVector_eq`
-/

noncomputable section

open Finset

namespace Canon

/-- The vector of a chain at `r`. -/
def chainVector (m : ℕ) : List ℤ → ℕ → (Fin (m + 1) → ℤ) → ℂ
  | [], r, u => weilKernel 1 0 0 r u
  | c :: cs, r, u => ∑ l : Fin (m + 1) → Fin ((m + 1) * r),
      expPiI (((c : ℚ) * tracelessForm (fun i => (l i : ℤ)) (fun i => (l i : ℤ)) -
        2 * tracelessForm (fun i => (l i : ℤ)) u) / r) * chainVector m cs r fun i => (l i : ℤ)

variable {m : ℕ}

theorem tracelessForm_smul_const_left (c : ℤ) (a b : Fin (m + 1) → ℤ) :
    tracelessForm (a + fun _ => c) b = tracelessForm a b := by
  rw [tracelessForm_add_left, tracelessForm_const, add_zero]

theorem tracelessForm_add_smul_self (s : ℤ) (u v : Fin (m + 1) → ℤ) :
    tracelessForm (u + s • v) (u + s • v) =
      tracelessForm u u + 2 * s * tracelessForm u v + s * s * tracelessForm v v := by
  simp only [tracelessForm_add_left, tracelessForm_add_right, tracelessForm_smul_left,
    tracelessForm_smul_right, tracelessForm_comm v u]
  ring

/-- A translation of all coordinates by `k (m + 1)` is, up to the diagonal, one by a root. -/
theorem smul_natCast_smul_eq_root_add_const (k : ℕ) (b : Fin (m + 1) → ℤ) :
    ∃ (β : Fin (m + 1) → ℤ) (c : ℤ), ∑ i, β i = 0 ∧
      (((m + 1) * k : ℕ) : ℤ) • b = (k : ℤ) • β + fun _ => c := by
  refine ⟨fun i => (m + 1 : ℕ) * b i - ∑ l, b l, (k : ℤ) * ∑ l, b l, ?_, ?_⟩
  · simp [sum_sub_distrib, ← mul_sum, Finset.card_univ]
  · funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    ring

/-- The kernel of a negative pair is that of the positive one up to the sign of the reversal. -/
theorem weilKernel_neg (p : ℕ) (q : ℤ) (r : ℕ) (l : Fin (m + 1) → ℤ) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), (σ.sign : ℂ) * ∑ x : Fin m → Fin p,
      expPiI ((q * tracelessForm (l + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ))
          (l + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ)) +
        2 * tracelessForm (l + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ))
          (staircaseWeight (m + 1) ∘ σ)) / (p * r)) =
      ((Fin.revPerm (n := m + 1)).sign : ℂ) * weilKernel p (-q) 0 r l := by
  rw [weilKernel, mul_sum, ← Equiv.sum_comp (Equiv.mulLeft Fin.revPerm)]
  refine sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, mul_assoc]
  congr 1
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have e : staircaseWeight (m + 1) ∘ ⇑((Fin.revPerm : Equiv.Perm (Fin (m + 1))) * σ) =
      -(staircaseWeight (m + 1) ∘ σ) + fun _ => (m : ℤ) := by
    funext i
    have hi := (σ i).isLt
    simp only [staircaseWeight, Function.comp_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply,
      Fin.val_rev, Pi.add_apply, Pi.neg_apply]
    omega
  rw [weilWave, e, tracelessForm_comm _ (-(_ ∘ _) + fun _ => (m : ℤ)),
    tracelessForm_smul_const_left, tracelessForm_neg_left, tracelessForm_comm (_ ∘ ⇑σ)]
  congr 1
  push_cast
  ring

/-- One step of a chain on the kernel of `(p, q)`. -/
theorem exists_chainStep {p : ℕ} (hp : 0 < p) (q c : ℤ) (hP : c * p - q ≠ 0) :
    ∃ (C : ℂ) (κ : ℚ), C ≠ 0 ∧ ∀ (r : ℕ), 0 < r → ∀ μ : Fin (m + 1) → ℤ,
      ∑ l : Fin (m + 1) → Fin ((m + 1) * r), expPiI (((c : ℚ) *
          tracelessForm (fun i => (l i : ℤ)) (fun i => (l i : ℤ)) -
            2 * tracelessForm (fun i => (l i : ℤ)) μ) / r) *
        weilKernel p q 0 r (fun i => (l i : ℤ)) =
      C * (Real.sqrt r : ℂ) ^ (m + 2) * expPiI (κ / r) *
        weilKernel (c * p - q).natAbs ((c * p - q).sign * p) 0 r μ := by
  set P := c * (p : ℤ) - q with hPdef
  set δ := staircaseWeight (m + 1)
  set K : ℂ := ((m + 1 : ℕ) : ℂ) ^ m * (Real.sqrt (m + 1 : ℕ) : ℂ) /
    (Real.sqrt P.natAbs : ℂ) ^ m * Complex.exp (Real.pi * Complex.I / 4 * (P.sign * m : ℤ)) with hK
  have hKne : K ≠ 0 := by
    have h1 : (0 : ℝ) < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.succ_pos m)
    have h2 : (0 : ℝ) < Real.sqrt P.natAbs :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (Int.natAbs_pos.2 hP))
    exact mul_ne_zero (div_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero m))
      (by exact_mod_cast h1.ne')) (pow_ne_zero _ (by exact_mod_cast h2.ne')))
      (Complex.exp_ne_zero _)
  set ε : ℂ := if 0 < P then 1 else ((Fin.revPerm (n := m + 1)).sign : ℂ)
  have hε : ε ≠ 0 := by
    simp only [ε]
    split_ifs
    · exact one_ne_zero
    · exact Int.cast_ne_zero.2 (Units.ne_zero _)
  refine ⟨ε * K * (Real.sqrt p : ℂ) ^ (m + 2) / p, -(tracelessForm δ δ / ((P : ℚ) * p)),
    div_ne_zero (mul_ne_zero (mul_ne_zero hε hKne) (pow_ne_zero _ (by
      exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.2 hp)).ne'))) (Nat.cast_ne_zero.2 hp.ne'),
    fun r hr μ => ?_⟩
  set e : (Fin (m + 1) → ℤ) → ℂ := fun l =>
    expPiI (((c : ℚ) * tracelessForm l l - 2 * tracelessForm l μ) / r)
  have he : ∀ l v, ∑ i, v i = 0 → e (l + (r : ℤ) • v) = e l := fun l v hv => by
    obtain ⟨k, hk⟩ := exists_tracelessForm_self_eq_two_mul hv
    refine expPiI_eq_of_sub (c * (∑ i, l i * v i) + c * r * k - ∑ i, μ i * v i) ?_
    rw [tracelessForm_add_smul_self, tracelessForm_add_left, tracelessForm_smul_left,
      tracelessForm_comm v μ, hk, tracelessForm_of_sum_eq_zero l hv,
      tracelessForm_of_sum_eq_zero μ hv]
    push_cast
    field_simp
    ring
  set g : Equiv.Perm (Fin (m + 1)) → (Fin (m + 1) → ℤ) → ℂ := fun σ l =>
    expPiI (((P : ℚ) * tracelessForm l l - 2 * tracelessForm l ((p : ℤ) • μ + δ ∘ σ)) /
      ((p * r : ℕ) : ℚ))
  have heg : ∀ (σ : Equiv.Perm (Fin (m + 1))) l v, ∑ i, v i = 0 →
      e l * weilWave p q r (l + (r : ℤ) • v) (δ ∘ σ) = g σ (l + (r : ℤ) • v) := fun σ l v hv => by
    rw [← he l v hv, weilWave, ← AddChar.map_add_eq_mul]
    simp only [g, hPdef, tracelessForm_add_right, tracelessForm_smul_right]
    congr 1
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    have : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    push_cast
    field_simp
    ring
  have hgroot : ∀ (σ : Equiv.Perm (Fin (m + 1))) l β, ∑ i, β i = 0 →
      g σ (l + ((p * r : ℕ) : ℤ) • β) = g σ l := fun σ l β hβ => by
    obtain ⟨k, hk⟩ := exists_tracelessForm_self_eq_two_mul hβ
    refine expPiI_eq_of_sub (P * (∑ i, l i * β i) + P * (p * r : ℕ) * k -
      ∑ i, ((p : ℤ) • μ + δ ∘ σ) i * β i) ?_
    set η := (p : ℤ) • μ + δ ∘ ⇑σ
    rw [tracelessForm_add_smul_self, tracelessForm_add_left, tracelessForm_smul_left,
      tracelessForm_comm β η, hk, tracelessForm_of_sum_eq_zero l hβ,
      tracelessForm_of_sum_eq_zero η hβ]
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    have : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    push_cast
    field_simp
    ring
  have hgconst : ∀ (σ : Equiv.Perm (Fin (m + 1))) u c', g σ (u + fun _ => c') = g σ u :=
      fun σ u c' => by
    simp only [g, tracelessForm_smul_const_left, tracelessForm_comm _ (_ + fun _ => c')]
  have hgper : ∀ (σ : Equiv.Perm (Fin (m + 1))) l b,
      g σ (l + (((m + 1) * (p * r) : ℕ) : ℤ) • b) = g σ l := fun σ l b => by
    obtain ⟨β, c', hβ, e'⟩ := smul_natCast_smul_eq_root_add_const (p * r) b
    rw [e', ← add_assoc, hgconst, hgroot σ l β hβ]
  -- the residues of the roots fill the box of side `n r` out to that of side `n p r`
  have hfill : ∀ (σ : Equiv.Perm (Fin (m + 1))),
      ∑ l : Fin (m + 1) → Fin ((m + 1) * r), ∑ x : Fin m → Fin p,
      g σ ((fun i => (l i : ℤ)) + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ)) =
        (p : ℂ)⁻¹ * ∑ l : Fin (m + 1) → Fin ((m + 1) * (p * r)), g σ fun i => (l i : ℤ) := by
    intro σ
    set H : (Fin (m + 1) → ℤ) → ℂ := fun l => ∑ x : Fin m → Fin p,
      g σ (l + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ))
    have hH : ∀ l b, H (l + (((m + 1) * r : ℕ) : ℤ) • b) = H l := fun l b => by
      obtain ⟨β, c', hβ, e'⟩ := smul_natCast_smul_eq_root_add_const r b
      have hper : ∀ v b, ∑ i, b i = 0 →
          g σ (l + (r : ℤ) • (v + (p : ℤ) • b)) = g σ (l + (r : ℤ) • v) := fun v b hb => by
        rw [smul_add, ← add_assoc, smul_smul, ← Nat.cast_mul, mul_comm r p, hgroot σ _ b hb]
      simp only [H]
      refine Eq.trans (sum_congr rfl fun x _ => ?_) ((sum_vectorOfSum_add hp 0 β
        (f := fun v => g σ (l + (r : ℤ) • v)) hper).trans (by rw [hβ, add_zero]))
      rw [e', ← add_assoc, add_right_comm, hgconst, add_assoc, ← smul_add, add_comm β]
    have hbig : ∀ v : Fin (m + 1) → ℤ,
        ∑ l : Fin (m + 1) → Fin ((m + 1) * (p * r)), g σ ((fun i => (l i : ℤ)) + v) =
          ∑ l : Fin (m + 1) → Fin ((m + 1) * (p * r)), g σ fun i => (l i : ℤ) := fun v =>
      sum_box_translate (by positivity) (hgper σ) v
    have h1 : ∑ l : Fin (m + 1) → Fin ((m + 1) * (p * r)), H (fun i => (l i : ℤ)) =
        (p : ℂ) ^ m * ∑ l : Fin (m + 1) → Fin ((m + 1) * (p * r)), g σ fun i => (l i : ℤ) := by
      simp only [H]
      rw [sum_comm, sum_congr rfl fun x _ => hbig _]
      simp
    have h2 : ∑ l : Fin (m + 1) → Fin ((m + 1) * (p * r)), H (fun i => (l i : ℤ)) =
        (p : ℂ) ^ (m + 1) * ∑ l : Fin (m + 1) → Fin ((m + 1) * r), H fun i => (l i : ℤ) := by
      rw [show (m + 1) * (p * r) = p * ((m + 1) * r) by ring]
      exact sum_box_mul hH
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    rw [h1, pow_succ] at h2
    field_simp
    exact (mul_left_cancel₀ (pow_ne_zero m hp') (by linear_combination h2)).symm
  have hwave : ∀ (σ : Equiv.Perm (Fin (m + 1))),
      ∑ l : Fin (m + 1) → Fin ((m + 1) * (p * r)), g σ (fun i => (l i : ℤ)) =
      K * (Real.sqrt p : ℂ) ^ (m + 2) * (Real.sqrt r : ℂ) ^ (m + 2) *
        expPiI (-(tracelessForm δ δ / ((P : ℚ) * p)) / r) *
        ∑ x : Fin m → Fin P.natAbs,
          expPiI (-((p * tracelessForm (μ + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ))
              (μ + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ)) +
            2 * tracelessForm (μ + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ)) (δ ∘ σ)) /
              ((P : ℚ) * r))) := by
    intro σ
    have := sum_tracelessForm_reciprocity (m := m) hP (Nat.mul_pos hp hr) ((p : ℤ) • μ + δ ∘ σ)
    simp only [g]
    rw [this, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p), Complex.ofReal_mul, mul_pow,
      ← hK, ← mul_assoc, mul_assoc _ (expPiI _), mul_sum _ _ (expPiI _)]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    set v := vectorOfSum 0 fun i => (x i : ℤ)
    rw [show (p : ℤ) • μ + δ ∘ ⇑σ + ((p * r : ℕ) : ℤ) • v = (p : ℤ) • (μ + (r : ℤ) • v) + δ ∘ ⇑σ by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring]
    set u := μ + (r : ℤ) • v
    simp only [tracelessForm_add_left, tracelessForm_add_right, tracelessForm_smul_left,
      tracelessForm_smul_right, tracelessForm_comm (δ ∘ ⇑σ) u, tracelessForm_comp_perm]
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    have : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    have : (P : ℚ) ≠ 0 := Int.cast_ne_zero.2 hP
    push_cast
    field_simp
    ring
  calc _ = ∑ σ : Equiv.Perm (Fin (m + 1)), (σ.sign : ℂ) * ∑ l : Fin (m + 1) → Fin ((m + 1) * r),
        ∑ x : Fin m → Fin p,
          g σ ((fun i => (l i : ℤ)) + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ)) := by
        simp only [weilKernel, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => sum_congr rfl fun l _ => sum_congr rfl fun x _ => ?_
        rw [mul_left_comm]
        exact congrArg _ (heg σ _ _ (sum_vectorOfSum _ _))
    _ = (p : ℂ)⁻¹ * K * (Real.sqrt p : ℂ) ^ (m + 2) * (Real.sqrt r : ℂ) ^ (m + 2) *
        expPiI (-(tracelessForm δ δ / ((P : ℚ) * p)) / r) *
          ∑ σ : Equiv.Perm (Fin (m + 1)), (σ.sign : ℂ) * ∑ x : Fin m → Fin P.natAbs,
            expPiI (-((p * tracelessForm (μ + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ))
                (μ + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ)) +
              2 * tracelessForm (μ + (r : ℤ) • vectorOfSum 0 fun i => (x i : ℤ)) (δ ∘ σ)) /
                ((P : ℚ) * r))) := by
        rw [mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        rw [hfill, hwave]
        ring
    _ = _ := by
        have hfin : ∀ t : ℂ, t = ε * weilKernel P.natAbs (P.sign * p) 0 r μ →
            (p : ℂ)⁻¹ * K * (Real.sqrt p : ℂ) ^ (m + 2) * (Real.sqrt r : ℂ) ^ (m + 2) *
              expPiI (-(tracelessForm δ δ / ((P : ℚ) * p)) / r) * t =
            ε * K * (Real.sqrt p : ℂ) ^ (m + 2) / p * (Real.sqrt r : ℂ) ^ (m + 2) *
              expPiI (-(tracelessForm δ δ / ((P : ℚ) * p)) / r) *
                weilKernel P.natAbs (P.sign * p) 0 r μ := fun t ht => by rw [ht]; ring
        refine hfin _ ?_
        rcases lt_or_gt_of_ne hP with hneg | hpos
        · rw [show ε = _ from if_neg (not_lt_of_gt hneg), Int.sign_eq_neg_one_of_neg hneg,
            neg_one_mul]
          rw [← weilKernel_neg]
          refine sum_congr rfl fun σ _ => congrArg _ (sum_congr rfl fun x _ => congrArg _ ?_)
          have hn : (P.natAbs : ℚ) = -(P : ℚ) := by
            rw [Nat.cast_natAbs, abs_of_neg hneg]
            push_cast
            ring
          rw [hn]
          push_cast
          rw [← neg_div, neg_mul, div_neg, ← neg_div]
        · rw [show ε = _ from if_pos hpos, Int.sign_eq_one_of_pos hpos, one_mul, one_mul]
          simp only [weilKernel, weilWave]
          refine sum_congr rfl fun σ _ => congrArg _ (sum_congr rfl fun x _ => congrArg _ ?_)
          rw [Nat.cast_natAbs, abs_of_pos hpos]
          simp [δ]

/-- A chain with nowhere vanishing tail numerators gives the kernel of the first column of its
matrix. -/
theorem exists_chainVector_eq (cs : List ℤ) (h : ∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0) :
    ∃ (C : ℂ) (κ : ℚ), C ≠ 0 ∧ ∀ (r : ℕ), 0 < r → ∀ μ : Fin (m + 1) → ℤ,
      chainVector m cs r μ = C * (Real.sqrt r : ℂ) ^ ((m + 2) * cs.length) * expPiI (κ / r) *
        weilKernel (chainMatrix cs 0 0).natAbs
          ((chainMatrix cs 0 0).sign * chainMatrix cs 1 0) 0 r μ := by
  induction cs with
  | nil => exact ⟨1, 0, one_ne_zero, fun r _ μ => by simp [chainVector, chainMatrix]⟩
  | cons c cs ih =>
    have ht : ∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0 := fun t ht =>
      h t (ht.trans (List.suffix_cons c cs))
    obtain ⟨C, κ, hC, hv⟩ := ih ht
    set P := chainMatrix cs 0 0
    set Q := chainMatrix cs 1 0
    have h0 : chainMatrix (c :: cs) 0 0 = c * P - Q ∧ chainMatrix (c :: cs) 1 0 = P := by
      simp [chainMatrix, P, Q, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    have hP : P ≠ 0 := ht cs List.suffix_rfl
    have hP' : c * P - Q ≠ 0 := h0.1 ▸ h (c :: cs) List.suffix_rfl
    have hs : c * (P.natAbs : ℤ) - P.sign * Q = P.sign * (c * P - Q) := by
      rw [mul_sub, mul_left_comm, Int.sign_mul_self_eq_natAbs]
    have hne : c * (P.natAbs : ℤ) - P.sign * Q ≠ 0 := by
      rw [hs]
      exact mul_ne_zero (by simp [Int.sign_eq_zero_iff_zero, hP]) hP'
    obtain ⟨C', κ', hC', hstep⟩ :=
      exists_chainStep (m := m) (Int.natAbs_pos.2 hP) (P.sign * Q) c hne
    refine ⟨C' * C, κ' + κ, mul_ne_zero hC' hC, fun r hr μ => ?_⟩
    have e1 : (c * (P.natAbs : ℤ) - P.sign * Q).natAbs = (c * P - Q).natAbs := by
      rw [hs, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hP, one_mul]
    have e2 : (c * (P.natAbs : ℤ) - P.sign * Q).sign * P.natAbs = (c * P - Q).sign * P := by
      rw [hs, Int.sign_mul, Int.sign_sign, mul_assoc, mul_left_comm, mul_comm P.sign]
      rw [← Int.sign_mul_self_eq_natAbs]
      ring_nf
      rcases lt_or_gt_of_ne hP with hP | hP
      · simp [Int.sign_eq_neg_one_of_neg hP]
      · simp [Int.sign_eq_one_of_pos hP]
    simp only [chainVector, hv r hr]
    rw [sum_congr rfl fun l _ => mul_left_comm _ _ _, ← mul_sum, hstep r hr μ, e1, e2, h0.1, h0.2,
      List.length_cons, Nat.mul_add_one, pow_add, add_div κ' κ, AddChar.map_add_eq_mul]
    ring

end Canon
