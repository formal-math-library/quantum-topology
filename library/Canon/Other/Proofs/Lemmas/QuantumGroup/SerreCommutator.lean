import Canon.Other.Proofs.QuantumGroup.Serre
import Canon.Other.Proofs.QuantumGroup.RootDatum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Serre

/-!
# The quantum Serre element commutes with the opposite generators

In any algebra in which `K γ` rescales each `f j` and `[e l, f j]` is a multiple of
`K αⱼ - K (-αⱼ)` for `l = j` and zero otherwise, every quantum Serre element in the `f`'s commutes
with every `e l`. The proof follows the iterated q-commutator and needs no q-binomial identity.
-/

namespace Canon.RootDatum

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)
  {k : Type*} [Field k] (q : kˣ) {A : Type*} [Ring A] [Algebra k A]
  {e f : I → A} {κ : X → A} {c : I → k}

lemma commute_qCommIter
    (hK : ∀ γ j, κ γ * f j =
      ((q ^ (-((D.d j : ℤ) * R.coroot j γ)) : kˣ) : k) • (f j * κ γ))
    (γ : X) (i j : I) : ∀ m : ℕ, κ γ * qCommIter (q ^ D.d i) (D.a i j) (f i) (f j) m =
      ((q ^ (-((m : ℤ) * ((D.d i : ℤ) * R.coroot i γ) + (D.d j : ℤ) * R.coroot j γ)) : kˣ) : k) •
        (qCommIter (q ^ D.d i) (D.a i j) (f i) (f j) m * κ γ)
  | 0 => by simpa using hK γ j
  | m + 1 => by
    have ih := commute_qCommIter hK γ i j m
    have h : ((q ^ (-((D.d i : ℤ) * R.coroot i γ)) : kˣ) : k) *
        ((q ^ (-((m : ℤ) * ((D.d i : ℤ) * R.coroot i γ) + (D.d j : ℤ) * R.coroot j γ)) : kˣ) : k) =
        ((q ^ (-(((m + 1 : ℕ) : ℤ) * ((D.d i : ℤ) * R.coroot i γ) +
          (D.d j : ℤ) * R.coroot j γ)) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
    rw [← h, qCommIter_succ, mul_sub, mul_smul_comm, ← mul_assoc, hK, smul_mul_assoc, mul_assoc,
      ih, ← mul_assoc (κ γ), ih, smul_mul_assoc, mul_assoc _ (κ γ), hK, sub_mul, smul_mul_assoc]
    simp only [mul_smul_comm, smul_smul, smul_sub, mul_assoc]
    module

lemma quantumSerre_commute
    (hK : ∀ γ j, κ γ * f j =
      ((q ^ (-((D.d j : ℤ) * R.coroot j γ)) : kˣ) : k) • (f j * κ γ))
    (hself : ∀ l, e l * f l - f l * e l = c l • (κ (R.root l) - κ (-R.root l)))
    (hne : ∀ l j, l ≠ j → e l * f j = f j * e l) {i j : I} (hij : i ≠ j) (l : I) :
    e l * D.quantumSerre q f i j = D.quantumSerre q f i j * e l := by
  classical
  obtain ⟨n, ha, hr⟩ := D.exists_a_eq_neg hij
  rw [D.quantumSerre_eq_qCommIter q f hij, hr]
  set p : kˣ := q ^ D.d i with hp
  let u : ℕ → A := qCommIter p (D.a i j) (f i) (f j)
  have hu : ∀ m, u (m + 1) =
      f i * u m - ((p ^ (D.a i j + 2 * m) : kˣ) : k) • (u m * f i) := fun m => rfl
  have hKu := fun γ m => R.commute_qCommIter q hK γ i j m
  rw [← sub_eq_zero]
  change e l * u (n + 1) - u (n + 1) * e l = 0
  by_cases hli : l = i
  · subst hli
    let t : ℕ → k := fun m => ((p ^ (D.a l j + 2 * m) : kˣ) : k)
    let t' : ℕ → k := fun m => ((p ^ (-(D.a l j + 2 * m)) : kˣ) : k)
    suffices key : ∀ m, e l * u m - u m * e l =
        (c l * ∑ s ∈ Finset.range m, (t' s - t s)) • (u (m - 1) * κ (R.root l)) by
      have hzero : ∑ s ∈ Finset.range (n + 1), (t' s - t s) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun s hs => ?_
        have := Finset.mem_range.1 hs
        simp only [t, t']
        congr 2
        omega
      rw [key, hzero, mul_zero, zero_smul]
    intro m
    induction m with
    | zero => simp [u, hne l j hij]
    | succ m ih =>
      have hKm : ∀ s : ℤ, κ (s • R.root l) * u m =
          ((p ^ (-s * (D.a l j + 2 * m)) : kˣ) : k) • (u m * κ (s • R.root l)) := by
        intro s
        rw [hKu]
        congr 2
        rw [map_smul, map_smul, R.coroot_root, D.a_self, smul_eq_mul, smul_eq_mul, hp,
          ← zpow_natCast q, ← zpow_mul]
        congr 1
        rw [R.coroot_root, show (D.d j : ℤ) * (s * D.a j l) = s * ((D.d j : ℤ) * D.a j l) by ring,
          ← D.symmetrizable l j]
        ring
      have h₁ : κ (R.root l) * u m = t' m • (u m * κ (R.root l)) := by
        simpa [t'] using hKm 1
      have h₂ : κ (-R.root l) * u m = t m • (u m * κ (-R.root l)) := by
        simpa [t, add_comm] using hKm (-1)
      have h₃ : (∑ s ∈ Finset.range m, (t' s - t s)) •
          (f l * (u (m - 1) * κ (R.root l)) - t m • (u (m - 1) * κ (R.root l) * f l)) =
          (∑ s ∈ Finset.range m, (t' s - t s)) • (u m * κ (R.root l)) := by
        rcases m with _ | m
        · simp
        congr 1
        have : t (m + 1) * ((q ^ (-((D.d l : ℤ) * R.coroot l (R.root l))) : kˣ) : k) = t m := by
          simp only [t, hp, ← Units.val_mul, ← zpow_natCast q (D.d l), ← zpow_mul, ← zpow_add,
            R.coroot_root, D.a_self]
          congr 2
          push_cast
          ring
        rw [Nat.succ_sub_one, mul_assoc (u m), hK, mul_smul_comm, smul_smul, this, hu, sub_mul,
          smul_mul_assoc, mul_assoc (f l), mul_assoc (u m)]
      have hself' : e l * f l = f l * e l + c l • (κ (R.root l) - κ (-R.root l)) := by
        rw [← hself l]; abel
      have ih' : e l * u m = u m * e l +
          (c l * ∑ s ∈ Finset.range m, (t' s - t s)) • (u (m - 1) * κ (R.root l)) := by
        rw [← ih]; abel
      rw [Finset.sum_range_succ, hu, Nat.add_sub_cancel, mul_add (c l), add_smul, mul_smul,
        ← h₃]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hself']
      simp only [add_mul, mul_assoc, ih', hself', sub_mul, mul_sub, mul_add, smul_mul_assoc,
        mul_smul_comm, h₁, h₂]
      simp only [t, t']
      module
  · by_cases hlj : l = j
    · subst hlj
      suffices key : ∀ m, e l * u m - u m * e l = c l •
          ((∏ s ∈ Finset.range m, (1 - ((p ^ (2 * (s : ℤ)) : kˣ) : k))) •
              (f i ^ m * κ (R.root l)) -
            (∏ s ∈ Finset.range m, (1 - ((p ^ (2 * (D.a i l + s)) : kˣ) : k))) •
              (f i ^ m * κ (-R.root l))) by
        rw [key, Finset.prod_eq_zero (i := 0) (by simp) (by simp),
          Finset.prod_eq_zero (i := n) (by simp) (by simp [ha])]
        simp
      intro m
      induction m with
      | zero => simpa [u] using hself l
      | succ m ih =>
        have hk : κ (R.root l) * f i = ((p ^ (-D.a i l) : kˣ) : k) • (f i * κ (R.root l)) := by
          rw [hK, hp, ← zpow_natCast q, ← zpow_mul, R.coroot_root]
          ring_nf
        have hk' : κ (-R.root l) * f i = ((p ^ (D.a i l) : kˣ) : k) • (f i * κ (-R.root l)) := by
          rw [hK, map_neg, R.coroot_root, hp, ← zpow_natCast q, ← zpow_mul]
          ring_nf
        have e₁ : ((p ^ (D.a i l + 2 * m) : kˣ) : k) * ((p ^ (-D.a i l) : kˣ) : k) =
            ((p ^ (2 * (m : ℤ)) : kˣ) : k) := by
          rw [← Units.val_mul, ← zpow_add]; congr 2; ring
        have e₂ : ((p ^ (D.a i l + 2 * m) : kˣ) : k) * ((p ^ (D.a i l) : kˣ) : k) =
            ((p ^ (2 * (D.a i l + m)) : kˣ) : k) := by
          rw [← Units.val_mul, ← zpow_add]; congr 2; ring
        have ih' := sub_eq_iff_eq_add.1 ih
        rw [Finset.prod_range_succ, Finset.prod_range_succ, hu, mul_sub, sub_mul, ← e₁, ← e₂]
        simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hne l i hli, ih']
        simp only [mul_assoc, hne l i hli, ih', mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
          mul_smul_comm, hk, hk', pow_succ, smul_sub, smul_add]
        rw [show f i * (f i ^ m * κ (R.root l)) = f i ^ m * (f i * κ (R.root l)) by
            rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ'],
          show f i * (f i ^ m * κ (-R.root l)) = f i ^ m * (f i * κ (-R.root l)) by
            rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ']]
        module
    · suffices ∀ m, e l * u m = u m * e l by simp [this]
      intro m
      induction m with
      | zero => simpa [u] using hne l j hlj
      | succ m ih =>
        rw [hu, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc (e l), hne l i hli,
          mul_assoc (f i), ih, ← mul_assoc (e l) (u m), ih, mul_assoc (u m) (e l), hne l i hli]
        simp only [mul_assoc]

end Canon.RootDatum
