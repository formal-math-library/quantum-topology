import Canon.Published2.FusionPath
import Canon.Lemmas.RingTheory.TruncatedClebschGordan
import Canon.RingTheory.Sl2VerlindeRing
import Canon.WRT.Colouring
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-!
# Tests for fusion paths
-/

namespace Published2.FusionPath.Sanity

variable {I : Type*} {n : ℕ} (N : I → I → I → ℕ)

/-- The product over a sequence with the right ends vanishes if it is no fusion path. -/
theorem multiplicity_eq_sum [Fintype I] [DecidableEq I] (b : Fin n → I) (d c : I) :
    multiplicity N b d c = ∑ p : Fin (n + 1) → I,
      if p 0 = d ∧ p (Fin.last n) = c then ∏ i : Fin n, N (p i.castSucc) (b i) (p i.succ) else 0 := by
  classical
  unfold multiplicity
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Set.indicator_apply]
  by_cases h : p 0 = d ∧ p (Fin.last n) = c
  · rw [if_pos h]
    by_cases h' : ∀ i : Fin n, N (p i.castSucc) (b i) (p i.succ) ≠ 0
    · exact if_pos ⟨h.1, h.2, h'⟩
    · rw [if_neg fun hp => h' hp.2.2]
      push Not at h'
      obtain ⟨i, hi⟩ := h'
      exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm
  · rw [if_neg h, if_neg fun hp => h ⟨hp.1, hp.2.1⟩]

/-- If no charge is fused with `d`, then `d` stays `d`. -/
theorem multiplicity_zero [DecidableEq I] (b : Fin 0 → I) (d c : I) :
    multiplicity N b d c = if d = c then 1 else 0 := by
  unfold multiplicity
  split_ifs with h
  · have : paths N b d c = {fun _ => d} := by
      ext p
      refine ⟨fun hp => funext fun i => ?_, fun hp => ?_⟩
      · rw [Fin.eq_zero i]
        exact hp.1
      · obtain rfl : p = fun _ => d := hp
        exact ⟨rfl, h, fun i => i.elim0⟩
    rw [this, finsum_mem_singleton, Fin.prod_univ_zero]
  · have : paths N b d c = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p hp =>
      h (hp.1.symm.trans hp.2.1)
    rw [this, finsum_mem_empty]

/-- Fusing `d` with one charge after the other: first with `b₀`, and then the result with the
charges of `b`. -/
theorem multiplicity_cons [Fintype I] (b₀ : I) (b : Fin n → I) (d c : I) :
    multiplicity N (Fin.cons b₀ b : Fin (n + 1) → I) d c =
      ∑ e, N d b₀ e * multiplicity N b e c := by
  classical
  have h : ∀ q : Fin (n + 1) → I, (∑ x, if x = d ∧ q (Fin.last n) = c then
      N x b₀ (q 0) * ∏ i : Fin n, N (q i.castSucc) (b i) (q i.succ) else 0) =
      ∑ e, N d b₀ e * if q 0 = e ∧ q (Fin.last n) = c then
        ∏ i : Fin n, N (q i.castSucc) (b i) (q i.succ) else 0 := by
    intro q
    by_cases hq : q (Fin.last n) = c
    · simp [hq]
    · simp [hq]
  rw [multiplicity_eq_sum, ← (Fin.consEquiv fun _ => I).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [multiplicity_eq_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Eq.trans ?_ (h q)
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ,
    Fin.prod_univ_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]

/-- Fusing with a single charge gives the fusion rules back. -/
theorem multiplicity_one [Fintype I] (b : Fin 1 → I) (d c : I) :
    multiplicity N b d c = N d (b 0) c := by
  classical
  have hb : b = (Fin.cons (b 0) Fin.elim0 : Fin (0 + 1) → I) :=
    funext fun i => by rw [Fin.eq_zero i]; rfl
  rw [hb, multiplicity_cons]
  simp [multiplicity_zero]

/-- If two charges fuse to a third one in at most one way, then the multiplicity is the number of
the fusion paths. -/
theorem multiplicity_eq_ncard (hN : ∀ x y z, N x y z ≤ 1) (b : Fin n → I) (d c : I) :
    multiplicity N b d c = (paths N b d c).ncard := by
  rw [← finsum_one]
  refine finsum_mem_congr rfl fun p hp => Finset.prod_eq_one fun i _ => ?_
  have := hp.2.2 i
  have := hN (p i.castSucc) (b i) (p i.succ)
  omega

/-- In a ring with a basis whose structure constants are the fusion rules, the multiplicity is the
coefficient of `V c` in the product of `V d` and the basis elements of the charges `b i`. -/
theorem repr_mul_prod [Fintype I] {A : Type*} [Ring A] (V : Module.Basis I ℤ A)
    (hV : ∀ x y z, V.repr (V x * V y) z = N x y z) (b : Fin n → I) (d c : I) :
    V.repr (V d * (List.ofFn fun i => V (b i)).prod) c = multiplicity N b d c := by
  classical
  induction n generalizing d with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, mul_one, V.repr_self, Finsupp.single_apply, multiplicity_zero]
    split_ifs <;> rfl
  | succ n ih =>
    have h : V d * V (b 0) = ∑ e, (N d (b 0) e : ℤ) • V e := by
      rw [← V.sum_repr (V d * V (b 0))]
      exact Finset.sum_congr rfl fun e _ => by rw [hV]
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, h, Finset.sum_mul, map_sum,
      Finsupp.finsetSum_apply]
    have hb : b = (Fin.cons (b 0) fun i => b i.succ : Fin (n + 1) → I) := (Fin.cons_self_tail b).symm
    conv_rhs => rw [hb, multiplicity_cons]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_mul_assoc, map_zsmul, Finsupp.smul_apply, ih fun i => b i.succ, smul_eq_mul,
      Nat.cast_mul]

/-- **The Verlinde ring.** At the level `k` of `sl₂` the coefficient of `V c` in the product of
`V d` and the elements `V (b i)` is the number of sequences of colours from `d` to `c` that form
admissible triples with the colours `b i`. -/
theorem repr_mul_prod_verlinde {k : ℕ} {A : Type*} [Ring A] {V : Module.Basis (Fin (k + 1)) ℤ A}
    {dual : Fin (k + 1) → Fin (k + 1)} (h : IsSl2VerlindeRing k V dual)
    (b : Fin n → Fin (k + 1)) (d c : Fin (k + 1)) :
    V.repr (V d * (List.ofFn fun i => V (b i)).prod) c =
      {p : Fin (n + 1) → Fin (k + 1) | p 0 = d ∧ p (Fin.last n) = c ∧
        ∀ i : Fin n, TuraevViro.Admissible (k + 2) (p i.castSucc) (b i) (p i.succ)}.ncard := by
  let N : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → ℕ := fun x y z =>
    if TuraevViro.Admissible (k + 2) x y z then 1 else 0
  have hV : ∀ x y z, V.repr (V x * V y) z = N x y z := by
    intro x y z
    rw [h.2.2 x y, TruncatedClebschGordan.sum_Icc_eq_sum_filter, map_sum, Finsupp.finsetSum_apply]
    simp only [Module.Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and, N, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine if_congr ?_ rfl rfl
    have := x.isLt
    have := y.isLt
    have := z.isLt
    unfold TuraevViro.Admissible
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by omega, by omega, by omega, h3, h1, by omega, h5, by omega⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨h5, by omega, h4, by omega, h7⟩
  rw [repr_mul_prod N V hV, multiplicity_eq_ncard N (fun x y z => by simp only [N]; split_ifs <;> omega)]
  congr 2
  ext p
  simp only [paths, N, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, Set.mem_ofPred_eq]

/-- **Fibonacci numbers.** The Fibonacci fusion rules have two charges, the vacuum `false` and `τ`,
the charge `true`, and `τ` and `τ` fuse to both. -/
def fibonacci (a b c : Bool) : ℕ :=
  if a && b then 1 else if c = (a || b) then 1 else 0

/-- The vacuum and `n` charges `τ` fuse to `τ` in as many ways as the `n`-th Fibonacci number. -/
theorem multiplicity_fibonacci (n : ℕ) :
    multiplicity fibonacci (fun _ : Fin n => true) false true = Nat.fib n ∧
      multiplicity fibonacci (fun _ : Fin n => true) true true = Nat.fib (n + 1) := by
  induction n with
  | zero => simp [multiplicity_zero]
  | succ n ih =>
    have hb : (fun _ : Fin (n + 1) => true) = Fin.cons true fun _ : Fin n => true :=
      (Fin.cons_self_tail _).symm
    rw [hb, multiplicity_cons, multiplicity_cons, Fintype.sum_bool, Fintype.sum_bool, ih.1, ih.2,
      Nat.fib_add_two (n := n)]
    simp [fibonacci, Nat.add_comm]

/-- **Colourings of a comb.** The comb has a spine of `n + 2` edges with one tooth at each of its
`n + 1` vertices.  Its colourings at the level `2 r` with given colours `d` and `c` at the ends of
the spine and `b i` at the teeth are the fusion paths from `d` to `c` of the colours of level
`r`. -/
theorem mem_colourings_comb_iff (r : ℕ) (b : Fin (n + 1) → ℕ) (d c : ℕ)
    (σ : Fin (n + 2) ⊕ Fin (n + 1) → ℕ) :
    σ ∈ WRT.colourings (2 * r)
        (fun i : Fin (n + 1) => ![Sum.inl i.castSucc, Sum.inr i, Sum.inl i.succ])
        (Sum.elim ![Sum.inl 0, Sum.inl (Fin.last (n + 1))] Sum.inr : Fin 2 ⊕ Fin (n + 1) → _)
        (Sum.elim ![d, c] b) ↔
      σ ∘ Sum.inr = b ∧ σ ∘ Sum.inl ∈
        paths (fun x y z => if TuraevViro.Admissible r x y z then 1 else 0) b d c := by
  have hr : WRT.colourLevel (2 * r) = r := by simp [WRT.colourLevel, Nat.not_odd_iff_even]
  have ho : ¬ Odd (2 * r) := by simp [Nat.not_odd_iff_even]
  unfold WRT.colourings paths
  simp only [hr, ho, Set.mem_ofPred_eq, false_imp_iff, and_true, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not, Function.comp_apply, Sum.forall, Fin.forall_fin_two,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨-, h, ⟨h0, h1⟩, hb⟩
    exact ⟨funext hb, h0, h1, fun i => by rw [← hb]; exact h i⟩
  · rintro ⟨rfl, h0, h1, h⟩
    refine ⟨⟨fun a => ?_, fun i => (h i).2.1⟩, fun i => h i, ⟨h0, h1⟩, fun _ => rfl⟩
    induction a using Fin.lastCases with
    | last => exact (h (Fin.last n)).2.2.1
    | cast i => exact (h i).1

end Published2.FusionPath.Sanity
