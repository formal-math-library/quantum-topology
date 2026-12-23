import Canon.Topology.Knot.Braid.WordProblem.Complexity

namespace Computability.RAM.Algorithm

/-- Helper lemma. On the inputs `i` with `P i`, where `f i ≥ c > 0`, a bound `r i ≤ C f i + C`
with one natural constant `C` holds if and only if a bound `r i ≤ k f i` with one positive real
`k` holds. -/
theorem exists_nat_mul_add_iff_exists_pos_mul {ι : Type*} (P : ι → Prop) (r f : ι → ℝ) {c : ℝ}
    (hc : 0 < c) (hf : ∀ i, P i → c ≤ f i) :
    (∃ C : ℕ, ∀ i, P i → r i ≤ C * f i + C) ↔ ∃ k : ℝ, 0 < k ∧ ∀ i, P i → r i ≤ k * f i := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C + C / c + 1, by positivity, fun i hi => ?_⟩
    have hfi := hf i hi
    have hf0 : 0 ≤ f i := hc.le.trans hfi
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have h1 : (C : ℝ) ≤ C / c * f i := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left hfi hC0
    have h2 := hC i hi
    nlinarith
  · rintro ⟨k, -, hk⟩
    refine ⟨⌈k⌉₊, fun i hi => ?_⟩
    have hf0 : 0 ≤ f i := hc.le.trans (hf i hi)
    have h1 : k * f i ≤ ⌈k⌉₊ * f i := mul_le_mul_of_nonneg_right (Nat.le_ceil k) hf0
    have h2 : (0 : ℝ) ≤ ⌈k⌉₊ := Nat.cast_nonneg _
    linarith [hk i hi]

/-- Every encoded input `(n, W)` meets the bound of `MagnitudeBoundedOnArtinWords` at `s = 0`,
with `a = b = 1` and `c = 0`, for every algorithm: before the first step every cell holds `n`,
`|W|`, a letter cell of absolute value at most `n - 1 + 1 = n`, or `0`. The clause is the
library's addition, not a sentence of the source, which assumes only that the braid index `n`
fits in a single computer word.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§4, prose (p. 25). -/
theorem magnitudeBound_at_zero (A : RAM.Algorithm) (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (q : RAM.State)
    (hq : RAM.exec A.program 0
      (RAM.initState (BraidGroup.encodeArtinWord n w)) =
        some q) :
    ∀ i, |q.mem i| ≤ ((1 * (n + w.length + 0) ^ 1 + 0 : ℕ) : ℤ) := by
  intro i
  simp only [RAM.exec, Option.some.injEq] at hq
  subst hq
  change |(BraidGroup.encodeArtinWord n w).getD i 0| ≤ _
  have hbd : ∀ x ∈ BraidGroup.encodeArtinWord n w, |x| ≤ ((n + w.length : ℕ) : ℤ) := by
    intro x hx
    simp only [BraidGroup.encodeArtinWord, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨⟨a, b⟩, -, rfl⟩
    · rw [abs_le]; constructor <;> push_cast <;> omega
    · rw [abs_le]; constructor <;> push_cast <;> omega
    · have ha : (a : ℕ) + 1 ≤ n := by have := a.isLt; omega
      have ha' : ((a : ℕ) : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast ha
      have hl : (0 : ℤ) ≤ (w.length : ℤ) := by positivity
      have h0 : (0 : ℤ) ≤ ((a : ℕ) : ℤ) := by positivity
      rw [Nat.cast_add]
      cases b
      · show |-(((a : ℕ) : ℤ) + 1)| ≤ (n : ℤ) + w.length
        rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
      · show |((a : ℕ) : ℤ) + 1| ≤ (n : ℤ) + w.length
        rw [abs_of_nonneg (by linarith)]; linarith
  simp only [one_mul, pow_one, add_zero]
  rw [List.getD_eq_getElem?_getD]
  cases hget : (BraidGroup.encodeArtinWord n w)[i]? with
  | none => simp; positivity
  | some x => simpa using hbd x (List.mem_of_getElem? hget)

/-- `MagnitudeBoundedOnArtinWords` is satisfiable: the algorithm with the empty program, valid on
every input, halts at once, and its cells are bounded at `s = 0` as every encoded input is
(`magnitudeBound_at_zero`). The clause is the library's addition, not a sentence of the source,
which assumes only that the braid index `n` fits in a single computer word.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§4, prose (p. 25). -/
theorem exists_magnitudeBoundedOnArtinWords : ∃ A : RAM.Algorithm, A.MagnitudeBoundedOnArtinWords := by
  have stop : ∀ xs, RAM.initState xs ∈ StateTransition.eval (RAM.step [.halt]) (RAM.initState xs) :=
    fun xs => StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, rfl⟩
  refine ⟨⟨[.halt], Set.univ, fun _ _ => True, fun xs _ => Part.dom_iff_mem.mpr ⟨_, stop xs⟩,
    fun xs _ => ?_, fun _ _ => trivial⟩,
    1, 1, 0, fun n w s q hq => ?_⟩
  · rw [Part.get_eq_of_mem (stop xs)]
    rfl
  cases s with
  | succ s =>
    change RAM.exec [.halt] (s + 1) (RAM.initState _) = some q at hq
    rw [RAM.exec, show RAM.step [.halt] (RAM.initState _) = none from rfl] at hq
    simp at hq
  | zero => exact magnitudeBound_at_zero _ n w q hq

/-- Helper lemma. A number of absolute value at most `a x^b + c` has bit length at most
`(a + b + c + 1) (⌊log₂ x⌋ + 1)`. -/
theorem bitLength_le_of_abs_le_mul_pow_add (v : ℤ) (a b c x : ℕ)
    (hv : |v| ≤ ((a * x ^ b + c : ℕ) : ℤ)) :
    v.bitLength ≤ (a + b + c + 1) * (Nat.log 2 x + 1) := by
  set P := 2 ^ (Nat.log 2 x + 1) with hP
  have hxP : x < P := Nat.lt_pow_succ_log_self (by norm_num) x
  have hP2 : 2 ≤ P := by
    rw [hP, pow_succ]
    have := Nat.one_le_two_pow (n := Nat.log 2 x)
    omega
  have ha : a + 1 ≤ P ^ a :=
    (Nat.lt_two_pow_self (n := a)).trans_le (Nat.pow_le_pow_left hP2 a)
  have hc : c + 1 ≤ P ^ c :=
    (Nat.lt_two_pow_self (n := c)).trans_le (Nat.pow_le_pow_left hP2 c)
  have hxb : x ^ b ≤ P ^ b := Nat.pow_le_pow_left hxP.le b
  have hPb : 1 ≤ P ^ b := Nat.one_le_pow _ _ (by omega)
  have hPabc1 : P ^ (a + b) ≤ P ^ (a + b + c) := Nat.pow_le_pow_right (by omega) (by omega)
  have hPabc2 : P ^ c ≤ P ^ (a + b + c) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : a * x ^ b + c < P ^ (a + b + c + 1) := by
    have h1 : a * x ^ b ≤ a * P ^ b := Nat.mul_le_mul_left a hxb
    have h2 : (a + 1) * P ^ b ≤ P ^ a * P ^ b := Nat.mul_le_mul_right _ ha
    have h3 : P ^ (a + b + c + 1) = P ^ (a + b + c) * P := pow_succ P _
    have h4 : P ^ (a + b + c) * 2 ≤ P ^ (a + b + c) * P := Nat.mul_le_mul_left _ hP2
    rw [← pow_add] at h2
    nlinarith
  have hN : v.natAbs ≤ a * x ^ b + c := by
    have : ((v.natAbs : ℕ) : ℤ) ≤ ((a * x ^ b + c : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; exact hv
    exact_mod_cast this
  have hpow : 2 ^ ((a + b + c + 1) * (Nat.log 2 x + 1)) = P ^ (a + b + c + 1) := by
    rw [hP, ← pow_mul, mul_comm]
  unfold Int.bitLength
  split_ifs with h0
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · rw [Nat.size_le, hpow]
    exact hN.trans_lt hlt

/-- Helper lemma. A number of bit length at most `k (⌊log₂ x⌋ + 1)` has absolute value at most
`2^k 2^k x^k + 2^k`. -/
theorem abs_le_of_bitLength_le_mul_log (v : ℤ) (k x : ℕ)
    (hv : v.bitLength ≤ k * (Nat.log 2 x + 1)) :
    |v| ≤ ((2 ^ k * 2 ^ k * x ^ k + 2 ^ k : ℕ) : ℤ) := by
  have hlt : v.natAbs < 2 ^ (k * (Nat.log 2 x + 1)) := by
    by_cases h0 : v = 0
    · rw [h0]; simp
    · rw [Int.bitLength_of_ne_zero h0, Nat.size_le] at hv
      exact hv
  have hL : 2 ^ Nat.log 2 x ≤ x + 1 := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (Nat.pow_log_le_self 2 hx).trans (Nat.le_succ x)
  have hx1 : (x + 1) ^ k ≤ 2 ^ k * x ^ k + 1 := by
    by_cases hx : x = 0
    · subst hx
      rcases k with _ | k <;> simp
    · calc (x + 1) ^ k ≤ (2 * x) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 2 ^ k * x ^ k := mul_pow 2 x k
        _ ≤ 2 ^ k * x ^ k + 1 := Nat.le_succ _
  have hpow : 2 ^ (k * (Nat.log 2 x + 1)) ≤ 2 ^ k * 2 ^ k * x ^ k + 2 ^ k := by
    calc 2 ^ (k * (Nat.log 2 x + 1)) = (2 * 2 ^ Nat.log 2 x) ^ k := by
          rw [mul_comm k, pow_mul, pow_succ, mul_comm]
      _ ≤ (2 * (x + 1)) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hL) k
      _ = 2 ^ k * (x + 1) ^ k := mul_pow 2 (x + 1) k
      _ ≤ 2 ^ k * (2 ^ k * x ^ k + 1) := Nat.mul_le_mul_left _ hx1
      _ = 2 ^ k * 2 ^ k * x ^ k + 2 ^ k := by ring
  have hN : v.natAbs ≤ 2 ^ k * 2 ^ k * x ^ k + 2 ^ k := (hlt.trans_le hpow).le
  rw [← Int.natCast_natAbs]
  exact_mod_cast hN

/-- `MagnitudeBoundedOnArtinWords` holds if and only if there is one natural `k` such that on every
encoded input `(n, W)`, every number stored after `s` executed instructions has bit length
(`Int.bitLength`) at most `k (⌊log₂ (n + |W| + s)⌋ + 1)`. So the clause asks exactly that every
cell fit in a machine word of `O(log (n + |W| + s))` bits. The source assumes only that the braid
index `n` fits in a single computer word; the clause is the library's addition, not a sentence of
the source, and asks this of every stored number, with a word size that grows with
`n + |W| + s`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§4, prose (p. 25). -/
theorem magnitudeBoundedOnArtinWords_iff_exists_bitLength_le (A : RAM.Algorithm) :
    A.MagnitudeBoundedOnArtinWords ↔
      ∃ k : ℕ, ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (s : ℕ) (q : RAM.State),
        RAM.exec A.program s
            (RAM.initState (BraidGroup.encodeArtinWord n w)) =
          some q →
          ∀ i, (q.mem i).bitLength ≤ k * (Nat.log 2 (n + w.length + s) + 1) := by
  constructor
  · rintro ⟨a, b, c, h⟩
    exact ⟨a + b + c + 1, fun n w s q hq i =>
      bitLength_le_of_abs_le_mul_pow_add _ a b c _ (h n w s q hq i)⟩
  · rintro ⟨k, h⟩
    exact ⟨2 ^ k * 2 ^ k, k, 2 ^ k, fun n w s q hq i =>
      abs_le_of_bitLength_le_mul_log _ k _ (h n w s q hq i)⟩

/-- An algorithm whose program is `m[0] ← m[0] · m[0]; IF 0 = 0 GOTO 0`, which squares the cell
holding the braid index again and again, fails `MagnitudeBoundedOnArtinWords`: on `(n, [])` it
stores `n^(2^b)` after `2b` steps, beyond `a (n + 2b)^b + c` for suitable `n`. Under the source's
'uniform cost criterion' each squaring is one step, so without the clause such a program would
compute numbers of exponentially many bits in few steps; the clause is the library's addition, not
a sentence of the source, which assumes only that the braid index `n` fits in a single computer
word.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§4, prose (p. 25). -/
theorem not_magnitudeBoundedOnArtinWords_of_program_eq_squaring (A : RAM.Algorithm)
    (hA : A.program = [.arith .mul (.direct 0) (.cell (.direct 0)) (.cell (.direct 0)),
      .branch .eq (.const 0) (.const 0) 0]) :
    ¬ A.MagnitudeBoundedOnArtinWords := by
  have hsq : ∀ (k : ℕ) (s : RAM.State), s.pc = 0 →
      ∃ q, RAM.exec A.program (2 * k) s = some q ∧ q.mem 0 = s.mem 0 ^ 2 ^ k := by
    intro k
    induction k with
    | zero => intro s _; exact ⟨s, rfl, by simp⟩
    | succ k ih =>
      rintro ⟨pc, m⟩ hs
      simp only at hs
      subst hs
      obtain ⟨q, hq, hq0⟩ := ih ⟨0, Function.update m 0 (m 0 * m 0)⟩ rfl
      refine ⟨q, ?_, ?_⟩
      · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
        simpa [RAM.exec, RAM.step, hA, RAM.Operand.eval, RAM.Dest.addr, RAM.ArithOp.apply] using hq
      · rw [hq0]
        simp only [Function.update_self]
        rw [pow_succ, pow_mul', sq]
  rintro ⟨a, b, c, h⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a * (n + 2 * b) ^ b + c < n ^ 2 ^ b := by
    obtain ⟨K, hK⟩ : ∃ K, K = a * 2 ^ b := ⟨_, rfl⟩
    refine ⟨K + c + 2 * b + 1, ?_⟩
    generalize hn : K + c + 2 * b + 1 = n
    have h1 : n + 2 * b ≤ 2 * n := by omega
    have h4 : 1 ≤ n ^ b := Nat.one_le_pow _ _ (by omega)
    have h5 : c * 1 ≤ c * n ^ b := mul_le_mul_of_nonneg_left h4 (Nat.zero_le c)
    have h6 : a * (n + 2 * b) ^ b ≤ K * n ^ b := by
      calc a * (n + 2 * b) ^ b ≤ a * (2 * n) ^ b :=
            mul_le_mul_of_nonneg_left (Nat.pow_le_pow_left h1 b) (Nat.zero_le a)
        _ = K * n ^ b := by rw [hK, mul_pow, mul_assoc]
    have h7 : (K + c + 1) * n ^ b ≤ n * n ^ b :=
      mul_le_mul_of_nonneg_right (by omega) (Nat.zero_le _)
    have h8 : n * n ^ b ≤ n ^ 2 ^ b := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self (n := b))
    nlinarith
  obtain ⟨q, hq, hq0⟩ := hsq b
    (RAM.initState (BraidGroup.encodeArtinWord n [])) rfl
  have hb := h n [] (2 * b) q hq 0
  rw [hq0] at hb
  change |((n : ℤ)) ^ 2 ^ b| ≤ ((a * (n + 0 + 2 * b) ^ b + c : ℕ) : ℤ) at hb
  rw [abs_of_nonneg (by positivity)] at hb
  have hb' : n ^ 2 ^ b ≤ a * (n + 0 + 2 * b) ^ b + c := by exact_mod_cast hb
  rw [Nat.add_zero] at hb'
  omega

/-- `MagnitudeBoundedOnArtinWords` is not met by every algorithm: the algorithm with the squaring
program `m[0] ← m[0] · m[0]; IF 0 = 0 GOTO 0` and no valid input fails it
(`not_magnitudeBoundedOnArtinWords_of_program_eq_squaring`). The clause is an addition of this
library and is not stated in the source.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§4, prose (p. 25). -/
theorem exists_not_magnitudeBoundedOnArtinWords :
    ∃ A : RAM.Algorithm, ¬ A.MagnitudeBoundedOnArtinWords :=
  ⟨⟨[.arith .mul (.direct 0) (.cell (.direct 0)) (.cell (.direct 0)),
      .branch .eq (.const 0) (.const 0) 0], ∅, fun _ _ => True, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ _ => trivial⟩,
    not_magnitudeBoundedOnArtinWords_of_program_eq_squaring _ rfl⟩

end Computability.RAM.Algorithm
