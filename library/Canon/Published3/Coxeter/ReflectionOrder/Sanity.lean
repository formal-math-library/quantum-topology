import Canon.Published3.Coxeter.ReflectionOrder
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for the order of the reflections along a word

* It is a strict order, total on what comes up along the word.
* The first letter comes first, and a reduced word orders its reflections as they stand in it.
* The roots: the powers of the Coxeter element carry the reflections of the word to the later ones.
* Dihedral groups: `s, s t s, s t s t s, …`, and in the infinite one `t` never comes up.
-/

namespace Published3.Coxeter.ReflectionOrderSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Property. The reflections of an initial piece are among those of the whole word. -/
theorem leftInvSeq_subset {u v : List B} (h : u <+: v) : cs.leftInvSeq u ⊆ cs.leftInvSeq v := by
  rw [List.prefix_iff_eq_take.1 h, cs.leftInvSeq_take]
  exact List.take_subset _ _

/-- Property. Two initial pieces of powers of a word are comparable. -/
theorem prefix_or_prefix {ω u v : List B} {m n : ℕ} (hu : u <+: (List.replicate m ω).flatten)
    (hv : v <+: (List.replicate n ω).flatten) : u <+: v ∨ v <+: u := by
  have h (m n : ℕ) : (List.replicate m ω).flatten <+: (List.replicate (m + n) ω).flatten :=
    ⟨(List.replicate n ω).flatten, by rw [List.replicate_add, List.flatten_append]⟩
  exact List.prefix_or_prefix_of_prefix (hu.trans (h m n))
    (hv.trans (by simpa [Nat.add_comm] using h n m))

/-- Property. No element comes before itself. -/
theorem irrefl (ω : List B) (t : W) : ¬ ComesBefore cs ω t t := fun ⟨_, _, _, h, h'⟩ => h' h

/-- Property. The order is transitive. -/
theorem trans {ω : List B} {t t' t'' : W} (h : ComesBefore cs ω t t')
    (h' : ComesBefore cs ω t' t'') : ComesBefore cs ω t t'' := by
  obtain ⟨m, u, hu, htu, htu'⟩ := h
  obtain ⟨n, v, hv, htv, htv'⟩ := h'
  rcases prefix_or_prefix hu hv with h | h
  · exact ⟨n, v, hv, leftInvSeq_subset cs h htu, htv'⟩
  · exact absurd (leftInvSeq_subset cs h htv) htu'

/-- Property. The order is total on the reflections that come up: of two different elements, one of
which comes up along the word, one comes before the other. -/
theorem total {ω : List B} {t t' : W} {m : ℕ}
    (ht : t ∈ cs.leftInvSeq (List.replicate m ω).flatten) (h : t ≠ t') :
    ComesBefore cs ω t t' ∨ ComesBefore cs ω t' t := by
  classical
  set v := (List.replicate m ω).flatten with hv
  have key {a b : W} (ha : a ∈ cs.leftInvSeq v)
      (hab : (cs.leftInvSeq v).idxOf a < (cs.leftInvSeq v).idxOf b) : ComesBefore cs ω a b := by
    refine ⟨m, v.take ((cs.leftInvSeq v).idxOf a + 1), List.take_prefix _ _, ?_, ?_⟩
    · rw [cs.leftInvSeq_take, List.mem_take_iff_idxOf_lt ha]
      exact Nat.lt_succ_self _
    · rw [cs.leftInvSeq_take]
      intro hb
      rw [List.mem_take_iff_idxOf_lt (List.mem_of_mem_take hb)] at hb
      omega
  rcases lt_trichotomy ((cs.leftInvSeq v).idxOf t) ((cs.leftInvSeq v).idxOf t') with h1 | h1 | h1
  · exact .inl (key ht h1)
  · exact absurd ((List.idxOf_inj ht).1 h1) h
  · have ht' : t' ∈ cs.leftInvSeq v :=
      List.idxOf_lt_length_iff.1 (h1.trans (List.idxOf_lt_length_iff.2 ht))
    exact .inr (key ht' h1)

/-- Value. The first letter comes before everything else. -/
theorem simple_head (i : B) (ω : List B) {t : W} (ht : t ≠ cs.simple i) :
    ComesBefore cs (i :: ω) (cs.simple i) t :=
  ⟨1, [i], by simp, by simp, by simpa using ht⟩

/-- Value. The reflections of a reduced word are ordered as they stand in the word. -/
theorem of_isReduced {ω : List B} (hω : cs.IsReduced ω) {i j : ℕ} (hij : i < j)
    (hj : j < (cs.leftInvSeq ω).length) :
    ComesBefore cs ω (cs.leftInvSeq ω)[i] (cs.leftInvSeq ω)[j] := by
  refine ⟨1, ω.take (i + 1), by simpa using List.take_prefix _ _, ?_, ?_⟩
  · rw [cs.leftInvSeq_take, List.mem_take_iff_getElem]
    exact ⟨i, by omega, rfl⟩
  · rw [cs.leftInvSeq_take, List.mem_take_iff_getElem]
    rintro ⟨k, hk, h⟩
    have := (hω.nodup_leftInvSeq.getElem_inj_iff).1 h
    omega

/-! ### Dihedral groups -/

section Dihedral

variable {D : Type*} [Group D] {N : CoxeterMatrix (Fin 2)} (ds : CoxeterSystem N D)

/-- Property. Two simple reflections `s`, `t` go to two neighbouring reflections of the dihedral
group of the order of `s t`. -/
theorem isLiftable :
    N.IsLiftable (![DihedralGroup.sr 0, DihedralGroup.sr 1] : Fin 2 → DihedralGroup (N 0 1)) := by
  have h : N 1 0 = N 0 1 := N.symmetric _ _
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, DihedralGroup.r_pow]

/-- Property. The reflections `(s t) ^ k s` with different `k` below the order of `s t` are
different, and so are all of them if that order is infinite. -/
theorem pow_mul_ne {j k : ℕ} (hjk : j < k) (hk : N 0 1 = 0 ∨ k < N 0 1) :
    (ds.simple 0 * ds.simple 1) ^ j * ds.simple 0 ≠
      (ds.simple 0 * ds.simple 1) ^ k * ds.simple 0 := by
  intro h
  have h' := congrArg (ds.lift ⟨_, isLiftable⟩) h
  simp only [map_mul, map_pow, CoxeterSystem.lift_apply_simple, Matrix.cons_val_zero,
    Matrix.cons_val_one, DihedralGroup.sr_mul_sr, DihedralGroup.r_pow, DihedralGroup.r_mul_sr,
    DihedralGroup.sr.injEq, sub_zero, one_mul, zero_sub, neg_inj] at h'
  rcases hk with hk | hk
  · rw [hk] at h'
    exact hjk.ne (by exact_mod_cast h')
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hjk.trans hk), Nat.mod_eq_of_lt hk] at h'
    exact hjk.ne h'

/-- Value. The reflections along the word `s t s t ⋯` are `(s t) ^ k s`, for `k = 0, 1, 2, …`. -/
theorem leftInvSeq_pair (m : ℕ) :
    ds.leftInvSeq (List.replicate m [0, 1]).flatten =
      (List.range (2 * m)).map fun k => (ds.simple 0 * ds.simple 1) ^ k * ds.simple 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [List.replicate_succ, List.flatten_cons, List.cons_append, List.cons_append, List.nil_append,
      CoxeterSystem.leftInvSeq, CoxeterSystem.leftInvSeq, ih, h2, List.range_succ_eq_map,
      List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, pow_zero, one_mul, pow_one, MulAut.conj_apply,
      CoxeterSystem.inv_simple, List.cons.injEq, List.map_inj_left, Function.comp_apply, true_and]
    refine fun a _ => ?_
    have e := pow_mul_comm' (ds.simple 0 * ds.simple 1) a
    calc _ = ds.simple 0 * ds.simple 1 * (ds.simple 0 * ds.simple 1) ^ a *
          (ds.simple 0 * ds.simple 1) * ds.simple 0 := by simp only [mul_assoc]
      _ = _ := by rw [← e, ← pow_succ, ← pow_succ]

/-- Value. In a dihedral group the order along `s t` is `s, s t s, s t s t s, …`: that of the
exponents in `(s t) ^ k s`, below the order of `s t`. -/
theorem dihedral {j k : ℕ} (hjk : j < k) (hk : N 0 1 = 0 ∨ k < N 0 1) :
    ComesBefore ds [0, 1] ((ds.simple 0 * ds.simple 1) ^ j * ds.simple 0)
      ((ds.simple 0 * ds.simple 1) ^ k * ds.simple 0) := by
  refine ⟨j + 1, (List.replicate (j + 1) [0, 1]).flatten.take (j + 1), List.take_prefix _ _, ?_, ?_⟩
  all_goals
    rw [ds.leftInvSeq_take, leftInvSeq_pair, ← List.map_take, List.take_range, List.mem_map]
  · exact ⟨j, by simp, rfl⟩
  · rintro ⟨i, hi, h⟩
    have hi' : i < k := by simp at hi; omega
    exact pow_mul_ne ds hi' hk h

/-- Non-example. In the infinite dihedral group the reflection `t` never comes up along the word
`s t`, so it comes before nothing. -/
theorem not_comesBefore (h : N 0 1 = 0) (x : D) : ¬ ComesBefore ds [0, 1] (ds.simple 1) x := by
  rintro ⟨m, u, hu, h1, -⟩
  have h2 := leftInvSeq_subset ds hu h1
  rw [leftInvSeq_pair, List.mem_map] at h2
  obtain ⟨k, -, hk⟩ := h2
  have h' := congrArg (ds.lift ⟨_, isLiftable⟩) hk
  simp only [map_mul, map_pow, CoxeterSystem.lift_apply_simple, Matrix.cons_val_zero,
    Matrix.cons_val_one, DihedralGroup.sr_mul_sr, DihedralGroup.r_pow, DihedralGroup.r_mul_sr,
    DihedralGroup.sr.injEq, sub_zero, one_mul, zero_sub] at h'
  rw [h] at h'
  have h3 : (-(k : ℤ)) = 1 := h'
  omega

end Dihedral

end Published3.Coxeter.ReflectionOrderSanity
