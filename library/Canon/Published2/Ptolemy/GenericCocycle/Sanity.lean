/-
Tests for `Canon.Published2.Ptolemy.GenericCocycle`.
-/
import Canon.Lemmas.Links2.Ptolemy.Minor
import Canon.Ptolemy.BoundaryUnipotent.Sanity
import Canon.Published2.CounterDiagonal.Decomposition.Sanity
import Canon.Published2.Ptolemy.GenericCocycle

/-!
# Tests for generic cocycles on a truncated simplex

* A generic tuple `g₀ N, …, g_k N` of cosets determines a generic cocycle: with `x` the left factor
  of `gᵢ⁻¹ * gⱼ` the matrix at the end at `i` of the edge `ij` is `gᵢ * x`.
* Every generic cocycle of complex matrices of determinant one is of this kind.
-/

namespace Published2.Ptolemy.Sanity

open CounterDiagonal Matrix

variable {k n : ℕ}

/-- A linear relation between the columns in a minor that is not zero is trivial. -/
theorem eq_zero_of_minor_ne_zero {K : Type*} [Field K] {A : Fin (k + 1) → Matrix (Fin n) (Fin n) K}
    {t : Fin (k + 1) → ℕ} {ht : ∑ i, t i = n} (h : minor A t ht ≠ 0) {v : Fin (k + 1) → Fin n → K}
    (h0 : ∀ i (c : Fin n), t i ≤ c → v i c = 0) (h1 : ∑ i, A i *ᵥ v i = 0) : v = 0 := by
  have hle (i) : t i ≤ n :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ht.le
  set e : Fin n ≃ (i : Fin (k + 1)) × Fin (t i) :=
    (finCongr ht.symm).trans finSigmaFinEquiv.symm with he
  have h2 : (fun j => v (e j).1 (Fin.castLE (hle _) (e j).2)) = 0 := by
    refine eq_zero_of_mulVec_eq_zero h (funext fun r => Eq.trans ?_ (congrFun h1 r))
    refine (Equiv.sum_comp e fun x => A x.1 r (Fin.castLE (hle _) x.2) *
      v x.1 (Fin.castLE (hle _) x.2)).trans ?_
    rw [Fintype.sum_sigma, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec, dotProduct, CounterDiagonal.Sanity.sum_castLE (hle i) _ _ _ fun c => rfl]
    intro c hc
    rw [h0 i c hc, mul_zero]
  ext i c
  by_cases hc : t i ≤ c
  · exact h0 i c hc
  · obtain ⟨j, hj⟩ := e.surjective ⟨i, c, not_le.1 hc⟩
    have := congrFun h2 j
    rw [hj] at this
    exact this

/-- Representatives of the cosets of a generic tuple differ by generic matrices. -/
theorem isGeneric_inv_mul {g : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ}
    (hg : IsGeneric fun i => (g i : SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n))
    {i j : Fin (k + 1)} (hij : j ≠ i) :
    CounterDiagonal.IsGeneric
      (((g i)⁻¹ * g j : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  intro m hm
  obtain ⟨w', hw', h0⟩ := exists_mulVec_eq_zero_iff.2 hm
  set A : Matrix (Fin n) (Fin n) ℂ := ↑((g i)⁻¹ * g j) with hA
  have hgA : (g i : Matrix (Fin n) (Fin n) ℂ) * A = g j := by
    rw [hA, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  let w : Fin n → ℂ := fun c => if h : (c : ℕ) < n - m then w' ⟨c, h⟩ else 0
  have hb : ∀ r : Fin n, (m : ℕ) ≤ r → (A *ᵥ w) r = 0 := fun r hr => by
    have := congrFun h0 ⟨r - m, by omega⟩
    rw [mulVec, dotProduct, CounterDiagonal.Sanity.sum_castLE (n.sub_le m) (fun c =>
      A r (Fin.castLE (n.sub_le m) c) * w' c)]
    · refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) this
      have hr' : (⟨m + (r - m), by omega⟩ : Fin n) = r := Fin.ext (by simp [hr])
      exact congrArg (fun r => A r (Fin.castLE (n.sub_le m) c) * w' c) hr'.symm
    · intro c hc
      simp [w, not_lt.2 hc]
    · intro c
      simp [w]
  let t : Fin (k + 1) → ℕ := fun l => if l = i then m else if l = j then n - m else 0
  have ht : ∑ l, t l = n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩), Finset.sum_eq_zero]
    · simp [t, hij]
    · intro l hl
      rw [Finset.mem_erase, Finset.mem_erase] at hl
      simp [t, hl.1, hl.2.1]
  have hmin := hg t ht
  rw [coordinate_mk] at hmin
  have hv := eq_zero_of_minor_ne_zero hmin
    (v := fun l => if l = i then -(A *ᵥ w) else if l = j then w else 0) (fun l c hc => ?_) ?_
  · refine hw' (funext fun c => ?_)
    have := congrFun (congrFun hv j) (Fin.castLE (n.sub_le m) c)
    simpa [hij, w] using this
  · by_cases h₁ : l = i
    · have hc' : (m : ℕ) ≤ c := by simpa [t, h₁] using hc
      simp [h₁, hb c hc']
    by_cases h₂ : l = j
    · have hc' : n - m ≤ (c : ℕ) := by simpa [t, h₂, hij] using hc
      simp [h₂, hij, w, not_lt.2 hc']
    · simp [h₁, h₂]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩), Finset.sum_eq_zero]
    · simp [hij, mulVec_neg, mulVec_mulVec, hgA]
    · intro l hl
      rw [Finset.mem_erase, Finset.mem_erase] at hl
      simp [hl.1, hl.2.1]

/-- If a minor is zero, then there is a linear relation between its columns. -/
theorem exists_relation_of_minor_eq_zero {K : Type*} [Field K]
    {A : Fin (k + 1) → Matrix (Fin n) (Fin n) K} {t : Fin (k + 1) → ℕ} {ht : ∑ i, t i = n}
    (h : minor A t ht = 0) : ∃ v : Fin (k + 1) → Fin n → K, v ≠ 0 ∧
      (∀ i (c : Fin n), t i ≤ c → v i c = 0) ∧ ∑ i, A i *ᵥ v i = 0 := by
  have hle (i) : t i ≤ n :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ht.le
  set e : Fin n ≃ (i : Fin (k + 1)) × Fin (t i) :=
    (finCongr ht.symm).trans finSigmaFinEquiv.symm with he
  obtain ⟨u, hu, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  have hv : ∀ x : (i : Fin (k + 1)) × Fin (t i),
      (if h : (Fin.castLE (hle x.1) x.2 : ℕ) < t x.1 then u (e.symm ⟨x.1, _, h⟩) else 0) =
        u (e.symm x) := fun x => dif_pos x.2.2
  refine ⟨fun i c => if h : (c : ℕ) < t i then u (e.symm ⟨i, c, h⟩) else 0, fun h1 => hu ?_,
    fun i c hc => dif_neg (not_lt.2 hc), ?_⟩
  · ext j
    have := congrFun (congrFun h1 (e j).1) (Fin.castLE (hle _) (e j).2)
    rwa [hv, e.symm_apply_apply] at this
  · ext r
    have h3 : ∑ x : (i : Fin (k + 1)) × Fin (t i), A x.1 r (Fin.castLE (hle x.1) x.2) *
        u (e.symm x) = 0 := by
      rw [← Equiv.sum_comp e]
      simp only [e.symm_apply_apply]
      exact congrFun h0 r
    rw [Fintype.sum_sigma] at h3
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h3
    rw [mulVec, dotProduct, CounterDiagonal.Sanity.sum_castLE (hle i)
      fun c => A i r (Fin.castLE (hle i) c) * u (e.symm ⟨i, c⟩)]
    · intro c hc
      simp [not_lt.2 hc]
    · intro c
      exact congrArg _ (hv ⟨i, c⟩)

/-- A matrix is generic if and only if the Ptolemy coordinates of its coset, together with that of
the identity, are not zero. -/
theorem isGeneric_pair_iff (A : SpecialLinearGroup (Fin n) ℂ) :
    IsGeneric (k := 1) (fun i => ((![1, A] i : SpecialLinearGroup (Fin n) ℂ) :
      SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n)) ↔
      CounterDiagonal.IsGeneric (A : Matrix (Fin n) (Fin n) ℂ) := by
  constructor
  · intro h
    simpa using isGeneric_inv_mul h (i := 0) (j := 1) (by decide)
  · intro hA t ht h
    rw [coordinate_mk] at h
    obtain ⟨v, hv, h0, h1⟩ := exists_relation_of_minor_eq_zero h
    rw [Fin.sum_univ_two] at h1 ht
    have h1' : v 0 + (A : Matrix (Fin n) (Fin n) ℂ) *ᵥ v 1 = 0 := by simpa using h1
    have h2 : v 1 = 0 := by
      by_cases hn : t 0 < n
      · refine CounterDiagonal.Sanity.eq_zero_of_mulVec hA ⟨t 0, hn⟩
          (fun c hc => h0 1 c (by simp at hc; omega)) fun r hr => ?_
        have := congrFun h1' r
        rwa [Pi.add_apply, h0 0 r hr, zero_add] at this
      · exact funext fun c => h0 1 c (by omega)
    rw [h2, mulVec_zero, add_zero] at h1'
    exact hv (funext (Fin.forall_fin_two.2 ⟨h1', h2⟩))

/-- The two factors in the counter-diagonal form of a generic matrix are the left factors of the
matrix and of its inverse. -/
theorem exists_mul_leftFactor {K : Type*} [Field K] {A B : Matrix (Fin n) (Fin n) K}
    (hA : CounterDiagonal.IsGeneric A) (hB : CounterDiagonal.IsGeneric B) (hBA : B * A = 1) :
    ∃ q, IsCounterDiagonal q ∧ A * leftFactor B = leftFactor A * q := by
  obtain ⟨y, q, hy, hy', hq, h⟩ := CounterDiagonal.Sanity.exists_isCounterDiagonal hA
  have hy1 : y.det = 1 := by
    rw [det_of_isUpperTriangular hy]
    exact Finset.prod_eq_one fun i _ => hy' i
  have hA0 : A.det ≠ 0 := fun h0 => by
    have := congrArg det hBA
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  have hq0 : q.det ≠ 0 := fun h0 => by
    have := congrArg det h
    rw [det_mul, det_mul, h0, mul_zero, hy1, mul_one] at this
    exact hA0 this
  have hne : ∀ i, q i i.rev ≠ 0 := fun i hi => hq0 <| det_eq_zero_of_row_eq_zero i fun j => by
    by_cases hj : j = i.rev
    · rw [hj, hi]
    · exact hq i j hj
  let q' : Matrix (Fin n) (Fin n) K := .of fun i j => if j = i.rev then (q j i)⁻¹ else 0
  have hqq' : q * q' = 1 := by
    ext i j
    rw [mul_apply, Finset.sum_eq_single i.rev]
    · by_cases hij : j = i
      · subst hij
        simp [q', hne]
      · simp [q', hij, Ne.symm hij]
    · intro l _ hl
      rw [hq i l hl, zero_mul]
    · simp
  refine ⟨q, hq, ?_⟩
  rw [← CounterDiagonal.Sanity.eq_leftFactor (x := y) (y := leftFactor A) (q := q') hB hy hy'
    (CounterDiagonal.Sanity.isUpperTriangular_leftFactor A)
    (CounterDiagonal.Sanity.leftFactor_self hA) (fun i j hij => by simp [q', hij]), h]
  calc B * leftFactor A = B * (leftFactor A * q) * q' := by rw [mul_assoc, mul_assoc, hqq', mul_one]
    _ = y * q' := by rw [← h, ← mul_assoc, hBA, one_mul]

/-- **The cocycle of a generic tuple.** The generic cocycles of complex matrices of determinant one
are those that the source attaches to generic tuples `g₀ N, …, g_k N`: the matrix at the end at `i`
of the edge between `i` and `j` is the product of `gᵢ` with the left factor of `gᵢ⁻¹ * gⱼ`. -/
theorem isGenericCocycle_iff
    (F : Fin (k + 2) → Fin (k + 2) → SpecialLinearGroup (Fin n) ℂ) :
    IsGenericCocycle (k := k + 1) (fun i j => (F i j : Matrix (Fin n) (Fin n) ℂ)) ↔
      ∃ g : Fin (k + 2) → SpecialLinearGroup (Fin n) ℂ,
        IsGeneric (k := k + 1)
          (fun i => (g i : SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n)) ∧
        ∀ i j, j ≠ i → (F i j : Matrix (Fin n) (Fin n) ℂ) = g i * leftFactor
          (((g i)⁻¹ * g j : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  have hinv : ∀ a : SpecialLinearGroup (Fin n) ℂ,
      ((a⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * a = 1 := fun a => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  constructor
  · intro h
    have hs : ∀ i : Fin (k + 2), (if i = 0 then 1 else 0) ≠ i := fun i => by
      split_ifs with hi
      · rw [hi]
        exact one_ne_zero
      · exact Ne.symm hi
    let g : Fin (k + 2) → SpecialLinearGroup (Fin n) ℂ := fun i => F i (if i = 0 then 1 else 0)
    have hg : IsGeneric (k := k + 1)
        (fun i => (g i : SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n)) := by
      intro t ht
      rw [coordinate_mk]
      exact (h.isUnit_minor _ hs t ht).ne_zero
    refine ⟨g, hg, fun i j hij => ?_⟩
    obtain ⟨u, hu, hu', hFu⟩ := h.exists_unipotent i _ j (hs i) hij
    obtain ⟨v, hv, hv', hFv⟩ := h.exists_unipotent j _ i (hs j) hij.symm
    obtain ⟨q, hq, hFq⟩ := h.exists_isCounterDiagonal i j hij
    rw [← CounterDiagonal.Sanity.eq_leftFactor (isGeneric_inv_mul hg hij) hu hu' hv hv' hq]
    · exact hFu
    · rw [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
      refine (congrArg _ (hFv.symm.trans hFq)).trans ?_
      rw [hFu, ← mul_assoc, ← mul_assoc, hinv, one_mul]
  · rintro ⟨g, hg, hF⟩
    have hN : ∀ i j, j ≠ i → (g i)⁻¹ * F i j ∈ Ptolemy.unipotentSubgroup n := fun i j hij => by
      rw [_root_.Ptolemy.Sanity.mem_unipotentSubgroup_iff, Matrix.SpecialLinearGroup.coe_mul,
        hF i j hij, ← mul_assoc, hinv, one_mul]
      exact ⟨fun a b hab => CounterDiagonal.Sanity.isUpperTriangular_leftFactor _ hab,
        CounterDiagonal.Sanity.leftFactor_self (isGeneric_inv_mul hg hij)⟩
    refine ⟨fun i j l hij hil => ?_, fun i j hij => ?_, fun s hs t ht => ?_⟩
    · have := mul_mem (inv_mem (hN i j hij)) (hN i l hil)
      rw [_root_.Ptolemy.Sanity.mem_unipotentSubgroup_iff] at this
      refine ⟨_, fun a b hab => this.1 a b hab, this.2, ?_⟩
      rw [← Matrix.SpecialLinearGroup.coe_mul]
      exact congrArg _ (by group : F i l = F i j * (((g i)⁻¹ * F i j)⁻¹ * ((g i)⁻¹ * F i l)))
    · obtain ⟨q, hq, h⟩ := exists_mul_leftFactor (isGeneric_inv_mul hg hij)
        (isGeneric_inv_mul hg hij.symm) (by
          rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_one]
          exact congrArg _ (by group : (g j)⁻¹ * g i * ((g i)⁻¹ * g j) = 1))
      refine ⟨q, hq, ?_⟩
      rw [hF i j hij, hF j i hij.symm, mul_assoc, ← h, ← mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    · have h1 : (fun i => (F i (s i) : Matrix (Fin n) (Fin n) ℂ)) = fun i => g i * leftFactor
          (((g i)⁻¹ * g (s i) : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
        funext fun i => hF i _ (hs i)
      have h2 := hg t ht
      rw [coordinate_mk] at h2
      rw [h1, minor_mul _ _
        (fun i a b hab => CounterDiagonal.Sanity.isUpperTriangular_leftFactor _ hab)
        fun i => CounterDiagonal.Sanity.leftFactor_self (isGeneric_inv_mul hg (hs i))]
      exact h2.isUnit

/-- The six matrices for the triple of cosets with the first columns `(1, 0)`, `(0, 1)`,
`(1, 1)`. -/
theorem isGenericCocycle_hexagon :
    IsGenericCocycle (k := 2) (n := 2) (R := ℤ) ![![1, !![1, 0; 0, 1], !![1, 1; 0, 1]],
      ![!![0, -1; 1, 0], 1, !![0, -1; 1, -1]], ![!![1, -1; 1, 0], !![1, 0; 1, 1], 1]] := by
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ i j l : Fin 3, j ≠ i → l ≠ i →
      let F : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![![1, !![1, 0; 0, 1], !![1, 1; 0, 1]],
        ![!![0, -1; 1, 0], 1, !![0, -1; 1, -1]], ![!![1, -1; 1, 0], !![1, 0; 1, 1], 1]]
      let u := !![F i j 1 1, -F i j 0 1; -F i j 1 0, F i j 0 0] * F i l
      (∀ a b, b < a → u a b = 0) ∧ (∀ r, u r r = 1) ∧ F i l = F i j * u := by
      decide +kernel
    intro i j l hij hil
    exact ⟨_, fun a b hab => (key i j l hij hil).1 a b hab, (key i j l hij hil).2⟩
  · have key : ∀ i j : Fin 3, j ≠ i →
      let F : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![![1, !![1, 0; 0, 1], !![1, 1; 0, 1]],
        ![!![0, -1; 1, 0], 1, !![0, -1; 1, -1]], ![!![1, -1; 1, 0], !![1, 0; 1, 1], 1]]
      let q := !![F i j 1 1, -F i j 0 1; -F i j 1 0, F i j 0 0] * F j i
      (∀ a b, b ≠ a.rev → q a b = 0) ∧ F j i = F i j * q := by
      decide +kernel
    intro i j hij
    exact ⟨_, (key i j hij).1, (key i j hij).2⟩
  · have key : ∀ (t : Fin 3 → Fin 3) (ht : ∑ i, (t i : ℕ) = 2) (s : Fin 3 → Fin 3),
        (∀ i, s i ≠ i) → ∃ x : Fin 2, minor (k := 2) (n := 2) (R := ℤ) (fun i =>
          ![![1, !![1, 0; 0, 1], !![1, 1; 0, 1]], ![!![0, -1; 1, 0], 1, !![0, -1; 1, -1]],
            ![!![1, -1; 1, 0], !![1, 0; 1, 1], 1]] i (s i)) (fun i => t i) ht = (-1) ^ x.1 := by
      decide +kernel
    intro s hs t ht
    have hle (i) : t i ≤ 2 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ht.le
    obtain ⟨x, hx⟩ := key (fun i => ⟨t i, Nat.lt_succ_of_le (hle i)⟩) ht s hs
    exact hx ▸ (isUnit_one.neg.pow _)

/-- Matrices at the two ends of a short edge that differ by a sign: the label is not in `N`. -/
theorem not_isGenericCocycle_neg :
    ¬ IsGenericCocycle (k := 2) (n := 1) (R := ℤ) fun i j => if i = 0 ∧ j = 1 then -1 else 1 :=
  fun h => by
    obtain ⟨u, -, hu, h⟩ := h.exists_unipotent 0 1 2 (by decide) (by decide)
    have := congrFun (congrFun h 0) 0
    simp [mul_apply, hu] at this

/-- Representatives of a generic pair of cosets whose quotient is not counter-diagonal. -/
theorem not_isGenericCocycle_const :
    ¬ IsGenericCocycle (k := 1) (n := 2) (R := ℤ) fun i _ => ![1, !![0, -1; 1, 1]] i := fun h => by
  obtain ⟨q, hq, h⟩ := h.exists_isCounterDiagonal 0 1 (by decide)
  have := congrFun (congrFun h 1) 1
  simp [hq 1 1 (by decide)] at this

/-- Coordinates that are not zero but not units either. -/
theorem not_isGenericCocycle_two :
    ¬ IsGenericCocycle (k := 1) (n := 1) (R := ℤ) fun _ _ => !![2] := fun h => by
  have := h.isUnit_minor ![1, 0] (by decide) ![1, 0] (by decide)
  rw [Int.isUnit_iff] at this
  revert this
  decide +kernel

end Published2.Ptolemy.Sanity
