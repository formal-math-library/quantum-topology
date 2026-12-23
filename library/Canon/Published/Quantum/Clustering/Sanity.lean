import Canon.Published.Quantum.Clustering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tests for the clustering of approximate codewords

The weight modulo a space is zero exactly on the space. If all fractions of violated checks are
allowed, the clustering property is a bound on light vectors alone. It makes the distance of the
code large. Approximate codewords cluster in the code with four qubits and the checks `XXXX` and
`ZZZZ`, and in the codes with one `X` check for each qubit; they do not cluster in the repetition
codes, where a long block of ones violates one check.
-/

namespace Published.Quantum.ClusteringSanity

variable {n m m' : ℕ}

/-- The weight modulo a set that is not empty is the weight of some translate. -/
theorem exists_weightModulo_eq {S : Set (Fin n → ZMod 2)} (hS : S.Nonempty) (y : Fin n → ZMod 2) :
    ∃ s ∈ S, weightModulo S y = hammingNorm (y + s) := by
  obtain ⟨s, hs, h⟩ := Nat.sInf_mem (hS.image fun s => hammingNorm (y + s))
  exact ⟨s, hs, h.symm⟩

/-- No translate is lighter. -/
theorem weightModulo_le {S : Set (Fin n → ZMod 2)} {s : Fin n → ZMod 2} (hs : s ∈ S)
    (y : Fin n → ZMod 2) : weightModulo S y ≤ hammingNorm (y + s) :=
  Nat.sInf_le ⟨s, hs, rfl⟩

/-- Modulo a space of vectors, translates by its elements have the same weight. -/
theorem weightModulo_add (S : Submodule (ZMod 2) (Fin n → ZMod 2)) (y : Fin n → ZMod 2)
    {s : Fin n → ZMod 2} (hs : s ∈ S) : weightModulo S (y + s) = weightModulo S y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht, h⟩ := exists_weightModulo_eq ⟨0, S.zero_mem⟩ y
    rw [h, show y + t = y + s + (t - s) by abel]
    exact weightModulo_le (S.sub_mem ht hs) _
  · obtain ⟨t, ht, h⟩ := exists_weightModulo_eq ⟨0, S.zero_mem⟩ (y + s)
    rw [h, add_assoc]
    exact weightModulo_le (S.add_mem hs ht) _

/-- A vector has weight zero modulo a space exactly when it lies in it. -/
theorem weightModulo_eq_zero_iff (S : Submodule (ZMod 2) (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    weightModulo S y = 0 ↔ y ∈ S := by
  constructor
  · intro h
    obtain ⟨t, ht, h'⟩ := exists_weightModulo_eq ⟨0, S.zero_mem⟩ y
    rw [h, eq_comm, hammingNorm_eq_zero, add_eq_zero_iff_eq_neg] at h'
    rw [h']
    exact S.neg_mem ht
  · intro h
    have := weightModulo_le (S := S) (S.neg_mem h) y
    simpa using this

/-- Without violated checks the approximate codewords are the codewords. -/
theorem approximateCodewords_zero {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    approximateCodewords H 0 = {y | H.mulVec y = 0} := by
  ext y
  simp [approximateCodewords]

/-- If all violations are allowed, every vector is an approximate codeword. -/
theorem approximateCodewords_one {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    approximateCodewords H 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  rw [approximateCodewords, Set.mem_ofPred_eq, one_mul]
  exact_mod_cast hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin m)

/-- A form of the clustering property that speaks of light vectors only. If every row of `H'` is in
the kernel of `H` and all fractions `δ` are allowed, then `H` clusters with respect to `H'` exactly
when the weight modulo the rows of `H'` of a vector lighter than `c₂ n` is at most `c₁ n / m` times
the number of checks of `H` that the vector violates. -/
theorem clusters_iff_forall_light (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (H' : Matrix (Fin m') (Fin n) (ZMod 2)) (hH : H * H'.transpose = 0) (hm : 0 < m)
    {c₁ c₂ δ₀ : ℝ} (hc₁ : 0 ≤ c₁) (hδ₀ : 1 < δ₀) :
    Clusters H H' c₁ c₂ δ₀ ↔ ∀ y : Fin n → ZMod 2, (hammingNorm y : ℝ) < c₂ * n →
      (weightModulo (Submodule.span (ZMod 2) (Set.range H'.row)) y : ℝ) ≤
        c₁ * n / m * hammingNorm (H.mulVec y) := by
  set S := Submodule.span (ZMod 2) (Set.range H'.row) with hS
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hker : ∀ s ∈ S, H.mulVec s = 0 := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      ext a
      exact congrFun (congrFun hH a) r
    | zero => exact H.mulVec_zero
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Matrix.mulVec_smul, hx, smul_zero]
  constructor
  · intro h y hy
    have hle : (hammingNorm (H.mulVec y) : ℝ) ≤ m := by
      exact_mod_cast (hammingNorm_le_card_fintype).trans_eq (Fintype.card_fin m)
    rcases h (hammingNorm (H.mulVec y) / m) (by positivity)
      (((div_le_one hm').2 hle).trans_lt hδ₀) y (by
        rw [approximateCodewords, Set.mem_ofPred_eq, div_mul_cancel₀ _ hm'.ne']) with h | h
    · calc _ ≤ _ := h
        _ = _ := by ring
    · have h0 := weightModulo_le (S := S) S.zero_mem y
      rw [add_zero] at h0
      have h0' : (weightModulo (S : Set (Fin n → ZMod 2)) y : ℝ) ≤ hammingNorm y := by
        exact_mod_cast h0
      linarith
  · intro h δ _ _ y hy
    refine or_iff_not_imp_right.2 fun h' => ?_
    rw [not_le] at h'
    obtain ⟨s, hs, he⟩ := exists_weightModulo_eq ⟨0, S.zero_mem⟩ y
    rw [he] at h'
    have := h (y + s) h'
    rw [weightModulo_add S y hs, Matrix.mulVec_add, hker s hs, add_zero] at this
    have hy' : (hammingNorm (H.mulVec y) : ℝ) ≤ δ * m := hy
    calc _ ≤ _ := this
      _ ≤ c₁ * n / m * (δ * m) := by gcongr
      _ = c₁ * δ * n := by field_simp

/-- The distance of a code that clusters approximate codewords is at least `c₂ n`. -/
theorem le_distance (C : _root_.Quantum.CSSCode n m m') {c₁ c₂ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ClustersCodewords C c₁ c₂ δ₀) {d : ℕ} (hd : C.distance ≤ d) : c₂ * n ≤ d := by
  have key : ∀ {k l : ℕ} (H : Matrix (Fin k) (Fin n) (ZMod 2))
      (H' : Matrix (Fin l) (Fin n) (ZMod 2)), Clusters H H' c₁ c₂ δ₀ →
        ∀ v, H.mulVec v = 0 → v ∉ Submodule.span (ZMod 2) (Set.range H'.row) →
          c₂ * n ≤ hammingNorm v := by
    intro k l H H' hc v hv hn
    rcases hc 0 le_rfl hδ₀ v (by simp [approximateCodewords, hv]) with h0 | h0
    · rw [mul_zero, zero_mul] at h0
      refine absurd ((weightModulo_eq_zero_iff _ _).1 ?_) hn
      exact_mod_cast le_antisymm h0 (by simp)
    · have := weightModulo_le (Submodule.span (ZMod 2) (Set.range H'.row)).zero_mem v
      rw [add_zero] at this
      exact h0.trans (by exact_mod_cast this)
  by_contra hlt
  rw [not_le] at hlt
  refine absurd hd (not_le.2 ?_)
  refine lt_of_lt_of_le (ENat.lt_add_one_iff (ENat.natCast_ne_top d) |>.2 le_rfl) ?_
  refine le_iInf₂ fun v hv => ?_
  have : c₂ * n ≤ hammingNorm v := by
    rcases hv with hv | hv
    · exact key _ _ h.1 v hv.1 hv.2
    · exact key _ _ h.2 v hv.1 hv.2
  have h2 : d < hammingNorm v := by exact_mod_cast hlt.trans_le this
  exact_mod_cast h2

/-- The code with four qubits and the checks `XXXX` and `ZZZZ`, which encodes two qubits. -/
def fourQubits : _root_.Quantum.CSSCode 4 1 1 where
  HX := !![1, 1, 1, 1]
  HZ := !![1, 1, 1, 1]
  orthogonal := by decide

/-- Approximate codewords cluster in the code with four qubits: a vector of even weight is a
multiple of the check or has weight two modulo it. -/
theorem clustersCodewords_fourQubits : ClustersCodewords fourQubits 1 (1 / 2) 1 := by
  suffices h : Clusters !![1, 1, 1, 1] !![1, 1, 1, 1] 1 (1 / 2) 1 from ⟨h, h⟩
  intro δ h0 h1 y hy
  have hdec : ∀ y : Fin 4 → ZMod 2, hammingNorm (!![1, 1, 1, 1].mulVec y : Fin 1 → ZMod 2) = 0 →
      (y = 0 ∨ y = 1) ∨ 2 ≤ hammingNorm y ∧ 2 ≤ hammingNorm (y + 1) := by decide
  have hspan : Submodule.span (ZMod 2)
      (Set.range (!![1, 1, 1, 1] : Matrix (Fin 1) (Fin 4) (ZMod 2)).row) =
        Submodule.span (ZMod 2) {1} := by
    rw [Set.range_unique]
    congr 2
    decide
  rw [hspan]
  have hlt : hammingNorm (!![1, 1, 1, 1].mulVec y : Fin 1 → ZMod 2) < 1 := by
    have : (hammingNorm (!![1, 1, 1, 1].mulVec y : Fin 1 → ZMod 2) : ℝ) ≤ δ * (1 : ℕ) := hy
    exact_mod_cast this.trans_lt (show δ * (1 : ℕ) < 1 by simpa using h1)
  rcases hdec y (by omega) with h | h
  · left
    rw [(weightModulo_eq_zero_iff _ y).2]
    · push_cast
      linarith
    · rcases h with rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.mem_span_singleton_self _
  · right
    obtain ⟨s, hs, he⟩ := exists_weightModulo_eq ⟨0, (Submodule.span (ZMod 2) {1}).zero_mem⟩ y
    rw [he]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
    have h2 : 2 ≤ hammingNorm (y + c • 1) := by
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
      · rw [zero_smul, add_zero]
        exact h.1
      · rw [one_smul]
        exact h.2
    norm_num
    exact h2

/-- Copies of one code that clusters form a family that does. -/
theorem isClusteringFamily_fourQubits : IsClusteringFamily fun _ : ℕ => fourQubits :=
  ⟨1, 1 / 2, 1, one_pos, by norm_num, one_pos, fun _ => clustersCodewords_fourQubits⟩

/-- The code with the checks `X` on every single one of `n` qubits and no `Z` checks. -/
def singleChecks (n : ℕ) : _root_.Quantum.CSSCode n n 0 where
  HX := 1
  HZ := 0
  orthogonal := Matrix.mul_zero _

/-- Approximate codewords cluster in this code: a vector that violates few `X` checks is light, and
every vector is a sum of rows of the `X` checks. The two check matrices play different parts. -/
theorem clustersCodewords_singleChecks (n : ℕ) : ClustersCodewords (singleChecks n) 1 1 1 := by
  constructor
  · intro δ h0 _ y _
    left
    rw [(weightModulo_eq_zero_iff _ y).2]
    · push_cast
      positivity
    · have h : y = ∑ i, y i • (1 : Matrix (Fin n) (Fin n) (ZMod 2)).row i := by
        ext j
        simp [Matrix.one_apply]
      rw [h]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro δ _ _ y hy
    left
    have h := weightModulo_le
      (Submodule.span (ZMod 2) (Set.range (singleChecks n).HZ.row)).zero_mem y
    rw [add_zero] at h
    have hy' : (hammingNorm ((1 : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec y) : ℝ) ≤ δ * n := hy
    rw [Matrix.one_mulVec] at hy'
    rw [one_mul]
    exact le_trans (by exact_mod_cast h) hy'

/-- In the repetition code of length four the vector `0011` violates one check out of three, but it
is neither light nor heavy for the constants `1` and `3 / 4`. -/
theorem not_clusters_repetition :
    ¬ Clusters !![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 1] (0 : Matrix (Fin 0) (Fin 4) (ZMod 2))
      1 (3 / 4) (1 / 2) := by
  intro h
  have hD : weightModulo (Submodule.span (ZMod 2)
      (Set.range (0 : Matrix (Fin 0) (Fin 4) (ZMod 2)).row)) ![0, 0, 1, 1] = 2 := by
    rw [Set.range_eq_empty, Submodule.span_empty, weightModulo]
    simpa using (by decide : hammingNorm (![0, 0, 1, 1] : Fin 4 → ZMod 2) = 2)
  have hH : hammingNorm ((!![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 1] :
      Matrix (Fin 3) (Fin 4) (ZMod 2)).mulVec ![0, 0, 1, 1]) = 1 := by decide
  have := h (1 / 3) (by norm_num) (by norm_num) ![0, 0, 1, 1] (by
    rw [approximateCodewords, Set.mem_ofPred_eq, hH]
    norm_num)
  rw [hD] at this
  norm_num at this

/-- The repetition code: the checks compare neighbours in a chain, and there are no `X` checks. -/
def chain (N : ℕ) : _root_.Quantum.CSSCode (N + 1) 0 N where
  HX := 0
  HZ := .of fun i j => if j = i.castSucc ∨ j = i.succ then 1 else 0
  orthogonal := Matrix.zero_mul _

/-- Repetition codes do not cluster: a block of ones at the start of the chain violates one check,
whatever its length. -/
theorem not_isClusteringFamily_chain : ¬ IsClusteringFamily chain := by
  rintro ⟨c₁, c₂, δ₀, hc₁, hc₂, hδ₀, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * c₁)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (k : ℝ) (max (k / c₂) (1 / δ₀)))
  obtain ⟨hkN, hN₂, hN₀⟩ : (k : ℝ) < N ∧ k / c₂ < N ∧ 1 / δ₀ < N := by simpa using hN
  have hk0 : (0 : ℝ) < k := by linarith
  have hN1 : (1 : ℝ) ≤ N := by
    have : 0 < N := by exact_mod_cast hk0.trans hkN
    exact_mod_cast this
  let y : Fin (N + 1) → ZMod 2 := fun j => if (j : ℕ) < k then 1 else 0
  have hy : hammingNorm y = k := by
    have : (Finset.univ.filter fun j => y j ≠ 0) =
        Finset.univ.filter fun j : Fin (N + 1) => (j : ℕ) < k := by
      ext j
      simp [y]
    rw [hammingNorm, this]
    have hk' : k < N := by exact_mod_cast hkN
    rw [Fin.card_filter_val_lt]
    omega
  have hH : hammingNorm ((chain N).HZ.mulVec y) ≤ 1 := by
    rw [hammingNorm, Finset.card_le_one]
    have hi : ∀ i : Fin N, (chain N).HZ.mulVec y i ≠ 0 → (i : ℕ) + 1 = k := by
      intro i hi
      have he : (chain N).HZ.mulVec y i = y i.castSucc + y i.succ := by
        simp only [chain, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter, Finset.filter_or, Finset.filter_eq', Finset.filter_eq',
          if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), Finset.sum_union,
          Finset.sum_singleton, Finset.sum_singleton]
        simp [Fin.castSucc_lt_succ.ne]
      rw [he] at hi
      simp only [y, Fin.val_castSucc, Fin.val_succ] at hi
      by_contra hne
      refine hi ?_
      split_ifs <;> first | omega | decide
    intro a ha b hb
    have h1 := hi a (Finset.mem_filter.1 ha).2
    have h2 := hi b (Finset.mem_filter.1 hb).2
    exact Fin.ext (by omega)
  have hD : weightModulo (Submodule.span (ZMod 2) (Set.range (chain N).HX.row)) y = k := by
    rw [Set.range_eq_empty, Submodule.span_empty, weightModulo]
    simp [hy]
  rcases (h N).1 (1 / N) (by positivity) (by
      rw [div_lt_comm₀ (by linarith) hδ₀]
      exact hN₀) y (by
      rw [approximateCodewords, Set.mem_ofPred_eq, one_div_mul_cancel (by linarith)]
      exact_mod_cast hH) with h' | h'
  · rw [hD] at h'
    have : c₁ * (1 / N) * (N + 1 : ℕ) ≤ 2 * c₁ := by
      push_cast
      rw [mul_assoc, mul_comm 2 c₁]
      gcongr
      rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
      linarith
    linarith
  · rw [hD] at h'
    rw [div_lt_iff₀ hc₂] at hN₂
    push_cast at h'
    nlinarith

end Published.Quantum.ClusteringSanity
