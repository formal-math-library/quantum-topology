/-
Tests for the defining representation of the quantum group of `sl(n)`.
-/
import Canon.RepresentationTheory.QuantumGroup.Forms.DefiningRep
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `QuantumGroup.slDefiningRep`

* The action on the basis: `E_i e_{i+1} = e_i`, `F_i e_i = e_{i+1}` and zero on the other basis
  vectors; `K_i e_i = q e_i`, `K_i e_{i+1} = q⁻¹ e_{i+1}` and `K_i e_j = e_j` otherwise.
* `e_0` is a highest weight vector of weight `ϖ₁`, and the highest weight vectors are its
  multiples.
* Comparison with `sl(n + 1)`: `E_i`, `F_i` act as the Chevalley generators of the Lie algebra do
  on the defining representation, and `K_i` acts on `e_j` by `q` to the eigenvalue of `h_i`; at
  `q = 1` every `K_i` is the identity.
* The formulas determine the representation, and over a field it is irreducible.
* `U_q(sl₃)` at `q = 2` on `ℚ³`, and a line that is not stable in rank `1`.
-/

namespace QuantumGroup.SlDefiningRepSanity

open LieAlgebra.SpecialLinear

universe u

section Ring

variable {k : Type u} [CommRing k] {n : ℕ} (q : kˣ)

/-- The representation on a generator is multiplication by its matrix. -/
theorem slDefiningRep_gen (g : Gen (Fin n)) (v : Fin (n + 1) → k) :
    slDefiningRep n q (UqAt.gen _ _ _ g) v = (slDefiningMatrix q g).mulVec v := by
  simp [slDefiningRep, UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `E_i v = v_{i+1} e_i` for every vector `v`. -/
theorem slDefiningRep_E_apply (i : Fin n) (v : Fin (n + 1) → k) :
    slDefiningRep n q (UqAt.gen _ _ _ (.E i)) v = v i.succ • Pi.single i.castSucc 1 := by
  rw [slDefiningRep_gen, slDefiningMatrix, Matrix.single_mulVec_eq, one_mul]

/-- `F_i v = v_i e_{i+1}` for every vector `v`. -/
theorem slDefiningRep_F_apply (i : Fin n) (v : Fin (n + 1) → k) :
    slDefiningRep n q (UqAt.gen _ _ _ (.F i)) v = v i.castSucc • Pi.single i.succ 1 := by
  rw [slDefiningRep_gen, slDefiningMatrix, Matrix.single_mulVec_eq, one_mul]

/-- `E_i e_{i+1} = e_i`. -/
theorem slDefiningRep_E_succ (i : Fin n) :
    slDefiningRep n q (UqAt.gen _ _ _ (.E i)) (Pi.single i.succ 1) = Pi.single i.castSucc 1 := by
  rw [slDefiningRep_E_apply, Pi.single_eq_same, one_smul]

/-- `E_i e_j = 0` for `j ≠ i + 1`. -/
theorem slDefiningRep_E_of_ne (i : Fin n) {j : Fin (n + 1)} (h : j ≠ i.succ) :
    slDefiningRep n q (UqAt.gen _ _ _ (.E i)) (Pi.single j 1) = 0 := by
  rw [slDefiningRep_E_apply, Pi.single_eq_of_ne h.symm, zero_smul]

/-- `F_i e_i = e_{i+1}`. -/
theorem slDefiningRep_F_castSucc (i : Fin n) :
    slDefiningRep n q (UqAt.gen _ _ _ (.F i)) (Pi.single i.castSucc 1) = Pi.single i.succ 1 := by
  rw [slDefiningRep_F_apply, Pi.single_eq_same, one_smul]

/-- `F_i e_j = 0` for `j ≠ i`. -/
theorem slDefiningRep_F_of_ne (i : Fin n) {j : Fin (n + 1)} (h : j ≠ i.castSucc) :
    slDefiningRep n q (UqAt.gen _ _ _ (.F i)) (Pi.single j 1) = 0 := by
  rw [slDefiningRep_F_apply, Pi.single_eq_of_ne h.symm, zero_smul]

/-- The eigenvalue of `K_i` on `e_i` is `q`. -/
theorem slDefiningWeight_castSucc (i : Fin n) : slDefiningWeight q i i.castSucc = q := by
  have h : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  simp [slDefiningWeight, h]

/-- The eigenvalue of `K_i` on `e_{i+1}` is `q⁻¹`. -/
theorem slDefiningWeight_succ (i : Fin n) : slDefiningWeight q i i.succ = q⁻¹ := by
  have h : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  simp [slDefiningWeight, h]

/-- The eigenvalue of `K_i` on `e_j` is `1` for `j ≠ i, i + 1`. -/
theorem slDefiningWeight_of_ne (i : Fin n) {j : Fin (n + 1)} (h1 : j ≠ i.castSucc)
    (h2 : j ≠ i.succ) : slDefiningWeight q i j = 1 := by
  simp [slDefiningWeight, h1, h2]

/-- `K_i` multiplies the `j`-th coordinate by `slDefiningWeight q i j`, and `K_i⁻¹` by its
inverse. -/
theorem slDefiningRep_K_apply (i : Fin n) (v : Fin (n + 1) → k) (j : Fin (n + 1)) :
    slDefiningRep n q (UqAt.gen _ _ _ (.K i)) v j = (slDefiningWeight q i j : k) * v j ∧
      slDefiningRep n q (UqAt.gen _ _ _ (.Kinv i)) v j =
        ((slDefiningWeight q i j)⁻¹ : kˣ) * v j := by
  constructor <;>
    · rw [slDefiningRep_gen]
      simp [slDefiningMatrix, Matrix.mulVec_diagonal]

/-- `K_i e_i = q e_i`. -/
theorem slDefiningRep_K_castSucc (i : Fin n) :
    slDefiningRep n q (UqAt.gen _ _ _ (.K i)) (Pi.single i.castSucc 1) =
      (q : k) • Pi.single i.castSucc 1 := by
  ext a
  rw [(slDefiningRep_K_apply q i _ a).1]
  by_cases h : a = i.castSucc
  · subst h
    simp [slDefiningWeight_castSucc]
  · simp [Pi.single_eq_of_ne h]

/-- `K_i e_{i+1} = q⁻¹ e_{i+1}`. -/
theorem slDefiningRep_K_succ (i : Fin n) :
    slDefiningRep n q (UqAt.gen _ _ _ (.K i)) (Pi.single i.succ 1) =
      ((q⁻¹ : kˣ) : k) • Pi.single i.succ 1 := by
  ext a
  rw [(slDefiningRep_K_apply q i _ a).1]
  by_cases h : a = i.succ
  · subst h
    simp [slDefiningWeight_succ]
  · simp [Pi.single_eq_of_ne h]

/-- `K_i e_j = e_j` for `j ≠ i, i + 1`. -/
theorem slDefiningRep_K_of_ne (i : Fin n) {j : Fin (n + 1)} (h1 : j ≠ i.castSucc)
    (h2 : j ≠ i.succ) :
    slDefiningRep n q (UqAt.gen _ _ _ (.K i)) (Pi.single j 1) = Pi.single j 1 := by
  ext a
  rw [(slDefiningRep_K_apply q i _ a).1]
  by_cases h : a = j
  · subst h
    simp [slDefiningWeight_of_ne q i h1 h2]
  · simp [Pi.single_eq_of_ne h]

/-- `K_i⁻¹ e_i = q⁻¹ e_i` and `K_i⁻¹ e_{i+1} = q e_{i+1}`. -/
theorem slDefiningRep_Kinv (i : Fin n) :
    slDefiningRep n q (UqAt.gen _ _ _ (.Kinv i)) (Pi.single i.castSucc 1) =
        ((q⁻¹ : kˣ) : k) • Pi.single i.castSucc 1 ∧
      slDefiningRep n q (UqAt.gen _ _ _ (.Kinv i)) (Pi.single i.succ 1) =
        (q : k) • Pi.single i.succ 1 := by
  constructor
  · ext a
    rw [(slDefiningRep_K_apply q i _ a).2]
    by_cases h : a = i.castSucc
    · subst h
      simp [slDefiningWeight_castSucc]
    · simp [Pi.single_eq_of_ne h]
  · ext a
    rw [(slDefiningRep_K_apply q i _ a).2]
    by_cases h : a = i.succ
    · subst h
      simp [slDefiningWeight_succ]
    · simp [Pi.single_eq_of_ne h]

/-- The vector `e_0` is a highest weight vector of weight the first fundamental weight `ϖ₁`:
every `E_i` kills it, `K_0 e_0 = q e_0` and `K_i e_0 = e_0` for `i ≠ 0`. -/
theorem slDefiningRep_highestWeight (i : Fin n) :
    slDefiningRep n q (UqAt.gen _ _ _ (.E i)) (Pi.single 0 1) = 0 ∧
      slDefiningRep n q (UqAt.gen _ _ _ (.K i)) (Pi.single 0 1) =
        ((q ^ (if (i : ℕ) = 0 then 1 else 0 : ℤ) : kˣ) : k) • Pi.single 0 1 := by
  refine ⟨slDefiningRep_E_of_ne q i (Fin.succ_ne_zero i).symm, ?_⟩
  split_ifs with h
  · have hi : (0 : Fin (n + 1)) = i.castSucc := by
      ext
      simp [h]
    rw [hi, slDefiningRep_K_castSucc, zpow_one]
  · rw [slDefiningRep_K_of_ne q i (fun h0 => h (by simpa [Fin.ext_iff] using h0.symm))
      (Fin.succ_ne_zero i).symm, zpow_zero, Units.val_one, one_smul]

/-- The highest weight vectors are the multiples of `e_0`: a vector killed by every `E_i` has
no other coordinate. -/
theorem eq_smul_single_zero_of_E_apply_eq_zero [Nontrivial k] (v : Fin (n + 1) → k)
    (h : ∀ i : Fin n, slDefiningRep n q (UqAt.gen _ _ _ (.E i)) v = 0) :
    v = v 0 • Pi.single 0 1 := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · have := congrFun (h i) i.castSucc
    rw [slDefiningRep_E_apply] at this
    simpa [Fin.succ_ne_zero] using this

/-- The generators `E_i`, `F_i` act as the Chevalley generators `e_i = E_{i,i+1}` and
`f_i = E_{i+1,i}` of the Lie algebra `sl(n + 1)` act in its defining representation, in which
a matrix acts on a column by multiplication. -/
theorem slDefiningRep_E_F_eq_lie (i : Fin n) (v : Fin (n + 1) → k) :
    slDefiningRep n q (UqAt.gen _ _ _ (.E i)) v =
        ⁅single i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne (1 : k), v⁆ ∧
      slDefiningRep n q (UqAt.gen _ _ _ (.F i)) v =
        ⁅single i.succ i.castSucc (Fin.castSucc_lt_succ (i := i)).ne' (1 : k), v⁆ := by
  constructor
  · rw [slDefiningRep_gen]
    rfl
  · rw [slDefiningRep_gen]
    rfl

/-- `K_i` is `q` to the power `h_i`: on each basis vector `e_j` the Cartan element
`h_i = E_{i,i} - E_{i+1,i+1}` of `sl(n + 1)` has an integer eigenvalue `m`, which is `1` for
`j = i`, `-1` for `j = i + 1` and `0` otherwise, and `K_i e_j = q^m e_j`. -/
theorem slDefiningRep_K_eq_zpow_lie (i : Fin n) (j : Fin (n + 1)) :
    ∃ m : ℤ, m = (if j = i.castSucc then 1 else if j = i.succ then -1 else 0) ∧
      ⁅singleSubSingle i.castSucc i.succ (1 : k), (Pi.single j 1 : Fin (n + 1) → k)⁆ =
        m • (Pi.single j 1 : Fin (n + 1) → k) ∧
      slDefiningRep n q (UqAt.gen _ _ _ (.K i)) (Pi.single j 1) =
        ((q ^ m : kˣ) : k) • Pi.single j 1 := by
  refine ⟨_, rfl, ?_, ?_⟩
  · change Matrix.mulVec (singleSubSingle i.castSucc i.succ (1 : k)).val _ = _
    rw [val_singleSubSingle, Matrix.sub_mulVec, Matrix.single_mulVec_eq,
      Matrix.single_mulVec_eq]
    have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    split_ifs with h1 h2
    · subst h1
      simp [hne]
    · subst h2
      simp [hne.symm]
    · simp [Ne.symm h1, Ne.symm h2]
  · have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    split_ifs with h1 h2
    · subst h1
      rw [slDefiningRep_K_castSucc, zpow_one]
    · subst h2
      rw [slDefiningRep_K_succ, zpow_neg_one]
    · rw [slDefiningRep_K_of_ne q i h1 h2, zpow_zero, Units.val_one, one_smul]

/-- At `q = 1` every `K_i` acts as the identity. -/
theorem slDefiningRep_K_one (i : Fin n) (v : Fin (n + 1) → k) :
    slDefiningRep n (1 : kˣ) (UqAt.gen _ _ _ (.K i)) v = v := by
  rw [slDefiningRep_gen]
  ext a
  simp [slDefiningMatrix, slDefiningWeight]

/-- The representation is determined by the formulas of the source: an algebra map to the
endomorphisms of `k^{n + 1}` under which `E_i`, `F_i` act by these formulas and
`K_i e_j = q^(δ_{i,j} - δ_{i+1,j}) e_j` is `slDefiningRep n q`. -/
theorem eq_slDefiningRep (f : UqAt (CartanMatrix.A n) 1 q →ₐ[k] Module.End k (Fin (n + 1) → k))
    (hE : ∀ i v, f (UqAt.gen _ _ _ (.E i)) v = v i.succ • Pi.single i.castSucc 1)
    (hF : ∀ i v, f (UqAt.gen _ _ _ (.F i)) v = v i.castSucc • Pi.single i.succ 1)
    (hK : ∀ i j, f (UqAt.gen _ _ _ (.K i)) (Pi.single j 1) =
      ((q ^ ((if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0) : ℤ) : kˣ) : k) •
        Pi.single j 1) :
    f = slDefiningRep n q := by
  have hKeq : ∀ i, f (UqAt.gen _ _ _ (.K i)) = slDefiningRep n q (UqAt.gen _ _ _ (.K i)) := by
    intro i
    refine (Pi.basisFun k (Fin (n + 1))).ext fun j => ?_
    rw [Pi.basisFun_apply, hK]
    ext a
    rw [(slDefiningRep_K_apply q i _ a).1]
    by_cases h : a = j
    · subst h
      simp [slDefiningWeight]
    · simp [Pi.single_eq_of_ne h]
  have hgen : ∀ g, f (UqAt.gen _ _ _ g) = slDefiningRep n q (UqAt.gen _ _ _ g) := by
    intro g
    cases g with
    | E i => exact LinearMap.ext fun v => by rw [hE, slDefiningRep_E_apply]
    | F i => exact LinearMap.ext fun v => by rw [hF, slDefiningRep_F_apply]
    | K i => exact hKeq i
    | Kinv i =>
      have h1 : UqAt.gen (CartanMatrix.A n) 1 q (.Kinv i) * UqAt.gen _ _ _ (.K i) = 1 := by
        simpa [UqAt.gen] using RingQuot.mkAlgHom_rel k
          (UqAt.Rel.Kinv_K (A := CartanMatrix.A n) (d := 1) (q := q) i)
      have h2 : UqAt.gen (CartanMatrix.A n) 1 q (.K i) * UqAt.gen _ _ _ (.Kinv i) = 1 := by
        simpa [UqAt.gen] using RingQuot.mkAlgHom_rel k
          (UqAt.Rel.K_Kinv (A := CartanMatrix.A n) (d := 1) (q := q) i)
      calc f (UqAt.gen _ _ _ (.Kinv i))
          = f (UqAt.gen _ _ _ (.Kinv i)) * slDefiningRep n q (UqAt.gen _ _ _ (.K i) *
              UqAt.gen _ _ _ (.Kinv i)) := by rw [h2, map_one, mul_one]
        _ = f (UqAt.gen _ _ _ (.Kinv i) * UqAt.gen _ _ _ (.K i)) *
              slDefiningRep n q (UqAt.gen _ _ _ (.Kinv i)) := by
            rw [map_mul, map_mul, hKeq, mul_assoc]
        _ = slDefiningRep n q (UqAt.gen _ _ _ (.Kinv i)) := by rw [h1, map_one, one_mul]
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  exact hgen g

end Ring

section Field

variable {K : Type u} [Field K] {n : ℕ} (q : Kˣ)

/-- Over a field the defining representation is irreducible: a subspace stable under the
quantum group is zero or everything. -/
theorem slDefiningRep_irreducible (W : Submodule K (Fin (n + 1) → K))
    (hW : ∀ x : UqAt (CartanMatrix.A n) 1 q, ∀ v ∈ W, slDefiningRep n q x v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
  have hE : ∀ i : Fin n, ∀ w ∈ W, w i.succ • (Pi.single i.castSucc 1 : Fin (n + 1) → K) ∈ W :=
    fun i w hw => by
      have := hW (UqAt.gen _ _ _ (.E i)) w hw
      rwa [slDefiningRep_E_apply] at this
  have hF : ∀ i : Fin n, ∀ w ∈ W, w i.castSucc • (Pi.single i.succ 1 : Fin (n + 1) → K) ∈ W :=
    fun i w hw => by
      have := hW (UqAt.gen _ _ _ (.F i)) w hw
      rwa [slDefiningRep_F_apply] at this
  have hsm : ∀ (c : K) (x : Fin (n + 1) → K), c ≠ 0 → c • x ∈ W → x ∈ W := fun c x hc hx => by
    have := W.smul_mem c⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hex : ∃ b, (Pi.single b 1 : Fin (n + 1) → K) ∈ W := by
    by_cases h : ∃ i : Fin n, v i.succ ≠ 0
    · obtain ⟨i, hi⟩ := h
      exact ⟨i.castSucc, hsm _ _ hi (hE i v hvW)⟩
    · simp only [not_exists, ne_eq, not_not] at h
      have hv : v = v 0 • Pi.single 0 1 := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [h i, Fin.succ_ne_zero]
      have hv0' : v 0 ≠ 0 := fun h0 => hv0 (by rw [hv, h0, zero_smul])
      have hmem : v 0 • (Pi.single 0 1 : Fin (n + 1) → K) ∈ W := by
        rw [← hv]
        exact hvW
      exact ⟨0, hsm _ _ hv0' hmem⟩
  obtain ⟨b, hb⟩ := hex
  have h0 : (Pi.single 0 1 : Fin (n + 1) → K) ∈ W := by
    induction b using Fin.induction with
    | zero => exact hb
    | succ i ih =>
      refine ih ?_
      have := hE i _ hb
      simpa using this
  have hall : ∀ c, (Pi.single c 1 : Fin (n + 1) → K) ∈ W := by
    intro c
    induction c using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      have := hF i _ ih
      simpa using this
  refine eq_top_iff.2 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun c _ => ?_
  have hx : Pi.single c (x c) = x c • (Pi.single c 1 : Fin (n + 1) → K) := by
    funext a
    simp [Pi.single_apply]
  rw [hx]
  exact W.smul_mem _ (hall c)

end Field

section Rat

/-- The unit `2` of `ℚ`. -/
def qTwo : ℚˣ := Units.mk0 2 two_ne_zero

/-- The defining representation of `U_q(sl₃)` at `q = 2` on `ℚ³`: `E₁ e₂ = e₁`, `E₂ e₃ = e₂`,
`F₁ e₁ = e₂`, `F₂ e₂ = e₃`, `K₁ = diag(2, 1/2, 1)`, `K₂ = diag(1, 2, 1/2)` and
`K₁⁻¹ = diag(1/2, 2, 1)` (indices as in the source, from `1`). -/
theorem slDefiningRep_slThree :
    slDefiningRep 2 qTwo (UqAt.gen _ _ _ (.E 0)) ![0, 1, 0] = ![1, 0, 0] ∧
      slDefiningRep 2 qTwo (UqAt.gen _ _ _ (.E 1)) ![0, 0, 1] = ![0, 1, 0] ∧
      slDefiningRep 2 qTwo (UqAt.gen _ _ _ (.F 0)) ![1, 0, 0] = ![0, 1, 0] ∧
      slDefiningRep 2 qTwo (UqAt.gen _ _ _ (.F 1)) ![0, 1, 0] = ![0, 0, 1] ∧
      slDefiningRep 2 qTwo (UqAt.gen _ _ _ (.K 0)) ![1, 1, 1] = ![2, 1 / 2, 1] ∧
      slDefiningRep 2 qTwo (UqAt.gen _ _ _ (.K 1)) ![1, 1, 1] = ![1, 2, 1 / 2] ∧
      slDefiningRep 2 qTwo (UqAt.gen _ _ _ (.Kinv 0)) ![1, 1, 1] = ![1 / 2, 2, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [slDefiningRep_gen] <;> ext a <;> fin_cases a <;>
    first
    | simp [slDefiningMatrix, slDefiningWeight, Matrix.mulVec_diagonal, qTwo]; done
    | simp [slDefiningMatrix, Matrix.mulVec, dotProduct, Matrix.single_apply]

/-- In rank `1` the line spanned by `e_0` is not stable: `F e_0 = e_1`. -/
theorem span_single_zero_not_stable :
    ¬ ∀ v ∈ Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)},
      slDefiningRep 1 qTwo (UqAt.gen _ _ _ (.F 0)) v ∈ Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)} := by
  intro h
  have h1 := h ![1, 0] (Submodule.subset_span rfl)
  rw [Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 := congrFun hc 1
  rw [slDefiningRep_gen] at h2
  simp [slDefiningMatrix, Matrix.mulVec, dotProduct, Matrix.single_apply] at h2

end Rat

end QuantumGroup.SlDefiningRepSanity
