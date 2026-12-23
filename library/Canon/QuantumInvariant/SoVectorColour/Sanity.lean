/-
Tests of the vector representation of `so(N)` as a colour.
-/
import Canon.QuantumInvariant.SoVectorColour
import Canon.Lemmas.QuantumInvariant.ColoredJonesValues
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.QuantumInvariant.StateSum
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.QuantumInvariant.VectorModule
import Canon.Lemmas.RootSystem.RankOneWord

/-!
# Tests of the vector representation of `so(N)` as a colour

* The Cartan data: type `B` for odd and type `D` for even `N`, with rank `N / 2`; `so(3)` has
  the datum of `sl(2)`, and the two nodes of `so(4)` are orthogonal.
* The representation: matrices act by multiplication; a nonzero symmetric matrix is not in
  `so(N)`; for `N ≥ 3` no proper subspace is stable.
* The deformation: its generators act by the stated matrices; they are skew for a nondegenerate
  symmetric form, as befits an orthogonal representation; it is irreducible of highest weight
  `ε₁`, which is `2` for `so(3)`, `(1, 1)` for `so(4)` and the first fundamental weight beyond,
  and no other weight.
* The invariant: it is the quotient of the Reshetikhin–Turaev invariant by its value on the
  unknot; for `so(3)` every framed link has exactly one value, the unknot the value `1`, and the
  unknot with framing `f` the value of the twist scalar to the power `f`.
-/

namespace QuantumInvariant

open scoped Manifold Matrix

namespace soVectorColour

namespace Sanity

open QuantumGroup

attribute [local instance] LieRing.ofAssociativeRing

section Classical

variable {N : ℕ} (hN : 3 ≤ N) (q : ℂˣ) (hq : ¬ IsOfFinOrder q)

theorem cartanDatum_parity :
    (N % 2 = 1 → cartanDatum N = CartanDatum.FiniteTypes.typeB (N / 2)) ∧
      (N % 2 = 0 → cartanDatum N = CartanDatum.FiniteTypes.typeD (N / 2)) :=
  ⟨fun h => if_pos h, fun h => if_neg (by omega)⟩

theorem cartanDatum_three : cartanDatum 3 = CartanDatum.typeA 1 := by
  rw [cartanDatum_parity.1 rfl]
  have h1 : (CartanDatum.FiniteTypes.typeB 1).cartan = (CartanDatum.typeA 1).cartan := by decide
  have h2 : (CartanDatum.FiniteTypes.typeB 1).d = (CartanDatum.typeA 1).d := by decide
  show CartanDatum.FiniteTypes.typeB 1 = CartanDatum.typeA 1
  revert h1 h2
  generalize CartanDatum.FiniteTypes.typeB 1 = A
  generalize CartanDatum.typeA 1 = B
  obtain ⟨a, d⟩ := A
  obtain ⟨b, e⟩ := B
  rintro rfl rfl
  rfl

theorem cartanDatum_four (i j : Fin 2) :
    (cartanDatum 4).cartan i j = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem rep_apply (x : LieAlgebra.Orthogonal.so (Fin N) ℂ) (v : Fin N → ℂ) :
    (soVectorColour N hN q hq).1 x v = (x : Matrix (Fin N) (Fin N) ℂ).mulVec v :=
  rfl

include hN in
theorem one_not_mem_so :
    (1 : Matrix (Fin N) (Fin N) ℂ) ∉ LieAlgebra.Orthogonal.so (Fin N) ℂ := by
  intro h
  rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_one] at h
  have h0 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h0
  norm_num at h0

theorem rep_irreducible (W : Submodule ℂ (Fin N → ℂ))
    (hW : ∀ x, ∀ v ∈ W, (soVectorColour N hN q hq).1 x v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  have step : ∀ (a b : Fin N) (v : Fin N → ℂ), v ∈ W → a ≠ b →
      Pi.single a (v b) - Pi.single b (v a) ∈ W := by
    intro a b v hv hab
    have hx : Matrix.single a b (1 : ℂ) - Matrix.single b a 1 ∈
        LieAlgebra.Orthogonal.so (Fin N) ℂ := by
      rw [LieAlgebra.Orthogonal.mem_so]
      simp [Matrix.transpose_single]
    have h := hW ⟨_, hx⟩ v hv
    rw [rep_apply] at h
    convert h using 1
    ext c
    simp [Matrix.sub_mulVec, Matrix.single_mulVec, Pi.single_apply, Function.update_apply]
  have other : ∀ a b : Fin N, ∃ c, c ≠ a ∧ c ≠ b := by
    intro a b
    by_contra hc
    push Not at hc
    have h1 : (Finset.univ : Finset (Fin N)) ⊆ {a, b} := fun c _ => by
      by_cases hca : c = a
      · simp [hca]
      · simp [hc c hca]
    have h2 := Finset.card_le_card h1
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have := h2.trans Finset.card_le_two
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
  have hsome : ∀ l, l ≠ k → Pi.single l (1 : ℂ) ∈ W := by
    intro l hl
    obtain ⟨j, hj, hj'⟩ := other k l
    have h := step l j _ (step j k v hv hj) hj'.symm
    have hval : (Pi.single j (v k) - Pi.single k (v j) : Fin N → ℂ) j = v k := by
      simp [hj]
    have hval' : (Pi.single j (v k) - Pi.single k (v j) : Fin N → ℂ) l = 0 := by
      simp [hj'.symm, hl]
    rw [hval, hval', Pi.single_zero, sub_zero] at h
    have h' := W.smul_mem (v k)⁻¹ h
    rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hk] at h'
  have hall : ∀ l, Pi.single l (1 : ℂ) ∈ W := by
    intro l
    by_cases hl : l = k
    · subst hl
      obtain ⟨j, hj, -⟩ := other l l
      have h := step l j _ (hsome j hj) hj.symm
      simpa [hj.symm] using h
    · exact hsome l hl
  refine (Submodule.eq_top_iff').2 fun y => ?_
  rw [pi_eq_sum_univ' y]
  exact W.sum_mem fun l _ => W.smul_mem _ (hall l)

end Classical

section Quantum

variable {N : ℕ} (hN : 3 ≤ N) (q : ℂˣ) (hq : ¬ IsOfFinOrder q)

theorem quantumRep_E (i : Fin (N / 2)) :
    (soVectorColour N hN q hq).2.1 (Uq.E ℂ q _ i) = raising q i := by
  show quantumRep hN q hq _ = _
  rw [quantumRep, Uq.liftRootLattice_E]

theorem quantumRep_F (i : Fin (N / 2)) :
    (soVectorColour N hN q hq).2.1 (Uq.F ℂ q _ i) = lowering i := by
  show quantumRep hN q hq _ = _
  rw [quantumRep, Uq.liftRootLattice_F]

theorem quantumRep_K (i : Fin (N / 2)) :
    (soVectorColour N hN q hq).2.1 (Uq.K ℂ q _ (Finsupp.single i 1)) =
      Matrix.diagonal fun j => ((q ^ weightExponent i j : ℂˣ) : ℂ) := by
  show quantumRep hN q hq _ = _
  rw [quantumRep, Uq.liftRootLattice_K_single]
  rfl

theorem quantumRep_five (hq' : ¬ IsOfFinOrder q) :
    (soVectorColour 5 (by norm_num) q hq').2.1 (Uq.E ℂ q _ 1) 1 2 = (q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ) ∧
      (soVectorColour 5 (by norm_num) q hq').2.1 (Uq.E ℂ q _ 0) 0 1 = 1 ∧
      (soVectorColour 5 (by norm_num) q hq').2.1 (Uq.F ℂ q _ 1) 2 1 = 1 ∧
      (soVectorColour 5 (by norm_num) q hq').2.1 (Uq.K ℂ q _ (Finsupp.single 1 1)) 1 1 =
        ((q ^ (2 : ℤ) : ℂˣ) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first | rw [quantumRep_E] | rw [quantumRep_F] | rw [quantumRep_K]
    simp [raising, raisingFactor, lowering, weightExponent,
      coroot, src, tgt, Fin.ext_iff]

/-- The Gram matrix of the symmetric bilinear form for which `e_j` pairs with the opposite vector
to `±1`, with alternating signs. -/
def gram (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => if b = a.rev then (-1) ^ (min a.val a.rev.val) else 0

theorem gram_symmetric_nondegenerate :
    (gram N)ᵀ = gram N ∧ gram N * gram N = 1 := by
  constructor
  · ext a b
    simp only [gram, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : a = b.rev
    · subst h
      simp [min_comm]
    · have h' : b ≠ a.rev := fun e => h (by rw [e, Fin.rev_rev])
      simp [h, h']
  · ext a b
    simp only [gram, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single a.rev (fun c _ hc => by simp [hc])
      fun h => absurd (Finset.mem_univ _) h]
    by_cases h : a = b
    · subst h
      simp [min_comm, ← pow_add]
    · simp [h, Ne.symm h]

theorem gram_mul_single (x y : Fin N) :
    gram N * Matrix.single x y 1 = Matrix.single x.rev y ((-1) ^ min x.val x.rev.val) := by
  ext a b
  by_cases hb : b = y
  · subst hb
    by_cases ha : a = x.rev
    · subst ha
      simp [gram, min_comm, -Fin.val_rev]
    · have hx : x ≠ a.rev := fun e => ha (by rw [e, Fin.rev_rev])
      simp [gram, Ne.symm ha, hx]
  · simp [Ne.symm hb, hb]

theorem single_mul_gram (x y : Fin N) :
    Matrix.single y x 1 * gram N = Matrix.single y x.rev ((-1) ^ min x.val x.rev.val) := by
  have h := congrArg Matrix.transpose (gram_mul_single x y)
  rwa [Matrix.transpose_mul, gram_symmetric_nondegenerate.1, Matrix.transpose_single,
    Matrix.transpose_single] at h

include hN in
theorem gram_sign (i : Fin (N / 2)) :
    ((-1 : ℂ) ^ min (tgt i).val (tgt i).rev.val) = -(-1) ^ min (src i).val (src i).rev.val := by
  by_cases h : 2 * (i.val + 1) = N
  · have h1 : min (tgt i).val (tgt i).rev.val = i.val := by
      simp only [tgt, Fin.val_rev]; omega
    have h2 : min (src i).val (src i).rev.val + 1 = i.val := by
      simp only [src, Fin.val_rev, if_pos h]; omega
    rw [h1, ← h2, pow_succ]
    ring
  · have h1 : min (tgt i).val (tgt i).rev.val = i.val + 1 := by
      simp only [tgt, Fin.val_rev]; omega
    have h2 : min (src i).val (src i).rev.val = i.val := by
      simp only [src, Fin.val_rev, if_neg h]; omega
    rw [h1, h2, pow_succ]
    ring

theorem quantumRep_skew (i : Fin (N / 2)) :
    ((soVectorColour N hN q hq).2.1 (Uq.F ℂ q _ i))ᵀ * gram N +
        gram N * (soVectorColour N hN q hq).2.1 (Uq.F ℂ q _ i) = 0 ∧
      ((soVectorColour N hN q hq).2.1 (Uq.E ℂ q _ i))ᵀ * gram N +
        gram N * (soVectorColour N hN q hq).2.1 (Uq.E ℂ q _ i) = 0 := by
  have hF : (lowering i)ᵀ * gram N + gram N * lowering i = 0 := by
    have hs := gram_sign hN i
    rw [lowering_transpose, lowering, add_mul, mul_add, gram_mul_single, gram_mul_single,
      single_mul_gram, single_mul_gram]
    simp only [Fin.rev_rev, hs, min_comm (a := (src i).rev.val)]
    rw [← Matrix.single_zero (src i) (tgt i).rev]
    ext a b
    simp only [Matrix.add_apply, Matrix.single_apply, ite_self]
    split_ifs <;> ring
  refine ⟨by rw [quantumRep_F]; exact hF, ?_⟩
  rw [quantumRep_E, raising, Matrix.transpose_smul, Matrix.transpose_transpose, smul_mul_assoc,
    mul_smul_comm, ← smul_add]
  obtain ⟨hsymm, hsq⟩ := gram_symmetric_nondegenerate (N := N)
  have h' : lowering i * gram N + gram N * (lowering i)ᵀ = 0 := by
    have := congrArg (fun M => gram N * M * gram N) hF
    simp only [mul_add, add_mul, mul_zero, zero_mul, ← mul_assoc, hsq, one_mul] at this
    rw [mul_assoc (gram N * (lowering i)ᵀ), hsq, mul_one, add_comm] at this
    exact this
  rw [h', smul_zero]

/-- The weight `ε₁` of the vector representation of `so(N)` in fundamental weights. -/
def firstWeight (N : ℕ) (i : Fin (N / 2)) : ℤ :=
  if i.val = 0 then (if N = 3 then 2 else 1) else if N = 4 then 1 else 0

theorem firstWeight_values :
    firstWeight 3 = ![2] ∧ firstWeight 4 = ![1, 1] ∧ firstWeight 6 = ![1, 0, 0] ∧
      firstWeight 7 = ![1, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

include hN in
theorem weightExponent_zero (i : Fin (N / 2)) :
    weightExponent i ⟨0, by omega⟩ = ((cartanDatum N).d i : ℤ) * firstWeight N i := by
  rw [cartanDatum_d, weightExponent, coroot, firstWeight]
  by_cases h : 2 * (i.val + 1) = N <;>
    simp only [src, h, if_true, if_false, tgt, Fin.ext_iff, Fin.val_rev] <;>
    simp (disch := omega) only [if_pos, if_neg] <;> (try split_ifs) <;> omega

theorem lowering_mulVec (i : Fin (N / 2)) (v : Fin N → ℂ) :
    lowering i *ᵥ v = Pi.single (tgt i) (v (src i)) + Pi.single (src i).rev (v (tgt i).rev) := by
  ext c
  simp [lowering, Matrix.add_mulVec, Matrix.single_mulVec, Pi.single_apply, Function.update_apply]

theorem transpose_lowering_mulVec (i : Fin (N / 2)) (v : Fin N → ℂ) :
    (lowering i)ᵀ *ᵥ v =
      Pi.single (src i) (v (tgt i)) + Pi.single (tgt i).rev (v (src i).rev) := by
  ext c
  simp [lowering_transpose, Matrix.add_mulVec, Matrix.single_mulVec, Pi.single_apply,
    Function.update_apply]

include hN in
theorem exists_node (j : Fin N) (hj : j.val ≠ 0) :
    (∃ i : Fin (N / 2), j = tgt i) ∨ ∃ i : Fin (N / 2), j = (src i).rev := by
  by_cases h : j.val ≤ N / 2
  · exact Or.inl ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp only [tgt]; omega)⟩
  · refine Or.inr ⟨⟨N - (j.val + 1), by omega⟩, Fin.ext ?_⟩
    simp only [src, Fin.val_rev]
    split_ifs <;> omega

include hq in
theorem raisingFactor_ne_zero (i : Fin (N / 2)) : raisingFactor q i ≠ 0 := by
  rw [raisingFactor]
  split_ifs with h
  · intro h0
    have h2 := zpow_sub_inv_ne_zero q hq (m := 2) two_pos
    apply h2
    have hq0 := q.ne_zero
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, ← inv_pow]
    simp only [Units.val_inv_eq_inv_val] at h0
    linear_combination ((q : ℂ) - (q : ℂ)⁻¹) * h0
  · exact one_ne_zero

variable {s : ℂˣ} (hs : ¬ IsOfFinOrder (s ^ (cartanDatum N).index))

theorem quantumRep_irreducible (y t : Fin N → ℂ) (hy : y ≠ 0) :
    ∃ u, ((soVectorColour N hN q hq).2.1 u).mulVec y = t := by
  set ρ := (soVectorColour N hN q hq).2.1 with hρ
  let W : Submodule ℂ (Fin N → ℂ) :=
    { carrier := {t | ∃ u, (ρ u).mulVec y = t}
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u + v, by rw [map_add, Matrix.add_mulVec]⟩
      zero_mem' := ⟨0, by rw [map_zero, Matrix.zero_mulVec]⟩
      smul_mem' := by
        rintro c _ ⟨u, rfl⟩
        exact ⟨c • u, by rw [map_smul, Matrix.smul_mulVec]⟩ }
  have hW : ∀ g, ∀ v ∈ W, (ρ g).mulVec v ∈ W := by
    rintro g _ ⟨u, rfl⟩
    exact ⟨g * u, by rw [map_mul, Matrix.mulVec_mulVec]⟩
  have hyW : y ∈ W := ⟨1, by rw [map_one, Matrix.one_mulVec]⟩
  have hF : ∀ i v, v ∈ W → lowering i *ᵥ v ∈ W := fun i v hv => by
    rw [← quantumRep_F hN q hq]; exact hW _ v hv
  have hE : ∀ i v, v ∈ W → (lowering i)ᵀ *ᵥ v ∈ W := fun i v hv => by
    have h := W.smul_mem (raisingFactor q i)⁻¹ (hW (Uq.E ℂ q _ i) v hv)
    rwa [hρ, quantumRep_E, raising, Matrix.smul_mulVec, smul_smul,
      inv_mul_cancel₀ (raisingFactor_ne_zero q hq i), one_smul] at h
  have hdown : ∀ n, ∀ v ∈ W, v ≠ 0 → (∀ j : Fin N, n ≤ j.val → v j = 0) →
      Pi.single ⟨0, by omega⟩ (1 : ℂ) ∈ W := by
    intro n
    induction n with
    | zero => exact fun v _ hv h => absurd (funext fun j => h j (Nat.zero_le _)) hv
    | succ n ih =>
      intro v hv hv0 hsupp
      by_cases hall : ∀ i, (lowering i)ᵀ *ᵥ v = 0
      · have hzero : ∀ j : Fin N, j.val ≠ 0 → v j = 0 := by
          intro j hj
          rcases exists_node hN j hj with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · have h := congrFun (hall i) (src i)
            rw [transpose_lowering_mulVec] at h
            simpa [src_ne_rev_tgt hN i i] using h
          · have h := congrFun (hall i) (tgt i).rev
            rw [transpose_lowering_mulVec] at h
            simpa [(src_ne_rev_tgt hN i i).symm] using h
        have hv1 : v = v ⟨0, by omega⟩ • Pi.single ⟨0, by omega⟩ (1 : ℂ) := by
          funext j
          by_cases hj : j.val = 0
          · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]
            simp
          · have hj' : j ≠ ⟨0, by omega⟩ := fun e => hj (congrArg Fin.val e)
            simp [hj', hzero j hj]
        have hne : v ⟨0, by omega⟩ ≠ 0 := fun e => hv0 (by rw [hv1, e, zero_smul])
        have h := W.smul_mem (v ⟨0, by omega⟩)⁻¹ hv
        rw [hv1, smul_smul] at h
        simpa [hne] using h
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        refine ih _ (hE i v hv) hi fun j hj => ?_
        rw [transpose_lowering_mulVec]
        have hlt := src_lt_tgt hN i
        simp only [Fin.lt_def] at hlt
        have e1 : j = src i → v (tgt i) = 0 := fun e => hsupp _ (by subst e; omega)
        have e2 : j = (tgt i).rev → v (src i).rev = 0 := fun e =>
          hsupp _ (by subst e; simp only [Fin.val_rev] at hj ⊢; omega)
        have hne := src_ne_rev_tgt hN i i
        by_cases h1 : j = src i <;> by_cases h2 : j = (tgt i).rev <;>
          simp [Pi.single_apply, h1, h2, e1, e2] <;> simp_all
  have hup : ∀ n, ∀ j : Fin N, j.val = n → Pi.single j (1 : ℂ) ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj
      by_cases h0 : n = 0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext (hj.trans h0)]
        exact hdown N y hyW hy fun k hk => absurd k.isLt (by omega)
      · rcases exists_node hN j (by omega) with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have hlt := src_lt_tgt hN i
          simp only [Fin.lt_def] at hlt
          have h := hF i _ (ih (src i).val (by omega) (src i) rfl)
          rw [lowering_mulVec] at h
          simpa [(src_ne_rev_tgt hN i i).symm] using h
        · have hlt := src_lt_tgt hN i
          simp only [Fin.lt_def] at hlt
          have h := hF i _ (ih (tgt i).rev.val
            (by simp only [Fin.val_rev] at hj ⊢; omega) (tgt i).rev rfl)
          rw [lowering_mulVec] at h
          simpa [src_ne_rev_tgt hN i i] using h
  show t ∈ W
  rw [pi_eq_sum_univ' t]
  exact W.sum_mem fun j _ => W.smul_mem _ (hup j.val j rfl)

theorem isHighestWeightSum_quantumRep :
    IsLinkValue.IsHighestWeightSum (cartanDatum N) s
      (soVectorColour N hN (s ^ (cartanDatum N).index) hs).2.1 (fun _ => firstWeight N) := by
  refine ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨Pi.single ⟨0, by omega⟩ 1, by simp,
    fun b h => absurd rfl h, fun i => ?_, fun i => ?_⟩, fun y hy _ t _ => ?_⟩⟩
  · rw [quantumRep_K]
    ext c
    by_cases hc : c = ⟨0, by omega⟩
    · subst hc
      simp [Matrix.mulVec_diagonal, weightExponent_zero hN]
    · simp [Matrix.mulVec_diagonal, hc]
  · rw [quantumRep_E, raising, Matrix.smul_mulVec, transpose_lowering_mulVec]
    have h1 : tgt i ≠ ⟨0, by omega⟩ := by simp [tgt, Fin.ext_iff]
    have h2 : (src i).rev ≠ ⟨0, by omega⟩ := by
      simp only [src, ne_eq, Fin.ext_iff, Fin.val_rev]
      split_ifs <;> omega
    simp [h1, h2]
  · exact quantumRep_irreducible hN _ hs y t hy

theorem eq_of_isHighestWeightSum_quantumRep {wt : Fin (N / 2) → ℤ}
    (h : IsLinkValue.IsHighestWeightSum (cartanDatum N) s
      (soVectorColour N hN (s ^ (cartanDatum N).index) hs).2.1 fun _ => wt) :
    wt = firstWeight N := by
  obtain ⟨z, hz0, -, hzw, hzs⟩ := (h.2 ⟨0, by omega⟩).1
  have hzero : ∀ j : Fin N, j.val ≠ 0 → z j = 0 := by
    intro j hj
    rcases exists_node hN j hj with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have h := congrFun (hzs i) (src i)
      rw [quantumRep_E, raising, Matrix.smul_mulVec, transpose_lowering_mulVec] at h
      simpa [src_ne_rev_tgt hN i i, raisingFactor_ne_zero _ hs i] using h
    · have h := congrFun (hzs i) (tgt i).rev
      rw [quantumRep_E, raising, Matrix.smul_mulVec, transpose_lowering_mulVec] at h
      simpa [(src_ne_rev_tgt hN i i).symm, raisingFactor_ne_zero _ hs i] using h
  have hz : z ⟨0, by omega⟩ ≠ 0 := fun e => hz0 (funext fun j => by
    by_cases hj : j.val = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]; exact e
    · exact hzero j hj)
  funext i
  have h := congrFun (hzw i) ⟨0, by omega⟩
  rw [quantumRep_K, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    weightExponent_zero hN] at h
  have h' := injective_zpow_iff_not_isOfFinOrder.2 hs (Units.ext (mul_right_cancel₀ hz h))
  exact (mul_left_cancel₀ (by exact_mod_cast ((cartanDatum N).d_pos i).ne') h').symm

end Quantum

section Invariant

variable {N : ℕ} (hN : 3 ≤ N) (q : ℂˣ) (hq : ¬ IsOfFinOrder q) (s : ℂˣ) {m : ℕ}
  (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)

theorem isNormalisedValue_iff (x : ℂ) :
    (soVectorColour N hN q hq).2.2 s L x ↔
      s ^ (cartanDatum N).index = q ∧ ∃ y u : ℂ,
        IsLinkValue (cartanDatum N) s L (fun _ => firstWeight N) y ∧
          IsLinkValue (cartanDatum N) s
            (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
              Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
            (fun _ => firstWeight N) u ∧
            u ≠ 0 ∧ x = y / u := by
  constructor
  · rintro ⟨hsq, h, wt, y, u, hwt, hy, hu⟩
    obtain rfl := eq_of_isHighestWeightSum_quantumRep hN h hwt
    exact ⟨hsq, y, u, hy, hu⟩
  · rintro ⟨rfl, y, u, hy, hu⟩
    exact ⟨rfl, hq, _, y, u, isHighestWeightSum_quantumRep hN hq, hy, hu⟩

theorem isLinkValue_unknot_three (hs : ¬ IsOfFinOrder s) :
    IsLinkValue (cartanDatum 3) s
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => firstWeight 3)
      (((s ^ (-4 : ℤ) : ℂˣ) : ℂ) + 1 + ((s ^ (4 : ℤ) : ℂˣ) : ℂ)) := by
  have hindex : (cartanDatum 3).index = 2 := cartanDatum_three ▸ index_typeA_one
  have hq : ¬ IsOfFinOrder (s ^ (cartanDatum 3).index) :=
    hindex ▸ fun h => hs (h.of_pow two_ne_zero)
  have : Subsingleton (Fin (3 / 2)) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨hs, 1, [], fun _ => ReshetikhinTuraev.Component.mk [] 0,
    Braid.isFramedClosure_nil_unknot, 3, _, _, isHighestWeightSum_quantumRep le_rfl hq,
    fun _ => ⟨0, rfl⟩, [⟨0, by norm_num⟩], (cartanDatum 3).isLongestWord_singleton _, ?_⟩
  rw [braidValue_nil_one, Fin.sum_univ_three]
  have hρ : -(cartanDatum 3).twoRho = -Finsupp.single (⟨0, by norm_num⟩ : Fin (3 / 2)) 1 := by
    congr 1
    ext i
    rw [Subsingleton.elim i ⟨0, by norm_num⟩, Finsupp.single_eq_same, cartanDatum_three]
    exact twoRho_typeA_one
  rw [hρ]
  have hK : (soVectorColour 3 le_rfl _ hq).2.1
      (Uq.K ℂ (s ^ (cartanDatum 3).index) _ (-Finsupp.single (⟨0, by norm_num⟩ : Fin (3 / 2)) 1)) =
      Matrix.diagonal fun j => ((((s ^ (cartanDatum 3).index) ^
        weightExponent (⟨0, by norm_num⟩ : Fin (3 / 2)) j)⁻¹ : ℂˣ) : ℂ) := by
    apply left_inv_eq_right_inv (a := (soVectorColour 3 le_rfl _ hq).2.1
      (Uq.K ℂ (s ^ (cartanDatum 3).index) _ (Finsupp.single (⟨0, by norm_num⟩ : Fin (3 / 2)) 1)))
    · rw [← map_mul, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, map_one]
    · rw [quantumRep_K, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext j
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hK, hindex]
  have e : weightExponent (⟨0, by norm_num⟩ : Fin (3 / 2)) (0 : Fin 3) = 2 ∧
      weightExponent (⟨0, by norm_num⟩ : Fin (3 / 2)) (1 : Fin 3) = 0 ∧
      weightExponent (⟨0, by norm_num⟩ : Fin (3 / 2)) (2 : Fin 3) = -2 := by decide
  simp only [Matrix.diagonal_apply_eq, e.1, e.2.1, e.2.2]
  rw [if_pos ⟨0, trivial, trivial⟩, one_mul, one_mul, one_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ← zpow_neg, ← zpow_neg, ← zpow_neg]
  norm_num

theorem unknot_three_ne_zero (hs : ¬ IsOfFinOrder s) :
    ((s ^ (-4 : ℤ) : ℂˣ) : ℂ) + 1 + ((s ^ (4 : ℤ) : ℂˣ) : ℂ) ≠ 0 := by
  intro h
  refine hs (isOfFinOrder_iff_pow_eq_one.2 ⟨12, by norm_num, Units.ext ?_⟩)
  have h0 := s.ne_zero
  simp [zpow_neg] at h
  field_simp at h
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  linear_combination ((s : ℂ) ^ 4 - 1) * h

theorem existsUnique_value_three (hs : ¬ IsOfFinOrder s)
    (hq : ¬ IsOfFinOrder (s ^ (cartanDatum 3).index)) :
    ∃! x : ℂ, (soVectorColour 3 le_rfl _ hq).2.2 s L x := by
  obtain ⟨y, hy, huniq⟩ := existsUnique_isLinkValue (cartanDatum 3) s
    (CartanDatum.FiniteTypes.isFiniteType_typeB 1) hs L (fun _ => firstWeight 3)
    (fun _ i => by show (0 : ℤ) ≤ firstWeight 3 i; unfold firstWeight; split_ifs <;> norm_num)
  have hu := isLinkValue_unknot_three s hs
  refine ⟨_, (isNormalisedValue_iff le_rfl _ hq s L _).2
    ⟨rfl, y, _, hy, hu, unknot_three_ne_zero s hs, rfl⟩, fun x hx => ?_⟩
  obtain ⟨-, y', u', hy', hu', -, rfl⟩ := (isNormalisedValue_iff le_rfl _ hq s L x).1 hx
  rw [huniq y' hy', hu'.unique hu]

theorem scaledCasimir_three :
    IsKnotValue.scaledCasimir (cartanDatum 3) (firstWeight 3) = 8 := by
  rw [cartanDatum_three, show firstWeight 3 = fun _ => 2 from funext fun i => by
    fin_cases i; rfl]
  exact scaledCasimir_typeA_one 2

theorem isNormalisedValue_unknot_three_iff (hs : ¬ IsOfFinOrder s)
    (hq : ¬ IsOfFinOrder (s ^ (cartanDatum 3).index)) (f : ℤ) (x : ℂ) :
    (soVectorColour 3 le_rfl _ hq).2.2 s
        (⟨Knot.unknot.toSphere, fun _ => f⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) x ↔
      x = ((s ^ (8 * f) : ℂˣ) : ℂ) := by
  have hu := isLinkValue_unknot_three s hs
  have hf := hu.update_framing 0 f
  have hfr : Function.update (fun _ : Fin 1 => (0 : ℤ)) 0 (0 + f) = fun _ => f :=
    funext fun c => by simp [Fin.fin_one_eq_zero c]
  rw [hfr, scaledCasimir_three, ← zpow_mul] at hf
  rw [isNormalisedValue_iff]
  constructor
  · rintro ⟨-, y, u, hy, hu', -, rfl⟩
    rw [hy.unique hf, hu'.unique hu, mul_div_assoc, div_self (unknot_three_ne_zero s hs), mul_one]
  · rintro rfl
    exact ⟨rfl, _, _, hf, hu, unknot_three_ne_zero s hs, by
      rw [mul_div_assoc, div_self (unknot_three_ne_zero s hs), mul_one]⟩

theorem isNormalisedValue_unknot_three (hs : ¬ IsOfFinOrder s)
    (hq : ¬ IsOfFinOrder (s ^ (cartanDatum 3).index)) :
    (soVectorColour 3 le_rfl _ hq).2.2 s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 :=
  (isNormalisedValue_unknot_three_iff s hs hq 0 1).2 (by simp)

theorem not_isNormalisedValue_of_ne_root {x : ℂ} (h : s ^ (cartanDatum N).index ≠ q) :
    ¬ (soVectorColour N hN q hq).2.2 s L x :=
  fun hx => h hx.1

end Invariant

end Sanity

end soVectorColour

end QuantumInvariant
