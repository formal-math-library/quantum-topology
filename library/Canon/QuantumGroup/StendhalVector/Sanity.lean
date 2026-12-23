/-
Tests for the vector of a Stendhal triple with signed labels.
-/
import Canon.QuantumGroup.StendhalVector
import Canon.Lemmas.QuantumGroup.StendhalVector
import Canon.Lemmas.QuantumGroup.TorusRep
import Canon.Lemmas.QuantumGroup.TorusTensor
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.Crystal.WeightLatticeSl2

/-!
# Tests for `QuantumGroup.IntegrableModule.stendhalVector`

Throughout, `W` is a weight lattice, `λ = (λ₁, …, λ_ℓ)` a list of dominant weights, `v` the
highest weight vector of a factor `V(λ_m)`, and `p^i_κ = stendhalVector W lam hlam i κ` the
vector of the triple with the signed labels `i` and the map `κ`.

* The recursion of the source on the rightmost strand, which determines the vectors: without
  strands the vector is `1`; if the rightmost strand is red, `p^i_κ = p^i_{κ⁻} ⊗ v`; if it is
  black with label `+j`, `p^i_κ = E_j p^{i⁻}_κ`, and with label `-j`, `p^i_κ = F_j p^{i⁻}_κ`,
  where `E_j`, `F_j` are the operators of the generators on the whole tensor product.
* The vectors are those of double Stendhal triples,
  `QuantumGroup.IntegrableModule.standardVector`: a black strand oriented upwards has the label
  `+j`, one oriented downwards the label `-j`.
* Values: without black strands the vector is `v ⊗ ⋯ ⊗ v`; for two red strands and one black
  strand with label `-j` it is `F_j v ⊗ v'` if the black strand stands between the red strands
  and `q_j ^ (-⟨h_j, λ₂⟩) • F_j v ⊗ v' + v ⊗ F_j v'` if it stands on their right; two black
  strands with the labels `-j`, `+j` on the right of all red strands give
  `[⟨h_j, λ₁ + ⋯ + λ_ℓ⟩]_{q_j} • v ⊗ ⋯ ⊗ v`; two black strands with the labels `-j`, `-j` on
  the right of two red strands with `⟨h_j, λ₁⟩ = ⟨h_j, λ₂⟩ = 1` give
  `(q_j + q_j⁻¹) • F_j v ⊗ F_j v'`, where `K_j⁻¹` acts on a vector that is not of highest weight.
* Vanishing: the vector is zero if the leftmost black strand has a label `+j`, and if a black
  strand stands on the left of all red strands.
* The vector of one red strand of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and one black strand with label
  `-j` on its right is not zero, and it is not the vector of the label `+j`: the sign matters.
* The vectors lie in the integral form of the tensor product.
* For `𝔰𝔩₂` with the weight lattice `ℤ` and `V(1) ⊗ V(1)`: one black strand with label `-1` on
  the right gives `q⁻¹ • F v ⊗ v + v ⊗ F v`, two black strands with labels `-1`, `+1` on the
  right give `(q + q⁻¹) • v ⊗ v`, and two with labels `-1`, `-1` give `(q + q⁻¹) • F v ⊗ F v`.
-/

namespace QuantumGroup.StendhalVectorSanity

open scoped TensorProduct

open QuantumGroup.IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

/-! ### The recursion of the source -/

/-- Value, clause (0) of the source. Without strands the tensor product is the trivial module
`ℚ(q)` and the vector is `1`. -/
theorem stendhalVector_of_no_strand (lam : Fin 0 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (i : Fin 0 → ℤˣ × I) (κ : Fin 0 →o Fin 1) :
    PiTensorProduct.isEmptyEquiv (Fin 0) (stendhalVector W lam hlam i κ) = 1 :=
  (congrArg (PiTensorProduct.isEmptyEquiv (Fin 0))
    (RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) 0 i
      fun m => (κ m).val)).trans (RootForm.isEmptyEquiv_orientedFold C _ _ _ _)

/-- Property, clause (1) of the source. If the rightmost strand is red, that is if the last red
strand has all `n` black strands on its left, then `p^i_κ = p^i_{κ⁻} ⊗ v`, where `κ⁻` is the
restriction of `κ` to the other red strands and `v` is the highest weight vector of the last
factor `V(λ_ℓ)`. -/
theorem stendhalVector_rightmost_red {l n : ℕ} (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : Fin n → ℤˣ × I) (κ : Fin (l + 1) →o Fin (n + 1))
    (κ' : Fin l →o Fin (n + 1)) (hκ : ∀ m, κ' m = κ m.castSucc)
    (hlast : κ (Fin.last l) = Fin.last n) :
    stendhalVector W lam hlam i κ =
      PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m))
        (stendhalVector W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) i κ')
        (vector W (lam (Fin.last l)) (hlam (Fin.last l))) := by
  have h1 := RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) n i
    fun m => (κ m).val
  have h2 := RootForm.foldl_signed_eq_orientedFold C (fun m : Fin l => labels W (lam m.castSucc))
    n i fun m => (κ' m).val
  have h3 := RootForm.orientedFold_snoc C (fun m => labels W (lam m)) n (fun a => (i a).2)
    (fun m => (κ m).val) (fun a => decide ((i a).1 = 1)) (by rw [hlast]; exact le_rfl)
  have h4 : (fun m : Fin l => (κ m.castSucc).val) = fun m => (κ' m).val :=
    funext fun m => by rw [hκ]
  rw [h4] at h3
  exact h1.trans (h3.trans (congrArg (fun x => PiTensorProduct.snocTensor
    (fun m => IntegrableModule W (lam m) (hlam m)) x
    (vector W (lam (Fin.last l)) (hlam (Fin.last l)))) h2.symm))

/-- Property, clause (2) of the source for a label `+j`. If the rightmost strand is black with
label `+j`, so that `κ` has its values in `{0, …, n}`, then `p^i_κ = E_j p^{i⁻}_κ`, where `i⁻`
is the list of the other labels and `E_j` is the operator of the generator on the tensor
product. -/
theorem stendhalVector_rightmost_black_pos {l n : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : Fin (n + 1) → ℤˣ × I) (κ : Fin l →o Fin (n + 2))
    (κ' : Fin l →o Fin (n + 1)) (j : I) (hκ : ∀ m, (κ' m).val = (κ m).val)
    (hlast : i (Fin.last n) = (1, j)) :
    stendhalVector W lam hlam i κ =
      piTensorE W lam hlam j (stendhalVector W lam hlam (fun a => i a.castSucc) κ') := by
  have h1 := RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) (n + 1) i
    fun m => (κ m).val
  have h2 := RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) n
    (fun a => i a.castSucc) fun m => (κ' m).val
  have h3 := RootForm.orientedFold_succ_of_le C (fun m => labels W (lam m)) n (fun a => (i a).2)
    (fun m => (κ m).val) (fun a => decide ((i a).1 = 1))
    (fun m => by rw [← hκ]; exact Nat.lt_succ_iff.mp (κ' m).isLt)
  have h4 : (fun m : Fin l => (κ m).val) = fun m => (κ' m).val := funext fun m => (hκ m).symm
  rw [hlast, if_pos (decide_eq_true rfl)] at h3
  rw [← h4] at h2
  rw [piTensorE_eq]
  exact h1.trans (h3.trans
    (congrArg (Carrier.piTensorE C (fun m => labels W (lam m)) j) h2.symm))

/-- Property, clause (2) of the source for a label `-j`. If the rightmost strand is black with
label `-j`, then `p^i_κ = F_j p^{i⁻}_κ`, with the operator `F_j` of the generator on the tensor
product. -/
theorem stendhalVector_rightmost_black_neg {l n : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : Fin (n + 1) → ℤˣ × I) (κ : Fin l →o Fin (n + 2))
    (κ' : Fin l →o Fin (n + 1)) (j : I) (hκ : ∀ m, (κ' m).val = (κ m).val)
    (hlast : i (Fin.last n) = (-1, j)) :
    stendhalVector W lam hlam i κ =
      piTensorF W lam hlam j (stendhalVector W lam hlam (fun a => i a.castSucc) κ') := by
  have h1 := RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) (n + 1) i
    fun m => (κ m).val
  have h2 := RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) n
    (fun a => i a.castSucc) fun m => (κ' m).val
  have h3 := RootForm.orientedFold_succ_of_le C (fun m => labels W (lam m)) n (fun a => (i a).2)
    (fun m => (κ m).val) (fun a => decide ((i a).1 = 1))
    (fun m => by rw [← hκ]; exact Nat.lt_succ_iff.mp (κ' m).isLt)
  have h4 : (fun m : Fin l => (κ m).val) = fun m => (κ' m).val := funext fun m => (hκ m).symm
  have h5 : ¬decide (((-1 : ℤˣ), j).1 = 1) = true := fun h =>
    (by decide : (-1 : ℤˣ) ≠ 1) (of_decide_eq_true h)
  rw [hlast, if_neg h5] at h3
  rw [← h4] at h2
  rw [piTensorF_eq]
  exact h1.trans (h3.trans
    (congrArg (Carrier.piTensorF C (fun m => labels W (lam m)) j) h2.symm))

/-! ### Double Stendhal triples -/

/-- The vectors are the standard vectors of double Stendhal triples: the vector of the Stendhal
triple `s` whose black strands are oriented upwards where `up` is true is the vector of the
signed labels `+j` for the strands oriented upwards and `-j` for those oriented downwards, `j`
being the label of the strand in `s`. -/
theorem standardVector_eq_stendhalVector {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (up : Fin (Multiset.card ν) → Bool) :
    standardVector W lam hlam s up =
      stendhalVector W lam hlam (fun a => (if up a then 1 else -1, s.seq a)) s.kappa := by
  have h1 := RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m))
    (Multiset.card ν) (fun a => ((if up a then 1 else -1 : ℤˣ), s.seq a))
    fun m => (s.kappa m).val
  have h2 : (fun a => decide (((if up a then 1 else -1 : ℤˣ), s.seq a).1 = 1)) = up := by
    funext a
    cases up a
    · exact decide_eq_false (by decide : (-1 : ℤˣ) ≠ 1)
    · exact decide_eq_true rfl
  rw [h2] at h1
  exact h1.symm

/-! ### Values -/

/-- Value. Without black strands the vector is the tensor product of the highest weight
vectors. -/
theorem stendhalVector_of_no_black_strand {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : Fin 0 → ℤˣ × I) (κ : Fin l →o Fin 1) :
    stendhalVector W lam hlam i κ = ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m) :=
  (RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) 0 i
    fun m => (κ m).val).trans (RootForm.orientedFold_zero C _ _ _ _)

/-- Value. Two red strands and one black strand with label `-j` between them: the vector is
`F_j v ⊗ v'`, with the generator `F_j` of the quantum group acting on `V(λ₁)`; the factor of the
red strand on the right of the black strand is not touched. -/
theorem stendhalVector_black_between (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (j : I) (i : Fin 1 → ℤˣ × I) (κ : Fin 2 →o Fin 2) (hi : i 0 = (-1, j)) (h0 : κ 0 = 0)
    (h1 : κ 1 = 1) :
    stendhalVector W lam hlam i κ =
      ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 0
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum j •
          vector W (lam 0) (hlam 0)) m := by
  have h := RootForm.orientedFold_one_between C (fun m => labels W (lam m)) (fun a => (i a).2)
    (fun m => (κ m).val) (fun a => decide ((i a).1 = 1)) (by rw [h0]; rfl)
    (by rw [h1]; exact Nat.one_pos)
    (decide_eq_false (by rw [hi]; exact (by decide : (-1 : ℤˣ) ≠ 1)))
  rw [hi] at h
  rw [uq_F_smul_eq_opF]
  exact (RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) 1 i
    fun m => (κ m).val).trans h

/-- Value. Two red strands and one black strand with label `-j` on their right: the vector is
`F_j (v ⊗ v') = q_j ^ (-⟨h_j, λ₂⟩) • F_j v ⊗ v' + v ⊗ F_j v'`. -/
theorem stendhalVector_black_right (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (j : I) (i : Fin 1 → ℤˣ × I) (κ : Fin 2 →o Fin 2) (hi : i 0 = (-1, j)) (h0 : κ 0 = 0)
    (h1 : κ 1 = 0) :
    stendhalVector W lam hlam i κ =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d j * (W.coroot j (lam 1)).toNat))⁻¹ •
          (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 0
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              W.torusDatum j • vector W (lam 0) (hlam 0)) m) +
        ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector W (lam m) (hlam m)) 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            W.torusDatum j • vector W (lam 1) (hlam 1)) m := by
  have h := RootForm.orientedFold_one_right C (fun m => labels W (lam m)) (fun a => (i a).2)
    (fun m => (κ m).val) (fun a => decide ((i a).1 = 1)) (by rw [h0]; rfl) (by rw [h1]; rfl)
    (decide_eq_false (by rw [hi]; exact (by decide : (-1 : ℤˣ) ≠ 1)))
  rw [hi] at h
  rw [uq_F_smul_eq_opF, uq_F_smul_eq_opF]
  exact (RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) 1 i
    fun m => (κ m).val).trans h

/-- Value. Two black strands with the labels `-j`, `+j` on the right of all red strands: the
vector is `E_j F_j (v ⊗ ⋯ ⊗ v) = [⟨h_j, λ₁ + ⋯ + λ_ℓ⟩]_{q_j} • v ⊗ ⋯ ⊗ v`. -/
theorem stendhalVector_neg_pos_right {l : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (j : I) (i : Fin 2 → ℤˣ × I) (κ : Fin l →o Fin 3)
    (h0 : i 0 = (-1, j)) (h1 : i 1 = (1, j)) (hκ : ∀ m, κ m = 0) :
    stendhalVector W lam hlam i κ =
      (((RatFunc.X : RatFunc ℚ) ^ C.d j - ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, (W.coroot j (lam m)).toNat) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d j * ∑ m, (W.coroot j (lam m)).toNat))⁻¹)) •
        ⨂ₜ[RatFunc ℚ] m, vector W (lam m) (hlam m) :=
  (RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) 2 i
    fun m => (κ m).val).trans
    (RootForm.orientedFold_two_down_up C (fun m => labels W (lam m)) (fun a => (i a).2)
      (fun m => (κ m).val) (fun a => decide ((i a).1 = 1)) j (fun m => by rw [hκ]; rfl)
      (by rw [h0]) (by rw [h1]) (decide_eq_false (by rw [h0]; exact (by decide : (-1 : ℤˣ) ≠ 1)))
      (decide_eq_true (by rw [h1])))

/-- Value. Two red strands with `⟨h_j, λ₁⟩ = ⟨h_j, λ₂⟩ = 1` and on their right two black strands
with the labels `-j`, `-j`: the vector is `F_j F_j (v ⊗ v') = (q_j + q_j⁻¹) • F_j v ⊗ F_j v'`.
In `F_j (v ⊗ F_j v') = F_j v ⊗ K_j⁻¹ F_j v' + v ⊗ F_j F_j v'` the element `K_j⁻¹` acts on the
vector `F_j v'` of weight `λ₂ - α_j`, which is not a highest weight vector, by `q_j`. -/
theorem stendhalVector_neg_neg_right (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (j : I) (i : Fin 2 → ℤˣ × I) (κ : Fin 2 →o Fin 3) (h0 : i 0 = (-1, j)) (h1 : i 1 = (-1, j))
    (hκ : ∀ m, κ m = 0) (hj : ∀ m, W.coroot j (lam m) = 1) :
    stendhalVector W lam hlam i κ =
      ((RatFunc.X : RatFunc ℚ) ^ C.d j + ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹) •
        ⨂ₜ[RatFunc ℚ] m, Function.update
          (Function.update (fun m => vector W (lam m) (hlam m)) 0
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              W.torusDatum j • vector W (lam 0) (hlam 0))) 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            W.torusDatum j • vector W (lam 1) (hlam 1)) m := by
  have hl : ∀ m, labels W (lam m) j = 1 := fun m => by
    change (W.coroot j (lam m)).toNat = 1
    rw [hj m]
    rfl
  have h := RootForm.orientedFold_two_down_down_right_of_eq_one C (fun m => labels W (lam m))
    (fun a => (i a).2) (fun m => (κ m).val) (fun a => decide ((i a).1 = 1)) j
    (fun m => by rw [hκ]; rfl) (by rw [h0]) (by rw [h1])
    (decide_eq_false (by rw [h0]; exact (by decide : (-1 : ℤˣ) ≠ 1)))
    (decide_eq_false (by rw [h1]; exact (by decide : (-1 : ℤˣ) ≠ 1))) hl
  rw [uq_F_smul_eq_opF, uq_F_smul_eq_opF]
  exact (RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) 2 i
    fun m => (κ m).val).trans h

/-! ### Vanishing -/

/-- Value. If the leftmost black strand has a label `+j`, the vector is zero: `E_j` kills the
tensor product of the highest weight vectors. -/
theorem stendhalVector_of_first_pos {l n : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : Fin (n + 1) → ℤˣ × I) (κ : Fin l →o Fin (n + 2))
    (h : (i 0).1 = 1) : stendhalVector W lam hlam i κ = 0 :=
  (RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) (n + 1) i
    fun m => (κ m).val).trans
    (RootForm.orientedFold_eq_zero_of_first_up C (fun m => labels W (lam m)) n _ _ _
      (decide_eq_true h))

/-- Non-example. If a black strand stands on the left of all red strands, that is if every red
strand has a black strand on its left, the vector is zero: the generator of the first black
strand acts on the tensor product of no factor, the trivial module. -/
theorem stendhalVector_of_isViolated {l n : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : Fin (n + 1) → ℤˣ × I) (κ : Fin l →o Fin (n + 2))
    (h : ∀ m, κ m ≠ 0) : stendhalVector W lam hlam i κ = 0 :=
  (RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) (n + 1) i
    fun m => (κ m).val).trans
    (RootForm.orientedFold_eq_zero_of_pos C (fun m => labels W (lam m)) n _ _ _
      fun m => Nat.pos_of_ne_zero fun h0 => h m (Fin.ext h0))

/-! ### The sign of a label matters -/

/-- Example. One red strand of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and one black strand with label
`-j` on its right: the vector `F_j v` is not zero. -/
theorem stendhalVector_ne_zero (lam : Fin 1 → P) (hlam : ∀ m, W.IsDominant (lam m)) (j : I)
    (hj : 1 ≤ W.coroot j (lam 0)) (i : Fin 1 → ℤˣ × I) (κ : Fin 1 →o Fin 2)
    (hi : i 0 = (-1, j)) (h0 : κ 0 = 0) : stendhalVector W lam hlam i κ ≠ 0 := by
  have h := RootForm.orientedFold_one_ne_zero C (fun m => labels W (lam m)) (fun a => (i a).2)
    (fun m => (κ m).val) (fun a => decide ((i a).1 = 1))
    (by
      rw [hi]
      show 1 ≤ (W.coroot j (lam 0)).toNat
      omega)
    (by rw [h0]; rfl) (decide_eq_false (by rw [hi]; exact (by decide : (-1 : ℤˣ) ≠ 1)))
  rwa [← RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) 1 i
    fun m => (κ m).val] at h

/-- Non-example. The sign matters. One red strand of weight `λ` with `⟨h_j, λ⟩ ≥ 1` and one
black strand on its right: the vector `F_j v` of the label `-j` is not the vector `E_j v = 0` of
the label `+j`. -/
theorem stendhalVector_neg_ne_pos (lam : Fin 1 → P) (hlam : ∀ m, W.IsDominant (lam m)) (j : I)
    (hj : 1 ≤ W.coroot j (lam 0)) (κ : Fin 1 →o Fin 2) (h0 : κ 0 = 0) :
    stendhalVector W lam hlam (fun _ : Fin 1 => ((-1 : ℤˣ), j)) κ ≠
      stendhalVector W lam hlam (fun _ : Fin 1 => ((1 : ℤˣ), j)) κ := by
  rw [stendhalVector_of_first_pos W lam hlam (fun _ : Fin 1 => ((1 : ℤˣ), j)) κ rfl]
  exact stendhalVector_ne_zero W lam hlam j hj _ κ rfl h0

/-! ### Integrality -/

/-- Property. The vectors lie in the integral form of the tensor product, the span over
`ℤ[q, q⁻¹]` of the pure tensors of integral vectors. -/
theorem stendhalVector_mem_integralForm {l n : ℕ} (lam : Fin l → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : Fin n → ℤˣ × I) (κ : Fin l →o Fin (n + 1)) :
    stendhalVector W lam hlam i κ ∈ piTensorIntegralForm W lam hlam := by
  rw [piTensorIntegralForm_eq]
  have h := RootForm.orientedFold_mem_piTensorIntegralForm C (fun m => labels W (lam m)) n
    (fun a => (i a).2) (fun m => (κ m).val) (fun a => decide ((i a).1 = 1))
  rwa [← RootForm.foldl_signed_eq_orientedFold C (fun m => labels W (lam m)) n i
    fun m => (κ m).val] at h

/-! ### The quantum group of `𝔰𝔩₂` -/

/-- Example. For `𝔰𝔩₂` with its weight lattice `ℤ`, two red strands of weight `1` and one black
strand with label `-1` on their right: the vector is `F (v ⊗ v) = q⁻¹ • F v ⊗ v + v ⊗ F v`. -/
theorem sl2_stendhalVector_black_right (h1 : ∀ _ : Fin 2, WeightLattice.sl2.IsDominant (1 : ℤ))
    (i : Fin 1 → ℤˣ × Fin 1) (κ : Fin 2 →o Fin 2) (hi : i 0 = (-1, 0)) (hκ0 : κ 0 = 0)
    (hκ1 : κ 1 = 0) :
    stendhalVector WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) h1 i κ =
      (RatFunc.X : RatFunc ℚ)⁻¹ •
          (⨂ₜ[RatFunc ℚ] m, Function.update
            (fun m : Fin 2 => vector WeightLattice.sl2 (1 : ℤ) (h1 m)) 0
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 (1 : ℤ) (h1 0)) m) +
        ⨂ₜ[RatFunc ℚ] m, Function.update
          (fun m : Fin 2 => vector WeightLattice.sl2 (1 : ℤ) (h1 m)) 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 (1 : ℤ) (h1 1)) m := by
  have h := stendhalVector_black_right WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) h1 0 i κ hi
    hκ0 hκ1
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hc : (WeightLattice.sl2.coroot 0 (1 : ℤ)).toNat = 1 := rfl
  rw [hd, hc, mul_one, pow_one] at h
  exact h

/-- Example. For `𝔰𝔩₂` with its weight lattice `ℤ`, two red strands of weight `1` and on their
right two black strands with the labels `-1`, `+1`: the vector is
`E F (v ⊗ v) = (q + q⁻¹) • v ⊗ v`. -/
theorem sl2_stendhalVector_neg_pos_right
    (h1 : ∀ _ : Fin 2, WeightLattice.sl2.IsDominant (1 : ℤ)) (i : Fin 2 → ℤˣ × Fin 1)
    (κ : Fin 2 →o Fin 3) (hi0 : i 0 = (-1, 0)) (hi1 : i 1 = (1, 0)) (hκ : ∀ m, κ m = 0) :
    stendhalVector WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) h1 i κ =
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
        ⨂ₜ[RatFunc ℚ] m, vector WeightLattice.sl2 (1 : ℤ) (h1 m) := by
  have h := stendhalVector_neg_pos_right WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) h1 0 i κ
    hi0 hi1 hκ
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hc : (WeightLattice.sl2.coroot 0 (1 : ℤ)).toNat = 1 := rfl
  rw [hd, hc, one_mul, pow_one] at h
  rw [h]
  congr 1
  have h2 : (RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := by
    have := RootForm.X_pow_sub_inv_ne_zero (k := 1) one_ne_zero
    rwa [pow_one] at this
  have h3 : (RatFunc.X : RatFunc ℚ) ^ 2 - ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ =
      ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹) *
        ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) := by
    rw [← inv_pow]
    ring
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [h3, inv_mul_cancel_left₀ h2]

/-- Example. For `𝔰𝔩₂` with its weight lattice `ℤ`, two red strands of weight `1` and on their
right two black strands with the labels `-1`, `-1`: the vector is
`F F (v ⊗ v) = (q + q⁻¹) • F v ⊗ F v`. -/
theorem sl2_stendhalVector_neg_neg_right
    (h1 : ∀ _ : Fin 2, WeightLattice.sl2.IsDominant (1 : ℤ)) (i : Fin 2 → ℤˣ × Fin 1)
    (κ : Fin 2 →o Fin 3) (hi0 : i 0 = (-1, 0)) (hi1 : i 1 = (-1, 0)) (hκ : ∀ m, κ m = 0) :
    stendhalVector WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) h1 i κ =
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹) •
        ⨂ₜ[RatFunc ℚ] m, Function.update
          (Function.update (fun m : Fin 2 => vector WeightLattice.sl2 (1 : ℤ) (h1 m)) 0
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 (1 : ℤ) (h1 0))) 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            WeightLattice.sl2.torusDatum 0 • vector WeightLattice.sl2 (1 : ℤ) (h1 1)) m := by
  have h := stendhalVector_neg_neg_right WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ)) h1 0 i κ
    hi0 hi1 hκ fun _ => rfl
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one] at h
  exact h

end QuantumGroup.StendhalVectorSanity
