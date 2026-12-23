import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.ColoredJones.StateSumMultisum
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPower
import Canon.VolumeConjecture.Proofs.Counterexample.Kron

/-!
# Braid words in a weight representation

The operator of a braid word on a tensor power of a weight representation of quantum `sl₂`, and
its comparison with the coloured braid matrices over a field.

## Main definitions

* `ConjectureProofs.VolumeConjecture.Cable.repWord`: the operator of a braid word.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.map_braidMatrix_eq_repWord`: for a Weyl module it is
  the coloured braid matrix.
* `ConjectureProofs.VolumeConjecture.Cable.repWord_mul_kron`: it passes through a tensor product
  of intertwiners and permutes the family as the strands are permuted.
-/

open QuantumGroup QuantumGroup.Sl2RMatrix QuantumGroup.Sl2Weight SiteMatrix ColoredJones
  LaurentPolynomial

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

variable {𝕜 : Type*} [Field 𝕜] {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {u s : 𝕜ˣ} {d : 𝕜}

section General

variable (u s) (M : ℕ) (wt : I → ℤ) (E F : Matrix I I 𝕜)

/-- The operator of one letter of a braid word on a tensor power of a weight representation. -/
def repLetter (m : ℕ) (x : Fin (m - 1) × Bool) : Matrix (Fin m → I) (Fin m → I) 𝕜 :=
  if x.2 then repBraiding u s wt E F M (strand x.1) (strandSucc x.1)
  else (repBraiding u s wt E F M (strand x.1) (strandSucc x.1))⁻¹

/-- The operator of a braid word on a tensor power of a weight representation; the first letter
acts last. -/
def repWord (m : ℕ) (w : List (Fin (m - 1) × Bool)) : Matrix (Fin m → I) (Fin m → I) 𝕜 :=
  (w.map (repLetter u s M wt E F m)).prod

variable {u s M wt E F}

/-- A power of `E` joins weights that differ by twice the exponent. -/
theorem wt_eq_of_E_pow_ne_zero (h : IsRep u d wt E F) (r : ℕ) {b a : I}
    (hba : (E ^ r) b a ≠ 0) : wt b = wt a + 2 * r := by
  induction r generalizing b with
  | zero =>
    have hb : b = a := by
      by_contra hne
      exact hba (by rw [pow_zero, Matrix.one_apply_ne hne])
    simp [hb]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply] at hba
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hba
    have h1 := wt_eq_of_E_ne_zero h (left_ne_zero_of_mul hc)
    have h2 := ih (right_ne_zero_of_mul hc)
    push_cast
    omega

/-- `E` is nilpotent of order at most `M + 1` if the weights lie between `-M` and `M`. -/
theorem E_pow_eq_zero (h : IsRep u d wt E F) {M : ℕ} (hM : ∀ a, |wt a| ≤ M) :
    E ^ (M + 1) = 0 := by
  ext b a
  by_contra hne
  have h1 := wt_eq_of_E_pow_ne_zero h (M + 1) hne
  have h2 := abs_le.1 (hM a)
  have h3 := abs_le.1 (hM b)
  omega

/-- `F` is nilpotent of order at most `M + 1` if the weights lie between `-M` and `M`. -/
theorem F_pow_eq_zero (h : IsRep u d wt E F) {M : ℕ} (hM : ∀ a, |wt a| ≤ M) :
    F ^ (M + 1) = 0 :=
  E_pow_eq_zero h.swap fun a => by rw [abs_neg]; exact hM a

end General

section Weyl

variable (n : ℕ)

/-- The weights of the Weyl module of highest weight `n`. -/
def weylWt (a : Fin (n + 1)) : ℤ :=
  (n : ℤ) - 2 * ((a : ℕ) : ℤ)

/-- The Weyl module is a weight representation. -/
theorem isRep_weyl (hd : d * ((u : 𝕜) - ((u⁻¹ : 𝕜ˣ) : 𝕜)) = 1)
    (hu : ∀ a : ℤ, u ^ a = 1 → a = 0) :
    IsRep u d (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) where
  rel := by
    have hK : kMat u⁻¹ (weylWt n) = Sl2Weyl.Kinv u n := by
      unfold kMat Sl2Weyl.Kinv weylWt
      congr 1
      funext a
      rw [inv_zpow', neg_sub]
    rw [hK]
    exact rel_weyl u n hd
  generic := hu
  inv := hd

/-- The weights of the Weyl module of highest weight `n` lie between `-n` and `n`. -/
theorem abs_weylWt_le (a : Fin (n + 1)) : |weylWt n a| ≤ n := by
  have := a.isLt
  rw [abs_le, weylWt]
  omega

/-- On a Weyl module the braiding of a weight representation is the braiding of quantum `sl₂`
times a power of `s`. -/
theorem repBraiding_weyl {ι : Type*} [Fintype ι] [DecidableEq ι] (hs : s ^ 2 = u)
    (hfac : ∀ m, qFactorial u m ≠ 0) {M : ℕ} (hM : n ≤ M) (i j : ι) :
    repBraiding u s (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) M i j =
      ((s ^ (-(n : ℤ) ^ 2) : 𝕜ˣ) : 𝕜) • braiding u n i j := by
  have hθ : theta (fun i : ι => singleHom i) (Sl2Weyl.E u n) (Sl2Weyl.F u n) (coeff u) M i j =
      thetaSite u n i j := by
    unfold theta thetaSite
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM))]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← map_pow, ← map_pow, singleHom_apply, singleHom_apply, Sl2Weyl.E_pow, Sl2Weyl.F_pow,
        single_smul, single_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1
      have := hfac m
      unfold coeff dcoeff
      field_simp
    · intro m _ hm
      rw [Finset.mem_range, not_lt] at hm
      obtain ⟨r, rfl⟩ : ∃ r, m = n + 1 + r := ⟨m - (n + 1), by omega⟩
      rw [← map_pow, pow_add, Sl2Weyl.E_pow_succ, zero_mul, map_zero, zero_mul, smul_zero]
  have hD : repTwist s (weylWt n) i j = ((s ^ (-(n : ℤ) ^ 2) : 𝕜ˣ) : 𝕜) • cartan u n i j := by
    unfold repTwist cartan
    rw [← Matrix.diagonal_smul]
    congr 1
    funext α
    rw [Pi.smul_apply, smul_eq_mul, cartanFun, ← hs, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add, weylWt, weylWt]
    congr 1
    push_cast
    ring
  unfold repBraiding braiding repR rmat rSite
  rw [hθ, hD, Matrix.mul_smul]
  rfl

variable {φ : LaurentPolynomial ℤ →+* 𝕜}

/-- The coloured braid matrix of one letter, over a field, is the operator of that letter on the
Weyl module. -/
theorem map_letterMatrix_eq_repLetter (hφ : φ (T 1) = s) (hs : s ^ 2 = u)
    (hfac : ∀ m, qFactorial u m ≠ 0) {M : ℕ} (hM : n ≤ M) (m : ℕ) (x : Fin (m - 1) × Bool) :
    (YangBaxter.letterMatrix (rPlus (n + 1)) (rMinus (n + 1)) m x).map φ =
      repLetter u s M (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) m x := by
  have hv : Units.map (φ : LaurentPolynomial ℤ →* 𝕜) v = u := by rw [map_v φ hφ, hs]
  obtain ⟨i, b⟩ := x
  have htrue : (YangBaxter.letterMatrix (rPlus (n + 1)) (rMinus (n + 1)) m (i, true)).map φ =
      repBraiding u s (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) M (strand i) (strandSucc i) := by
    rw [letterMatrix_true, repBraiding_weyl n hs hfac hM,
      Matrix.map_smul' φ _ _ (map_mul φ), map_braiding, hv, map_T φ hφ]
  have hprod : YangBaxter.letterMatrix (rPlus (n + 1)) (rMinus (n + 1)) m (i, true) *
      YangBaxter.letterMatrix (rPlus (n + 1)) (rMinus (n + 1)) m (i, false) = 1 := by
    rw [letterMatrix_true, letterMatrix_false, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← T_add, braiding_mul_braidingInv v n (strand_ne_strandSucc i), neg_add_cancel, T_zero,
      one_smul]
  cases b with
  | true => exact htrue
  | false =>
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← htrue, ← Matrix.map_mul, hprod, Matrix.map_one φ φ.map_zero φ.map_one]

/-- The coloured braid matrix, over a field, is the operator of the word on the Weyl module. -/
theorem map_braidMatrix_eq_repWord (hφ : φ (T 1) = s) (hs : s ^ 2 = u)
    (hfac : ∀ m, qFactorial u m ≠ 0) {M : ℕ} (hM : n ≤ M) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    (braidMatrix (n + 1) m w).map φ =
      repWord u s M (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) m w := by
  unfold braidMatrix YangBaxter.wordMatrix repWord
  induction w with
  | nil => simp [Matrix.map_one]
  | cons x w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Matrix.map_mul, ih,
      map_letterMatrix_eq_repLetter n hφ hs hfac hM]

/-- The braidings of a Weyl module are invertible. -/
theorem isUnit_det_repBraiding_weyl {ι : Type*} [Fintype ι] [DecidableEq ι] (hs : s ^ 2 = u)
    (hfac : ∀ m, qFactorial u m ≠ 0) {M : ℕ} (hM : n ≤ M) {i j : ι} (hij : i ≠ j) :
    IsUnit (repBraiding u s (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) M i j).det := by
  rw [repBraiding_weyl n hs hfac hM, Matrix.det_smul]
  exact (IsUnit.mk0 _ (Units.ne_zero _)).pow _ |>.mul
    (Matrix.isUnit_det_of_right_inverse (braiding_mul_braidingInv u n hij))

end Weyl

section Intertwine

variable {M : ℕ} {wJ : J → ℤ} {EJ FJ : Matrix J J 𝕜} {wI : I → ℤ} {EI FI : Matrix I I 𝕜}

/-- The operator of a word passes through a tensor product of intertwiners, whose members move
with the strands, if the braidings of both representations are invertible. -/
theorem repWord_mul_kron {m : ℕ}
    (hJ : ∀ i j : Fin m, i ≠ j → IsUnit (repBraiding u s wJ EJ FJ M i j).det)
    (hI : ∀ i j : Fin m, i ≠ j → IsUnit (repBraiding u s wI EI FI M i j).det)
    (w : List (Fin (m - 1) × Bool)) {f : Fin m → Matrix J I 𝕜}
    (hf : ∀ l, Intertwines wJ EJ FJ wI EI FI (f l)) :
    repWord u s M wJ EJ FJ m w * kron f =
      kron (fun l => f (Braid.strandPerm w l)) * repWord u s M wI EI FI m w := by
  induction w generalizing f with
  | nil => simp [repWord]
  | cons x w ih =>
    have key : ∀ g : Fin m → Matrix J I 𝕜, (∀ l, Intertwines wJ EJ FJ wI EI FI (g l)) →
        repLetter u s M wJ EJ FJ m x * kron g =
          kron (fun l => g (Equiv.swap (strand x.1) (strandSucc x.1) l)) *
            repLetter u s M wI EI FI m x := by
      intro g hg
      have hne := strand_ne_strandSucc x.1
      have hpos := fun (g' : Fin m → Matrix J I 𝕜)
          (hg' : ∀ l, Intertwines wJ EJ FJ wI EI FI (g' l)) =>
        repBraiding_mul_kron u s M hg' (strand x.1) (strandSucc x.1)
      unfold repLetter
      split_ifs
      · exact hpos g hg
      · set σ := Equiv.swap (strand x.1) (strandSucc x.1)
        have h1 := hpos (fun l => g (σ l)) fun l => hg _
        have hgσ : (fun l => g (σ (σ l))) = g := by funext l; simp [σ]
        simp only [hgσ] at h1
        set A := repBraiding u s wJ EJ FJ M (strand x.1) (strandSucc x.1)
        set B := repBraiding u s wI EI FI M (strand x.1) (strandSucc x.1)
        calc A⁻¹ * kron g = A⁻¹ * (kron g * B) * B⁻¹ := by
              rw [Matrix.mul_assoc A⁻¹, Matrix.mul_assoc (kron g),
                Matrix.mul_nonsing_inv _ (hI _ _ hne), Matrix.mul_one]
          _ = A⁻¹ * A * kron (fun l => g (σ l)) * B⁻¹ := by
              rw [← h1, ← Matrix.mul_assoc A⁻¹]
          _ = kron (fun l => g (σ l)) * B⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ (hJ _ _ hne), Matrix.one_mul]
    rw [repWord, repWord, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      Matrix.mul_assoc, ← repWord, ih hf, ← Matrix.mul_assoc, key _ fun l => hf _,
      Matrix.mul_assoc, ← repWord]
    rfl

end Intertwine

end ConjectureProofs.VolumeConjecture.Cable
