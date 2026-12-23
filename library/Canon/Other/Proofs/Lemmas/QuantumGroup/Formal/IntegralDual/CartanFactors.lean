import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.AntipodeLeg
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData

/-!
# The Cartan factors in the completed square

The exponential factors `exp (ℏ ∑ C i j H i ⊗ H j / 2)` multiply by adding the matrices, are
inverted by `S ⊗ id`, and for the inverse Gram matrix move an element of weight `γ` in one leg past
them at the cost of `K γ` in the other leg. The square of the inverse factor is the sum of the
`ℏ ^ |κ| u'(κ) H^κ ⊗ H̆^κ`.

## Main statements

* `Canon.FormalQuantumGroup.tensorLeg_mul_cartanFactor`: moving a weight element.
* `Canon.FormalQuantumGroup.IsStandardData.antipodeLeg_cartanFactor`: the value of `S ⊗ id`.
* `Canon.FormalQuantumGroup.hasAdicSum_cartanFactor_square`: the expansion of the square.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

/-- Scalars act on a completed tensor power as the constant series. -/
theorem C_smul_tensorPower {n : ℕ} (c : k) (z : TensorPower a d n) :
    (C c : PowerSeries k) • z = c • z := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1

/-- Legs take scalar multiples to scalar multiples. -/
theorem tensorLeg_smul {n : ℕ} (i : Fin n) (c : k) (x : FormalQuantumGroup a d) :
    tensorLeg a d i (c • x) = c • tensorLeg a d i x := by
  rw [← C_smul_tensorPower, ← map_smul]
  rw [show (C c : PowerSeries k) = algebraMap k _ c from rfl, algebraMap_smul]

variable [Fintype I]

/-- The class of the exponent of a Cartan factor. -/
theorem relConst_cartanExponent (C : Matrix I I k) :
    relConst d a (algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, C i j • cartanPair (k := k) i j) =
      algebraMap ℚ k (1 / 2) • ∑ i, ∑ j,
        C i j • (tensorLeg a d (0 : Fin 2) (H a d i) * tensorLeg a d 1 (H a d j)) := by
  simp only [map_smul, map_sum, cartanPair, map_mul, relConst_single]
  rfl

/-- The class of the exponent of `K γ` in a leg. -/
theorem relConst_cartanSymbol {n : ℕ} (p : Fin n) (γ : I →₀ ℤ) :
    relConst d a (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Free I k) p
        (cartanSymbol d γ)) =
      ∑ i, ((γ i : k) * half d i) • tensorLeg a d p (H a d i) := by
  simp only [cartanSymbol, map_sum, map_smul, relConst_single]
  rfl

omit [Fintype I] in
/-- The Cartan generators in the legs commute. -/
theorem commute_tensorLeg_H {n : ℕ} (p q : Fin n) (i j : I) :
    Commute (tensorLeg a d p (H a d i)) (tensorLeg a d q (H a d j)) := by
  rcases eq_or_ne p q with rfl | h
  · exact (commute_H a d i j).map (tensorLeg a d p)
  · simp only [H, tensorLeg_mk, tensorMk_legSeries_C]
    exact commute_symClass d a h _ _

/-- A Cartan generator in a leg commutes with the exponent of a Cartan factor. -/
theorem commute_tensorLeg_H_cartanExponent (C : Matrix I I k) (p : Fin 2) (l : I) :
    Commute (tensorLeg a d p (H a d l))
      (relConst d a (algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, C i j • cartanPair (k := k) i j)) := by
  rw [relConst_cartanExponent]
  exact (Commute.sum_right _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    ((commute_tensorLeg_H p 0 l i).mul_right (commute_tensorLeg_H p 1 l j)).smul_right _).smul_right
      _

/-- `K γ` in a leg commutes with the Cartan factors. -/
theorem commute_tensorLeg_K_cartanFactor (C : Matrix I I k) (p : Fin 2) (γ : I →₀ ℤ) :
    Commute (tensorLeg a d p (K a d γ)) (tensorMk a d (cartanFactor C)) := by
  refine semiconjBy_tensorMk_expSeries (z := tensorLeg a d p (K a d γ)) ?_
  rw [tensorLeg_K]
  refine ((semiconjBy_tensorMk_expSeries (y := _) ?_ : Commute _ _)).symm
  rw [relConst_cartanSymbol]
  refine Commute.sum_right _ _ _ fun l _ ↦ ?_
  exact (commute_tensorLeg_H_cartanExponent C p l).symm.smul_right _

/-- Cartan factors multiply by adding the matrices. -/
theorem tensorMk_cartanFactor_add (C C' : Matrix I I k) :
    tensorMk a d (cartanFactor C) * tensorMk a d (cartanFactor C') =
      tensorMk a d (cartanFactor (C + C')) := by
  have e : algebraMap ℚ k (1 / 2) • (∑ i, ∑ j, (C + C') i j • cartanPair (k := k) i j) =
      algebraMap ℚ k (1 / 2) • (∑ i, ∑ j, C i j • cartanPair (k := k) i j) +
        algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, C' i j • cartanPair (k := k) i j := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  conv_rhs => rw [cartanFactor, e]
  refine (tensorMk_expSeries_add ?_).symm
  rw [relConst_cartanExponent C']
  refine (Commute.sum_right _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ?_).smul_right _
  exact (((commute_tensorLeg_H_cartanExponent C 0 i).symm.mul_right
    (commute_tensorLeg_H_cartanExponent C 1 j).symm).smul_right _)

omit [Fintype I] [Algebra ℚ k] in
/-- The flip of a pair of Cartan generators. -/
theorem flip_C_cartanPair (i j : I) :
    HAdic.flip (C (cartanPair (k := k) i j)) = C (cartanPair (k := k) j i) := by
  rw [cartanPair, map_mul, ← legSeries_C_apply, ← legSeries_C_apply, flip_legSeries,
    legSeries_C_apply, legSeries_C_apply, ← map_mul, cartanPair]

/-- The flip transposes the matrix of a Cartan factor. -/
theorem flip_cartanFactor (C : Matrix I I k) :
    HAdic.flip (cartanFactor C) = cartanFactor C.transpose := by
  have h : ∀ i j, placeLegs (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2) (cartanPair (k := k) i j) =
      cartanPair j i := fun i j ↦ by
    refine PowerSeries.C_injective (R := ⨂[k] _ : Fin 2, Free I k) ?_
    rw [← flip_C_cartanPair i j, HAdic.flip, mapAlgHom_apply, map_C]
    rfl
  rw [cartanFactor, cartanFactor, HAdic.flip, mapAlgHom_expSeries_apply, map_smul, map_sum]
  simp only [map_sum, map_smul, h, Matrix.transpose_apply]
  rw [Finset.sum_comm]

variable [DecidableEq I] {D : CartanDatum I} {w : List I}

omit [Fintype I] [DecidableEq I] [Algebra ℚ k] in
/-- The Gram matrix of the coroots is symmetric. -/
theorem IsStandardData.gramMatrix_transpose (h : IsStandardData D d w) :
    (gramMatrix D.a d).transpose = gramMatrix D.a d := by
  ext i j
  simp only [gramMatrix, Matrix.transpose_apply, Matrix.of_apply]
  have := h.symmetric i j
  calc (D.a i j : k) * ↑(d j)⁻¹ = (d i : k) * D.a i j * ↑(d j)⁻¹ * ↑(d i)⁻¹ := by
        rw [mul_comm _ (↑(d i)⁻¹ : k), ← mul_assoc (↑(d i)⁻¹ : k), ← mul_assoc (↑(d i)⁻¹ : k),
          Units.inv_mul, one_mul]
    _ = _ := by rw [this, mul_comm (d j : k), mul_assoc (D.a j i : k), Units.mul_inv, mul_one]

/-- An element of weight `γ` in a leg moves past the inverse Cartan factor at the cost of `K γ` in
the other leg. -/
theorem tensorLeg_mul_cartanFactor (h : IsStandardData D d w) {l l' : Fin 2} (hll : l ≠ l')
    {x : FormalQuantumGroup D.a d} {γ : I →₀ ℤ}
    (hx : ∀ j, H D.a d j * x - x * H D.a d j = (D.rootLattice.coroot j γ : k) • x) :
    tensorLeg D.a d l x * tensorMk D.a d (cartanFactor (-(gramMatrix D.a d)⁻¹)) =
      tensorMk D.a d (cartanFactor (-(gramMatrix D.a d)⁻¹)) * tensorLeg D.a d l' (K D.a d γ) *
        tensorLeg D.a d l x := by
  set G := (gramMatrix D.a d)⁻¹ with hG
  set T := tensorLeg D.a d (n := 2)
  set y : ⨂[k] _ : Fin 2, Free I k :=
    algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, (-G) i j • cartanPair i j with hy
  set s := PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) l'
    (cartanSymbol d γ) with hs
  have hGT : ∀ i j, G j i = G i j := fun i j ↦ by
    have := congrFun (congrFun (Matrix.transpose_nonsing_inv (gramMatrix D.a d)) i) j
    rwa [h.gramMatrix_transpose] at this
  have hrs : relConst d D.a s = ∑ i, ((γ i : k) * half d i) • T l' (H D.a d i) :=
    relConst_cartanSymbol l' γ
  have hy' : relConst d D.a y = algebraMap ℚ k (1 / 2) •
      ∑ i, ∑ j, (-G) i j • (T l' (H D.a d i) * T l (H D.a d j)) := by
    rw [hy, relConst_cartanExponent]
    congr 1
    fin_cases l <;> fin_cases l'
    · exact absurd rfl hll
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.neg_apply, Matrix.neg_apply, hGT]
      exact congrArg _ (commute_tensorLeg_H _ _ _ _).eq
    · rfl
    · exact absurd rfl hll
  have hc : ∀ i, Commute (T l' (H D.a d i)) (T l x) := fun i ↦ by
    fin_cases l <;> fin_cases l'
    exacts [absurd rfl hll, (commute_tensorLeg x _).symm, commute_tensorLeg _ x, absurd rfl hll]
  have hbr : ∀ j, T l (H D.a d j) * T l x - T l x * T l (H D.a d j) =
      (D.rootLattice.coroot j γ : k) • T l x := fun j ↦ by
    rw [← map_mul, ← map_mul, ← map_sub, hx, tensorLeg_smul]
  have hCβ : ∀ i, ∑ j, G i j * (D.rootLattice.coroot j γ : k) = (γ i : k) * (d i : k) := by
    intro i
    have hβ : ∀ j, (D.rootLattice.coroot j γ : k) =
        ∑ m, gramMatrix D.a d j m * ((γ m : k) * (d m : k)) := fun j ↦ by
      conv_lhs => rw [← Finsupp.univ_sum_single γ]
      simp only [map_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show Finsupp.single m (γ m) = γ m • Finsupp.single m (1 : ℤ) by simp, map_smul,
        smul_eq_mul, show D.rootLattice.coroot j (Finsupp.single m 1) = D.a j m from
          D.rootLattice.coroot_root j m, Int.cast_mul, gramMatrix, Matrix.of_apply]
      have hu : ((d j : k)) * ↑(d j)⁻¹ = 1 := Units.mul_inv _
      linear_combination (-(γ m : k) * (D.a j m : k)) * hu +
        ((γ m : k) * (↑(d j)⁻¹ : k)) * h.symmetric j m
    simp only [hβ, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Matrix.mul_apply, hG,
      Matrix.nonsing_inv_mul _ (isUnit_det_gramMatrix h.isFiniteType d), Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hconj : SemiconjBy (T l x) (relConst d D.a y) (relConst d D.a (y + s)) := by
    rw [SemiconjBy, map_add, add_mul, ← sub_eq_iff_eq_add', ← neg_inj, neg_sub, hy', hrs,
      Finset.sum_mul, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, ← smul_sub,
      ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc]
    calc algebraMap ℚ k (1 / 2) • ∑ j, ((-G) i j • (T l' (H D.a d i) * T l (H D.a d j)) * T l x -
          T l x * ((-G) i j • (T l' (H D.a d i) * T l (H D.a d j))))
        = algebraMap ℚ k (1 / 2) • ∑ j, (-(G i j) * (D.rootLattice.coroot j γ : k)) •
            (T l' (H D.a d i) * T l x) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_assoc, ← mul_assoc (T l x),
            ← (hc i).eq, mul_assoc, ← mul_sub, hbr, mul_smul_comm, smul_smul, Matrix.neg_apply]
      _ = _ := by
          rw [← Finset.sum_smul, smul_smul, ← neg_smul]
          congr 1
          simp only [neg_mul, Finset.sum_neg_distrib, hCβ, half]
          ring
  have key := (semiconjBy_tensorMk_expSeries hconj).eq
  rw [tensorMk_expSeries_add (by
    rw [hrs]
    refine Commute.sum_right _ _ _ fun i _ ↦ ?_
    exact (commute_tensorLeg_H_cartanExponent (-G) l' i).symm.smul_right _),
    ← tensorLeg_K] at key
  exact key

variable (h : IsStandardData D d w)

omit [DecidableEq I] in
/-- `S ⊗ id` inverts the Cartan factors. -/
theorem IsStandardData.antipodeLeg_cartanFactor (C : Matrix I I k) :
    h.antipodeLeg (tensorMk D.a d (cartanFactor C)) = tensorMk D.a d (cartanFactor (-C)) := by
  set y : ⨂[k] _ : Fin 2, Free I k :=
    algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, C i j • cartanPair i j with hy
  have hneg : algebraMap ℚ k (1 / 2) • (∑ i, ∑ j, (-C) i j • cartanPair (k := k) i j) = -y := by
    simp only [hy, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.neg_apply]
      module
  have hk : ∀ (c : k) z, h.antipodeLeg (c • z) = c • h.antipodeLeg z := fun c z ↦ by
    rw [← C_smul_tensorPower, map_smul, C_smul_tensorPower]
  have hpow : ∀ m : ℕ, h.antipodeLeg (relConst d D.a y ^ m) = relConst d D.a (-y) ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, h.antipodeLeg_one]
    | succ m ih =>
      have hcm : ∀ (p : Fin 2) i, Commute (tensorLeg D.a d p (H D.a d i))
          (relConst d D.a (-y) ^ m) := fun p i ↦ by
        rw [map_neg, hy]
        exact (commute_tensorLeg_H_cartanExponent C p i).neg_right.pow_right m
      rw [pow_succ', pow_succ']
      conv_lhs => arg 2; arg 1; rw [hy, relConst_cartanExponent]
      conv_rhs => arg 1; rw [map_neg, hy, relConst_cartanExponent]
      rw [smul_mul_assoc, hk, neg_mul, smul_mul_assoc, ← smul_neg, Finset.sum_mul, Finset.sum_mul,
        map_sum, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, smul_mul_assoc, hk, h.antipodeLeg_legs_mul, ih, ← smul_neg]
      congr 1
      rw [show (h.antipode (H D.a d i)).unop = -H D.a d i from antipodeHom_H _ _ i,
        map_neg (tensorLeg D.a d (0 : Fin 2)), mul_neg, (hcm 1 j).eq,
        mul_assoc, (commute_tensorLeg_H 1 0 j i).eq]
      exact congrArg Neg.neg ((hcm 0 i).mul_left (hcm 1 j)).eq.symm
  have h1 := (hasAdicSum_tensorMk_expSeries (a := D.a) (d := d) y).map h.antipodeLeg
  simp only [map_smul, hk, hpow] at h1
  refine h1.unique tensorPower_separated ?_
  rw [cartanFactor, hneg]
  exact hasAdicSum_tensorMk_expSeries _

variable (D d) in
/-- The square of the inverse Cartan factor is the sum of the `ℏ ^ |κ| u'(κ) H^κ ⊗ H̆^κ`. -/
theorem hasAdicSum_cartanFactor_square :
    HasAdicSum (X : PowerSeries k)
      (fun κ : I → ℕ ↦ (X : PowerSeries k) ^ (∑ i, κ i) •
        ((∏ i, algebraMap ℚ k ((-1) ^ κ i / (κ i).factorial) * (((d i)⁻¹ ^ κ i : kˣ) : k)) •
          (tensorLeg D.a d (0 : Fin 2) (cartanMonomial D.a d κ) *
            tensorLeg D.a d 1 (fundamentalMonomial D d κ))))
      (tensorMk D.a d (cartanFactor (-(gramMatrix D.a d)⁻¹ + -(gramMatrix D.a d)⁻¹))) := by
  classical
  set G := (gramMatrix D.a d)⁻¹ with hG
  set T := tensorLeg D.a d (n := 2)
  set y : ⨂[k] _ : Fin 2, Free I k :=
    algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, (-G + -G) i j • cartanPair i j with hy
  set A : I → TensorPower D.a d 2 := fun i ↦ T 0 ((d i : k) • H D.a d i)
  set B : I → TensorPower D.a d 2 := fun i ↦ T 1 (fundamentalH D d i)
  set c : I → k := fun i ↦ -↑(d i)⁻¹
  have hy' : relConst d D.a y = ∑ i, c i • (A i * B i) := by
    rw [hy, relConst_cartanExponent, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : (↑(d i)⁻¹ : k) * (d i : k) = 1 := Units.inv_mul _
    have h2 : algebraMap ℚ k (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
      norm_num
    simp only [A, B, c, fundamentalH, map_sum, ← hG, tensorLeg_smul, T, Finset.mul_sum,
      Finset.smul_sum, mul_smul_comm, smul_mul_assoc, smul_smul, Matrix.add_apply,
      Matrix.neg_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    linear_combination (-(G i j)) * h2 + (G i j) * hd
  have hA : ∀ i j, Commute (A i) (A j) := fun i j ↦
    (((commute_H D.a d i j).smul_left (d i : k)).smul_right (d j : k)).map (T 0)
  have hB : ∀ i j, Commute (B i) (B j) := fun i j ↦ (commute_sum_H D d _ _).map (T 1)
  have hAB : ∀ i j, Commute (A i) (B j) := fun i j ↦ commute_tensorLeg _ _
  have hz : ∀ i j, Commute (c i • (A i * B i)) (c j • (A j * B j)) := fun i j ↦
    ((((hA i j).mul_right (hAB i j)).mul_left ((hAB j i).symm.mul_right (hB i j))).smul_left
      _).smul_right _
  have hpow : ∀ m : ℕ, algebraMap ℚ k ((m.factorial : ℚ)⁻¹) • relConst d D.a y ^ m =
      ∑ κ ∈ Finset.piAntidiag (Finset.univ : Finset I) m,
        (∏ i, algebraMap ℚ k ((-1) ^ κ i / (κ i).factorial) * (((d i)⁻¹ ^ κ i : kˣ) : k)) •
          (T 0 (cartanMonomial D.a d κ) * T 1 (fundamentalMonomial D d κ)) := by
    intro m
    rw [hy', Finset.sum_pow_eq_sum_piAntidiag_of_commute (s := Finset.univ) _
      (fun i _ j _ _ ↦ hz i j) m, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    rw [Finset.mem_piAntidiag] at hκ
    have hAp : (((Finset.univ : Finset I) : Set I)).Pairwise
        (Function.onFun Commute fun i ↦ A i ^ κ i) := fun i _ j _ _ ↦ (hA i j).pow_pow _ _
    have hBp : (((Finset.univ : Finset I) : Set I)).Pairwise
        (Function.onFun Commute fun i ↦ B i ^ κ i) := fun i _ j _ _ ↦ (hB i j).pow_pow _ _
    have hABp : (((Finset.univ : Finset I) : Set I)).Pairwise
        (Function.onFun Commute fun i ↦ A i ^ κ i * B i ^ κ i) := fun i _ j _ _ ↦
      (((hA i j).pow_pow _ _).mul_right ((hAB i j).pow_pow _ _)).mul_left
        (((hAB j i).pow_pow _ _).symm.mul_right ((hB i j).pow_pow _ _))
    have hprod : Finset.univ.noncommProd (fun i ↦ (c i • (A i * B i)) ^ κ i)
        (fun i _ j _ _ ↦ (hz i j).pow_pow _ _) =
        (∏ i, c i ^ κ i) •
          (T 0 (cartanMonomial D.a d κ) * T 1 (fundamentalMonomial D d κ)) := by
      refine (Finset.noncommProd_congr rfl (fun i _ ↦ by
        rw [smul_pow, (hAB i i).mul_pow]) _).trans ?_
      refine (noncommProd_smul Finset.univ (fun i ↦ c i ^ κ i)
        (fun i ↦ A i ^ κ i * B i ^ κ i) hABp
        fun i hi j hj hij ↦ ((hABp hi hj hij).smul_left _).smul_right _).trans ?_
      congr 1
      refine (Finset.noncommProd_mul_distrib (fun i ↦ A i ^ κ i) (fun i ↦ B i ^ κ i) hAp hBp
        fun i _ j _ _ ↦ ((hAB j i).pow_pow _ _).symm).trans ?_
      exact congrArg₂ (· * ·)
        ((Finset.map_noncommProd _ _ _ _).trans
          (Finset.noncommProd_congr rfl (fun i _ ↦ map_pow (T 0) _ _) _)).symm
        ((Finset.map_noncommProd _ _ _ _).trans
          (Finset.noncommProd_congr rfl (fun i _ ↦ map_pow (T 1) _ _) _)).symm
    rw [hprod, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_smul]
    congr 1
    have hm := Nat.multinomial_spec Finset.univ κ
    rw [hκ.1] at hm
    have hne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hq : (m.factorial : ℚ)⁻¹ * (Nat.multinomial Finset.univ κ : ℚ) =
        ∏ i, ((κ i).factorial : ℚ)⁻¹ := by
      rw [Finset.prod_inv_distrib, eq_comm, inv_eq_iff_eq_inv, mul_inv, inv_inv, ← div_eq_mul_inv,
        eq_div_iff (Nat.cast_ne_zero.2 fun h0 ↦ Nat.factorial_ne_zero m (by
          rw [← hm, h0, mul_zero])), ← Nat.cast_prod, ← Nat.cast_mul, hm]
    rw [← map_natCast (algebraMap ℚ k) (Nat.multinomial Finset.univ κ), ← map_mul, hq, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [c, div_eq_mul_inv, map_mul, map_pow, map_neg, map_one, Units.val_pow_eq_pow_val]
    rw [neg_pow]
    ring
  intro N
  set s := (Finset.range N).biUnion fun m ↦ Finset.piAntidiag (Finset.univ : Finset I) m with hs
  refine ⟨s, fun s' hs' ↦ ?_⟩
  obtain ⟨v, hv⟩ := (hasAdicSum_tensorMk_expSeries (a := D.a) (d := d) y).exists_sub_sum_range N
  set g : (I → ℕ) → TensorPower D.a d 2 := fun κ ↦
    (∏ i, algebraMap ℚ k ((-1) ^ κ i / (κ i).factorial) * (((d i)⁻¹ ^ κ i : kˣ) : k)) •
      (T 0 (cartanMonomial D.a d κ) * T 1 (fundamentalMonomial D d κ))
  have hsum : ∑ κ ∈ s, (X : PowerSeries k) ^ (∑ i, κ i) • g κ = ∑ m ∈ Finset.range N,
      (X : PowerSeries k) ^ m •
        (algebraMap ℚ k ((m.factorial : ℚ)⁻¹) • relConst d D.a y ^ m) := by
    rw [hs, Finset.sum_biUnion fun p _ q _ hpq ↦ Finset.disjoint_left.2 fun l hp hq ↦
      hpq ((Finset.mem_piAntidiag.1 hp).1.symm.trans (Finset.mem_piAntidiag.1 hq).1)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hpow, Finset.smul_sum]
    exact Finset.sum_congr rfl fun κ hκ ↦ by rw [(Finset.mem_piAntidiag.1 hκ).1]
  refine ⟨v - ∑ κ ∈ s' \ s, (X : PowerSeries k) ^ ((∑ i, κ i) - N) • g κ, ?_⟩
  rw [← Finset.sum_sdiff hs', hsum, smul_sub, ← hv, Finset.smul_sum]
  rw [show ∑ κ ∈ s' \ s, (X : PowerSeries k) ^ N • (X : PowerSeries k) ^ ((∑ i, κ i) - N) • g κ =
      ∑ κ ∈ s' \ s, (X : PowerSeries k) ^ (∑ i, κ i) • g κ from Finset.sum_congr rfl fun κ hκ ↦ by
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (not_lt.1 fun hlt ↦ (Finset.mem_sdiff.1 hκ).2
      (Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 hlt,
        Finset.mem_piAntidiag.2 ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩⟩))]]
  rw [cartanFactor, ← hy]
  abel

end Canon.FormalQuantumGroup

end
