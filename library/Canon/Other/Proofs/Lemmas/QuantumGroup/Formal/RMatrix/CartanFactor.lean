import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.DrinfeldJimbo

/-!
# Conjugation by the Cartan factor of the R-matrix

Modulo the relations of the completed tensor square the series `exp (ℏ ∑ c l m H l ⊗ H m)` moves
a symbol of weight `w` in one leg to the same symbol times an exponential in the other leg and
commutes with the `H`. The coefficients of the Drinfeld–Jimbo R-matrix make that exponential a
`K`.

## Main results

* `Canon.FormalQuantumGroup.expSeries_mul_C_mem`: moving an element past an exponential.
* `Canon.FormalQuantumGroup.cartanExp_mul_left`, `cartanExp_mul_right`: the conjugation.
* `Canon.FormalQuantumGroup.drinfeldJimboCartan_apply`: the coefficients of the R-matrix.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon

namespace HAdic

variable {A : Type*} [Ring A]

/-- A series whose coefficients, as constants, lie in a closed span lies in it. -/
theorem mem_closedSpan_of_C_coeff_mem {S : Set (PowerSeries A)} {u : PowerSeries A}
    (h : ∀ i, C (coeff i u) ∈ closedSpan S) : u ∈ closedSpan S := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  have hu : u = (∑ i ∈ Finset.range N, C (coeff i u) * X ^ i) +
      X ^ N * PowerSeries.mk fun j ↦ coeff (j + N) u := by
    ext j
    simp only [map_add, map_sum, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
      coeff_X_pow_mul']
    split_ifs with h₁ h₂ <;> first | omega | simp_all
  rw [hu]
  refine add_mem (sum_mem fun i _ ↦ TwoSidedIdeal.mul_mem_right _ _ _ ?_)
    (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span (Or.inr rfl)))
  exact (TwoSidedIdeal.mem_iInf _).1 (h i) N

end HAdic

namespace FormalQuantumGroup

universe u

variable {I : Type*} {k : Type u} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}

variable (a d n) in
/-- The elements of the tensor power that vanish in the completed one as constant series. -/
def constIdeal : TwoSidedIdeal (⨂[k] _ : Fin n, Free I k) :=
  TwoSidedIdeal.comap (C : (⨂[k] _ : Fin n, Free I k) →+* _) (relationIdeal d a n)

/-- A constant lies in `constIdeal` when its constant series lies in the ideal of relations. -/
theorem mem_constIdeal {x : ⨂[k] _ : Fin n, Free I k} :
    x ∈ constIdeal a d n ↔ C x ∈ relationIdeal d a n :=
  TwoSidedIdeal.mem_comap _

variable (a d n) in
/-- The quotient by `constIdeal`. -/
def constQuotient : (⨂[k] _ : Fin n, Free I k) →ₐ[k] (constIdeal a d n).ringCon.Quotient :=
  (constIdeal a d n).ringCon.mkₐ k

/-- Two constants have one class when their difference lies in `constIdeal`. -/
theorem constQuotient_eq_iff {x y : ⨂[k] _ : Fin n, Free I k} :
    constQuotient a d n x = constQuotient a d n y ↔ x - y ∈ constIdeal a d n :=
  Quotient.eq''.trans (TwoSidedIdeal.rel_iff _ _ _)

/-- Series that agree in the quotient by `constIdeal` agree modulo the relations. -/
theorem sub_mem_of_map_constQuotient_eq {u v : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (h : mapAlgHom (constQuotient a d n) u = mapAlgHom (constQuotient a d n) v) :
    u - v ∈ relationIdeal d a n := by
  refine HAdic.mem_closedSpan_of_C_coeff_mem fun i ↦ mem_constIdeal.1 ?_
  rw [map_sub]
  refine constQuotient_eq_iff.1 ?_
  simpa [mapAlgHom_apply] using congrArg (coeff i) h

/-- If `x e = e (x + y)` and `x` commutes with `y` modulo the relations then
`exp (ℏ x) e = e exp (ℏ y) exp (ℏ x)` modulo the relations. -/
theorem expSeries_mul_C_mem {x y e : ⨂[k] _ : Fin n, Free I k}
    (h : constQuotient a d n x * constQuotient a d n e =
      constQuotient a d n e * (constQuotient a d n x + constQuotient a d n y))
    (hxy : Commute (constQuotient a d n x) (constQuotient a d n y)) :
    expSeries (k := k) x * C e - C e * expSeries (k := k) y * expSeries (k := k) x ∈
      relationIdeal d a n := by
  refine sub_mem_of_map_constQuotient_eq ?_
  simp only [map_mul, mapAlgHom_expSeries_apply]
  rw [mul_assoc _ (expSeries (k := k) _), ← expSeries_add_of_commute hxy.symm,
    add_comm (constQuotient a d n y), mapAlgHom_apply, map_C]
  refine PowerSeries.ext fun i ↦ ?_
  simp only [coeff_mul_C, coeff_C_mul, expSeries, coeff_mk, smul_mul_assoc, mul_smul_comm]
  exact congrArg _ (SemiconjBy.pow_right (a := constQuotient a d n e) h.symm i).eq.symm

/-- Exponentials of elements commuting modulo the relations with a series commute with it modulo
the relations. -/
theorem expSeries_commute_mem {x : ⨂[k] _ : Fin n, Free I k}
    {u : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (h : ∀ m, Commute (constQuotient a d n x) (constQuotient a d n (coeff m u))) :
    expSeries (k := k) x * u - u * expSeries (k := k) x ∈ relationIdeal d a n := by
  refine sub_mem_of_map_constQuotient_eq ?_
  simp only [map_mul, mapAlgHom_expSeries_apply]
  exact (expSeries_commute_of_coeff fun m ↦ by simpa [mapAlgHom_apply] using h m).eq

section Legs

variable (a d) in
/-- A symbol in a leg of the tensor square, modulo the relations. -/
def legConst (p : Fin n) : Free I k →ₐ[k] (constIdeal a d n).ringCon.Quotient :=
  (constQuotient a d n).comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Free I k) p)

/-- A constant relator vanishes in every leg. -/
theorem legConst_eq_zero_of_rel {x : Free I k} (h : Rel d a (C x)) (p : Fin n) :
    legConst a d p x = 0 := by
  rw [legConst, AlgHom.comp_apply, ← map_zero (constQuotient a d n)]
  refine constQuotient_eq_iff.2 ?_
  rw [sub_zero, mem_constIdeal, ← legSeries_C_apply]
  exact HAdic.subset_closedSpan _ ⟨p, _, h, rfl⟩

/-- Constants in different legs commute. -/
theorem commute_legConst {p p' : Fin n} (h : p ≠ p') (x y : Free I k) :
    Commute (legConst a d p x) (legConst a d p' y) :=
  (commute_singleAlgHom h x y).map (constQuotient a d n)

/-- The symbols `H` in any legs commute. -/
theorem commute_legConst_H (p p' : Fin n) (l m : I) :
    Commute (legConst a d p (freeH l)) (legConst a d p' (freeH m)) := by
  rcases eq_or_ne p p' with rfl | h
  · rw [Commute, SemiconjBy, ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
    exact legConst_eq_zero_of_rel (Rel.H_H l m) _
  · exact commute_legConst h _ _

/-- A symbol has weight `wt` when `[H l, x] = wt l • x` modulo the relations. -/
def HasWeight (p : Fin n) (x : Free I k) (wt : I → k) : Prop :=
  ∀ l, legConst a d p (freeH l) * legConst a d p x =
    legConst a d p x * legConst a d p (freeH l) + wt l • legConst a d p x

/-- The symbol `E j` has the weight `α_j`. -/
theorem hasWeight_freeE (p : Fin n) (j : I) :
    HasWeight (d := d) (a := a) p (freeE j) fun l ↦ (a l j : k) := fun l ↦ by
  have := legConst_eq_zero_of_rel (Rel.H_E (d := d) (a := a) l j) p
  simp only [map_sub, map_mul, map_smul] at this
  rw [← sub_eq_zero, ← this]
  abel

/-- The symbol `F j` has the weight `-α_j`. -/
theorem hasWeight_freeF (p : Fin n) (j : I) :
    HasWeight (d := d) (a := a) p (freeF j) fun l ↦ -(a l j : k) := fun l ↦ by
  have := legConst_eq_zero_of_rel (Rel.H_F (d := d) (a := a) l j) p
  simp only [map_add, map_sub, map_mul, map_smul] at this
  rw [← sub_eq_zero, ← this, neg_smul]
  abel

variable [Fintype I] [DecidableEq I]

/-- The exponent `∑ c l m H l ⊗ H m` of a Cartan factor. -/
def cartanPairExponent (c : I → I → k) : ⨂[k] _ : Fin 2, Free I k :=
  ∑ l, ∑ m, c l m • cartanPair l m

omit [DecidableEq I] in
/-- The class of the exponent of a Cartan pairing in the constants of the two legs. -/
theorem constQuotient_cartanPairExponent (c : I → I → k) :
    constQuotient a d 2 (cartanPairExponent c) =
      ∑ l, ∑ m, c l m • (legConst a d 0 (freeH l) * legConst a d 1 (freeH m)) := by
  simp only [cartanPairExponent, cartanPair, map_sum, map_smul, map_mul]
  rfl

omit [DecidableEq I] in
/-- The exponent commutes with the `H` in either leg. -/
theorem commute_cartanPairExponent_H (c : I → I → k) (p : Fin 2) (i : I) :
    Commute (constQuotient a d 2 (cartanPairExponent c)) (legConst a d p (freeH i)) := by
  rw [constQuotient_cartanPairExponent]
  exact Commute.sum_left _ _ _ fun l _ ↦ Commute.sum_left _ _ _ fun m _ ↦
    ((commute_legConst_H 0 p l i).mul_left (commute_legConst_H 1 p m i)).smul_left _

/-- The Cartan factor moves a symbol of weight `wt` in the first leg to the symbol times
`exp (ℏ t H j)` in the second when `∑ wt l c l m` is `t` at `m = j` and zero elsewhere. -/
theorem cartanExp_mul_left (c : I → I → k) {x : Free I k} {wt : I → k} {t : k} {j : I}
    (hx : HasWeight (d := d) (a := a) (0 : Fin 2) x wt)
    (hc : ∀ m, ∑ l, wt l * c l m = if m = j then t else 0) :
    expSeries (k := k) (cartanPairExponent c) * legSeries 0 (C x) -
        legSeries 0 (C x) * legSeries 1 (expSeries (k := k) (t • freeH j)) *
          expSeries (k := k) (cartanPairExponent c) ∈ relationIdeal d a 2 := by
  rw [legSeries_C_apply, show legSeries (k := k) (1 : Fin 2) (expSeries (k := k) (t • freeH j)) =
    expSeries (k := k) (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1
      (t • freeH j)) from mapAlgHom_expSeries_apply _ _]
  refine expSeries_mul_C_mem ?_ ?_
  · change constQuotient a d 2 (cartanPairExponent c) * legConst a d (0 : Fin 2) x =
      legConst a d (0 : Fin 2) x * (_ + legConst a d (1 : Fin 2) (t • freeH j))
    rw [mul_add, constQuotient_cartanPairExponent, Finset.mul_sum, Finset.sum_mul]
    have e : ∑ l, ∑ m, (wt l * c l m) • (legConst a d (0 : Fin 2) x * legConst a d 1 (freeH m)) =
        legConst a d (0 : Fin 2) x * legConst a d (1 : Fin 2) (t • freeH j) := by
      rw [Finset.sum_comm]
      simp [← Finset.sum_smul, hc, map_smul]
    rw [← e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_mul_assoc, mul_assoc,
        (commute_legConst (d := d) (a := a) (by decide : (1 : Fin 2) ≠ 0) (freeH m) x).eq,
      ← mul_assoc, hx l, add_mul, smul_add, mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
      mul_comm (c l m)]
  · rw [show constQuotient a d 2 (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 ↦ Free I k) 1 (t • freeH j)) = legConst a d (1 : Fin 2) (t • freeH j)
            from rfl,
      map_smul]
    exact (commute_cartanPairExponent_H c 1 j).smul_right t

/-- The Cartan factor moves a symbol of weight `wt` in the second leg to `exp (ℏ t H j)` in the
first times the symbol when `∑ c l m wt m` is `t` at `l = j` and zero elsewhere. -/
theorem cartanExp_mul_right (c : I → I → k) {x : Free I k} {wt : I → k} {t : k} {j : I}
    (hx : HasWeight (d := d) (a := a) (1 : Fin 2) x wt)
    (hc : ∀ l, ∑ m, wt m * c l m = if l = j then t else 0) :
    expSeries (k := k) (cartanPairExponent c) * legSeries 1 (C x) -
        legSeries 0 (expSeries (k := k) (t • freeH j)) * legSeries 1 (C x) *
          expSeries (k := k) (cartanPairExponent c) ∈ relationIdeal d a 2 := by
  have hswap : legSeries (k := k) (0 : Fin 2) (expSeries (k := k) (t • freeH j)) *
      legSeries 1 (C x) = legSeries 1 (C x) * legSeries 0 (expSeries (k := k) (t • freeH j)) :=
    HAdic.commute_of_coeff fun a b ↦ by
      simp only [legSeries, mapAlgHom_apply, coeff_map]
      exact commute_singleAlgHom (k := k) (A := Free I k) (by decide : (0 : Fin 2) ≠ 1) _ _
  rw [hswap, legSeries_C_apply, show legSeries (k := k) (0 : Fin 2)
      (expSeries (k := k) (t • freeH j)) = expSeries (k := k) (PiTensorProduct.singleAlgHom
      (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 (t • freeH j)) from mapAlgHom_expSeries_apply _ _]
  refine expSeries_mul_C_mem ?_ ?_
  · change constQuotient a d 2 (cartanPairExponent c) * legConst a d (1 : Fin 2) x =
      legConst a d (1 : Fin 2) x * (_ + legConst a d (0 : Fin 2) (t • freeH j))
    rw [mul_add, constQuotient_cartanPairExponent, Finset.mul_sum, Finset.sum_mul]
    have e : ∑ l, ∑ m, (wt m * c l m) • (legConst a d (1 : Fin 2) x * legConst a d 0 (freeH l)) =
        legConst a d (1 : Fin 2) x * legConst a d (0 : Fin 2) (t • freeH j) := by
      simp [← Finset.sum_smul, hc, map_smul]
    rw [← e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_mul_assoc, mul_assoc, hx m, mul_add, smul_add, ← mul_assoc,
      (commute_legConst (d := d) (a := a) (by decide : (0 : Fin 2) ≠ 1) (freeH l) x).eq, mul_assoc,
          mul_smul_comm,
      mul_smul_comm, smul_smul,
          (commute_legConst (d := d) (a := a) (by decide : (0 : Fin 2) ≠ 1) (freeH l) x).eq,
      mul_comm (c l m)]
  · rw [show constQuotient a d 2 (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 ↦ Free I k) 0 (t • freeH j)) = legConst a d (0 : Fin 2) (t • freeH j)
            from rfl,
      map_smul]
    exact (commute_cartanPairExponent_H c 0 j).smul_right t

omit [DecidableEq I] in
/-- The Cartan factor commutes with the `H` in either leg. -/
theorem cartanExp_commute_H (c : I → I → k) (p : Fin 2) (i : I) :
    expSeries (k := k) (cartanPairExponent c) * legSeries p (C (freeH i)) -
      legSeries p (C (freeH i)) * expSeries (k := k) (cartanPairExponent c) ∈
          relationIdeal d a 2 := by
  refine expSeries_commute_mem fun m ↦ ?_
  rw [legSeries_C_apply, coeff_C]
  split_ifs
  · exact commute_cartanPairExponent_H c p i
  · simp

omit [DecidableEq I] in
/-- The Cartan factor commutes with the exponentials of the `H` in either leg. -/
theorem cartanExp_commute_exp (c : I → I → k) (p : Fin 2) (i : I) (t : k) :
    expSeries (k := k) (cartanPairExponent c) * legSeries p (expSeries (k := k) (t • freeH i)) -
      legSeries p (expSeries (k := k) (t • freeH i)) * expSeries (k := k) (cartanPairExponent c) ∈
        relationIdeal d a 2 := by
  refine expSeries_commute_mem fun m ↦ ?_
  have h : Commute (constQuotient a d 2 (cartanPairExponent c)) (legConst a d p (t • freeH i)) := by
    rw [map_smul]
    exact (commute_cartanPairExponent_H c p i).smul_right t
  rw [legSeries, mapAlgHom_expSeries_apply, expSeries, coeff_mk, map_smul, map_pow]
  exact (h.pow_right m).smul_right _

end Legs

section Coefficients

variable (k) [Fintype I] [DecidableEq I] (D : CartanDatum I)

/-- The coefficients `d_l c_lm d_m` of the Drinfeld–Jimbo Cartan factor, `c` inverse to the
symmetrised Cartan matrix. -/
def drinfeldJimboCartan (l m : I) : k :=
  algebraMap ℚ k ((D.d l : ℚ) * (Matrix.of fun i j ↦ ((D.d i : ℤ) * D.a i j : ℚ))⁻¹ l m * D.d m)

/-- The coefficients contract with a column of the Cartan matrix to the symmetriser, from either
side. -/
theorem drinfeldJimboCartan_apply (hD : D.IsFiniteType) (j : I) :
    (∀ m, ∑ l, (D.a l j : k) * drinfeldJimboCartan k D l m =
        if m = j then (D.d j : k) else 0) ∧
      ∀ l, ∑ m, (D.a m j : k) * drinfeldJimboCartan k D l m =
        if l = j then (D.d j : k) else 0 := by
  set B : Matrix I I ℚ := Matrix.of fun i j ↦ ((D.d i : ℤ) * D.a i j : ℚ) with hB
  have hBe : B = D.dotMatrix := by
    ext i j
    simp [B, CartanDatum.dotMatrix, CartanDatum.dot]
  have hsymm : ∀ l m, B l m = B m l := fun l m ↦ by
    simp [hBe, CartanDatum.dotMatrix, D.dot_comm l m]
  have hu : IsUnit B.det := by
    obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) :=
      Subsingleton.elim _ _
    rw [hBe]
    classical exact (Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit_dotMatrix
  have hl : ∀ m, ∑ l, B j l * B⁻¹ l m = (1 : Matrix I I ℚ) j m := fun m ↦ by
    rw [← Matrix.mul_nonsing_inv B hu, Matrix.mul_apply]
  have hr : ∀ l, ∑ m, B⁻¹ l m * B m j = (1 : Matrix I I ℚ) l j := fun l ↦ by
    rw [← Matrix.nonsing_inv_mul B hu, Matrix.mul_apply]
  have cast : ∀ l, (D.a l j : k) = algebraMap ℚ k (D.a l j : ℚ) := fun l ↦ by simp
  constructor
  · intro m
    calc ∑ l, (D.a l j : k) * drinfeldJimboCartan k D l m
        = algebraMap ℚ k ((∑ l, B j l * B⁻¹ l m) * D.d m) := by
          simp only [drinfeldJimboCartan, cast, ← map_mul, ← map_sum, Finset.sum_mul, ← hB]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hsymm j l]
          simp only [B, Matrix.of_apply]
          push_cast
          ring
      _ = _ := by
          rw [hl, Matrix.one_apply]
          rcases eq_or_ne m j with rfl | h <;> simp [*, Ne.symm]
  · intro l
    calc ∑ m, (D.a m j : k) * drinfeldJimboCartan k D l m
        = algebraMap ℚ k ((D.d l : ℚ) * ∑ m, B⁻¹ l m * B m j) := by
          simp only [drinfeldJimboCartan, cast, ← map_mul, ← map_sum, Finset.mul_sum, ← hB]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [B, Matrix.of_apply]
          push_cast
          ring
      _ = _ := by
          rw [hr, Matrix.one_apply]
          rcases eq_or_ne l j with rfl | h <;> simp [*]

end Coefficients

end FormalQuantumGroup

end Canon

end
