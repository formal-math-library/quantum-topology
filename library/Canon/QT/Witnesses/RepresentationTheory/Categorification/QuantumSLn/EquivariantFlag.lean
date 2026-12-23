import Canon.RepresentationTheory.Categorification.QuantumSLn.EquivariantFlag
import Canon.RepresentationTheory.Categorification.QuantumSLn.EquivariantFlag.Sanity

open MvPolynomial
open scoped TensorProduct

noncomputable section

namespace QT.Witnesses.RepresentationTheory.Categorification.QuantumSLn.EquivariantFlag

open NStepFlag NStepFlag.EqSanity

/-- Ring maps out of `H^G_K` agree if they agree on the variables. -/
theorem eqHom_ext {m : ℕ} {K : DimSeq m} {R : Type} [Semiring R] (f g : EqCohomology K →+* R)
    (h : ∀ v, f (Ideal.Quotient.mk _ (X v)) = g (Ideal.Quotient.mk _ (X v))) : f = g :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun
    (RingHom.ext_rat ((f.comp (Ideal.Quotient.mk _)).comp C)
      ((g.comp (Ideal.Quotient.mk _)).comp C)) q) h)

/-- The variables above the rank of their block vanish in `H^G_K`. -/
theorem mk_X_above {m : ℕ} (K : DimSeq m) (hK : IsValid K) (j : Fin (m + 1)) (a : ℕ)
    (h : blockSize K j ≤ a) : (Ideal.Quotient.mk (eqRelations K) (X (j, a)) : EqCohomology K) =
      0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, eqRelations, if_pos hK]
  exact Ideal.subset_span ⟨j, a, h, rfl⟩

/-- The values of `lineLift` on the variables. -/
def phi {m : ℕ} (K : DimSeq m) {R : Type} [Zero R] (e : Fin (m + 1) → R)
    (v : Fin (m + 1) × ℕ) : R :=
  if v.2 = 0 ∧ 0 < blockSize K v.1 then e v.1 else 0

/-- The ring map `H^G_K → R` sending the first Chern class `x(K)_{j,1}` of each
nonempty block to `e j`, every other variable to `0`. -/
def lineLift {m : ℕ} (K : DimSeq m) (hK : IsValid K) {R : Type} [CommRing R] [Algebra ℚ R]
    (e : Fin (m + 1) → R) : EqCohomology K →+* R :=
  Ideal.Quotient.lift _ (aeval (R := ℚ) (phi K e)).toRingHom fun p hp => by
    rw [eqRelations, if_pos hK] at hp
    refine RingHom.mem_ker.1 ((Ideal.span_le.2 ?_ :
      _ ≤ RingHom.ker (aeval (R := ℚ) (phi K e)).toRingHom) hp)
    rintro _ ⟨j, a, hja, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, phi,
      if_neg (by simp only at hja ⊢; omega)]

/-- `lineLift` on classes of polynomials. -/
theorem lineLift_mk {m : ℕ} (K : DimSeq m) (hK : IsValid K) {R : Type} [CommRing R]
    [Algebra ℚ R] (e : Fin (m + 1) → R) (p : MvPolynomial (Fin (m + 1) × ℕ) ℚ) :
    lineLift K hK e (Ideal.Quotient.mk _ p) =
      aeval (R := ℚ) (phi K e) p :=
  rfl

/-- `lineLift` on a variable. -/
theorem lineLift_X {m : ℕ} (K : DimSeq m) (hK : IsValid K) {R : Type} [CommRing R]
    [Algebra ℚ R] (e : Fin (m + 1) → R) (v : Fin (m + 1) × ℕ) :
    lineLift K hK e (Ideal.Quotient.mk _ (X v)) = phi K e v := by
  rw [lineLift_mk, aeval_X]

/-- `lineLift` on the first Chern class of a nonempty block. -/
theorem lineLift_pos {m : ℕ} (K : DimSeq m) (hK : IsValid K) {R : Type} [CommRing R]
    [Algebra ℚ R] (e : Fin (m + 1) → R) (j : Fin (m + 1)) (h : 0 < blockSize K j) :
    lineLift K hK e (Ideal.Quotient.mk _ (X (j, 0))) = e j := by
  rw [lineLift_X]; exact if_pos ⟨rfl, h⟩

/-- `ℚ[x, y]`, `x = X 0`, `y = X 1`. -/
abbrev P : Type := MvPolynomial (Fin 2) ℚ

/-- The swap `x ↔ y`. -/
def swapP : P →ₐ[ℚ] P := aeval ![X 1, X 0]

/-- The divided difference of `x^a y^b`,
`∑_{f<a} x^{a+b-1-f} y^f - ∑_{g<b} x^{a+b-1-g} y^g`. -/
def dd (a b : ℕ) : P :=
  ∑ f ∈ Finset.range a, X 0 ^ (a + b - 1 - f) * X 1 ^ f -
    ∑ g ∈ Finset.range b, X 0 ^ (a + b - 1 - g) * X 1 ^ g

/-- The divided difference `∂ : ℚ[x, y] → ℚ[x, y]`, `∂ p = (p - swap p) / (x - y)`. -/
def ddOp : P →ₗ[ℚ] P := (basisMonomials (Fin 2) ℚ).constr ℚ fun u => dd (u 0) (u 1)

/-- The telescoping sum `(x - y) ∑_{f<n} x^{N-1-f} y^f = x^N - x^{N-n} y^n`. -/
theorem telescope (N : ℕ) : ∀ n ≤ N, (X 0 - X 1 : P) *
    ∑ f ∈ Finset.range n, X 0 ^ (N - 1 - f) * X 1 ^ f = X 0 ^ N - X 0 ^ (N - n) * X 1 ^ n
  | 0, _ => by simp
  | n + 1, h => by
    rw [Finset.sum_range_succ, mul_add, telescope N n (by omega),
      show N - n = N - 1 - n + 1 by omega, show N - 1 - n = N - (n + 1) by omega]
    ring

/-- `(x - y) · dd a b = x^a y^b - x^b y^a`. -/
theorem dd_spec (a b : ℕ) : (X 0 - X 1 : P) * dd a b = X 0 ^ a * X 1 ^ b - X 0 ^ b * X 1 ^ a := by
  rw [dd, mul_sub, telescope _ a (by omega), telescope _ b (by omega),
    show a + b - a = b by omega, show a + b - b = a by omega]
  ring

/-- The monomials of `ℚ[x, y]`. -/
theorem monomial_eq_xy (u : Fin 2 →₀ ℕ) (c : ℚ) :
    monomial u c = C c * (X 0 ^ u 0 * X 1 ^ u 1 : P) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]

/-- `∂ (x^a y^b) = dd a b`. -/
theorem ddOp_xy (a b : ℕ) : ddOp (X 0 ^ a * X 1 ^ b) = dd a b := by
  have := monomial_eq_xy (Finsupp.single 0 a + Finsupp.single 1 b) 1
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply, Fin.isValue,
    one_ne_zero, zero_ne_one, ↓reduceIte, add_zero, zero_add, map_one, one_mul] at this
  have hb : basisMonomials (Fin 2) ℚ (Finsupp.single 0 a + Finsupp.single 1 b) =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by rw [coe_basisMonomials]
  rw [← this, ddOp, ← hb, Module.Basis.constr_basis]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply, Fin.isValue,
    one_ne_zero, zero_ne_one, ↓reduceIte, add_zero, zero_add]

/-- `(x - y) ∂ p = p - swap p`. -/
theorem ddOp_spec (p : P) : (X 0 - X 1 : P) * ddOp p = p - swapP p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [monomial_eq_xy, ← smul_eq_C_mul, map_smul, ddOp_xy, mul_smul_comm, dd_spec, map_smul]
    simp only [swapP, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_sub]
    ring_nf
  | add p q hp hq => rw [map_add, mul_add, hp, hq, map_add]; ring

/-- `x - y ≠ 0`. -/
theorem X_sub_X_ne_zero : (X 0 - X 1 : P) ≠ 0 :=
  sub_ne_zero.2 fun h => absurd (MvPolynomial.X_injective h) (by decide)

/-- `∂` is linear over the symmetric polynomials. -/
theorem ddOp_mul (s p : P) (hs : swapP s = s) : ddOp (s * p) = s * ddOp p := by
  refine mul_left_cancel₀ X_sub_X_ne_zero ?_
  rw [ddOp_spec, mul_left_comm, ddOp_spec, map_mul, hs]
  ring

/-- `x + y` is symmetric. -/
theorem swapP_add : swapP (X 1 + X 0) = X 1 + X 0 := by
  simp only [swapP, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- `x y` is symmetric. -/
theorem swapP_mul : swapP (X 1 * X 0) = X 1 * X 0 := by
  simp only [swapP, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- `x + y` is symmetric. -/
theorem swapP_add' : swapP (X 0 + X 1) = X 0 + X 1 := by
  simp only [swapP, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- `x y` is symmetric. -/
theorem swapP_mul' : swapP (X 0 * X 1) = X 0 * X 1 := by
  simp only [swapP, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- The swap on monomials. -/
theorem swapP_xy (a b : ℕ) : swapP (X 0 ^ a * X 1 ^ b) = X 0 ^ b * X 1 ^ a := by
  simp only [swapP, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

section TwoLetter

variable {r : ℕ} (k : DimSeq r) (s s' : ℤˣ × Fin r)

/-- Pure tensors of `H^{G,s s'}_k`. -/
def tm (x : (eqTwoStep s (signedAction [s'] k)).1) (y : (eqIterated k [s']).1) :
    (eqIterated k [s, s']).1 :=
  letI := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  letI := (eqIterated k [s']).2.1.toAlgebra
  x ⊗ₜ[EqRingOf (signedAction [s'] k)] y

/-- `x ↦ x ⊗ 1`. -/
def tmL : (eqTwoStep s (signedAction [s'] k)).1 →+* (eqIterated k [s, s']).1 :=
  letI := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  letI := (eqIterated k [s']).2.1.toAlgebra
  Algebra.TensorProduct.includeLeftRingHom

/-- `y ↦ 1 ⊗ y`. -/
def tmR : (eqIterated k [s']).1 →+* (eqIterated k [s, s']).1 :=
  letI := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  letI := (eqIterated k [s']).2.1.toAlgebra
  (Algebra.TensorProduct.includeRight (R := EqRingOf (signedAction [s'] k))
    (A := (eqTwoStep s (signedAction [s'] k)).1)).toRingHom

theorem tmL_apply (x : (eqTwoStep s (signedAction [s'] k)).1) : tmL k s s' x = tm k s s' x 1 :=
  rfl

theorem tmR_apply (y : (eqIterated k [s']).1) : tmR k s s' y = tm k s s' 1 y := rfl

/-- Products of pure tensors. -/
theorem tm_mul (x x' : (eqTwoStep s (signedAction [s'] k)).1) (y y' : (eqIterated k [s']).1) :
    tm k s s' x y * tm k s s' x' y' = tm k s s' (x * x') (y * y') := by
  let _ := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (eqIterated k [s']).2.1.toAlgebra
  exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

/-- A pure tensor is `(x ⊗ 1)(1 ⊗ y)`. -/
theorem tm_eq (x : (eqTwoStep s (signedAction [s'] k)).1) (y : (eqIterated k [s']).1) :
    tm k s s' x y = tmL k s s' x * tmR k s s' y := by
  rw [tmL_apply, tmR_apply, tm_mul, mul_one, one_mul]

/-- The middle ring passes across the tensor sign. -/
theorem tm_balance (b : EqRingOf (signedAction [s'] k)) :
    tmL k s s' ((eqTwoStep s (signedAction [s'] k)).2.2 b) =
      tmR k s s' ((eqIterated k [s']).2.1 b) := by
  let _ := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (eqIterated k [s']).2.1.toAlgebra
  have h1 : (eqTwoStep s (signedAction [s'] k)).2.2 b =
      b • (1 : (eqTwoStep s (signedAction [s'] k)).1) := by
    rw [Algebra.smul_def, mul_one]; rfl
  have h2 : (eqIterated k [s']).2.1 b = b • (1 : (eqIterated k [s']).1) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [tmL_apply, tmR_apply, tm, tm, h1, h2]
  exact (TensorProduct.smul_tmul' b (1 : (eqTwoStep s (signedAction [s'] k)).1)
    (1 : (eqIterated k [s']).1)).symm.trans (TensorProduct.tmul_smul b
      (1 : (eqTwoStep s (signedAction [s'] k)).1) (1 : (eqIterated k [s']).1)).symm

/-- Ring maps out of `H^{G,s s'}_k` agreeing on both factors agree. -/
theorem tm_ringHom_ext {R : Type} [Semiring R] (f g : (eqIterated k [s, s']).1 →+* R)
    (hL : f.comp (tmL k s s') = g.comp (tmL k s s'))
    (hR : f.comp (tmR k s s') = g.comp (tmR k s s')) : f = g := by
  let _ := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (eqIterated k [s']).2.1.toAlgebra
  refine RingHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact f.map_zero.trans g.map_zero.symm
  | tmul x y =>
    change f (tm k s s' x y) = g (tm k s s' x y)
    rw [tm_eq, map_mul, map_mul]
    exact congrArg₂ (· * ·) (RingHom.congr_fun hL x) (RingHom.congr_fun hR y)
  | add z z' hz hz' =>
    exact (f.map_add z z').trans ((congrArg₂ (· + ·) hz hz').trans (g.map_add z z').symm)

/-- The ring map `H^{G,s s'}_k → R`, `x ⊗ y ↦ θL x · θR y`. -/
def theta {R : Type} [CommRing R] (θL : (eqTwoStep s (signedAction [s'] k)).1 →+* R)
    (θR : (eqIterated k [s']).1 →+* R)
    (h : θL.comp (eqTwoStep s (signedAction [s'] k)).2.2 =
      θR.comp (eqIterated k [s']).2.1) : (eqIterated k [s, s']).1 →+* R :=
  letI := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  letI := (eqIterated k [s']).2.1.toAlgebra
  letI := (θR.comp (eqIterated k [s']).2.1).toAlgebra
  haveI : IsScalarTower (EqRingOf (signedAction [s'] k)) (EqRingOf (signedAction [s'] k))
    (eqTwoStep s (signedAction [s'] k)).1 := ⟨fun x y z => mul_smul x y z⟩
  haveI : IsScalarTower (EqRingOf (signedAction [s'] k)) (EqRingOf (signedAction [s'] k)) R :=
    ⟨fun x y z => mul_smul x y z⟩
  (Algebra.TensorProduct.lift
    ({ θL with commutes' := fun b => RingHom.congr_fun h b } :
      (eqTwoStep s (signedAction [s'] k)).1 →ₐ[EqRingOf (signedAction [s'] k)] R)
    ({ θR with commutes' := fun _ => rfl } :
      (eqIterated k [s']).1 →ₐ[EqRingOf (signedAction [s'] k)] R)
    fun _ _ => Commute.all _ _).toRingHom

/-- `theta` on pure tensors. -/
theorem theta_tm {R : Type} [CommRing R] (θL : (eqTwoStep s (signedAction [s'] k)).1 →+* R)
    (θR : (eqIterated k [s']).1 →+* R)
    (h : θL.comp (eqTwoStep s (signedAction [s'] k)).2.2 = θR.comp (eqIterated k [s']).2.1)
    (x : (eqTwoStep s (signedAction [s'] k)).1) (y : (eqIterated k [s']).1) :
    theta k s s' θL θR h (tm k s s' x y) = θL x * θR y := by
  let _ := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (eqIterated k [s']).2.1.toAlgebra
  let _ := (θR.comp (eqIterated k [s']).2.1).toAlgebra
  have : IsScalarTower (EqRingOf (signedAction [s'] k)) (EqRingOf (signedAction [s'] k))
    (eqTwoStep s (signedAction [s'] k)).1 := ⟨fun x y z => mul_smul x y z⟩
  have : IsScalarTower (EqRingOf (signedAction [s'] k)) (EqRingOf (signedAction [s'] k)) R :=
    ⟨fun x y z => mul_smul x y z⟩
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem theta_tmL {R : Type} [CommRing R] (θL : (eqTwoStep s (signedAction [s'] k)).1 →+* R)
    (θR : (eqIterated k [s']).1 →+* R)
    (h : θL.comp (eqTwoStep s (signedAction [s'] k)).2.2 = θR.comp (eqIterated k [s']).2.1)
    (x : (eqTwoStep s (signedAction [s'] k)).1) : theta k s s' θL θR h (tmL k s s' x) = θL x := by
  rw [tmL_apply, theta_tm, map_one, mul_one]

theorem theta_tmR {R : Type} [CommRing R] (θL : (eqTwoStep s (signedAction [s'] k)).1 →+* R)
    (θR : (eqIterated k [s']).1 →+* R)
    (h : θL.comp (eqTwoStep s (signedAction [s'] k)).2.2 = θR.comp (eqIterated k [s']).2.1)
    (y : (eqIterated k [s']).1) : theta k s s' θL θR h (tmR k s s' y) = θR y := by
  rw [tmR_apply, theta_tm, map_one, one_mul]

/-- The left ring acts on the left factor. -/
theorem left_act (a : EqRingOf (signedAction [s, s'] k)) :
    (eqIterated k [s, s']).2.1 a = tmL k s s' ((eqTwoStep s (signedAction [s'] k)).2.1 a) :=
  rfl

/-- The right ring acts on the right factor. -/
theorem right_act (b : EqCohomology k) :
    (eqIterated k [s, s']).2.2 b = tmR k s s' ((eqIterated k [s']).2.2 b) :=
  rfl

/-- `ξ` on the left strand. -/
def xiL : (eqTwoStep s (signedAction [s'] k)).1 := eqLetterXi s (signedAction [s'] k)

/-- `ξ` on the right strand. -/
def xiR : (eqIterated k [s']).1 := eqLetterXi s' (some k)

/-- `ξ^p ⊗ ξ^q` as a pure tensor. -/
theorem strand_tm (p q : ℕ) :
    eqStrandDiagram k [s, s'] [(p, 1), (q, 1)] =
      tm k s s' (xiL k s s' ^ p) (xiR k s' ^ q) := by
  change tm k s s' (eqLetterDiagram s (signedAction [s'] k) (p, 1))
    (eqLetterDiagram s' (some k) (q, 1)) = _
  simp only [eqLetterDiagram, map_one, mul_one]
  rfl

/-- `ℚ → H^{G,s s'}_k`. -/
abbrev ratM : ℚ →+* (eqIterated k [s, s']).1 := eqRatConst k [s, s']

/-- `ℚ[x, y] → H^{G,s s'}_k`, `x ↦ ξ ⊗ 1`, `y ↦ 1 ⊗ ξ`. -/
def iota : P →+* (eqIterated k [s, s']).1 :=
  eval₂Hom (ratM k s s') ![tmL k s s' (xiL k s s'), tmR k s s' (xiR k s')]

theorem iota_X0 : iota k s s' (X 0) = tmL k s s' (xiL k s s') := by
  rw [iota, eval₂Hom_X']; rfl

theorem iota_X1 : iota k s s' (X 1) = tmR k s s' (xiR k s') := by
  rw [iota, eval₂Hom_X']; rfl

/-- `ξ^p ⊗ ξ^q = ι (x^p y^q)`. -/
theorem strand_iota (p q : ℕ) :
    eqStrandDiagram k [s, s'] [(p, 1), (q, 1)] = iota k s s' (X 0 ^ p * X 1 ^ q) := by
  rw [strand_tm, tm_eq, map_mul, map_pow, map_pow, map_pow, map_pow, iota_X0, iota_X1]

/-- `ι ∘ D ∘ Θ` is a bimodule map when `Θ` inverts `ι`, `Θ` of the ring actions is
symmetric and `D` is linear over the symmetric polynomials. -/
theorem isEqBimodHom_conj (Θ : (eqIterated k [s, s']).1 →+* P)
    (hιΘ : (iota k s s').comp Θ = RingHom.id _) (D : P →+ P)
    (hD : ∀ u p, swapP u = u → D (u * p) = u * D p)
    (hL : ∀ a, swapP (Θ ((eqIterated k [s, s']).2.1 (Ideal.Quotient.mk _ a))) =
      Θ ((eqIterated k [s, s']).2.1 (Ideal.Quotient.mk _ a)))
    (hR : ∀ b, swapP (Θ ((eqIterated k [s, s']).2.2 b)) = Θ ((eqIterated k [s, s']).2.2 b)) :
    IsEqBimodHom k ((iota k s s').toAddMonoidHom.comp (D.comp Θ.toAddMonoidHom)) := by
  have hid : ∀ z, iota k s s' (Θ z) = z := fun z => RingHom.congr_fun hιΘ z
  refine ⟨fun a x => ?_, fun b x => ?_⟩
  · simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, map_mul]
    rw [hD _ _ (hL a), map_mul, hid]
  · simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, map_mul]
    rw [hD _ _ (hR b), map_mul, hid]

end TwoLetter

section TwoStep

variable {r : ℕ}

/-- The dimension sequence `(s o)^{+i}` or `o^{+i}` whose ring is `H^{G,s}_o`. -/
abbrev twoK (s : ℤˣ × Fin r) (o : Option (DimSeq r)) : DimSeq (r + 1) :=
  plusSeq ((if s.1 = 1 then o else signedStep s o).getD emptySeq) s.2

theorem plus_fst (i : Fin r) (o : Option (DimSeq r)) (v : Fin (r + 1) × ℕ) :
    (eqTwoStep ((1 : ℤˣ), i) o).2.1 (Ideal.Quotient.mk _ (X v)) =
      (Ideal.Quotient.mk (eqRelations (twoK ((1 : ℤˣ), i) o))
        (forgetVar (twoK ((1 : ℤˣ), i) o) i.castSucc v) : (eqTwoStep ((1 : ℤˣ), i) o).1) := by
  unfold eqTwoStep; simp only [↓reduceDIte]; exact eqForget_mk_X _ _ _ _ _

theorem plus_snd (i : Fin r) (o : Option (DimSeq r)) (v : Fin (r + 1) × ℕ) :
    (eqTwoStep ((1 : ℤˣ), i) o).2.2 (Ideal.Quotient.mk _ (X v)) =
      (Ideal.Quotient.mk (eqRelations (twoK ((1 : ℤˣ), i) o))
        (forgetVar (twoK ((1 : ℤˣ), i) o) i.succ v) : (eqTwoStep ((1 : ℤˣ), i) o).1) := by
  unfold eqTwoStep; simp only [↓reduceDIte]; exact eqForget_mk_X _ _ _ _ _

theorem minus_fst (i : Fin r) (o : Option (DimSeq r)) (v : Fin (r + 1) × ℕ) :
    (eqTwoStep ((-1 : ℤˣ), i) o).2.1 (Ideal.Quotient.mk _ (X v)) =
      (Ideal.Quotient.mk (eqRelations (twoK ((-1 : ℤˣ), i) o))
        (forgetVar (twoK ((-1 : ℤˣ), i) o) i.succ v) : (eqTwoStep ((-1 : ℤˣ), i) o).1) := by
  have h : ¬((-1 : ℤˣ), i).1 = 1 := by show ¬((-1 : ℤˣ) = 1); decide
  unfold eqTwoStep; simp only [h, ↓reduceDIte]; exact eqForget_mk_X _ _ _ _ _

theorem minus_snd (i : Fin r) (o : Option (DimSeq r)) (v : Fin (r + 1) × ℕ) :
    (eqTwoStep ((-1 : ℤˣ), i) o).2.2 (Ideal.Quotient.mk _ (X v)) =
      (Ideal.Quotient.mk (eqRelations (twoK ((-1 : ℤˣ), i) o))
        (forgetVar (twoK ((-1 : ℤˣ), i) o) i.castSucc v) : (eqTwoStep ((-1 : ℤˣ), i) o).1) := by
  have h : ¬((-1 : ℤˣ), i).1 = 1 := by show ¬((-1 : ℤˣ) = 1); decide
  unfold eqTwoStep; simp only [h, ↓reduceDIte]; exact eqForget_mk_X _ _ _ _ _

end TwoStep

section Forget

/-- `phi` on the first Chern class of a nonempty block. -/
theorem phi_pos {m : ℕ} (K : DimSeq m) {R : Type} [Zero R] (e : Fin (m + 1) → R)
    (j : Fin (m + 1)) (h : 0 < blockSize K j) : phi K e (j, 0) = e j :=
  if_pos ⟨rfl, h⟩

/-- The Chern polynomial of a rank-one block. -/
theorem blockChern_one {m : ℕ} (K : DimSeq m) (j : Fin (m + 1)) (h : blockSize K j = 1) :
    blockChern K j = 1 + Polynomial.C (X (j, 0)) * Polynomial.X := by
  simp only [blockChern, h, Finset.range_one, Finset.sum_singleton, zero_add, pow_one]

/-- The Chern polynomial of an empty block. -/
theorem blockChern_zero {m : ℕ} (K : DimSeq m) (j : Fin (m + 1)) (h : blockSize K j = 0) :
    blockChern K j = 1 := by
  simp only [blockChern, h, Finset.range_zero, Finset.sum_empty, add_zero]

/-- The coefficient of `t` in `1 + x t`. -/
theorem coeff_line {σ : Type} (x : MvPolynomial σ ℚ) :
    (1 + Polynomial.C x * Polynomial.X).coeff 1 = x := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X, one_ne_zero,
    ↓reduceIte, zero_add]

theorem fv0122_c1_0 (K : DimSeq 2) (hK : K = ![0, 1, 2, 2]) (c : Fin 2) (hc : c = 1)
    (v : Fin 2 × ℕ) (hv : v = (0, 0)) : forgetVar K c v = X (0, 0) := by
  subst hK hc hv
  rw [forgetVar, if_neg (by decide)]
  rfl

theorem fv0122_c1_1 (K : DimSeq 2) (hK : K = ![0, 1, 2, 2]) (c : Fin 2) (hc : c = 1)
    (v : Fin 2 × ℕ) (hv : v = (1, 0)) : forgetVar K c v = X (1, 0) := by
  subst hK hc hv
  rw [forgetVar, if_pos rfl, blockChern_one _ _ (by decide), blockChern_zero _ _ (by decide),
    mul_one]
  exact coeff_line _

theorem fv0122_c0_0 (K : DimSeq 2) (hK : K = ![0, 1, 2, 2]) (c : Fin 2) (hc : c = 0)
    (v : Fin 2 × ℕ) (hv : v = (0, 0)) :
    forgetVar K c v = X (0, 0) + X (1, 0) := by
  subst hK hc hv
  rw [forgetVar, if_pos rfl, blockChern_one _ _ (by decide), blockChern_one _ _ (by decide)]
  exact (coeff_pair _ _).1

theorem fv0122_c0_1 (K : DimSeq 2) (hK : K = ![0, 1, 2, 2]) (c : Fin 2) (hc : c = 0)
    (v : Fin 2 × ℕ) (hv : v = (0, 1)) :
    forgetVar K c v = X (0, 0) * X (1, 0) := by
  subst hK hc hv
  rw [forgetVar, if_pos rfl, blockChern_one _ _ (by decide), blockChern_one _ _ (by decide)]
  exact (coeff_pair _ _).2

theorem fv0012_c0_0 (K : DimSeq 2) (hK : K = ![0, 0, 1, 2]) (c : Fin 2) (hc : c = 0)
    (v : Fin 2 × ℕ) (hv : v = (0, 0)) : forgetVar K c v = X (1, 0) := by
  subst hK hc hv
  rw [forgetVar, if_pos rfl, blockChern_zero _ _ (by decide), blockChern_one _ _ (by decide),
    one_mul]
  exact coeff_line _

theorem fv0012_c0_1 (K : DimSeq 2) (hK : K = ![0, 0, 1, 2]) (c : Fin 2) (hc : c = 0)
    (v : Fin 2 × ℕ) (hv : v = (1, 0)) : forgetVar K c v = X (2, 0) := by
  subst hK hc hv
  rw [forgetVar, if_neg (by decide)]
  rfl

theorem fv0012_c1_0 (K : DimSeq 2) (hK : K = ![0, 0, 1, 2]) (c : Fin 2) (hc : c = 1)
    (v : Fin 2 × ℕ) (hv : v = (1, 0)) :
    forgetVar K c v = X (1, 0) + X (2, 0) := by
  subst hK hc hv
  rw [forgetVar, if_pos rfl, blockChern_one _ _ (by decide), blockChern_one _ _ (by decide)]
  exact (coeff_pair _ _).1

theorem fv0012_c1_1 (K : DimSeq 2) (hK : K = ![0, 0, 1, 2]) (c : Fin 2) (hc : c = 1)
    (v : Fin 2 × ℕ) (hv : v = (1, 1)) :
    forgetVar K c v = X (1, 0) * X (2, 0) := by
  subst hK hc hv
  rw [forgetVar, if_pos rfl, blockChern_one _ _ (by decide), blockChern_one _ _ (by decide)]
  exact (coeff_pair _ _).2

end Forget

namespace CrossUp

/-- The dimension sequence `(0, 0, 2)` of `sl_2` at `N = 2` (`λ = -2`). -/
abbrev kUp : DimSeq 1 := ![0, 0, 2]

/-- `H^{G,+1}_{(0,1,2)} = H^G_{(0,1,2,2)} → ℚ[x, y]`, `ξ = x(1)_{2,1} ↦ x`,
`x(1)_{1,1} ↦ y`. -/
abbrev θL : (eqTwoStep sPlus (signedAction [sPlus] kUp)).1 →+* P :=
  lineLift (twoK sPlus (signedAction [sPlus] kUp)) (by decide) ![X 1, X 0, 0]

/-- `H^{G,+1}_{(0,0,2)} = H^G_{(0,0,1,2)} → ℚ[x, y]`, `ξ = x_{2,1} ↦ y`, `x_{3,1} ↦ x`. -/
abbrev θR : (eqIterated kUp [sPlus]).1 →+* P :=
  lineLift (twoK sPlus (some kUp)) (by decide) ![0, X 1, X 0]

theorem θL_X (j : Fin 3) (h : 0 < blockSize (twoK sPlus (signedAction [sPlus] kUp)) j) :
    θL (Ideal.Quotient.mk _ (X (j, 0))) = ![X 1, X 0, 0] j :=
  lineLift_pos _ _ _ _ h

theorem θR_X (j : Fin 3) (h : 0 < blockSize (twoK sPlus (some kUp)) j) :
    θR (Ideal.Quotient.mk _ (X (j, 0))) = ![0, X 1, X 0] j :=
  lineLift_pos _ _ _ _ h

theorem compat : θL.comp (eqTwoStep sPlus (signedAction [sPlus] kUp)).2.2 =
    θR.comp (eqIterated kUp [sPlus]).2.1 := by
  refine eqHom_ext _ _ fun v => ?_
  obtain ⟨j, a⟩ := v
  simp only [RingHom.comp_apply]
  fin_cases j <;> rcases a with _ | a
  · show θL ((eqTwoStep sPlus (signedAction [sPlus] kUp)).2.2 (Ideal.Quotient.mk _ (X _))) =
      θR ((eqTwoStep sPlus (some kUp)).2.1
        (Ideal.Quotient.mk (eqRelations ((signedStep sPlus (some kUp)).getD emptySeq)) (X _)))
    rw [plus_snd, plus_fst, fv0122_c1_0 _ (by decide) _ (by decide) _ (by decide),
      fv0012_c0_0 _ (by decide) _ (by decide) _ (by decide)]
    exact (θL_X 0 (by decide)).trans (θR_X 1 (by decide)).symm
  · rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.le_add_left 1 a)), map_zero,
      map_zero, map_zero, map_zero]
  · show θL ((eqTwoStep sPlus (signedAction [sPlus] kUp)).2.2 (Ideal.Quotient.mk _ (X _))) =
      θR ((eqTwoStep sPlus (some kUp)).2.1
        (Ideal.Quotient.mk (eqRelations ((signedStep sPlus (some kUp)).getD emptySeq)) (X _)))
    rw [plus_snd, plus_fst, fv0122_c1_1 _ (by decide) _ (by decide) _ (by decide),
      fv0012_c0_1 _ (by decide) _ (by decide) _ (by decide)]
    exact (θL_X 1 (by decide)).trans (θR_X 2 (by decide)).symm
  · rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.le_add_left 1 a)), map_zero,
      map_zero, map_zero, map_zero]

/-- `H^{G,(+1)(+1)}_{(0,0,2)} → ℚ[x, y]`, `ξ ⊗ 1 ↦ x`, `1 ⊗ ξ ↦ y` (an isomorphism:
`H*_{GL(2)}(Fl(ℚ²))`). -/
abbrev Θ : (eqIterated kUp [sPlus, sPlus]).1 →+* P := theta kUp sPlus sPlus θL θR compat

/-- In the tensor product, `x(1)_{1,1} ⊗ 1 = 1 ⊗ ξ`. -/
theorem bal0 : tmL kUp sPlus sPlus (Ideal.Quotient.mk (eqRelations
    (twoK sPlus (signedAction [sPlus] kUp))) (X (0, 0))) = tmR kUp sPlus sPlus (xiR kUp sPlus) := by
  have hA : (eqTwoStep sPlus (signedAction [sPlus] kUp)).2.2 (Ideal.Quotient.mk _ (X (0, 0))) =
      (Ideal.Quotient.mk (eqRelations (twoK sPlus (signedAction [sPlus] kUp))) (X (0, 0)) :
        (eqTwoStep sPlus (signedAction [sPlus] kUp)).1) := by
    rw [plus_snd, fv0122_c1_0 _ (by decide) _ (by decide) _ (by decide)]
  have hC : (eqIterated kUp [sPlus]).2.1 (Ideal.Quotient.mk (eqRelations
      ((signedAction [sPlus] kUp).getD emptySeq)) (X (0, 0))) = xiR kUp sPlus := by
    show (eqTwoStep sPlus (some kUp)).2.1 (Ideal.Quotient.mk (eqRelations
      ((signedStep sPlus (some kUp)).getD emptySeq)) (X (0, 0))) = _
    rw [plus_fst, fv0012_c0_0 _ (by decide) _ (by decide) _ (by decide)]
    rfl
  rw [← hA, tm_balance, hC]

/-- In the tensor product, `1 ⊗ x(1)_{3,1} = ξ ⊗ 1`. -/
theorem bal1 : tmR kUp sPlus sPlus (Ideal.Quotient.mk (eqRelations
    (twoK sPlus (some kUp))) (X (2, 0))) = tmL kUp sPlus sPlus (xiL kUp sPlus sPlus) := by
  have hA : (eqTwoStep sPlus (signedAction [sPlus] kUp)).2.2 (Ideal.Quotient.mk _ (X (1, 0))) =
      xiL kUp sPlus sPlus := by
    rw [plus_snd, fv0122_c1_1 _ (by decide) _ (by decide) _ (by decide)]
    rfl
  have hC : (eqIterated kUp [sPlus]).2.1 (Ideal.Quotient.mk (eqRelations
      ((signedAction [sPlus] kUp).getD emptySeq)) (X (1, 0))) =
      (Ideal.Quotient.mk (eqRelations (twoK sPlus (some kUp))) (X (2, 0)) :
        (eqIterated kUp [sPlus]).1) := by
    show (eqTwoStep sPlus (some kUp)).2.1 (Ideal.Quotient.mk (eqRelations
      ((signedStep sPlus (some kUp)).getD emptySeq)) (X (1, 0))) = _
    rw [plus_fst, fv0012_c0_1 _ (by decide) _ (by decide) _ (by decide)]
  rw [← hA, tm_balance, hC]

theorem Θ_tmL (x : (eqTwoStep sPlus (signedAction [sPlus] kUp)).1) :
    Θ (tmL kUp sPlus sPlus x) = θL x :=
  theta_tmL _ _ _ _ _ _ x

theorem Θ_tmR (y : (eqIterated kUp [sPlus]).1) : Θ (tmR kUp sPlus sPlus y) = θR y :=
  theta_tmR _ _ _ _ _ _ y

theorem θL_xi : θL (xiL kUp sPlus sPlus) = X 0 := θL_X 1 (by decide)

theorem θR_xi : θR (xiR kUp sPlus) = X 1 := θR_X 1 (by decide)

/-- `ι ∘ Θ = id`. -/
theorem iota_Θ : (iota kUp sPlus sPlus).comp Θ = RingHom.id _ := by
  refine tm_ringHom_ext _ _ _ _ _ (eqHom_ext _ _ fun v => ?_) (eqHom_ext _ _ fun v => ?_)
  · obtain ⟨j, a⟩ := v
    fin_cases j <;> rcases a with _ | a
    · exact (congrArg (iota kUp sPlus sPlus) ((Θ_tmL _).trans (θL_X 0 (by decide)))).trans
        ((iota_X1 _ _ _).trans bal0.symm)
    · rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.le_add_left 1 a))]
      exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm
    · exact (congrArg (iota kUp sPlus sPlus) ((Θ_tmL _).trans (θL_X 1 (by decide)))).trans
        (iota_X0 _ _ _)
    · rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.le_add_left 1 a))]
      exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm
    · rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.zero_le 0))]
      exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm
    · rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.zero_le (a + 1)))]
      exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm
  · obtain ⟨j, a⟩ := v
    fin_cases j <;> rcases a with _ | a
    · rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.zero_le 0))]
      exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm
    · rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.zero_le (a + 1)))]
      exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm
    · exact (congrArg (iota kUp sPlus sPlus) ((Θ_tmR _).trans (θR_X 1 (by decide)))).trans
        (iota_X1 _ _ _)
    · rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.le_add_left 1 a))]
      exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm
    · exact (congrArg (iota kUp sPlus sPlus) ((Θ_tmR _).trans (θR_X 2 (by decide)))).trans
        ((iota_X0 _ _ _).trans bal1.symm)
    · rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.le_add_left 1 a))]
      exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm

/-- `Θ` of the left ring action is symmetric. -/
theorem symL (a : MvPolynomial (Fin 2 × ℕ) ℚ) :
    swapP (Θ ((eqIterated kUp [sPlus, sPlus]).2.1 (Ideal.Quotient.mk _ a))) =
      Θ ((eqIterated kUp [sPlus, sPlus]).2.1 (Ideal.Quotient.mk _ a)) := by
  refine RingHom.congr_fun (eqHom_ext ((swapP : P →+* P).comp
    (Θ.comp (eqIterated kUp [sPlus, sPlus]).2.1)) (Θ.comp (eqIterated kUp [sPlus, sPlus]).2.1)
      fun v => ?_) (Ideal.Quotient.mk _ a)
  obtain ⟨j, a⟩ := v
  fin_cases j <;> rcases a with _ | _ | a
  · have h : Θ ((eqIterated kUp [sPlus, sPlus]).2.1 (Ideal.Quotient.mk (eqRelations
        ((signedAction [sPlus, sPlus] kUp).getD emptySeq)) (X (0, 0)))) = X 1 + X 0 := by
      show Θ (tmL kUp sPlus sPlus ((eqTwoStep sPlus (signedAction [sPlus] kUp)).2.1
        (Ideal.Quotient.mk (eqRelations ((signedStep sPlus (signedAction [sPlus] kUp)).getD
          emptySeq)) (X (0, 0))))) = _
      rw [Θ_tmL, plus_fst, fv0122_c0_0 _ (by decide) _ (by decide) _ (by decide),
        map_add]
      exact (θL.map_add _ _).trans (congrArg₂ (· + ·) (θL_X 0 (by decide)) (θL_X 1 (by decide)))
    exact (congrArg swapP h).trans (swapP_add.trans h.symm)
  · have h : Θ ((eqIterated kUp [sPlus, sPlus]).2.1 (Ideal.Quotient.mk (eqRelations
        ((signedAction [sPlus, sPlus] kUp).getD emptySeq)) (X (0, 1)))) = X 1 * X 0 := by
      show Θ (tmL kUp sPlus sPlus ((eqTwoStep sPlus (signedAction [sPlus] kUp)).2.1
        (Ideal.Quotient.mk (eqRelations ((signedStep sPlus (signedAction [sPlus] kUp)).getD
          emptySeq)) (X (0, 1))))) = _
      rw [Θ_tmL, plus_fst, fv0122_c0_1 _ (by decide) _ (by decide) _ (by decide),
        map_mul]
      exact (θL.map_mul _ _).trans (congrArg₂ (· * ·) (θL_X 0 (by decide)) (θL_X 1 (by decide)))
    exact (congrArg swapP h).trans (swapP_mul.trans h.symm)
  all_goals
    rw [mk_X_above _ (by decide) _ _ (by
      first
      | exact le_trans (by decide : _ ≤ 0) (Nat.zero_le _)
      | exact le_trans (by decide : _ ≤ 2) (by omega))]
    exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm

/-- `Θ` of the right ring action is symmetric. -/
theorem symR (b : EqCohomology kUp) :
    swapP (Θ ((eqIterated kUp [sPlus, sPlus]).2.2 b)) =
      Θ ((eqIterated kUp [sPlus, sPlus]).2.2 b) := by
  refine RingHom.congr_fun (eqHom_ext ((swapP : P →+* P).comp
    (Θ.comp (eqIterated kUp [sPlus, sPlus]).2.2)) (Θ.comp (eqIterated kUp [sPlus, sPlus]).2.2)
      fun v => ?_) b
  obtain ⟨j, a⟩ := v
  fin_cases j <;> rcases a with _ | _ | a
  rotate_left 3
  · have h : Θ ((eqIterated kUp [sPlus, sPlus]).2.2 (Ideal.Quotient.mk (eqRelations kUp)
        (X (1, 0)))) = X 1 + X 0 := by
      show Θ (tmR kUp sPlus sPlus ((eqTwoStep sPlus (some kUp)).2.2
        (Ideal.Quotient.mk (eqRelations ((some kUp).getD emptySeq)) (X (1, 0))))) = _
      refine (Θ_tmR _).trans ?_
      rw [plus_snd, fv0012_c1_0 _ (by decide) _ (by decide) _ (by decide), map_add]
      exact (θR.map_add _ _).trans (congrArg₂ (· + ·) (θR_X 1 (by decide)) (θR_X 2 (by decide)))
    exact (congrArg swapP h).trans (swapP_add.trans h.symm)
  · have h : Θ ((eqIterated kUp [sPlus, sPlus]).2.2 (Ideal.Quotient.mk (eqRelations kUp)
        (X (1, 1)))) = X 1 * X 0 := by
      show Θ (tmR kUp sPlus sPlus ((eqTwoStep sPlus (some kUp)).2.2
        (Ideal.Quotient.mk (eqRelations ((some kUp).getD emptySeq)) (X (1, 1))))) = _
      refine (Θ_tmR _).trans ?_
      rw [plus_snd, fv0012_c1_1 _ (by decide) _ (by decide) _ (by decide), map_mul]
      exact (θR.map_mul _ _).trans (congrArg₂ (· * ·) (θR_X 1 (by decide)) (θR_X 2 (by decide)))
    exact (congrArg swapP h).trans (swapP_mul.trans h.symm)
  all_goals
    rw [mk_X_above _ (by decide) _ _ (by
      first
      | exact le_trans (by decide : _ ≤ 0) (Nat.zero_le _)
      | exact le_trans (by decide : _ ≤ 2) (by omega))]
    exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm

/-- The image under `ΓG_2` of the upward `sl_2` crossing `E E 1_{-2} → E E 1_{-2}` at `N = 2`,
`k = (0, 0, 2)` (Khovanov–Lauda III, §6.3.3, with the formulas (6.8)): on
`H^{G,(+1)(+1)}_k = H^G_{(0,1,2,2)} ⊗_{H^G_{(0,1,2)}} H^G_{(0,0,1,2)} ≅ ℚ[ξ_L, ξ_R]
= H*_{GL(2)}(Fl(ℚ²))` the divided difference `∂ f = (f - s f) / (ξ_L - ξ_R)`, linear over the
symmetric polynomials `H^G_{(0,2,2)}`, `H^G_{(0,0,2)}` acting on both sides (the nil-Hecke
action). -/
def eqCrossingImageP1 : EqCrossingImage kUp 0 0 where
  toHom := (iota kUp sPlus sPlus).toAddMonoidHom.comp (ddOp.toAddMonoidHom.comp Θ.toAddMonoidHom)
  isBimod := isEqBimodHom_conj kUp sPlus sPlus Θ iota_Θ ddOp.toAddMonoidHom
    (fun u p hu => ddOp_mul u p hu) symL symR
  apply_xi a b _ := by
    change iota kUp sPlus sPlus (ddOp (Θ (eqStrandDiagram kUp [sPlus, sPlus] [(a, 1), (b, 1)]))) =
      _
    rw [strand_tm, tm_eq, map_mul, Θ_tmL, Θ_tmR, map_pow, map_pow, θL_xi, θR_xi, ddOp_xy]
    simp only [eqCrossingValue, ↓reduceIte, dd, map_sub, map_sum, ← strand_iota]

end CrossUp

namespace CrossDown

/-- The dimension sequence `(0, 2, 2)` of `sl_2` at `N = 2` (`λ = 2`). -/
abbrev kDn : DimSeq 1 := ![0, 2, 2]

/-- The letter `-1` of `sl_2`. -/
abbrev sMinus : ℤˣ × Fin 1 := (-1, 0)

/-- `H^{G,-1}_{(0,1,2)} = H^G_{(0,0,1,2)} → ℚ[x, y]`, `ξ = x_{2,1} ↦ x`, `x_{3,1} ↦ y`. -/
abbrev θL : (eqTwoStep sMinus (signedAction [sMinus] kDn)).1 →+* P :=
  lineLift (twoK sMinus (signedAction [sMinus] kDn)) (by decide) ![0, X 0, X 1]

/-- `H^{G,-1}_{(0,2,2)} = H^G_{(0,1,2,2)} → ℚ[x, y]`, `x_{1,1} ↦ x`, `ξ = x_{2,1} ↦ y`. -/
abbrev θR : (eqIterated kDn [sMinus]).1 →+* P :=
  lineLift (twoK sMinus (some kDn)) (by decide) ![X 0, X 1, 0]

theorem θL_X (j : Fin 3) (h : 0 < blockSize (twoK sMinus (signedAction [sMinus] kDn)) j) :
    θL (Ideal.Quotient.mk _ (X (j, 0))) = ![0, X 0, X 1] j :=
  lineLift_pos _ _ _ _ h

theorem θR_X (j : Fin 3) (h : 0 < blockSize (twoK sMinus (some kDn)) j) :
    θR (Ideal.Quotient.mk _ (X (j, 0))) = ![X 0, X 1, 0] j :=
  lineLift_pos _ _ _ _ h

theorem compat : θL.comp (eqTwoStep sMinus (signedAction [sMinus] kDn)).2.2 =
    θR.comp (eqIterated kDn [sMinus]).2.1 := by
  refine eqHom_ext _ _ fun v => ?_
  obtain ⟨j, a⟩ := v
  fin_cases j <;> rcases a with _ | a
  · show θL ((eqTwoStep sMinus (signedAction [sMinus] kDn)).2.2 (Ideal.Quotient.mk _ (X _))) =
      θR ((eqTwoStep sMinus (some kDn)).2.1
        (Ideal.Quotient.mk (eqRelations ((signedStep sMinus (some kDn)).getD emptySeq)) (X _)))
    rw [minus_snd, minus_fst, fv0012_c0_0 _ (by decide) _ (by decide) _ (by decide),
      fv0122_c1_0 _ (by decide) _ (by decide) _ (by decide)]
    exact (θL_X 1 (by decide)).trans (θR_X 0 (by decide)).symm
  rotate_left
  · show θL ((eqTwoStep sMinus (signedAction [sMinus] kDn)).2.2 (Ideal.Quotient.mk _ (X _))) =
      θR ((eqTwoStep sMinus (some kDn)).2.1
        (Ideal.Quotient.mk (eqRelations ((signedStep sMinus (some kDn)).getD emptySeq)) (X _)))
    rw [minus_snd, minus_fst, fv0012_c0_1 _ (by decide) _ (by decide) _ (by decide),
      fv0122_c1_1 _ (by decide) _ (by decide) _ (by decide)]
    exact (θL_X 2 (by decide)).trans (θR_X 1 (by decide)).symm
  all_goals
    rw [mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.le_add_left 1 a))]
    exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm

/-- `H^{G,(-1)(-1)}_{(0,2,2)} → ℚ[x, y]`, `ξ ⊗ 1 ↦ x`, `1 ⊗ ξ ↦ y`. -/
abbrev Θ : (eqIterated kDn [sMinus, sMinus]).1 →+* P := theta kDn sMinus sMinus θL θR compat

theorem Θ_tmL (x : (eqTwoStep sMinus (signedAction [sMinus] kDn)).1) :
    Θ (tmL kDn sMinus sMinus x) = θL x :=
  theta_tmL _ _ _ _ _ _ x

theorem Θ_tmR (y : (eqIterated kDn [sMinus]).1) : Θ (tmR kDn sMinus sMinus y) = θR y :=
  theta_tmR _ _ _ _ _ _ y

/-- In the tensor product, `x_{3,1} ⊗ 1 = 1 ⊗ ξ`. -/
theorem balA : tmL kDn sMinus sMinus (Ideal.Quotient.mk (eqRelations
    (twoK sMinus (signedAction [sMinus] kDn))) (X (2, 0))) =
      tmR kDn sMinus sMinus (xiR kDn sMinus) := by
  have hA : (eqTwoStep sMinus (signedAction [sMinus] kDn)).2.2 (Ideal.Quotient.mk _ (X (1, 0))) =
      (Ideal.Quotient.mk (eqRelations (twoK sMinus (signedAction [sMinus] kDn))) (X (2, 0)) :
        (eqTwoStep sMinus (signedAction [sMinus] kDn)).1) := by
    rw [minus_snd, fv0012_c0_1 _ (by decide) _ (by decide) _ (by decide)]
  have hC : (eqIterated kDn [sMinus]).2.1 (Ideal.Quotient.mk (eqRelations
      ((signedAction [sMinus] kDn).getD emptySeq)) (X (1, 0))) = xiR kDn sMinus := by
    show (eqTwoStep sMinus (some kDn)).2.1 (Ideal.Quotient.mk (eqRelations
      ((signedStep sMinus (some kDn)).getD emptySeq)) (X (1, 0))) = _
    rw [minus_fst, fv0122_c1_1 _ (by decide) _ (by decide) _ (by decide)]
    rfl
  rw [← hA, tm_balance, hC]

/-- In the tensor product, `1 ⊗ x_{1,1} = ξ ⊗ 1`. -/
theorem balC : tmR kDn sMinus sMinus (Ideal.Quotient.mk (eqRelations
    (twoK sMinus (some kDn))) (X (0, 0))) = tmL kDn sMinus sMinus (xiL kDn sMinus sMinus) := by
  have hA : (eqTwoStep sMinus (signedAction [sMinus] kDn)).2.2 (Ideal.Quotient.mk _ (X (0, 0))) =
      xiL kDn sMinus sMinus := by
    rw [minus_snd, fv0012_c0_0 _ (by decide) _ (by decide) _ (by decide)]
    rfl
  have hC : (eqIterated kDn [sMinus]).2.1 (Ideal.Quotient.mk (eqRelations
      ((signedAction [sMinus] kDn).getD emptySeq)) (X (0, 0))) =
      (Ideal.Quotient.mk (eqRelations (twoK sMinus (some kDn))) (X (0, 0)) :
        (eqIterated kDn [sMinus]).1) := by
    show (eqTwoStep sMinus (some kDn)).2.1 (Ideal.Quotient.mk (eqRelations
      ((signedStep sMinus (some kDn)).getD emptySeq)) (X (0, 0))) = _
    rw [minus_fst, fv0122_c1_0 _ (by decide) _ (by decide) _ (by decide)]
  rw [← hA, tm_balance, hC]

theorem θL_xi : θL (xiL kDn sMinus sMinus) = X 0 := θL_X 1 (by decide)

theorem θR_xi : θR (xiR kDn sMinus) = X 1 := θR_X 1 (by decide)

/-- `ι ∘ Θ = id`. -/
theorem iota_Θ : (iota kDn sMinus sMinus).comp Θ = RingHom.id _ := by
  refine tm_ringHom_ext _ _ _ _ _ (eqHom_ext _ _ fun v => ?_) (eqHom_ext _ _ fun v => ?_)
  · obtain ⟨j, a⟩ := v
    fin_cases j <;> rcases a with _ | a
    rotate_left 2
    · exact (congrArg (iota kDn sMinus sMinus) ((Θ_tmL _).trans (θL_X 1 (by decide)))).trans
        (iota_X0 _ _ _)
    rotate_left
    · exact (congrArg (iota kDn sMinus sMinus) ((Θ_tmL _).trans (θL_X 2 (by decide)))).trans
        ((iota_X1 _ _ _).trans balA.symm)
    all_goals
      rw [mk_X_above _ (by decide) _ _ (by
        first
        | exact le_trans (by decide : _ ≤ 0) (Nat.zero_le _)
        | exact le_trans (by decide : _ ≤ 1) (by omega))]
      exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm
  · obtain ⟨j, a⟩ := v
    fin_cases j <;> rcases a with _ | a
    · exact (congrArg (iota kDn sMinus sMinus) ((Θ_tmR _).trans (θR_X 0 (by decide)))).trans
        ((iota_X0 _ _ _).trans balC.symm)
    rotate_left
    · exact (congrArg (iota kDn sMinus sMinus) ((Θ_tmR _).trans (θR_X 1 (by decide)))).trans
        (iota_X1 _ _ _)
    all_goals
      rw [mk_X_above _ (by decide) _ _ (by
        first
        | exact le_trans (by decide : _ ≤ 0) (Nat.zero_le _)
        | exact le_trans (by decide : _ ≤ 1) (by omega))]
      exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm

/-- `Θ` of the left ring action is symmetric. -/
theorem symL (a : MvPolynomial (Fin 2 × ℕ) ℚ) :
    swapP (Θ ((eqIterated kDn [sMinus, sMinus]).2.1 (Ideal.Quotient.mk _ a))) =
      Θ ((eqIterated kDn [sMinus, sMinus]).2.1 (Ideal.Quotient.mk _ a)) := by
  refine RingHom.congr_fun (eqHom_ext ((swapP : P →+* P).comp
    (Θ.comp (eqIterated kDn [sMinus, sMinus]).2.1)) (Θ.comp (eqIterated kDn [sMinus, sMinus]).2.1)
      fun v => ?_) (Ideal.Quotient.mk _ a)
  obtain ⟨j, a⟩ := v
  fin_cases j <;> rcases a with _ | _ | a
  rotate_left 3
  · have h : Θ ((eqIterated kDn [sMinus, sMinus]).2.1 (Ideal.Quotient.mk (eqRelations
        ((signedAction [sMinus, sMinus] kDn).getD emptySeq)) (X (1, 0)))) = X 0 + X 1 := by
      show Θ (tmL kDn sMinus sMinus ((eqTwoStep sMinus (signedAction [sMinus] kDn)).2.1
        (Ideal.Quotient.mk (eqRelations ((signedStep sMinus (signedAction [sMinus] kDn)).getD
          emptySeq)) (X (1, 0))))) = _
      rw [Θ_tmL, minus_fst, fv0012_c1_0 _ (by decide) _ (by decide) _ (by decide), map_add]
      exact (θL.map_add _ _).trans (congrArg₂ (· + ·) (θL_X 1 (by decide)) (θL_X 2 (by decide)))
    exact (congrArg swapP h).trans (swapP_add'.trans h.symm)
  · have h : Θ ((eqIterated kDn [sMinus, sMinus]).2.1 (Ideal.Quotient.mk (eqRelations
        ((signedAction [sMinus, sMinus] kDn).getD emptySeq)) (X (1, 1)))) = X 0 * X 1 := by
      show Θ (tmL kDn sMinus sMinus ((eqTwoStep sMinus (signedAction [sMinus] kDn)).2.1
        (Ideal.Quotient.mk (eqRelations ((signedStep sMinus (signedAction [sMinus] kDn)).getD
          emptySeq)) (X (1, 1))))) = _
      rw [Θ_tmL, minus_fst, fv0012_c1_1 _ (by decide) _ (by decide) _ (by decide), map_mul]
      exact (θL.map_mul _ _).trans (congrArg₂ (· * ·) (θL_X 1 (by decide)) (θL_X 2 (by decide)))
    exact (congrArg swapP h).trans (swapP_mul'.trans h.symm)
  all_goals
    rw [mk_X_above _ (by decide) _ _ (by
      first
      | exact le_trans (by decide : _ ≤ 0) (Nat.zero_le _)
      | exact le_trans (by decide : _ ≤ 2) (by omega))]
    exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm

/-- `Θ` of the right ring action is symmetric. -/
theorem symR (b : EqCohomology kDn) :
    swapP (Θ ((eqIterated kDn [sMinus, sMinus]).2.2 b)) =
      Θ ((eqIterated kDn [sMinus, sMinus]).2.2 b) := by
  refine RingHom.congr_fun (eqHom_ext ((swapP : P →+* P).comp
    (Θ.comp (eqIterated kDn [sMinus, sMinus]).2.2)) (Θ.comp (eqIterated kDn [sMinus, sMinus]).2.2)
      fun v => ?_) b
  obtain ⟨j, a⟩ := v
  fin_cases j <;> rcases a with _ | _ | a
  · have h : Θ ((eqIterated kDn [sMinus, sMinus]).2.2 (Ideal.Quotient.mk (eqRelations kDn)
        (X (0, 0)))) = X 0 + X 1 := by
      show Θ (tmR kDn sMinus sMinus ((eqTwoStep sMinus (some kDn)).2.2
        (Ideal.Quotient.mk (eqRelations ((some kDn).getD emptySeq)) (X (0, 0))))) = _
      refine (Θ_tmR _).trans ?_
      rw [minus_snd, fv0122_c0_0 _ (by decide) _ (by decide) _ (by decide), map_add]
      exact (θR.map_add _ _).trans (congrArg₂ (· + ·) (θR_X 0 (by decide)) (θR_X 1 (by decide)))
    exact (congrArg swapP h).trans (swapP_add'.trans h.symm)
  · have h : Θ ((eqIterated kDn [sMinus, sMinus]).2.2 (Ideal.Quotient.mk (eqRelations kDn)
        (X (0, 1)))) = X 0 * X 1 := by
      show Θ (tmR kDn sMinus sMinus ((eqTwoStep sMinus (some kDn)).2.2
        (Ideal.Quotient.mk (eqRelations ((some kDn).getD emptySeq)) (X (0, 1))))) = _
      refine (Θ_tmR _).trans ?_
      rw [minus_snd, fv0122_c0_1 _ (by decide) _ (by decide) _ (by decide), map_mul]
      exact (θR.map_mul _ _).trans (congrArg₂ (· * ·) (θR_X 0 (by decide)) (θR_X 1 (by decide)))
    exact (congrArg swapP h).trans (swapP_mul'.trans h.symm)
  all_goals
    rw [mk_X_above _ (by decide) _ _ (by
      first
      | exact le_trans (by decide : _ ≤ 0) (Nat.zero_le _)
      | exact le_trans (by decide : _ ≤ 2) (by omega))]
    exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm

/-- The image under `ΓG_2` of the downward `sl_2` crossing `F F 1_2 → F F 1_2` at `N = 2`,
`k = (0, 2, 2)` (Khovanov–Lauda III, §6.3.3, with the formulas (6.9)): on
`H^{G,(-1)(-1)}_k = H^G_{(0,0,1,2)} ⊗_{H^G_{(0,1,2)}} H^G_{(0,1,2,2)} ≅ ℚ[ξ_L, ξ_R]
= H*_{GL(2)}(Fl(ℚ²))` the divided difference `f ↦ (s f - f) / (ξ_L - ξ_R)`, linear over the
symmetric polynomials acting on both sides (the nil-Hecke action). -/
def eqCrossingImageDownP1 : EqCrossingImageDown kDn 0 0 where
  toHom := (iota kDn sMinus sMinus).toAddMonoidHom.comp
    ((ddOp.toAddMonoidHom.comp swapP.toRingHom.toAddMonoidHom).comp Θ.toAddMonoidHom)
  isBimod := isEqBimodHom_conj kDn sMinus sMinus Θ iota_Θ
    (ddOp.toAddMonoidHom.comp swapP.toRingHom.toAddMonoidHom)
    (fun u p hu => by
      change ddOp (swapP (u * p)) = u * ddOp (swapP p)
      rw [map_mul, hu, ddOp_mul _ _ hu]) symL symR
  apply_xi a b _ := by
    change iota kDn sMinus sMinus (ddOp (swapP (Θ (eqStrandDiagram kDn [sMinus, sMinus]
      [(a, 1), (b, 1)])))) = _
    rw [strand_tm, tm_eq, map_mul, Θ_tmL, Θ_tmR, map_pow, map_pow, θL_xi, θR_xi, swapP_xy,
      ddOp_xy, dd, Nat.add_comm b a]
    simp only [eqCrossingValueDown, ↓reduceIte, map_sub, map_sum, ← strand_iota]

end CrossDown

namespace Cap

open CrossDown (sMinus)

/-- `x(k)_{j,1} ∈ H^G_{(0,1,2)} = ℚ[x_{1,1}, x_{2,1}]`. -/
abbrev t (j : Fin 2) : EqCohomology k012 := Ideal.Quotient.mk _ (X (j, 0))

/-- `H^{G,-1}_{(0,2,2)} = H^G_{(0,1,2,2)} ≅ H^G_{(0,1,2)}` (the last block is empty). -/
abbrev ρL : (eqTwoStep sMinus (signedAction [sPlus] k012)).1 →+* EqCohomology k012 :=
  lineLift (twoK sMinus (signedAction [sPlus] k012)) (by decide) ![t 0, t 1, 0]

/-- `H^{G,+1}_{(0,1,2)} = H^G_{(0,1,2,2)} ≅ H^G_{(0,1,2)}`. -/
abbrev ρR : (eqIterated k012 [sPlus]).1 →+* EqCohomology k012 :=
  lineLift (twoK sPlus (some k012)) (by decide) ![t 0, t 1, 0]

theorem ρL_X (j : Fin 3) (h : 0 < blockSize (twoK sMinus (signedAction [sPlus] k012)) j) :
    ρL (Ideal.Quotient.mk _ (X (j, 0))) = ![t 0, t 1, 0] j :=
  lineLift_pos _ _ _ _ h

theorem ρR_X (j : Fin 3) (h : 0 < blockSize (twoK sPlus (some k012)) j) :
    ρR (Ideal.Quotient.mk _ (X (j, 0))) = ![t 0, t 1, 0] j :=
  lineLift_pos _ _ _ _ h

theorem compat : ρL.comp (eqTwoStep sMinus (signedAction [sPlus] k012)).2.2 =
    ρR.comp (eqIterated k012 [sPlus]).2.1 := by
  refine eqHom_ext _ _ fun v => ?_
  obtain ⟨j, a⟩ := v
  fin_cases j <;> rcases a with _ | _ | a
  · show ρL ((eqTwoStep sMinus (signedAction [sPlus] k012)).2.2 (Ideal.Quotient.mk _ (X _))) =
      ρR ((eqTwoStep sPlus (some k012)).2.1
        (Ideal.Quotient.mk (eqRelations ((signedStep sPlus (some k012)).getD emptySeq)) (X _)))
    rw [minus_snd, plus_fst, fv0122_c0_0 _ (by decide) _ (by decide) _ (by decide),
      fv0122_c0_0 _ (by decide) _ (by decide) _ (by decide), map_add, map_add]
    exact ((ρL.map_add _ _).trans
      (congrArg₂ (· + ·) (ρL_X 0 (by decide)) (ρL_X 1 (by decide)))).trans
      ((ρR.map_add _ _).trans (congrArg₂ (· + ·) (ρR_X 0 (by decide)) (ρR_X 1 (by decide)))).symm
  · show ρL ((eqTwoStep sMinus (signedAction [sPlus] k012)).2.2 (Ideal.Quotient.mk _ (X _))) =
      ρR ((eqTwoStep sPlus (some k012)).2.1
        (Ideal.Quotient.mk (eqRelations ((signedStep sPlus (some k012)).getD emptySeq)) (X _)))
    rw [minus_snd, plus_fst, fv0122_c0_1 _ (by decide) _ (by decide) _ (by decide),
      fv0122_c0_1 _ (by decide) _ (by decide) _ (by decide), map_mul, map_mul]
    exact ((ρL.map_mul _ _).trans
      (congrArg₂ (· * ·) (ρL_X 0 (by decide)) (ρL_X 1 (by decide)))).trans
      ((ρR.map_mul _ _).trans (congrArg₂ (· * ·) (ρR_X 0 (by decide)) (ρR_X 1 (by decide)))).symm
  all_goals
    rw [mk_X_above _ (by decide) _ _ (by
      first
      | exact le_trans (by decide : _ ≤ 0) (Nat.zero_le _)
      | exact le_trans (by decide : _ ≤ 2) (by omega))]
    exact (RingHom.map_zero _).trans (RingHom.map_zero _).symm

/-- The cap `H^{G,(-1)(+1)}_{(0,1,2)} → H^G_{(0,1,2)}`, `x ⊗ y ↦ ρL x · ρR y`. -/
abbrev capHom : (eqIterated k012 [sMinus, sPlus]).1 →+* EqCohomology k012 :=
  theta k012 sMinus sPlus ρL ρR compat

/-- `t j` vanishes above rank. -/
theorem k012_above (j : Fin 2) (a : ℕ) :
    (Ideal.Quotient.mk (eqRelations k012) (X (j, a + 1)) : EqCohomology k012) = 0 :=
  mk_X_above _ (by decide) _ _ (le_trans (by fin_cases j <;> decide) (Nat.le_add_left 1 a))

/-- `ρL` inverts the left structure map `H^G_{(0,1,2)} → H^G_{(0,1,2,2)}`. -/
theorem ρL_left (a : MvPolynomial (Fin 2 × ℕ) ℚ) :
    ρL ((eqTwoStep sMinus (signedAction [sPlus] k012)).2.1 (Ideal.Quotient.mk _ a)) =
      Ideal.Quotient.mk (eqRelations k012) a := by
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun q => ?_) fun v => ?_ :
    (ρL.comp (eqTwoStep sMinus (signedAction [sPlus] k012)).2.1).comp (Ideal.Quotient.mk _) =
      Ideal.Quotient.mk (eqRelations k012)) a
  · exact RingHom.congr_fun (RingHom.ext_rat (R := EqCohomology k012)
      (((ρL.comp (eqTwoStep sMinus (signedAction [sPlus] k012)).2.1).comp
        (Ideal.Quotient.mk _)).comp C) ((Ideal.Quotient.mk (eqRelations k012)).comp C)) q
  · obtain ⟨j, a⟩ := v
    fin_cases j <;> rcases a with _ | a
    · show ρL ((eqTwoStep sMinus (signedAction [sPlus] k012)).2.1 (Ideal.Quotient.mk (eqRelations
        ((signedStep sMinus (signedAction [sPlus] k012)).getD emptySeq)) (X _))) = _
      rw [minus_fst, fv0122_c1_0 _ (by decide) _ (by decide) _ (by decide)]
      exact ρL_X 0 (by decide)
    rotate_left
    · show ρL ((eqTwoStep sMinus (signedAction [sPlus] k012)).2.1 (Ideal.Quotient.mk (eqRelations
        ((signedStep sMinus (signedAction [sPlus] k012)).getD emptySeq)) (X _))) = _
      rw [minus_fst, fv0122_c1_1 _ (by decide) _ (by decide) _ (by decide)]
      exact ρL_X 1 (by decide)
    all_goals
      refine (congrArg (fun z => ρL ((eqTwoStep sMinus (signedAction [sPlus] k012)).2.1 z))
        (mk_X_above _ (by decide) _ _ (le_trans (by decide) (Nat.le_add_left 1 a)))).trans ?_
      exact ((congrArg ρL (RingHom.map_zero _)).trans (RingHom.map_zero _)).trans
        (k012_above _ a).symm

/-- `ρR` inverts the right structure map `H^G_{(0,1,2)} → H^G_{(0,1,2,2)}`. -/
theorem ρR_right (b : EqCohomology k012) :
    ρR ((eqIterated k012 [sPlus]).2.2 b) = b := by
  refine RingHom.congr_fun (eqHom_ext (ρR.comp (eqIterated k012 [sPlus]).2.2) (RingHom.id _)
    fun v => ?_) b
  obtain ⟨j, a⟩ := v
  fin_cases j <;> rcases a with _ | a
  · show ρR ((eqTwoStep sPlus (some k012)).2.2 (Ideal.Quotient.mk (eqRelations
      ((some k012).getD emptySeq)) (X _))) = _
    rw [plus_snd, fv0122_c1_0 _ (by decide) _ (by decide) _ (by decide)]
    exact ρR_X 0 (by decide)
  rotate_left
  · show ρR ((eqTwoStep sPlus (some k012)).2.2 (Ideal.Quotient.mk (eqRelations
      ((some k012).getD emptySeq)) (X _))) = _
    rw [plus_snd, fv0122_c1_1 _ (by decide) _ (by decide) _ (by decide)]
    exact ρR_X 1 (by decide)
  all_goals
    rw [k012_above]
    exact RingHom.map_zero _

/-- The redefined dual generators of the rank-one block: `x̄(k)_{2,n} = (-x(k)_{2,1})^n`. -/
theorem eqDualGen_k012 (n : ℕ) : eqDualGen k012 1 n = (-t 1) ^ n := by
  induction n with
  | zero => simp only [eqDualGen, pow_zero]
  | succ n ih =>
    rw [eqDualGen, Fin.sum_univ_succ, Fintype.sum_eq_zero _ fun f => ?_]
    · simp only [Fin.val_zero, zero_add, Nat.sub_zero, ih, add_zero, pow_succ]
      rw [show eqGen k012 1 1 = t 1 from rfl]
      ring
    · rw [eqGen, if_neg (by omega), Fin.val_succ, show f.val + 1 + 1 - 1 = f.val + 1 by omega,
        k012_above, zero_mul]

/-- The image under `ΓG_2` of the counter-clockwise `sl_2` cap `F E 1_0 → 1_0` at `N = 2`,
`k = (0, 1, 2)` (Khovanov–Lauda III, §6.3.3, the cap (6.4) with the redefined dual generators
(6.30)): `H^G_k = H*_{GL(2)}(P¹) = ℚ[x_{1,1}, x_{2,1}]`, the cap
`H^G_{(0,1,2,2)} ⊗_{H^G_{(0,2,2)}} H^G_{(0,1,2,2)} → H^G_k`, `x ⊗ y ↦ x y`,
`ξ^a ⊗ ξ^b ↦ x_{2,1}^{a+b} = (-1)^{a+b} x̄(k)_{2,a+b}`. -/
def eqCapImageP1 : EqCapImage k012 0 true where
  toHom := capHom.toAddMonoidHom
  isBimod := ⟨fun a x => (capHom.map_mul _ _).trans (congrArg (· * capHom x)
      ((theta_tmL _ _ _ _ _ _ _).trans (ρL_left a))),
    fun b x => (capHom.map_mul _ _).trans (congrArg (· * capHom x)
      ((theta_tmR _ _ _ _ _ _ _).trans (ρR_right b)))⟩
  apply_xi a b := by
    change capHom (eqStrandDiagram k012 [sMinus, sPlus] [(a, 1), (b, 1)]) = _
    rw [strand_tm, theta_tm, map_pow, map_pow,
      show ρL (xiL k012 sMinus sPlus) = t 1 from ρL_X 1 (by decide),
      show ρR (xiR k012 sPlus) = t 1 from ρR_X 1 (by decide), ← pow_add]
    have he : capExponent k012 0 true (a + b) = ((a + b : ℕ) : ℤ) := by
      simp only [capExponent, cond_true]
      rw [show ((k012 (Fin.succ 0).castSucc : ℕ) : ℤ) - k012 (Fin.succ 0).succ = -1 by decide]
      ring
    rw [eqCapValue, he, if_neg (by omega), Int.toNat_natCast,
      show cupBlock (0 : Fin 1) (!true) = 1 from rfl, eqDualGen_k012, zsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    congr 1
    ring

end Cap

/-- `ΓG_2` of the counter-clockwise `sl_2` cap at `k = (0, 1, 2)`, `H^G_k = H*_{GL(2)}(P¹)`:
`Cap.eqCapImageP1`. -/
def capP1 : EqCapImage k012 0 true := Cap.eqCapImageP1

/-- `ΓG_2` of the upward `sl_2` crossing at `k = (0, 0, 2)`, the divided difference on
`H*_{GL(2)}(Fl(ℚ²))`: `CrossUp.eqCrossingImageP1`. -/
def crossUpP1 : EqCrossingImage CrossUp.kUp 0 0 := CrossUp.eqCrossingImageP1

/-- `ΓG_2` of the downward `sl_2` crossing at `k = (0, 2, 2)`, the divided difference on
`H*_{GL(2)}(Fl(ℚ²))`: `CrossDown.eqCrossingImageDownP1`. -/
def crossDnP1 : EqCrossingImageDown CrossDown.kDn 0 0 :=
  CrossDown.eqCrossingImageDownP1

end QT.Witnesses.RepresentationTheory.Categorification.QuantumSLn.EquivariantFlag
