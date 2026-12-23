import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.QuasiRAction
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoYangBaxter

noncomputable section

namespace QuasiRActionSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo QuantumGroup.QuasiRAction Finsupp TensorProduct
open scoped Matrix

/-- The form `(a, b) ↦ c · a · b` on `ℤ[Unit]`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def unitForm (c : ℤ) : LinearMap.BilinForm ℤ (Unit →₀ ℤ) :=
  linearCombination ℤ fun _ => linearCombination ℤ fun _ => c

/-- The form on basis vectors.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem unitForm_single (c a b : ℤ) :
    unitForm c (single () a) (single () b) = a * b * c := by
  simp only [unitForm, linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The Cartan datum of `sl₂` on one vertex, `i · i = 2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def sl2 : _root_.CartanDatum Unit where
  finite := inferInstance
  form := unitForm 2
  isSymm := by
    refine LinearMap.BilinForm.isSymm_def.2 fun x y => ?_
    have h : LinearMap.flip (unitForm 2) = unitForm 2 := by
      refine lhom_ext fun i a => lhom_ext fun j b => ?_
      rw [LinearMap.flip_apply, Subsingleton.elim i (), Subsingleton.elim j (), unitForm_single,
        unitForm_single]
      ring
    simpa only [LinearMap.flip_apply] using LinearMap.congr_fun₂ h y x
  exists_form_single_self i := ⟨1, one_pos, by rw [Subsingleton.elim i (), unitForm_single]; ring⟩
  exists_d i j h := (h (Subsingleton.elim i j)).elim

/-- The Gram matrix of `sl₂` is `(2)`: the pairing of the unique simple root with itself is `2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gram_sl2 : sl2.pairing () () = 2 := by
  simp [_root_.CartanDatum.pairing, sl2, unitForm_single]

/-- The family `Θ_0 = 1`, `Θ_α = c F ⊗ E`, all other terms `0`: the part of Lusztig's `Θ` that
acts on `V_2` (with `c = -(v - v⁻¹)`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def twoTerm (c : RatFunc ℚ) (ν : Unit → ℤ) : UqRoot ℚ (Matrix.of sl2.pairing) ⊗[RatFunc ℚ] UqRoot ℚ (Matrix.of sl2.pairing) :=
  if ν = 0 then 1 else if ν = Pi.single () 1 then c • (F () ⊗ₜ E ()) else 0

/-- `Θ_V = 1 + c ρ(F) ⊗ ρ(E)` for the two-term family, on any representation `V` of `U_q(sl₂)`:
the finite sum of `thetaAction` computed.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaAction_twoTerm {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    (ρ : UqRoot ℚ (Matrix.of sl2.pairing) →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V) (c : RatFunc ℚ) :
    thetaAction ρ (twoTerm c) = 1 + c • TensorProduct.map (ρ (F ())) (ρ (E ())) := by
  have hne : (0 : Unit → ℤ) ≠ Pi.single () 1 := by
    intro h
    have := congrFun h ()
    simp at this
  rw [thetaAction, finsum_eq_sum_of_support_subset _ (s := {0, Pi.single () 1}) ?_,
    Finset.sum_pair hne]
  · simp only [twoTerm, ↓reduceIte, if_neg hne.symm, map_one, map_smul, pair_tmul]
  · intro ν hν
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra h
    rw [not_or] at h
    exact hν (by simp [twoTerm, h.1, h.2])

/-- `braiding = (1 + c ρ(F) ⊗ ρ(E)) P Dm` for the two-term family.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braiding_twoTerm {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    (ρ : UqRoot ℚ (Matrix.of sl2.pairing) →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V) (c : RatFunc ℚ)
    (Dm : Module.End (RatFunc ℚ) (V ⊗[RatFunc ℚ] V)) :
    braiding ρ (twoTerm c) Dm = (1 + c • TensorProduct.map (ρ (F ())) (ρ (E ()))) *
      (TensorProduct.comm (RatFunc ℚ) V V).toLinearMap * Dm := by
  rw [braiding, thetaAction_twoTerm]

section CartanPart

variable (D : _root_.CartanDatum Unit) (N : ℕ)

open SlTwoModule SlTwoRMatrix

/-- `D_N` commutes with `ρ(K_μ) ⊗ 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_mul_K_one (μ : Unit → ℤ) :
    cartanPart (param D) N * TensorProduct.map (rep ℚ D N (K μ)) 1 =
      TensorProduct.map (rep ℚ D N (K μ)) 1 * cartanPart (param D) N := by
  refine ((Pi.basisFun (RatFunc ℚ) (Fin N)).tensorProduct
    (Pi.basisFun (RatFunc ℚ) (Fin N))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [basisFun_tensor_apply]
  simp only [Module.End.mul_apply, TensorProduct.map_tmul, Module.End.one_apply]
  rw [cartanPart_single, map_smul, TensorProduct.map_tmul, Module.End.one_apply, cartanPart_tmul,
    tmul_eq_sum N (rep ℚ D N (K μ) (Pi.single a 1)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  simp only [rep_single_apply, matRep_K, kMat, Matrix.diagonal_apply, Pi.single_apply]
  by_cases hi : i = a
  · by_cases hj : j = b
    · simp only [hj, hi, if_true]
      ring
    · simp [hj, hi]
  · simp [hi]

/-- `D_N` commutes with `1 ⊗ ρ(K_μ)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_mul_one_K (μ : Unit → ℤ) :
    cartanPart (param D) N * TensorProduct.map 1 (rep ℚ D N (K μ)) =
      TensorProduct.map 1 (rep ℚ D N (K μ)) * cartanPart (param D) N := by
  refine ((Pi.basisFun (RatFunc ℚ) (Fin N)).tensorProduct
    (Pi.basisFun (RatFunc ℚ) (Fin N))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [basisFun_tensor_apply]
  simp only [Module.End.mul_apply, TensorProduct.map_tmul, Module.End.one_apply]
  rw [cartanPart_single, map_smul, TensorProduct.map_tmul, Module.End.one_apply, cartanPart_tmul,
    tmul_eq_sum N (Pi.single a 1) (rep ℚ D N (K μ) (Pi.single b 1)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  simp only [rep_single_apply, matRep_K, kMat, Matrix.diagonal_apply, Pi.single_apply]
  by_cases hi : i = a
  · by_cases hj : j = b
    · simp only [hj, hi, if_true]
      ring
    · simp [hj, hi]
  · simp [hi]

/-- In a monoid: if `d e = 1`, `e d = 1` and `d x = y d`, then `e y = x e`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem conj_inv {M : Type*} [Monoid M] {d e x y : M} (hde : d * e = 1) (hed : e * d = 1)
    (h : d * x = y * d) : e * y = x * e := by
  calc e * y = e * y * (d * e) := by rw [hde, mul_one]
    _ = e * (y * d) * e := by simp only [mul_assoc]
    _ = e * (d * x) * e := by rw [h]
    _ = x * e := by rw [← mul_assoc e d x, hed, one_mul]

/-- `ρ(K_α) ρ(K_{-α}) = 1` and `ρ(K_{-α}) ρ(K_α) = 1` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_K_mul_K_neg (μ : Unit → ℤ) :
    rep ℚ D N (K μ) * rep ℚ D N (K (-μ)) = 1 ∧ rep ℚ D N (K (-μ)) * rep ℚ D N (K μ) = 1 := by
  constructor
  · rw [← map_mul, HopfWitness.K_mul_K_neg, map_one]
  · rw [← map_mul, HopfWitness.K_neg_mul_K, map_one]

/-- The inverse `D_N⁻¹ = v^{-(wt, wt)}` (up to the unit beneath) of the Cartan part `D_N` of the
braiding beneath satisfies the rules `IsCartanPart` on `V_N`, for every `N`: the operator that
`braiding` expects.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isCartanPart_cartanPart_inv :
    IsCartanPart (rep ℚ D N) (cartanPart (param D)⁻¹ N) := by
  obtain ⟨hde, hed⟩ := cartanPart_mul_cartanPart_inv (k := ℚ) (param D) N
  have hK := rep_K_mul_K_neg D N ((1 : Matrix Unit Unit ℤ) ())
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · obtain rfl : i = () := rfl
    refine conj_inv hde hed ?_
    calc cartanPart (param D) N *
          TensorProduct.map (rep ℚ D N (E ())) (rep ℚ D N (K (-(1 : Matrix Unit Unit ℤ) ())))
        = cartanPart (param D) N * TensorProduct.map (rep ℚ D N (E ())) 1 *
            TensorProduct.map 1 (rep ℚ D N (K (-(1 : Matrix Unit Unit ℤ) ()))) := by
          rw [mul_assoc, ← TensorProduct.map_mul, mul_one, one_mul]
      _ = TensorProduct.map (rep ℚ D N (E ())) 1 * cartanPart (param D) N := by
          rw [cartanPart_mul_E_one, mul_assoc, cartanPart_mul_one_K, ← mul_assoc,
            ← TensorProduct.map_mul, mul_one, hK.1]
  · obtain rfl : i = () := rfl
    refine conj_inv hde hed ?_
    calc cartanPart (param D) N * TensorProduct.map 1 (rep ℚ D N (E ()))
        = cartanPart (param D) N *
            TensorProduct.map (rep ℚ D N (K (-(1 : Matrix Unit Unit ℤ) ()))) (rep ℚ D N (E ())) *
            TensorProduct.map (rep ℚ D N (K ((1 : Matrix Unit Unit ℤ) ()))) 1 := by
          rw [mul_assoc, ← TensorProduct.map_mul, mul_one, hK.2]
      _ = TensorProduct.map (rep ℚ D N (K ((1 : Matrix Unit Unit ℤ) ()))) (rep ℚ D N (E ())) *
            cartanPart (param D) N := by
          rw [cartanPart_mul_Km_E, mul_assoc, cartanPart_mul_K_one, ← mul_assoc,
            ← TensorProduct.map_mul, one_mul, mul_one]
  · obtain rfl : i = () := rfl
    refine conj_inv hde hed ?_
    calc cartanPart (param D) N * TensorProduct.map (rep ℚ D N (F ())) 1
        = cartanPart (param D) N *
            TensorProduct.map (rep ℚ D N (F ())) (rep ℚ D N (K ((1 : Matrix Unit Unit ℤ) ()))) *
            TensorProduct.map 1 (rep ℚ D N (K (-(1 : Matrix Unit Unit ℤ) ()))) := by
          rw [mul_assoc, ← TensorProduct.map_mul, mul_one, hK.1]
      _ = TensorProduct.map (rep ℚ D N (F ())) (rep ℚ D N (K (-(1 : Matrix Unit Unit ℤ) ()))) *
            cartanPart (param D) N := by
          rw [cartanPart_mul_F_Kp, mul_assoc, cartanPart_mul_one_K, ← mul_assoc,
            ← TensorProduct.map_mul, one_mul, mul_one]
  · obtain rfl : i = () := rfl
    refine conj_inv hde hed ?_
    calc cartanPart (param D) N *
          TensorProduct.map (rep ℚ D N (K ((1 : Matrix Unit Unit ℤ) ()))) (rep ℚ D N (F ()))
        = cartanPart (param D) N * TensorProduct.map 1 (rep ℚ D N (F ())) *
            TensorProduct.map (rep ℚ D N (K ((1 : Matrix Unit Unit ℤ) ()))) 1 := by
          rw [mul_assoc, ← TensorProduct.map_mul, mul_one, one_mul]
      _ = TensorProduct.map 1 (rep ℚ D N (F ())) * cartanPart (param D) N := by
          rw [cartanPart_mul_one_F, mul_assoc, cartanPart_mul_K_one, ← mul_assoc,
            ← TensorProduct.map_mul, mul_one, hK.2]
  · exact conj_inv hde hed (cartanPart_mul_K_K D N μ)

end CartanPart

/-- The Cartan rules at `(sl₂, V_3)`, a closed term: `D_3⁻¹` on `V_3 ⊗ V_3`, not a scalar (its
eigenvalues `v^{-cartanExp 3 a b}` range over `v^{-4}, …, v^{0}`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isCartanPart_three :
    IsCartanPart (SlTwoModule.rep ℚ sl2 3) (SlTwoRMatrix.cartanPart (SlTwoModule.param sl2)⁻¹ 3) :=
  isCartanPart_cartanPart_inv sl2 3

section Theta

variable {k : Type*} [Field k]

/-- `U_v(sl₂)` over `k(v)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
abbrev Uk (k : Type*) [Field k] := UqRoot k (Matrix.of sl2.pairing)

/-- `(α A)_α = 2` for `sl₂`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem vecMul_one : ((1 : Matrix Unit Unit ℤ) () ᵥ* (Matrix.of sl2.pairing)) () = 2 := by
  simpa [Matrix.vecMul, dotProduct] using gram_sl2

/-- `(-α A)_α = -2` for `sl₂`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem vecMul_neg_one : (-(1 : Matrix Unit Unit ℤ) () ᵥ* (Matrix.of sl2.pairing)) () = -2 := by
  simpa [Matrix.vecMul, dotProduct] using gram_sl2

/-- `K_α E = v² E K_α`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem kp_mul_E : ((K ((1 : Matrix Unit Unit ℤ) ()) : Uk k) * E () : Uk k) =
    ((RatFunc.X : RatFunc k) ^ 2 : RatFunc k) • (E () * (K ((1 : Matrix Unit Unit ℤ) ()) : Uk k))
    := by
  rw [HopfWitness.K_mul_E, vecMul_one, Units.val_zpow_eq_zpow_val]
  simp [ratParam]

/-- `K_α⁻¹ E = v⁻² E K_α⁻¹`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem km_mul_E : ((K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k) * E () : Uk k) =
    ((RatFunc.X : RatFunc k) ^ 2 : RatFunc k)⁻¹ •
    (E () * (K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k)) := by
  rw [HopfWitness.K_mul_E, vecMul_neg_one, Units.val_zpow_eq_zpow_val]
  simp [ratParam]

/-- `K_α F = v⁻² F K_α`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem kp_mul_F : ((K ((1 : Matrix Unit Unit ℤ) ()) : Uk k) * F () : Uk k) =
    ((RatFunc.X : RatFunc k) ^ 2 : RatFunc k)⁻¹ •
    (F () * (K ((1 : Matrix Unit Unit ℤ) ()) : Uk k)) := by
  rw [HopfWitness.K_mul_F, vecMul_one, Units.val_zpow_eq_zpow_val]
  simp [ratParam]

/-- `K_α⁻¹ F = v² F K_α⁻¹`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem km_mul_F : ((K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k) * F () : Uk k) =
    ((RatFunc.X : RatFunc k) ^ 2 : RatFunc k) • (F () * (K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k))
    := by
  rw [HopfWitness.K_mul_F, vecMul_neg_one, Units.val_zpow_eq_zpow_val]
  simp [ratParam]

/-- `E F = F E + (v - v⁻¹)⁻¹ (K_α - K_α⁻¹)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem E_mul_F' : (E () * F () : Uk k) = F () * E () + ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹
    • ((K ((1 : Matrix Unit Unit ℤ) ()) : Uk k) - (K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k)) := by
  have h := HopfWitness.E_mul_F_sub_F_mul_E (k := k) (A := (Matrix.of sl2.pairing))
      (P := (Matrix.of sl2.pairing))
    (C := 1) ()
  have hc : ((↑(ratParam k ^ ((Matrix.of sl2.pairing) () () / 2)) : RatFunc k) -
      ↑(ratParam k ^ (-((Matrix.of sl2.pairing) () () / 2))))⁻¹ =
          ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ := by
    rw [Matrix.of_apply, gram_sl2]
    simp [ratParam]
  rw [hc] at h
  rw [← h]
  abel

/-- `1 + r + ⋯ + r^{n-1}`, `r = v²`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def gs (n : ℕ) : RatFunc k := ∑ j ∈ Finset.range n, ((RatFunc.X : RatFunc k) ^ 2) ^ j

/-- `1 + r⁻¹ + ⋯ + r^{-(n-1)}`, `r = v²`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def gs' (n : ℕ) : RatFunc k := ∑ j ∈ Finset.range n, ((RatFunc.X : RatFunc k) ^ 2)⁻¹ ^ j

/-- The geometric sum, shifted at the front.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem geom_succ {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), q ^ j = 1 + q * ∑ j ∈ Finset.range m, q ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum]; simp only [pow_succ', pow_zero]; ring

/-- `gs (m + 1) = 1 + r gs m`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gs_succ' (m : ℕ) : gs (m + 1) = 1 + ((RatFunc.X : RatFunc k) ^ 2) * gs (k := k) m :=
    geom_succ _ _

/-- `gs' (m + 1) = 1 + r⁻¹ gs' m`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gs'_succ' (m : ℕ) : gs' (m + 1) = 1 + ((RatFunc.X : RatFunc k) ^ 2)⁻¹ * gs' (k := k) m :=
    geom_succ _ _

/-- `gs (m + 1) = gs m + r^m`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gs_succ (m : ℕ) : gs (m + 1) = gs (k := k) m + ((RatFunc.X : RatFunc k) ^ 2) ^ m :=
    Finset.sum_range_succ _ _

/-- `gs' (m + 1) = gs' m + r^{-m}`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gs'_succ (m : ℕ) : gs' (m + 1) = gs' (k := k) m + ((RatFunc.X : RatFunc k) ^ 2)⁻¹ ^ m :=
    Finset.sum_range_succ _ _

/-- `a b = c b a` gives `a b^n = c^n b^n a`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem comm_pow {a b : Uk k} {c : RatFunc k}
    (h : a * b = c • (b * a)) (n : ℕ) : a * b ^ n = c ^ n • (b ^ n * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

/-- `E F^{n+1}` moved to `F^{n+1} E` plus the Cartan terms.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem E_mul_Fpow (n : ℕ) : (E () * F () ^ (n + 1) : Uk k) =
    F () ^ (n + 1) * E () +
      F () ^ n * ((((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs' (n + 1)) •
          (K ((1 : Matrix Unit Unit ℤ) ()) : Uk k) -
        (((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs (n + 1)) •
            (K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k)) := by
  induction n with
  | zero => simp [gs, gs', E_mul_F', smul_sub]
  | succ n ih =>
    calc (E () * F () ^ (n + 2) : Uk k) = (E () * F () ^ (n + 1)) * F () := by
          rw [pow_succ _ (n + 1), mul_assoc]
      _ = F () ^ (n + 1) * (E () * F ()) + F () ^ n *
          ((((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs' (n + 1)) •
            ((K ((1 : Matrix Unit Unit ℤ) ()) : Uk k) * F ()) -
                (((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs (n + 1)) •
                ((K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k) * F ())) := by
          rw [ih]; simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc]
      _ = _ := by
          rw [E_mul_F', kp_mul_F, km_mul_F]
          simp only [mul_add, mul_sub, mul_smul_comm, smul_smul, smul_sub, ← mul_assoc,
            ← pow_succ]
          rw [gs_succ' (n + 1), gs'_succ' (n + 1),
            show ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ *
                (1 + ((RatFunc.X : RatFunc k) ^ 2)⁻¹ * gs' (n + 1)) =
                ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ +
                ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs' (n + 1) *
                ((RatFunc.X : RatFunc k) ^ 2)⁻¹
              by ring,
            show ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ *
                (1 + ((RatFunc.X : RatFunc k) ^ 2) * gs (n + 1)) =
                ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ +
                ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs (n + 1) * (RatFunc.X : RatFunc k) ^
                2 by ring,
            add_smul, add_smul]
          abel

/-- `E^{n+1} F` moved to `F E^{n+1}` plus the Cartan terms.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem E_pow_mul_F (n : ℕ) : (E () ^ (n + 1) * F () : Uk k) =
    F () * E () ^ (n + 1) +
      E () ^ n * ((((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs (n + 1)) •
          (K ((1 : Matrix Unit Unit ℤ) ()) : Uk k) -
        (((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs' (n + 1)) •
            (K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k)) := by
  induction n with
  | zero => simp [gs, gs', E_mul_F', smul_sub]
  | succ n ih =>
    calc (E () ^ (n + 2) * F () : Uk k) = E () * (E () ^ (n + 1) * F ()) := by
          rw [pow_succ' _ (n + 1), mul_assoc]
      _ = (E () * F ()) * E () ^ (n + 1) + E () ^ (n + 1) *
          ((((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs (n + 1)) •
            (K ((1 : Matrix Unit Unit ℤ) ()) : Uk k) -
                (((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs' (n + 1)) •
                (K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k)) := by
          rw [ih, mul_add, ← mul_assoc, ← mul_assoc, ← pow_succ']
      _ = _ := by
          rw [E_mul_F']
          simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc,
            comm_pow kp_mul_E, comm_pow km_mul_E]
          simp only [mul_sub, mul_smul_comm, smul_smul, smul_sub, ← pow_succ']
          rw [gs_succ (n + 1), gs'_succ (n + 1),
            show ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ *
                (gs (n + 1) + ((RatFunc.X : RatFunc k) ^ 2) ^ (n + 1)) =
              ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * ((RatFunc.X : RatFunc k) ^ 2) ^ (n + 1)
                  + ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs (n + 1) by ring,
            show ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ *
                (gs' (n + 1) + ((RatFunc.X : RatFunc k) ^ 2)⁻¹ ^ (n + 1)) =
              ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * ((RatFunc.X : RatFunc k) ^ 2)⁻¹ ^
                  (n + 1) + ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs' (n + 1) by ring,
            add_smul, add_smul]
          abel

/-- `v - v⁻¹ ≠ 0`, so `(v - v⁻¹)⁻¹ ≠ 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem xx_ne_zero : ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ ≠ 0 := by
  refine inv_ne_zero fun h => ?_
  have h1 : algebraMap (Polynomial k) (RatFunc k) (Polynomial.X * Polynomial.X) =
      algebraMap (Polynomial k) (RatFunc k) 1 := by
    rw [map_mul, RatFunc.algebraMap_X, map_one]
    have h' : (RatFunc.X : RatFunc k) = RatFunc.X⁻¹ := sub_eq_zero.1 h
    nth_rw 2 [h']
    exact mul_inv_cancel₀ RatFunc.X_ne_zero
  have h2 := congrArg (Polynomial.eval 0) (IsFractionRing.injective (Polynomial k) (RatFunc k) h1)
  simp at h2

/-- `v² ≠ 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rr_ne_zero : (((RatFunc.X : RatFunc k) ^ 2) : RatFunc k) ≠ 0 := pow_ne_zero _
    RatFunc.X_ne_zero

/-- `gs (n + 1) ≠ 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gs_ne_zero (n : ℕ) : gs (k := k) (n + 1) ≠ 0 := by
  have hg : gs (k := k) (n + 1) = algebraMap (Polynomial k) (RatFunc k)
      (∑ j ∈ Finset.range (n + 1), (Polynomial.X ^ 2) ^ j) := by
    simp [gs, map_sum, map_pow, RatFunc.algebraMap_X]
  intro h
  rw [hg] at h
  have h0 := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).1 h
  apply_fun Polynomial.eval 0 at h0
  simp [Polynomial.eval_finsetSum, Finset.sum_range_succ'] at h0

/-- `gs' (n + 1) = r^{-n} gs (n + 1)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem gs'_eq (n : ℕ) : gs' (k := k) (n + 1) = ((RatFunc.X : RatFunc k) ^ 2)⁻¹ ^ n * gs (n + 1)
    := by
  rw [gs', ← Finset.sum_range_reflect, gs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := by simp at hj; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + m + 1 - 1 - j = m by omega]
  rw [pow_add, mul_comm (((RatFunc.X : RatFunc k) ^ 2)⁻¹ ^ j), mul_assoc, inv_pow
      ((RatFunc.X : RatFunc k) ^ 2) j,
    inv_mul_cancel₀ (pow_ne_zero _ rr_ne_zero), mul_one]

/-- The coefficients `c_0 = 1`, `c_{n+1} = -c_n / ((v - v⁻¹)⁻¹ [n+1]_v v^n)`, i.e.
`c_n = (-1)^n v^{-n(n-1)/2} (v - v⁻¹)^n / [n]_v!`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def cc : ℕ → RatFunc k
  | 0 => 1
  | n + 1 => -cc n / (((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs (n + 1))

/-- The recursion of `c_n`, multiplied out.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cc_succ_mul (n : ℕ) : cc (k := k) (n + 1) *
    (((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs (n + 1)) = -cc n :=
  div_mul_cancel₀ _ (mul_ne_zero xx_ne_zero (gs_ne_zero n))

/-- The recursion of `c_n` against `gs'`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cc_succ_mul' (n : ℕ) :
    cc (k := k) (n + 1) * (((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs' (n + 1)) =
        -(((RatFunc.X : RatFunc k) ^ 2)⁻¹ ^ n * cc n) := by
  rw [gs'_eq, show ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ *
      (((RatFunc.X : RatFunc k) ^ 2)⁻¹ ^ n * gs (n + 1)) = ((RatFunc.X : RatFunc k) ^ 2)⁻¹ ^ n *
      (((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ * gs (n + 1)) by
    ring, mul_left_comm, cc_succ_mul, mul_neg]

/-- The components `Θ_n = c_n F^n ⊗ E^n` (`n ≥ 0`), `0` in negative degree.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def theta : ℤ → Uk k ⊗[RatFunc k] Uk k
  | Int.ofNat n => cc (k := k) n • ((F () ^ n) ⊗ₜ (E () ^ n))
  | Int.negSucc _ => 0

/-- `Θ_n` at a natural number.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem theta_ofNat (n : ℕ) :
    theta (k := k) (n : ℤ) = cc (k := k) n • ((F () ^ n : Uk k) ⊗ₜ[RatFunc k] (E () ^ n : Uk k)) :=
  rfl

/-- The `E`-component of the intertwining, in degree `n + 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem theta_E (n : ℕ) :
    (E () ⊗ₜ 1) * theta (k := k) ((n + 1 : ℕ) : ℤ) +
        ((K ((1 : Matrix Unit Unit ℤ) ()) : Uk k) ⊗ₜ E ()) * theta (n : ℤ) =
      theta ((n + 1 : ℕ) : ℤ) * (E () ⊗ₜ 1) + theta (n : ℤ) *
          ((K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k) ⊗ₜ E ()) := by
  rw [theta_ofNat, theta_ofNat]
  simp only [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]
  rw [← pow_succ', ← pow_succ, E_mul_Fpow, comm_pow kp_mul_F]
  simp only [smul_tmul', ← add_tmul]
  congr 1
  simp only [mul_sub, mul_smul_comm, smul_add, smul_sub, smul_smul, cc_succ_mul, cc_succ_mul',
    neg_smul]
  rw [mul_comm (cc n)]
  abel

/-- The `F`-component of the intertwining, in degree `n + 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem theta_F (n : ℕ) :
    (1 ⊗ₜ F ()) * theta (k := k) ((n + 1 : ℕ) : ℤ) +
        (F () ⊗ₜ (K (-(1 : Matrix Unit Unit ℤ) ()) : Uk k)) * theta (n : ℤ) =
      theta ((n + 1 : ℕ) : ℤ) * (1 ⊗ₜ F ()) + theta (n : ℤ) *
          (F () ⊗ₜ (K ((1 : Matrix Unit Unit ℤ) ()) : Uk k)) := by
  rw [theta_ofNat, theta_ofNat]
  simp only [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]
  rw [← pow_succ', ← pow_succ, E_pow_mul_F, comm_pow km_mul_E, ← tmul_smul, ← tmul_smul,
    ← tmul_smul, ← tmul_smul, ← tmul_add, ← tmul_add]
  congr 1
  simp only [mul_sub, mul_smul_comm, smul_add, smul_sub, smul_smul, cc_succ_mul, cc_succ_mul',
    neg_smul]
  rw [mul_comm (cc n)]
  abel

/-- Lusztig's quasi-R-matrix of `U_q(sl₂)` of the datum `sl₂`, in simple-root coordinates:
`Θ_{nα} = c_n F^n ⊗ E^n` (`n ≥ 0`), `0` otherwise.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def sl2QuasiR (ν : Unit → ℤ) : Uk k ⊗[RatFunc k] Uk k := theta (ν ())

/-- The shift `ν - α` in coordinates.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem sl2QuasiR_sub (ν : Unit → ℤ) (i : Unit) :
    sl2QuasiR (k := k) (ν - Pi.single i 1) = theta (ν () - 1) := by
  cases i
  simp [sl2QuasiR]

/-- `Θ_0 = 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem theta_zero : theta (k := k) 0 = 1 := by
  change cc (k := k) 0 • ((F () ^ 0 : Uk k) ⊗ₜ[RatFunc k] (E () ^ 0 : Uk k)) = 1
  simp [cc, Algebra.TensorProduct.one_def]

/-- `Θ_{nα}` acts as `0` on `V_N ⊗ V_N` for `n ≥ N`, since `F^N = 0` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem pair_theta_eq_zero (N n : ℕ) (hn : N ≤ n) :
    (Module.endTensorEndAlgHom.comp
      (Algebra.TensorProduct.map (SlTwoModule.rep k sl2 N) (SlTwoModule.rep k sl2 N)) :
        Uk k ⊗[RatFunc k] Uk k →ₐ[RatFunc k] Module.End (RatFunc k)
          ((Fin N → RatFunc k) ⊗[RatFunc k] (Fin N → RatFunc k))) (theta (n : ℤ)) = 0 := by
  rw [theta_ofNat, map_smul, pair_tmul, map_pow,
    pow_eq_zero_of_le hn (SlTwoRMatrix.rep_F_pow sl2 N), TensorProduct.map_zero_left, smul_zero]

/-- On `V_N` only the terms `Θ_{nα}`, `n < N`, act (`F^N = 0` on `V_N`): the finiteness
hypothesis of the module, met.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem sl2QuasiR_support_finite (N : ℕ) :
    (Function.support fun ν => (Module.endTensorEndAlgHom.comp
      (Algebra.TensorProduct.map (SlTwoModule.rep k sl2 N) (SlTwoModule.rep k sl2 N)) :
        Uk k ⊗[RatFunc k] Uk k →ₐ[RatFunc k] Module.End (RatFunc k)
          ((Fin N → RatFunc k) ⊗[RatFunc k] (Fin N → RatFunc k))) (sl2QuasiR ν)).Finite := by
  refine ((Finset.range N).finite_toSet.image fun n : ℕ => fun _ : Unit => (n : ℤ)).subset ?_
  intro ν hν
  simp only [Function.mem_support, sl2QuasiR] at hν
  rcases h : ν () with n | n
  · by_cases hn : n < N
    · refine ⟨n, by simpa using hn, ?_⟩
      funext u
      cases u
      rw [h]
      rfl
    · rw [h] at hν
      exact (hν (pair_theta_eq_zero N n (not_lt.1 hn))).elim
  · rw [h] at hν
    exact (hν (map_zero _)).elim

end Theta

section Gauss

variable {K : Type*} [Field K]

/-- `x^{a+b} - x^{-(a+b)} = x^{-b} (x^a - x^{-a}) + x^a (x^b - x^{-b})`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem qsplit (x : K) (hx : x ≠ 0) (a b : ℕ) :
    x ^ (a + b) - (x ^ (a + b))⁻¹ =
      (x⁻¹) ^ b * (x ^ a - (x ^ a)⁻¹) + x ^ a * (x ^ b - (x ^ b)⁻¹) := by
  have h1 : x ^ a ≠ 0 := pow_ne_zero _ hx
  have h2 : x ^ b ≠ 0 := pow_ne_zero _ hx
  rw [pow_add, inv_pow, mul_inv]
  field_simp
  ring

/-- The recursion of `c_n(x)` multiplied out.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaCoeff_succ_mul (x : K) (hgen : ∀ n : ℕ, x ^ (n + 1) - (x ^ (n + 1))⁻¹ ≠ 0)
    (n : ℕ) :
    SlTwoRMatrix.thetaCoeff x (n + 1) * (x ^ (n + 1) - (x ^ (n + 1))⁻¹) =
      SlTwoRMatrix.thetaCoeff x n * (x - x⁻¹) ^ 2 * x ^ n := by
  rw [SlTwoRMatrix.thetaCoeff]
  exact div_mul_cancel₀ _ (hgen n)

/-- The recursion of `c_n(x⁻¹)` multiplied out.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaCoeff_inv_succ_mul (x : K) (hgen : ∀ n : ℕ, x ^ (n + 1) - (x ^ (n + 1))⁻¹ ≠ 0)
    (n : ℕ) :
    SlTwoRMatrix.thetaCoeff x⁻¹ (n + 1) * (x ^ (n + 1) - (x ^ (n + 1))⁻¹) =
      -(SlTwoRMatrix.thetaCoeff x⁻¹ n * (x - x⁻¹) ^ 2 * x⁻¹ ^ n) := by
  have := thetaCoeff_succ_mul x⁻¹ (fun m => by
    rw [inv_pow, inv_inv]
    intro h
    exact hgen m (by rw [← neg_eq_zero, neg_sub]; exact h)) n
  have hq : x ^ (n + 1) - (x ^ (n + 1))⁻¹ = -(x⁻¹ ^ (n + 1) - (x⁻¹ ^ (n + 1))⁻¹) := by
    rw [inv_pow, inv_inv]; ring
  rw [hq, mul_neg, this, inv_inv]
  ring

/-- The convolution `S_m = Σ_{a+b=m} c_a(x⁻¹) c_b(x)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def convo (x : K) (m : ℕ) : K :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
    SlTwoRMatrix.thetaCoeff x⁻¹ p.1 * SlTwoRMatrix.thetaCoeff x p.2

/-- `q_{m+1} S_{m+1} = (x - x⁻¹)² q_m S_m`, where `q_n = x^n - x^{-n}`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem convo_succ (x : K) (hx : x ≠ 0) (hgen : ∀ n : ℕ, x ^ (n + 1) - (x ^ (n + 1))⁻¹ ≠ 0)
    (m : ℕ) :
    (x ^ (m + 1) - (x ^ (m + 1))⁻¹) * convo x (m + 1) =
      (x - x⁻¹) ^ 2 * (x ^ m - (x ^ m)⁻¹) * convo x m := by
  set u := SlTwoRMatrix.thetaCoeff x⁻¹
  set t := SlTwoRMatrix.thetaCoeff x
  have hL : (x ^ (m + 1) - (x ^ (m + 1))⁻¹) * convo x (m + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
        ((x⁻¹) ^ p.2 * (u p.1 * (x ^ p.1 - (x ^ p.1)⁻¹)) * t p.2 +
          x ^ p.1 * u p.1 * (t p.2 * (x ^ p.2 - (x ^ p.2)⁻¹))) := by
    rw [convo, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, qsplit x hx]
    ring
  rw [hL, Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ']
  simp only [pow_zero, inv_one, sub_self, mul_zero, zero_mul, zero_add]
  have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (x⁻¹) ^ p.2 * (u (p.1 + 1) * (x ^ (p.1 + 1) - (x ^ (p.1 + 1))⁻¹)) * t p.2 =
        -((x - x⁻¹) ^ 2 * (x⁻¹) ^ m * (u p.1 * t p.2)) := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [thetaCoeff_inv_succ_mul x hgen, ← hp, pow_add]
    ring
  have h2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      x ^ p.1 * u p.1 * (t (p.2 + 1) * (x ^ (p.2 + 1) - (x ^ (p.2 + 1))⁻¹)) =
        (x - x⁻¹) ^ 2 * x ^ m * (u p.1 * t p.2) := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [thetaCoeff_succ_mul x hgen, ← hp, pow_add]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, convo, inv_pow]
  ring

/-- `S_{m+1} = 0` (Gauss's identity): `Θ Θ̄ = 1` in coefficients, the second factor being the
fourth leaf's `Θ̄` and the first Lusztig's `Θ`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem convo_succ_eq_zero (x : K) (hx : x ≠ 0)
    (hgen : ∀ n : ℕ, x ^ (n + 1) - (x ^ (n + 1))⁻¹ ≠ 0) (m : ℕ) : convo x (m + 1) = 0 := by
  induction m with
  | zero =>
    have h := convo_succ x hx hgen 0
    simp only [pow_zero, inv_one, sub_self, mul_zero, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (by simpa using hgen 0)
  | succ m ih =>
    have h := convo_succ x hx hgen (m + 1)
    rw [ih, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (hgen (m + 1))

/-- `S_0 = 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem convo_zero (x : K) : convo x 0 = 1 := by
  simp [convo, SlTwoRMatrix.thetaCoeff]

end Gauss

section Closure

variable {k : Type*} [Field k]

open SlTwoModule SlTwoRMatrix

/-- `w = v_i = v` for `sl₂`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2_val : ((param sl2 : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X := by
  rw [param, Matrix.of_apply, gram_sl2]
  simp [ratParam]

/-- `v^{n+1} - v^{-(n+1)} ≠ 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem X_gen (n : ℕ) :
    (RatFunc.X : RatFunc k) ^ (n + 1) - ((RatFunc.X : RatFunc k) ^ (n + 1))⁻¹ ≠ 0 := by
  have h := param_pow_sub_inv_ne_zero (k := k) sl2 n
  rwa [param_sl2_val] at h

/-- `q_{n+1} = (v - v⁻¹)² v^{-n} (v - v⁻¹)⁻¹ gs (n+1)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem q_eq (n : ℕ) :
    (RatFunc.X : RatFunc k) ^ (n + 1) - ((RatFunc.X : RatFunc k) ^ (n + 1))⁻¹ =
      ((RatFunc.X : RatFunc k) - (RatFunc.X)⁻¹) ^ 2 * (RatFunc.X : RatFunc k)⁻¹ ^ n *
        (((RatFunc.X : RatFunc k) - (RatFunc.X)⁻¹)⁻¹ * gs (n + 1)) := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hs : (RatFunc.X : RatFunc k) - (RatFunc.X)⁻¹ ≠ 0 := fun h => xx_ne_zero (k := k) (by
    rw [h, inv_zero])
  have hgs : gs (k := k) (n + 1) * ((RatFunc.X : RatFunc k) ^ 2 - 1) =
      ((RatFunc.X : RatFunc k) ^ 2) ^ (n + 1) - 1 := geom_sum_mul _ _
  set X := (RatFunc.X : RatFunc k) with hXdef
  set y := X⁻¹ with hy
  set g := gs (k := k) (n + 1) with hg
  have hyx : y * X = 1 := inv_mul_cancel₀ hX
  have hs2 : (X - y) ^ 2 * (X - y)⁻¹ = X - y := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hs, mul_one]
  have h1 : (X - y) ^ 2 * y ^ n * ((X - y)⁻¹ * g) = y ^ (n + 1) * (g * (X ^ 2 - 1)) := by
    calc (X - y) ^ 2 * y ^ n * ((X - y)⁻¹ * g) = ((X - y) ^ 2 * (X - y)⁻¹) * y ^ n * g := by
          ring
      _ = (X - y) * y ^ n * g := by rw [hs2]
      _ = y ^ (n + 1) * (g * (X ^ 2 - 1)) := by
          linear_combination (-(y ^ n * g * X)) * hyx
  have hpow : (y * X) ^ (n + 1) = 1 := by rw [hyx, one_pow]
  rw [h1, hgs, ← inv_pow, ← hy]
  linear_combination (-(X ^ (n + 1))) * hpow

/-- Lusztig's coefficients are the fourth leaf's at `v⁻¹`: `c_n = c_n(v⁻¹)` (the bar
involution).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cc_eq (n : ℕ) : cc (k := k) n = thetaCoeff (RatFunc.X : RatFunc k)⁻¹ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := thetaCoeff_inv_succ_mul (RatFunc.X : RatFunc k) X_gen n
    have h2 : cc (k := k) (n + 1) *
        ((RatFunc.X : RatFunc k) ^ (n + 1) - ((RatFunc.X : RatFunc k) ^ (n + 1))⁻¹) =
        -(cc (k := k) n * ((RatFunc.X : RatFunc k) - (RatFunc.X)⁻¹) ^ 2 *
          (RatFunc.X : RatFunc k)⁻¹ ^ n) := by
      rw [q_eq, show ∀ a b c d : RatFunc k, a * (b * c * d) = b * c * (a * d) by
        intros; ring, cc_succ_mul]
      ring
    rw [← ih] at h1
    exact mul_right_cancel₀ (X_gen n) (h2.trans h1.symm)

/-- On `V_N`, `Θ_V = Σ_{n<N} c_n ρ(F)^n ⊗ ρ(E)^n`: `thetaAction` computed at Lusztig's `Θ`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaAction_sl2QuasiR (N : ℕ) :
    thetaAction (rep k sl2 N) sl2QuasiR = ∑ n ∈ Finset.range N,
      cc (k := k) n • TensorProduct.map (rep k sl2 N (F ()) ^ n) (rep k sl2 N (E ()) ^ n) := by
  have hsub : (Function.support fun ν => (Module.endTensorEndAlgHom.comp
      (Algebra.TensorProduct.map (rep k sl2 N) (rep k sl2 N)) :
        UqRoot k (Matrix.of sl2.pairing) ⊗[RatFunc k] UqRoot k (Matrix.of sl2.pairing)
            →ₐ[RatFunc k] Module.End (RatFunc k)
          ((Fin N → RatFunc k) ⊗[RatFunc k] (Fin N → RatFunc k))) (sl2QuasiR ν)) ⊆
      ↑((Finset.range N).image fun n : ℕ => fun _ : Unit => (n : ℤ)) := by
    rw [Finset.coe_image]
    intro ν hν
    simp only [Function.mem_support, sl2QuasiR] at hν
    rcases h : ν () with n | n
    · by_cases hn : n < N
      · refine ⟨n, by simpa using hn, ?_⟩
        funext u
        cases u
        rw [h]
        rfl
      · rw [h] at hν
        exact (hν (pair_theta_eq_zero N n (not_lt.1 hn))).elim
    · rw [h] at hν
      exact (hν (map_zero _)).elim
  rw [thetaAction, finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun n _ => ?_
    simp only [sl2QuasiR]
    rw [theta_ofNat, map_smul, pair_tmul, map_pow, map_pow]
  · intro a _ b _ hab
    have h : (a : ℤ) = b := congrFun hab ()
    exact_mod_cast h

/-- `Θ_V Θ̄_N = 1` on `V_N ⊗ V_N`: Lusztig's `Θ`, acting by `thetaAction`, and `Θ̄_N` are inverse (a value of `thetaAction` computed: the reading `Θ_V = Θ̄_N` fails, since
`Θ̄_N² ≠ 1` for `N ≥ 2`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem thetaAction_mul_theta {N : ℕ} (hN : 0 < N) :
    thetaAction (rep k sl2 N) sl2QuasiR *
      SlTwoRMatrix.theta ((param sl2 : (RatFunc k)ˣ) : RatFunc k) N (rep k sl2 N (E ()))
        (rep k sl2 N (F ())) = 1 := by
  set Y := TensorProduct.map (rep k sl2 N (F ())) (rep k sl2 N (E ())) with hY
  have hpow : ∀ n, TensorProduct.map (rep k sl2 N (F ()) ^ n) (rep k sl2 N (E ()) ^ n) = Y ^ n :=
    fun n => (TensorProduct.map_pow _ _ n).symm
  have hYN : ∀ m, N ≤ m → Y ^ m = 0 := by
    intro m hm
    rw [← hpow, pow_eq_zero_of_le hm (rep_F_pow sl2 N), TensorProduct.map_zero_left]
  rw [thetaAction_sl2QuasiR, SlTwoRMatrix.theta, param_sl2_val, Finset.sum_mul_sum]
  simp only [hpow, cc_eq]
  have hg : ∀ a b, N ≤ a + b →
      (thetaCoeff (RatFunc.X : RatFunc k)⁻¹ a • Y ^ a) *
        (thetaCoeff (RatFunc.X : RatFunc k) b • Y ^ b) = 0 := by
    intro a b hab
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hYN _ hab, smul_zero]
  rw [SlTwoYangBaxter.sum_range_sum_range_eq_sum_antidiagonal N _ hg]
  have hm : ∀ m ∈ Finset.range N, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (thetaCoeff (RatFunc.X : RatFunc k)⁻¹ p.1 • Y ^ p.1) *
        (thetaCoeff (RatFunc.X : RatFunc k) p.2 • Y ^ p.2) =
        convo (RatFunc.X : RatFunc k) m • Y ^ m := by
    intro m _
    rw [convo, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hp]
  rw [Finset.sum_congr rfl hm]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', convo_zero, pow_zero, one_smul]
  simp only [convo_succ_eq_zero (RatFunc.X : RatFunc k) RatFunc.X_ne_zero X_gen, zero_smul,
    Finset.sum_const_zero, zero_add]

/-- The Cartan part is symmetric under the flip: `P D P = D`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem flip_cartanPart (u : (RatFunc k)ˣ) (N : ℕ) :
    (TensorProduct.comm (RatFunc k) (Fin N → RatFunc k) (Fin N → RatFunc k)).toLinearMap *
        cartanPart u N *
        (TensorProduct.comm (RatFunc k) (Fin N → RatFunc k) (Fin N → RatFunc k)).toLinearMap =
      cartanPart u N := by
  refine ((Pi.basisFun (RatFunc k) (Fin N)).tensorProduct
    (Pi.basisFun (RatFunc k) (Fin N))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [basisFun_tensor_apply]
  simp only [Module.End.mul_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  rw [cartanPart_single, cartanPart_single, map_smul, TensorProduct.comm_tmul]
  congr 3
  simp only [cartanExp]
  ring

/-- `Ř Ř_N = 1`: the braiding that the module builds from Lusztig's `Θ` (with `Dm = D_N⁻¹`) is the
inverse of `Ř_N = P D_N Θ̄_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braiding_mul_braiding {N : ℕ} (hN : 0 < N) :
    braiding (rep k sl2 N) sl2QuasiR (cartanPart (param sl2)⁻¹ N) *
      SlTwoRMatrix.braiding k sl2 N = 1 := by
  have hDD := (cartanPart_mul_cartanPart_inv (k := k) (param sl2) N).2
  unfold QuasiRAction.braiding SlTwoRMatrix.braiding
  calc thetaAction (rep k sl2 N) sl2QuasiR *
          (TensorProduct.comm (RatFunc k) (Fin N → RatFunc k) (Fin N → RatFunc k)).toLinearMap *
          cartanPart (param sl2)⁻¹ N *
        ((TensorProduct.comm (RatFunc k) (Fin N → RatFunc k) (Fin N → RatFunc k)).toLinearMap *
          cartanPart (param sl2) N *
          SlTwoRMatrix.theta ((param sl2 : (RatFunc k)ˣ) : RatFunc k) N (rep k sl2 N (E ()))
            (rep k sl2 N (F ())))
      = thetaAction (rep k sl2 N) sl2QuasiR *
          ((TensorProduct.comm (RatFunc k) (Fin N → RatFunc k) (Fin N → RatFunc k)).toLinearMap *
            cartanPart (param sl2)⁻¹ N *
            (TensorProduct.comm (RatFunc k) (Fin N → RatFunc k) (Fin N → RatFunc k)).toLinearMap) *
          (cartanPart (param sl2) N *
          SlTwoRMatrix.theta ((param sl2 : (RatFunc k)ˣ) : RatFunc k) N (rep k sl2 N (E ()))
            (rep k sl2 N (F ()))) := by simp only [mul_assoc]
    _ = thetaAction (rep k sl2 N) sl2QuasiR * (cartanPart (param sl2)⁻¹ N *
          cartanPart (param sl2) N) *
          SlTwoRMatrix.theta ((param sl2 : (RatFunc k)ˣ) : RatFunc k) N (rep k sl2 N (E ()))
            (rep k sl2 N (F ())) := by rw [flip_cartanPart]; simp only [mul_assoc]
    _ = 1 := by rw [hDD, mul_one, thetaAction_mul_theta hN]

/-- `Ř_N Ř = 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braiding_mul_braiding' {N : ℕ} (hN : 0 < N) :
    SlTwoRMatrix.braiding k sl2 N *
      braiding (rep k sl2 N) sl2QuasiR (cartanPart (param sl2)⁻¹ N) = 1 :=
  mul_eq_one_comm.1 (braiding_mul_braiding hN)

/-- In a monoid, the braid relation passes to two-sided inverses.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braid_inv {M : Type*} [Monoid M] {a b a' b' : M} (ha : a * a' = 1) (ha' : a' * a = 1)
    (hb : b * b' = 1) (hb' : b' * b = 1) (h : a * b * a = b * a * b) :
    a' * b' * a' = b' * a' * b' := by
  have hu : (⟨a, a', ha, ha'⟩ : Mˣ) * ⟨b, b', hb, hb'⟩ * ⟨a, a', ha, ha'⟩ =
      ⟨b, b', hb, hb'⟩ * ⟨a, a', ha, ha'⟩ * ⟨b, b', hb, hb'⟩ := Units.ext h
  have h2 := congrArg (fun u : Mˣ => ((u⁻¹ : Mˣ) : M)) hu
  simp only [mul_inv_rev, Units.val_mul, Units.inv_mk] at h2
  simpa only [mul_assoc] using h2

/-- `e.conj` is multiplicative.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem conj_mul' {V W : Type*} [AddCommMonoid V] [Module (RatFunc k) V] [AddCommMonoid W]
    [Module (RatFunc k) W] (e : V ≃ₗ[RatFunc k] W) (f g : Module.End (RatFunc k) V) :
    e.conj (f * g) = e.conj f * e.conj g :=
  LinearMap.ext fun x => by simp [LinearEquiv.conj_apply]

/-- `Ř = Θ_V P D_N⁻¹` is invertible on `V_N ⊗ V_N` (its inverse is `Ř_N`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isUnit_braiding_sl2 {N : ℕ} (hN : 0 < N) :
    IsUnit (braiding (rep k sl2 N) sl2QuasiR (cartanPart (param sl2)⁻¹ N)) :=
  ⟨⟨_, _, braiding_mul_braiding hN, braiding_mul_braiding' hN⟩, rfl⟩

end Closure

end QuasiRActionSanity

end
