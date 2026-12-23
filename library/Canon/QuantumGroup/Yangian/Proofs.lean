/-
Proof of Drinfeld's classification for the Yangian.
-/
import Canon.Lemmas.YangianWord.ColourBound
import Canon.Lemmas.YangianWord.ShiftRatio
import Canon.Lemmas.YangianWord.SimpleModule
import Canon.Lemmas.YangianWord.Transpose
import Canon.QuantumGroup.Yangian.Statements
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Drinfeld's classification for the Yangian

A finite-dimensional simple module of the Yangian has a vector killed by the raising currents that
is an eigenvector of the Cartan currents, and is then the quotient of the free module on lowering
words by its radical.  That quotient carries all the relations for every highest weight once it is
finite dimensional, and it is finite dimensional exactly when the weight comes from polynomials.

## Main declarations

* `QuantumGroup.Yangian.irreducible_classification_proved`: the classification.
-/

noncomputable section

universe u

namespace QuantumGroup.Yangian

open YangianWord (IsTriangular Irreducible qraise qlower qcartan highest series serreSum cartanTerm)

variable {I : Type} (C : CartanDatum I)

/-- Half the pairing of two nodes, as a complex number. -/
def halfPairing (i j : I) : ℂ :=
  (C.pairing i j : ℂ) / 2

theorem halfPairing_comm (i j : I) : halfPairing C i j = halfPairing C j i := by
  rw [halfPairing, halfPairing, CartanDatum.pairing, CartanDatum.pairing, C.symm]

theorem two_mul_halfPairing (i j : I) : 2 * halfPairing C i j = C.pairing i j := by
  rw [halfPairing, mul_div_cancel₀ _ two_ne_zero]

theorem halfPairing_self (i : I) : halfPairing C i i = C.d i := by
  rw [halfPairing, CartanDatum.pairing, C.cartan_diag]; push_cast; ring

theorem halfPairing_self_ne_zero (i : I) : halfPairing C i i ≠ 0 := by
  rw [halfPairing_self]; exact_mod_cast (C.d_pos i).ne'

/-- In finite type some combination of the `ξ_{i,0}` has eigenvalue one on every simple root. -/
theorem exists_sum_mul_pairing_eq_one [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) :
    ∃ z : I → ℂ, ∀ j, ∑ i, z i * (2 * halfPairing C i j) = 1 := by
  set M : Matrix I I ℂ := (Matrix.of C.pairing).map (Int.cast : ℤ → ℂ)
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast hC.det_pairing_ne_zero
  refine ⟨Matrix.vecMul (fun _ => 1) M⁻¹, fun j => ?_⟩
  have h := congrFun (Matrix.vecMul_vecMul (fun _ => (1 : ℂ)) M⁻¹ M) j
  rw [Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one] at h
  simp only [two_mul_halfPairing]
  exact h

/-- The equation of a Drinfeld polynomial at `ħ = 1` in terms of the series of the eigenvalues. -/
theorem isDrinfeldPolynomial_one_iff (d : ℂ) (δ : I → ℕ → ℂ) (i : I) (P : Polynomial ℂ) :
    IsDrinfeldPolynomial 1 d (δ i) P ↔ P.Monic ∧ series δ i * (P.reverse : PowerSeries ℂ)
      = ((P.comp (Polynomial.X + Polynomial.C d)).reverse : PowerSeries ℂ) := by
  have h : PowerSeries.mk (fun n => if n = 0 then 1 else (1 : ℂ) * δ i (n - 1)) = series δ i := by
    ext (_ | n) <;> simp
  rw [IsDrinfeldPolynomial, h, mul_one]

/-- An element of the Yangian is built from the generators. -/
theorem induction_gen {motive : Yangian C 1 → Prop} (a : Yangian C 1)
    (algebraMap : ∀ c : ℂ, motive (algebraMap ℂ _ c))
    (hx : ∀ s i r, motive (x C 1 s i r)) (hxi : ∀ i r, motive (xi C 1 i r))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) : motive a := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel C 1) a
  induction b using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact algebraMap c
  | grade1 g =>
    rcases g with ⟨s, i, r⟩ | ⟨i, r⟩
    · exact hx s i r
    · exact hxi i r
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

section Module

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (Yangian C 1) V]
  [IsScalarTower ℂ (Yangian C 1) V]

/-- The operator of `x^±_{i,r}` on a module. -/
def current (s : Bool) (i : I) (r : ℕ) : Module.End ℂ V :=
  Algebra.lsmul ℂ ℂ V (x C 1 s i r)

/-- The operator of `ξ_{i,r}` on a module. -/
def cartanCurrent (i : I) (r : ℕ) : Module.End ℂ V :=
  Algebra.lsmul ℂ ℂ V (xi C 1 i r)

variable {V}

@[simp] theorem current_apply (s : Bool) (i : I) (r : ℕ) (v : V) :
    current C V s i r v = x C 1 s i r • v := rfl

@[simp] theorem cartanCurrent_apply (i : I) (r : ℕ) (v : V) :
    cartanCurrent C V i r v = xi C 1 i r • v := rfl

/-- The relations hold for the operators on a module. -/
theorem map_rel {a b : FreeAlgebra ℂ (Gen I)} (h : Rel C 1 a b) :
    ((Algebra.lsmul ℂ ℂ V).comp (RingQuot.mkAlgHom ℂ (Rel C 1))) a
      = ((Algebra.lsmul ℂ ℂ V).comp (RingQuot.mkAlgHom ℂ (Rel C 1))) b := by
  rw [AlgHom.comp_apply, AlgHom.comp_apply, RingQuot.mkAlgHom_rel ℂ h]

variable (V) in
/-- The operators on a module satisfy the triangular relations. -/
theorem isTriangular_currents [DecidableEq I] :
    IsTriangular (halfPairing C) (current C V true) (current C V false) (cartanCurrent C V) := by
  have hx : ∀ s i r, ((Algebra.lsmul ℂ ℂ V).comp (RingQuot.mkAlgHom ℂ (Rel C 1)))
      (free (.x s i r)) = current C V s i r := fun _ _ _ => rfl
  have hxi : ∀ i r, ((Algebra.lsmul ℂ ℂ V).comp (RingQuot.mkAlgHom ℂ (Rel C 1)))
      (free (.xi i r)) = cartanCurrent C V i r := fun _ _ => rfl
  have hshift : ∀ (s : Bool) i j n r,
      cartanTerm (cartanCurrent C V) i (n + 1) * current C V s j r
          - cartanTerm (cartanCurrent C V) i n * current C V s j (r + 1)
          - (sgn s * halfPairing C i j) • (cartanTerm (cartanCurrent C V) i n * current C V s j r)
        = current C V s j r * cartanTerm (cartanCurrent C V) i (n + 1)
          - current C V s j (r + 1) * cartanTerm (cartanCurrent C V) i n
          + (sgn s * halfPairing C i j)
              • (current C V s j r * cartanTerm (cartanCurrent C V) i n) := by
    intro s i j n r
    rcases n with _ | n
    · have h := map_rel C (V := V) (Rel.xi_zero_x s i j r)
      simp only [Ring.lie_def, map_sub, map_mul, map_smul, hx, hxi] at h
      simp only [YangianWord.cartanTerm_succ, YangianWord.cartanTerm_zero, one_mul, mul_one,
        halfPairing]
      linear_combination (norm := module) h
    · have h := map_rel C (V := V) (Rel.xi_x s i j n r)
      simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_add, hx, hxi] at h
      simp only [YangianWord.cartanTerm_succ, halfPairing]
      linear_combination (norm := module) h
  refine ⟨fun i r j s => ?_, fun i j n s => ?_, fun i j n s => ?_, fun i j r s => ?_⟩
  · have h := map_rel C (V := V) (Rel.xi_xi i j r s)
    simp only [Ring.lie_def, map_sub, map_mul, hxi, map_zero, sub_eq_zero] at h
    exact h
  · have h := hshift true i j n s
    rwa [show sgn true = 1 from rfl, one_mul] at h
  · have h := hshift false i j n s
    rw [show sgn false = -1 from rfl, neg_one_mul] at h
    linear_combination (norm := module) h
  · by_cases hij : i = j
    · subst hij
      have h := map_rel C (V := V) (Rel.xPlus_xMinus i r s)
      simp only [Ring.lie_def, map_sub, map_mul, hx, hxi] at h
      rw [if_pos rfl, ← h]; abel
    · have h := map_rel C (V := V) (Rel.xPlus_xMinus_of_ne i j hij r s)
      simp only [Ring.lie_def, map_sub, map_mul, hx, map_zero, sub_eq_zero] at h
      rw [if_neg hij, add_zero, h]

/-- A complex subspace preserved by the generators of the Yangian is a submodule. -/
theorem smul_mem_of_currents (P : Submodule ℂ V) (hx : ∀ s i r, ∀ v ∈ P, x C 1 s i r • v ∈ P)
    (hxi : ∀ i r, ∀ v ∈ P, xi C 1 i r • v ∈ P) (a : Yangian C 1) {v : V} (hv : v ∈ P) :
    a • v ∈ P := by
  induction a using induction_gen C generalizing v with
  | algebraMap c => rw [algebraMap_smul]; exact P.smul_mem c hv
  | hx s i r => exact hx s i r v hv
  | hxi i r => exact hxi i r v hv
  | add a b ha hb => rw [add_smul]; exact add_mem (ha hv) (hb hv)
  | mul a b ha hb => rw [mul_smul]; exact ha (hb hv)

/-- A linear map commuting with the generators commutes with the Yangian. -/
theorem map_smul_of_currents {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (Yangian C 1) W]
    [IsScalarTower ℂ (Yangian C 1) W] (f : V →ₗ[ℂ] W)
    (hx : ∀ s i r v, f (x C 1 s i r • v) = x C 1 s i r • f v)
    (hxi : ∀ i r v, f (xi C 1 i r • v) = xi C 1 i r • f v) (a : Yangian C 1) (v : V) :
    f (a • v) = a • f v := by
  induction a using induction_gen C generalizing v with
  | algebraMap c => rw [algebraMap_smul, algebraMap_smul, map_smul]
  | hx s i r => exact hx s i r v
  | hxi i r => exact hxi i r v
  | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]
  | mul a b ha hb => rw [mul_smul, mul_smul, ha, hb]

variable [Fintype I] [DecidableEq I] [IsSimpleModule (Yangian C 1) V]

/-- A simple module with a highest vector is the simple quotient of the free lowering module. -/
theorem exists_equiv (hC : C.IsFiniteType) {c : I → ℕ → ℂ} {v : V}
    (hv : IsHighestWeightVector C 1 c v) :
    ∃ Φ : Irreducible (halfPairing C) c ≃ₗ[ℂ] V, Φ (highest (halfPairing C) c) = v ∧
      (∀ i r y, Φ (qraise (halfPairing C) c i r y) = x C 1 true i r • Φ y) ∧
      (∀ i r y, Φ (qlower (halfPairing C) c i r y) = x C 1 false i r • Φ y) ∧
      ∀ i r y, Φ (qcartan (halfPairing C) c i r y) = xi C 1 i r • Φ y := by
  obtain ⟨z, hz⟩ := exists_sum_mul_pairing_eq_one C hC
  obtain ⟨hv0, he, hh, -⟩ := hv
  refine YangianWord.exists_equiv_irreducible (isTriangular_currents C V) hz hv0 he hh
    fun P hP h1 h2 h3 => ?_
  let P' : Submodule (Yangian C 1) V :=
    { P.toAddSubmonoid with
      smul_mem' := fun a w hw => smul_mem_of_currents C P
        (fun s i r u hu => by cases s <;> [exact h2 i r u hu; exact h1 i r u hu]) h3 a hw }
  rcases IsSimpleOrder.eq_bot_or_eq_top P' with h | h
  · refine absurd ((Submodule.eq_bot_iff _).2 fun w hw => ?_) hP
    exact (Submodule.eq_bot_iff _).1 h w hw
  · exact Submodule.eq_top_iff'.2 fun w => (h ▸ Submodule.mem_top : w ∈ P')

/-- Simple modules with the same eigenvalues are isomorphic. -/
theorem nonempty_equiv_of_eq (hC : C.IsFiniteType) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (Yangian C 1) W] [IsScalarTower ℂ (Yangian C 1) W] [IsSimpleModule (Yangian C 1) W]
    {c : I → ℕ → ℂ} {v : V} {w : W} (hv : IsHighestWeightVector C 1 c v)
    (hw : IsHighestWeightVector C 1 c w) : Nonempty (V ≃ₗ[Yangian C 1] W) := by
  obtain ⟨Φ, -, hΦe, hΦf, hΦh⟩ := exists_equiv C hC hv
  obtain ⟨Ψ, -, hΨe, hΨf, hΨh⟩ := exists_equiv C hC hw
  set T := Φ.symm.trans Ψ
  have hT : ∀ a u, T (a • u) = a • T u := map_smul_of_currents C T.toLinearMap
    (fun s i r u => by
      obtain ⟨y, rfl⟩ := Φ.surjective u
      cases s
      · simp [T, ← hΦf, hΨf]
      · simp [T, ← hΦe, hΨe])
    fun i r u => by
      obtain ⟨y, rfl⟩ := Φ.surjective u
      simp [T, ← hΦh, hΨh]
  exact ⟨{ T.toAddEquiv with map_smul' := hT }⟩

/-- Highest vectors of a simple module are proportional, and their eigenvalues agree. -/
theorem eq_smul_of_isHighestWeightVector (hC : C.IsFiniteType) {c c' : I → ℕ → ℂ} {v v' : V}
    (hv : IsHighestWeightVector C 1 c v) (hv' : IsHighestWeightVector C 1 c' v') :
    (∃ a : ℂ, a ≠ 0 ∧ v' = a • v) ∧ c' = c := by
  obtain ⟨Φ, hΦ, hΦe, -, -⟩ := exists_equiv C hC hv
  obtain ⟨y, rfl⟩ := Φ.surjective v'
  obtain ⟨a, rfl⟩ := YangianWord.eq_smul_highest_of_qraise_eq_zero y fun i r =>
    Φ.injective (by rw [hΦe, map_zero]; exact hv'.2.1 i r)
  rw [map_smul, hΦ] at hv' ⊢
  have ha : a ≠ 0 := fun h => hv'.1 (by rw [h, zero_smul])
  refine ⟨⟨a, ha, rfl⟩, funext fun i => funext fun r => ?_⟩
  have h := hv'.2.2.1 i r
  rw [smul_comm, hv.2.2.1, smul_smul, smul_smul, mul_comm] at h
  exact mul_right_cancel₀ ha (smul_left_injective ℂ hv.1 h).symm

end Module

section Classification

variable [Fintype I] [DecidableEq I]

/-- A finite-dimensional simple module has a highest vector, with one monic polynomial at each
node. -/
theorem exists_highest_weight_vector (hC : C.IsFiniteType) (V : Type*) [AddCommGroup V]
    [Module ℂ V] [Module (Yangian C 1) V] [IsScalarTower ℂ (Yangian C 1) V]
    [FiniteDimensional ℂ V] [IsSimpleModule (Yangian C 1) V] :
    ∃ (c : I → ℕ → ℂ) (v : V), IsHighestWeightVector C 1 c v ∧
      ∀ i, ∃! P : Polynomial ℂ, IsDrinfeldPolynomial 1 (C.d i : ℂ) (c i) P := by
  obtain ⟨z, hz⟩ := exists_sum_mul_pairing_eq_one C hC
  have : Nontrivial V := IsSimpleModule.nontrivial (Yangian C 1) V
  obtain ⟨c, v, hv0, he, hh⟩ :=
    YangianWord.exists_highest_vector (isTriangular_currents C V) hz
  have hv : IsHighestWeightVector C 1 c v :=
    ⟨hv0, he, hh, IsSimpleModule.span_singleton_eq_top (Yangian C 1) hv0⟩
  obtain ⟨Φ, -⟩ := exists_equiv C hC hv
  have : FiniteDimensional ℂ (Irreducible (halfPairing C) c) := Φ.symm.finiteDimensional
  refine ⟨c, v, hv, fun i => ?_⟩
  obtain ⟨P, hP, hPc⟩ := YangianWord.exists_monic_ratio (halfPairing C) c (halfPairing_comm C) i
    (halfPairing_self_ne_zero C i)
  rw [halfPairing_self] at hPc
  refine ⟨P, (isDrinfeldPolynomial_one_iff _ c i P).2 ⟨hP, hPc⟩, fun Q hQ => ?_⟩
  obtain ⟨hQ, hQc⟩ := (isDrinfeldPolynomial_one_iff _ c i Q).1 hQ
  exact YangianWord.monic_eq_of_series (by exact_mod_cast (C.d_pos i).ne') hQ hP hQc hPc

omit [Fintype I] [DecidableEq I] in
/-- The eigenvalues of a tuple of monic polynomials. -/
theorem exists_weight (P : I → Polynomial ℂ) (hP : ∀ i, (P i).Monic) :
    ∃ c : I → ℕ → ℂ, ∀ i, IsDrinfeldPolynomial 1 (C.d i : ℂ) (c i) (P i) := by
  set S : I → PowerSeries ℂ := fun i =>
    (((P i).comp (Polynomial.X + Polynomial.C (C.d i : ℂ))).reverse : PowerSeries ℂ)
      * ((P i).reverse : PowerSeries ℂ)⁻¹
  refine ⟨fun i r => PowerSeries.coeff (r + 1) (S i),
    fun i => (isDrinfeldPolynomial_one_iff (C.d i : ℂ)
      (fun i r => PowerSeries.coeff (r + 1) (S i)) i (P i)).2 ⟨hP i, ?_⟩⟩
  have h0 : PowerSeries.constantCoeff ((P i).reverse : PowerSeries ℂ) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_reverse, (hP i).leadingCoeff]
    exact one_ne_zero
  have hS : series (fun i r => PowerSeries.coeff (r + 1) (S i)) i = S i := by
    ext (_ | n)
    · rw [YangianWord.coeff_zero_series, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_coe,
        Polynomial.coeff_zero_reverse, Polynomial.coeff_zero_reverse, (hP i).leadingCoeff,
        ((hP i).comp_X_add_C _).leadingCoeff]
      norm_num
    · simp
  rw [hS, mul_assoc, PowerSeries.inv_mul_cancel _ h0, mul_one]

/-- The operators of the generators on a simple quotient of the free lowering module. -/
def genAction (c : I → ℕ → ℂ) : Gen I → Module.End ℂ (Irreducible (halfPairing C) c)
  | .x true i r => qraise (halfPairing C) c i r
  | .x false i r => qlower (halfPairing C) c i r
  | .xi i r => qcartan (halfPairing C) c i r

/-- The Serre relation in the form of `Rel`, from its form with sums over orders. -/
theorem sum_perm_foldr_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (g : ℕ → Module.End ℂ V) (h : Module.End ℂ V) (h0 : serreSum g h n (Finset.range n) = 0) :
    ∑ π : Equiv.Perm (Fin n), (List.ofFn fun k => g (π k)).foldr (fun a b => ⁅a, b⁆) h = 0 := by
  rw [YangianWord.sum_perm_foldr_lie (fun a _ s f => by
    simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]) h n
      fun k => g k, ← h0, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    YangianWord.serreSum_map]
  rfl

/-- A finite-dimensional simple quotient of the free lowering module is a module of the
Yangian. -/
theorem exists_algHom (hC : C.IsFiniteType) (c : I → ℕ → ℂ)
    [FiniteDimensional ℂ (Irreducible (halfPairing C) c)] :
    ∃ ρ : Yangian C 1 →ₐ[ℂ] Module.End ℂ (Irreducible (halfPairing C) c),
      (∀ i r, ρ (x C 1 true i r) = qraise (halfPairing C) c i r) ∧
      (∀ i r, ρ (x C 1 false i r) = qlower (halfPairing C) c i r) ∧
      ∀ i r, ρ (xi C 1 i r) = qcartan (halfPairing C) c i r := by
  set B := halfPairing C
  set L := Irreducible B c
  set ρ₀ := FreeAlgebra.lift ℂ (genAction C c)
  have hT := YangianWord.isTriangular_irreducible B c
  obtain ⟨z, hz⟩ := exists_sum_mul_pairing_eq_one C hC
  have hρ : ∀ g, ρ₀ (free g) = genAction C c g := fun g => FreeAlgebra.lift_ι_apply _ g
  have hfold : ∀ (l : List (FreeAlgebra ℂ (Gen I))) (a : FreeAlgebra ℂ (Gen I)),
      ρ₀ (l.foldr (fun p q => ⁅p, q⁆) a) = (l.map ρ₀).foldr (fun p q => ⁅p, q⁆) (ρ₀ a) := by
    intro l a
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.foldr_cons, List.map_cons, Ring.lie_def, map_sub, map_mul] at ih ⊢
      rw [ih]
  have hrel : ∀ ⦃a b⦄, Rel C 1 a b → ρ₀ a = ρ₀ b := by
    intro a b hab
    induction hab with
    | xi_xi i j r s =>
      simp only [Ring.lie_def, map_sub, map_mul, map_zero, hρ, genAction, sub_eq_zero]
      exact hT.cartan_comm i r j s
    | xi_zero_x ε i j s =>
      cases ε <;> simp only [Ring.lie_def, map_sub, map_mul, map_smul, hρ, genAction, sgn,
        ↓reduceIte, Bool.false_eq_true]
      · rw [hT.cartan_zero_mul_lower, two_mul_halfPairing]; module
      · rw [hT.cartan_zero_mul_raise, two_mul_halfPairing]; module
    | xi_x ε i j r s =>
      cases ε <;> simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_add, hρ, genAction, sgn,
        ↓reduceIte, Bool.false_eq_true]
      · have h := hT.lower_shift i j (r + 1) s
        simp only [YangianWord.cartanTerm_succ, B, halfPairing] at h
        linear_combination (norm := module) h
      · have h := hT.raise_shift i j (r + 1) s
        simp only [YangianWord.cartanTerm_succ, B, halfPairing] at h
        linear_combination (norm := module) h
    | x_x ε i j r s =>
      cases ε <;> simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_add, hρ, genAction, sgn,
        ↓reduceIte, Bool.false_eq_true]
      · rw [YangianWord.qlower_quadratic B c (halfPairing_comm C) i j r s]
        simp only [B, halfPairing]; module
      · rw [YangianWord.qraise_quadratic B c (halfPairing_comm C) hz i j r s]
        simp only [B, halfPairing]; module
    | xPlus_xMinus i r s =>
      simp only [Ring.lie_def, map_sub, map_mul, hρ, genAction]
      rw [hT.raise_lower i i r s, if_pos rfl]; abel
    | xPlus_xMinus_of_ne i j h r s =>
      simp only [Ring.lie_def, map_sub, map_mul, hρ, genAction, map_zero]
      rw [hT.raise_lower i j r s, if_neg h]; abel
    | serre ε i j h rs s =>
      have hm : 0 < C.serreExp i j ∧ ((C.serreExp i j : ℂ) - 1) * B i i + 2 * B i j = 0 := by
        have h0 := C.cartan_nonpos i j h
        refine ⟨by rw [CartanDatum.serreExp]; omega, ?_⟩
        have h1 : (C.serreExp i j : ℂ) = 1 - (C.cartan i j : ℂ) := by
          rw [CartanDatum.serreExp, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
          push_cast; rfl
        simp only [B]
        rw [h1, two_mul_halfPairing, halfPairing_self, CartanDatum.pairing]
        push_cast; ring
      set r' : ℕ → ℕ := fun a => if ha : a < C.serreExp i j then rs ⟨a, ha⟩ else 0
      have hr : ∀ k : Fin (C.serreExp i j), r' k = rs k := fun k => by simp [r', k.isLt]
      simp only [map_sum, hfold, map_zero, List.map_ofFn, hρ, Function.comp_def, ← hr]
      cases ε <;> simp only [genAction]
      · exact sum_perm_foldr_eq_zero (fun a => qlower B c i (r' a)) _
          (YangianWord.qlower_serre B c (halfPairing_comm C) i j (halfPairing_self_ne_zero C i)
            hm.1 hm.2 r' s)
      · exact sum_perm_foldr_eq_zero (fun a => qraise B c i (r' a)) _
          (YangianWord.qraise_serre B c (halfPairing_comm C) hz i j (halfPairing_self_ne_zero C i)
            hm.1 hm.2 r' s)
  refine ⟨RingQuot.liftAlgHom ℂ ⟨ρ₀, hrel⟩, ?_, ?_, ?_⟩ <;> intro i r <;>
    exact (RingQuot.liftAlgHom_mkAlgHom_apply ℂ ρ₀ hrel _).trans (hρ _)

/-- Every tuple of monic polynomials occurs. -/
theorem exists_module (hC : C.IsFiniteType) (P : I → Polynomial ℂ) (hP : ∀ i, (P i).Monic) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module (Yangian C 1) V)
      (_ : IsScalarTower ℂ (Yangian C 1) V),
      FiniteDimensional ℂ V ∧ IsSimpleModule (Yangian C 1) V ∧
        HasDrinfeldPolynomials C 1 V P := by
  obtain ⟨c, hc⟩ := exists_weight C P hP
  set L := Irreducible (halfPairing C) c
  have hfin : FiniteDimensional ℂ L :=
    YangianWord.finiteDimensional_irreducible (a := C.cartan) (dn := C.d) C.cartan_diag
      C.cartan_nonpos C.d_pos C.symm
      (fun i j => by rw [two_mul_halfPairing, CartanDatum.pairing]; push_cast; rfl) hP
      (fun i => by rw [halfPairing_self]; exact ((isDrinfeldPolynomial_one_iff _ c i _).1 (hc i)).2)
      (hC.exists_card_le _)
  obtain ⟨ρ, hρe, hρf, hρh⟩ := exists_algHom C hC c
  let : Module (Yangian C 1) L := Module.compHom L ρ.toRingHom
  have : IsScalarTower ℂ (Yangian C 1) L :=
    ⟨fun a y v => show ρ (a • y) v = a • ρ y v by rw [map_smul]; rfl⟩
  have hact : ∀ (a : Yangian C 1) (v : L), a • v = ρ a v := fun _ _ => rfl
  set h₀ := highest (halfPairing C) c
  have h0 : h₀ ≠ 0 := fun h =>
    YangianWord.single_nil_notMem_radical _ c ((YangianWord.mk_eq_zero _ c).1 h)
  have : Nontrivial L := ⟨⟨h₀, 0, h0⟩⟩
  have hsimple : IsSimpleModule (Yangian C 1) L := by
    refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun Q => ?_ }
    rw [or_iff_not_imp_left]
    intro hQ
    have h := YangianWord.eq_top_of_invariant (Q.restrictScalars ℂ) (by simpa using hQ)
      (fun i r v hv => by rw [← hρe, ← hact]; exact Q.smul_mem _ hv)
      (fun i r v hv => by rw [← hρf, ← hact]; exact Q.smul_mem _ hv)
    simpa using h
  refine ⟨ULift.{u} L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsSimpleModule.congr ULift.moduleEquiv, one_ne_zero, c, ULift.up h₀,
    ⟨?_, ?_, ?_, ?_⟩, hc⟩
  · exact fun h => h0 (congrArg ULift.down h)
  · intro i r
    refine ULift.ext _ _ ?_
    simp only [ULift.smul_down, ULift.zero_down, hact, hρe]
    exact YangianWord.qraise_highest _ c i r
  · intro i r
    refine ULift.ext _ _ ?_
    simp only [ULift.smul_down, hact, hρh]
    exact YangianWord.qcartan_highest _ c i r
  · have : IsSimpleModule (Yangian C 1) (ULift.{u} L) := IsSimpleModule.congr ULift.moduleEquiv
    exact IsSimpleModule.span_singleton_eq_top _ fun h => h0 (congrArg ULift.down h)

end Classification

open scoped Classical in
/-- Drinfeld's classification for the Yangian at `ħ = 1`.

Route: a simple finite-dimensional module is the quotient of the free module on lowering words by
the radical of its pairing with raising words, evaluated by iterated residues
(`QuantumGroup.Yangian.exists_module`, `QuantumGroup.Yangian.nonempty_equiv_of_eq`); the Serre
relations are interpolation identities, those of the raising currents follow by transposition, and
finite dimension follows from local nilpotency and reflection of weights. No coproduct, evaluation
map or Poincaré–Birkhoff–Witt basis is used. -/
theorem irreducible_classification_proved {I : Type} [Fintype I] (C : CartanDatum I)
    (hfin : C.IsFiniteType) (_hind : C.IsIndecomposable) (_hd : Finset.univ.gcd C.d = 1) :
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Module (Yangian C 1) V]
        [IsScalarTower ℂ (Yangian C 1) V] [FiniteDimensional ℂ V]
        [IsSimpleModule (Yangian C 1) V],
      ∃ (c : I → ℕ → ℂ) (v : V), IsHighestWeightVector C 1 c v ∧
        (∀ (c' : I → ℕ → ℂ) (v' : V), IsHighestWeightVector C 1 c' v' →
          ∃ a : ℂ, a ≠ 0 ∧ v' = a • v) ∧
        ∀ i, ∃! P : Polynomial ℂ, IsDrinfeldPolynomial 1 (C.d i : ℂ) (c i) P) ∧
    (∀ (V W : Type u) [AddCommGroup V] [Module ℂ V] [Module (Yangian C 1) V]
        [IsScalarTower ℂ (Yangian C 1) V] [FiniteDimensional ℂ V]
        [IsSimpleModule (Yangian C 1) V]
        [AddCommGroup W] [Module ℂ W] [Module (Yangian C 1) W]
        [IsScalarTower ℂ (Yangian C 1) W] [FiniteDimensional ℂ W]
        [IsSimpleModule (Yangian C 1) W]
        (P Q : I → Polynomial ℂ), HasDrinfeldPolynomials C 1 V P →
          HasDrinfeldPolynomials C 1 W Q →
            (P = Q ↔ Nonempty (V ≃ₗ[Yangian C 1] W))) ∧
    (∀ P : I → Polynomial ℂ, (∀ i, (P i).Monic) →
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module (Yangian C 1) V)
        (_ : IsScalarTower ℂ (Yangian C 1) V),
        FiniteDimensional ℂ V ∧ IsSimpleModule (Yangian C 1) V ∧
          HasDrinfeldPolynomials C 1 V P) := by
  refine ⟨?_, ?_, exists_module C hfin⟩
  · intro V _ _ _ _ _ _
    obtain ⟨c, v, hv, hP⟩ := exists_highest_weight_vector C hfin V
    exact ⟨c, v, hv, fun c' v' hv' => (eq_smul_of_isHighestWeightVector C hfin hv hv').1, hP⟩
  · intro V W _ _ _ _ _ _ _ _ _ _ _ _ P Q hP hQ
    obtain ⟨-, c, v, hv, hc⟩ := hP
    obtain ⟨-, c', w, hw, hc'⟩ := hQ
    simp only [isDrinfeldPolynomial_one_iff] at hc hc'
    constructor
    · rintro rfl
      suffices h : c' = c from nonempty_equiv_of_eq C hfin hv (h ▸ hw)
      funext i r
      have hu : ((P i).reverse : PowerSeries ℂ) ≠ 0 := fun h => by
        have := congrArg (PowerSeries.coeff 0) h
        simp [(hc i).1.leadingCoeff] at this
      have h := mul_right_cancel₀ hu ((hc' i).2.trans (hc i).2.symm)
      simpa using congrArg (PowerSeries.coeff (r + 1)) h
    · rintro ⟨T⟩
      have hTv : IsHighestWeightVector C 1 c (T v) := by
        refine ⟨fun h => hv.1 (T.injective (by rw [h, map_zero])), fun i r => ?_, fun i r => ?_,
          IsSimpleModule.span_singleton_eq_top _ fun h => hv.1 (T.injective (by rw [h, map_zero]))⟩
        · rw [← map_smul, hv.2.1, map_zero]
        · rw [← map_smul, hv.2.2.1]
          exact T.toLinearMap.map_smul_of_tower (c i r) v
      have hcc := (eq_smul_of_isHighestWeightVector C hfin hTv hw).2
      subst hcc
      funext i
      exact YangianWord.monic_eq_of_series (by exact_mod_cast (C.d_pos i).ne') (hc i).1 (hc' i).1
        (hc i).2 (hc' i).2

end QuantumGroup.Yangian

end
