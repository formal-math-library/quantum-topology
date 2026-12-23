/-
Simple modules of semisimple Hopf algebras of odd dimension.
-/
import Canon.Lemmas.Hopf.DoubleIntegral
import Canon.Lemmas.Hopf.DoubleSweedlerPower
import Canon.Lemmas.Hopf.ExponentPrimes
import Canon.Lemmas.Hopf.FactorizableDivisibility
import Canon.Lemmas.Hopf.FrobeniusSchurTwo
import Canon.Lemmas.Hopf.InvolutorySemisimple
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.Hopf.SweedlerPeriod
import Canon.RingTheory.HopfAlgebra.Kaplansky
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Simple modules in odd dimension

The theorem of Kashina, Sommerhäuser and Zhu: in a semisimple Hopf algebra of odd dimension over
an algebraically closed field of characteristic zero only the trivial simple module is self-dual,
so all simple modules have odd dimension. It is a partial result towards Kaplansky's sixth
conjecture, and it is not that conjecture.

The value of the character of a block at the `m`-th Sweedler power of the integral is, up to a
factor, the trace of `u ^ m` on a piece of the regular module of the double, `u` the Drinfeld
element. As `u` has finite order with primes in the dimension, these values vanish for `m`
prime to the dimension once the first one does.

* `Kaplansky.blockTrace_convPow_eq_zero`: the vanishing.
* `Kaplansky.blockTrace_comp_antipode_ne`: no nontrivial block is self-dual.
* `Kaplansky.odd_finrank_of_odd_finrank`: the dimensions of simple modules are odd.
-/

open Coalgebra HopfAlgebra SplitAlgebra WithConv
open scoped TensorProduct

namespace ConjectureProofs.Kaplansky

-- the freeness instance found where the lemmas on the double are stated
attribute [local instance high] Module.Free.of_divisionRing

section Galois

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- If `g ^ e = 1` and `P` is an idempotent commuting with `g` with `tr (g P) = 0`, then
`tr (g ^ m P) = 0` for every `m` prime to `e`. -/
theorem trace_pow_mul_eq_zero [IsAlgClosed k] {g P : Module.End k V} {e m : ℕ} (he : 0 < e)
    (hg : g ^ e = 1) (hP : IsIdempotentElem P) (hgP : Commute g P) (hm : m.Coprime e)
    (h : LinearMap.trace k V (g * P) = 0) : LinearMap.trace k V (g ^ m * P) = 0 := by
  classical
  have hne : NeZero (e : k) := ⟨Nat.cast_ne_zero.2 he.ne'⟩
  obtain ⟨ζ, hζroot⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic e k)
    (Polynomial.degree_cyclotomic_pos e k he).ne'
  have hζ : IsPrimitiveRoot ζ e := Polynomial.isRoot_cyclotomic_iff.1 hζroot
  have hζ0 : ζ ≠ 0 := hζ.ne_zero he.ne'
  let π : ℕ → Module.End k V := fun j =>
    (e : k)⁻¹ • ∑ l ∈ Finset.range e, (ζ ^ j)⁻¹ ^ l • g ^ l
  -- `π j` is fixed by `ζ ^ (-j) g`
  have hfix : ∀ j, g * π j = ζ ^ j • π j := by
    intro j
    have hj : ζ ^ j ≠ 0 := pow_ne_zero _ hζ0
    let F : ℕ → Module.End k V := fun l => (ζ ^ j)⁻¹ ^ l • g ^ l
    have hje : (ζ ^ j) ^ e = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hFe : F e = F 0 := by simp [F, hg, inv_pow, hje]
    have hshift : ∑ l ∈ Finset.range e, F (l + 1) = ∑ l ∈ Finset.range e, F l := by
      have h1 := Finset.sum_range_succ' F e
      have h2 := Finset.sum_range_succ F e
      rw [hFe] at h2
      exact add_right_cancel (h1.symm.trans h2)
    simp only [π, mul_smul_comm, Finset.mul_sum, smul_comm (ζ ^ j) (e : k)⁻¹]
    congr 1
    have hstep : ∀ l, g * ((ζ ^ j)⁻¹ ^ l • g ^ l) = ζ ^ j • F (l + 1) := by
      intro l
      simp only [F, mul_smul_comm, ← pow_succ', smul_smul]
      congr 1
      rw [pow_succ']
      field_simp
    rw [Finset.sum_congr rfl fun l _ => (mul_smul_comm _ g (g ^ l)).symm.trans (hstep l),
      ← Finset.smul_sum, hshift]
  have hfixpow : ∀ j a, g ^ a * π j = (ζ ^ j) ^ a • π j := by
    intro j a
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, mul_assoc, hfix, mul_smul_comm, ih, smul_smul, pow_succ']
  have hidem : ∀ j, IsIdempotentElem (π j) := by
    intro j
    have hj : ζ ^ j ≠ 0 := pow_ne_zero _ hζ0
    change π j * π j = π j
    have hterm : ∀ l, ((ζ ^ j)⁻¹ ^ l • g ^ l) * π j = π j := fun l => by
      rw [smul_mul_assoc, hfixpow, smul_smul, ← mul_pow, inv_mul_cancel₀ hj, one_pow, one_smul]
    conv_lhs => arg 1; simp only [π]
    rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_const,
      Finset.card_range, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hne.out, one_smul]
  have hsum : ∑ j ∈ Finset.range e, π j = 1 := by
    simp only [π, ← Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single 0]
    · simp [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hne.out]
    · intro l hl hl0
      have hle : l < e := Finset.mem_range.1 hl
      have hne1 : (ζ ^ l)⁻¹ ≠ 1 := by
        rw [ne_eq, inv_eq_one]
        exact hζ.pow_ne_one_of_pos_of_lt hl0 hle
      have hgeom : ∑ j ∈ Finset.range e, (ζ ^ j)⁻¹ ^ l = 0 := by
        have : ∀ j, (ζ ^ j)⁻¹ ^ l = (ζ ^ l)⁻¹ ^ j := fun j => by
          simp only [inv_pow, ← pow_mul, mul_comm]
        simp only [this, geom_sum_eq hne1]
        rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one]
        simp
      rw [← Finset.sum_smul, hgeom, zero_smul]
    · simp [he.ne']
  have hcomm : ∀ j, Commute (π j) P := fun j =>
    (Commute.sum_left _ _ _ fun l _ => ((hgP.pow_left l).smul_left _)).smul_left _
  choose N hN using fun j =>
    exists_intCast_trace ((hidem j).mul_of_commute (hcomm j) hP)
  have htr : ∀ a, LinearMap.trace k V (g ^ a * P) =
      Polynomial.aeval (ζ ^ a)
        (∑ j ∈ Finset.range e, Polynomial.C (N j : ℚ) * Polynomial.X ^ j) := by
    intro a
    conv_lhs => rw [← mul_one (g ^ a), ← hsum, Finset.mul_sum, Finset.sum_mul, map_sum]
    simp only [hfixpow, smul_mul_assoc, map_smul, hN, map_sum, map_mul, 
      map_pow, Polynomial.aeval_X, map_intCast, smul_eq_mul, ← pow_mul, mul_comm]
  rw [htr]
  obtain ⟨q, hq⟩ := minpoly.dvd ℚ ζ
    (show Polynomial.aeval ζ _ = 0 by rw [← pow_one ζ, ← htr 1, pow_one, h])
  rw [hq, map_mul, ← Polynomial.cyclotomic_eq_minpoly_rat hζ he]
  have hroot : Polynomial.aeval (ζ ^ m) (Polynomial.cyclotomic e ℚ) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact Polynomial.isRoot_cyclotomic_iff.2 (hζ.pow_of_coprime m hm)
  rw [hroot, zero_mul]

/-- An involution commuting with a rank-one projection has non-zero trace on its image. -/
theorem trace_involution_comp_ne_zero {τ P : Module.End k V}
    (hτ : ∀ x, τ (τ x) = x) (hP : IsIdempotentElem P) (hcomm : ∀ x, τ (P x) = P (τ x))
    (h1 : LinearMap.trace k V P = 1) : LinearMap.trace k V (τ ∘ₗ P) ≠ 0 := by
  have hproj := (LinearMap.isProj_range_iff_isIdempotentElem P).2 hP
  have hrank : Module.finrank k (LinearMap.range P) = 1 := by
    have h := hproj.trace
    rw [h1] at h
    exact_mod_cast h.symm
  obtain ⟨⟨x, hx⟩, hx0, hspan⟩ := finrank_eq_one_iff'.1 hrank
  have hx0 : x ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hPx : P x = x := hproj.map_id x hx
  obtain ⟨c, hc⟩ := hspan ⟨τ x, τ x, by rw [← hcomm, hPx]⟩
  have hcx : c • x = τ x := congrArg Subtype.val hc
  have hscal : τ ∘ₗ P = c • P := by
    ext y
    obtain ⟨a, ha⟩ := hspan ⟨P y, LinearMap.mem_range_self P y⟩
    have ha : a • x = P y := congrArg Subtype.val ha
    rw [LinearMap.comp_apply, LinearMap.smul_apply, ← ha, map_smul, ← hcx, smul_comm]
  rw [hscal, map_smul, h1, smul_eq_mul, mul_one]
  intro hc0
  refine hx0 ((hτ x).symm.trans ?_)
  rw [← hcx, hc0, zero_smul, map_zero]

end Galois

section Double

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The map of the double into the endomorphisms of `H` is injective. -/
theorem toEndAntipode_injective :
    Function.Injective (Hopf.DrinfeldDouble.toEndAntipode k H) := by
  let S : H ≃ₗ[k] H := LinearEquiv.ofBijective _ (Hopf.antipode_bijective k H)
  let E : Hopf.Dual k H ⊗[k] H →ₗ[k] H →ₗ[k] H :=
    LinearMap.lcomp k H S.toLinearMap ∘ₗ dualTensorHom k H H ∘ₗ
      (TensorProduct.congr (Hopf.Dual.linearEquiv k H) (LinearEquiv.refl k H)).toLinearMap
  have hE : Function.Injective E := by
    intro a b hab
    refine (TensorProduct.congr (Hopf.Dual.linearEquiv k H) (LinearEquiv.refl k H)).injective ?_
    refine (dualTensorHomEquiv k H H).injective (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := S.surjective x
    exact LinearMap.congr_fun hab y
  have hEq : ∀ z : Hopf.Dual k H ⊗[k] H, Hopf.DrinfeldDouble.toEndAntipode k H z = E z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero E).symm
    | add a b ha hb => exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans
        (map_add E a b).symm)
    | tmul f h => rfl
  intro a b hab
  exact hE ((hEq a).symm.trans (hab.trans (hEq b)))

/-- The powers of the Drinfeld element of the double go to the Sweedler powers. -/
theorem toEndAntipode_pow (hS : Hopf.IsInvolutory k H) (j : ℕ) :
    Hopf.DrinfeldDouble.toEndAntipode k H
        (Hopf.drinfeldElement k (Hopf.DrinfeldDouble.rMatrix k H) ^ j) =
      (toConv (LinearMap.id : H →ₗ[k] H) ^ j).ofConv := by
  induction j with
  | zero => rw [pow_zero, pow_zero, Hopf.DrinfeldDouble.toEndAntipode_one]
  | succ j ih =>
    rw [pow_succ', pow_succ', Hopf.DrinfeldDouble.toEndAntipode_drinfeldElement_mul hS, ih,
      toConv_ofConv]

variable [CharZero k]

/-- The trace of a left multiplication of the double of an involutory Hopf algebra is `n` times
the pairing of the normalised integral with the regular trace. -/
theorem trace_mulLeft_double (hS : Hopf.IsInvolutory k H) {Λ : H}
    (hΛ : Hopf.IsLeftIntegral k Λ) (h1 : counit (R := k) Λ = 1) (z : Hopf.DrinfeldDouble k H) :
    LinearMap.trace k _ (LinearMap.mulLeft k z) = (Module.finrank k H : k) *
      Hopf.DrinfeldDouble.pairingForm k H (Hopf.traceFunctional k H) Λ z := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
  have hn : (Module.finrank k H : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hSD := Hopf.DrinfeldDouble.isInvolutory k H hS
  have hnD : (Module.finrank k (Hopf.DrinfeldDouble k H) : k) ≠ 0 := by
    rw [Hopf.DrinfeldDouble.finrank_eq_sq, Nat.cast_pow]
    exact pow_ne_zero 2 hn
  set L := Hopf.DrinfeldDouble.pairingForm k H (Hopf.traceFunctional k H) Λ
  have hL : Hopf.IsRightIntegralOn k L :=
    Hopf.DrinfeldDouble.isRightIntegralOn_pairingForm
      (Hopf.lid_rTensor_traceFunctional_comul_of_involutive hS hn) hΛ
  have hT : Hopf.IsRightIntegralOn k (Hopf.traceFunctional k (Hopf.DrinfeldDouble k H)) :=
    Hopf.lid_rTensor_traceFunctional_comul_of_involutive hSD hnD
  have hL1 : L 1 = (Module.finrank k H : k) := by
    rw [← mul_one (1 : Hopf.DrinfeldDouble k H)]
    nth_rw 1 [← Hopf.DrinfeldDouble.inl_one k H]
    rw [← Hopf.DrinfeldDouble.inr_one k H, Hopf.DrinfeldDouble.pairingForm_inl_mul_inr,
      Hopf.Dual.one_apply, h1, one_mul, Hopf.traceFunctional_one_of_involutive hS]
  have hL0 : L ≠ 0 := fun h => hn (by rw [← hL1, h, LinearMap.zero_apply])
  obtain ⟨c, hc⟩ := hL.exists_eq_smul hL0 hT
  have hc1 := LinearMap.congr_fun hc 1
  rw [Hopf.traceFunctional_one_of_involutive hSD, LinearMap.smul_apply, hL1, smul_eq_mul,
    Hopf.DrinfeldDouble.finrank_eq_sq, Nat.cast_pow, sq] at hc1
  rw [mul_right_cancel₀ hn hc1]
  have h2 := LinearMap.congr_fun hc z
  rwa [Hopf.traceFunctional_apply, Hopf.antipode_comp_antipode_of_involutive hSD,
    LinearMap.comp_id, LinearMap.smul_apply, smul_eq_mul] at h2

variable [IsAlgClosed k]

/-- The Drinfeld element of the double has order dividing a power of the dimension. -/
theorem exists_drinfeldElement_pow_eq_one (hS : Hopf.IsInvolutory k H) :
    ∃ j, Hopf.drinfeldElement k (Hopf.DrinfeldDouble.rMatrix k H) ^
      (Module.finrank k H ^ j) = 1 := by
  obtain ⟨j, hj⟩ := Hopf.exists_pow_finrank_convPow_id_eq_one k H hS
  refine ⟨j, toEndAntipode_injective ?_⟩
  rw [toEndAntipode_pow hS, hj, Hopf.DrinfeldDouble.toEndAntipode_one]

/-- If a central idempotent `E` has `t (Λ) = 0` for the form `t h = τ (h E)`, `τ` the regular
trace, then `t (Pₘ Λ) = 0` for every `m` prime to the dimension. -/
theorem traceFunctional_convPow_mul_eq_zero (hS : Hopf.IsInvolutory k H) {Λ : H}
    (hΛ : Hopf.IsLeftIntegral k Λ) (h1 : counit (R := k) Λ = 1)
    (hSΛ : antipode k Λ = Λ) {E : H} (hE : IsIdempotentElem E)
    (h0 : Hopf.traceFunctional k H (Λ * E) = 0) {m : ℕ} (hm : m.Coprime (Module.finrank k H)) :
    Hopf.traceFunctional k H ((toConv (LinearMap.id : H →ₗ[k] H) ^ m).ofConv Λ * E) = 0 := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
  obtain ⟨j, hj⟩ := exists_drinfeldElement_pow_eq_one hS
  set u := Hopf.drinfeldElement k (Hopf.DrinfeldDouble.rMatrix k H)
  set Q := Hopf.DrinfeldDouble.inr k H E with hQ
  have hG : ∀ z, LinearMap.trace k _ (LinearMap.mulLeft k (z * Q)) =
      (Module.finrank k H : k) *
        Hopf.traceFunctional k H (Hopf.DrinfeldDouble.toEndAntipode k H z Λ * E) := by
    intro z
    rw [trace_mulLeft_double hS hΛ h1]
    congr 1
    refine Hopf.DrinfeldDouble.induction_inl_mul_inr k H (p := fun z =>
      Hopf.DrinfeldDouble.pairingForm k H (Hopf.traceFunctional k H) Λ (z * Q) =
        Hopf.traceFunctional k H (Hopf.DrinfeldDouble.toEndAntipode k H z Λ * E)) ?_ ?_ ?_ z
    · simp
    · intro s t hs ht
      simp only [add_mul, map_add, LinearMap.add_apply, hs, ht]
    · intro f h
      rw [mul_assoc, hQ, Hopf.DrinfeldDouble.inr_mul_inr,
        Hopf.DrinfeldDouble.pairingForm_inl_mul_inr,
        Hopf.DrinfeldDouble.toEndAntipode_inl_mul_inr, hSΛ, smul_mul_assoc, map_smul, smul_eq_mul]
  let M : Hopf.DrinfeldDouble k H →ₐ[k] Module.End k (Hopf.DrinfeldDouble k H) :=
    Algebra.lmul k (Hopf.DrinfeldDouble k H)
  have hpow : ∀ a, LinearMap.trace k _ (M u ^ a * M Q) = (Module.finrank k H : k) *
      Hopf.traceFunctional k H ((toConv (LinearMap.id : H →ₗ[k] H) ^ a).ofConv Λ * E) := by
    intro a
    rw [← map_pow, ← map_mul]
    exact (hG _).trans (by rw [toEndAntipode_pow hS])
  have hz := trace_pow_mul_eq_zero (g := M u) (P := M Q) (pow_pos Module.finrank_pos j)
    (by rw [← map_pow, hj, map_one])
    ((show IsIdempotentElem Q by
      change Q * Q = Q
      rw [hQ, Hopf.DrinfeldDouble.inr_mul_inr, hE.eq]).map M)
    ((show Commute u Q from (Hopf.DrinfeldDouble.drinfeldElement_rMatrix_comm hS Q).symm).map M)
    (hm.pow_right j)
    (by
      have := hpow 1
      rw [pow_one, pow_one, ofConv_toConv, LinearMap.id_apply, h0, mul_zero] at this
      exact this)
  rw [hpow] at hz
  exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

end Double

section Blocks

variable {k H ι : Type*} [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Fintype ι] [DecidableEq ι] {d : ι → ℕ} [∀ i, NeZero (d i)]
  (e : H ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)

omit [CharZero k] [FiniteDimensional k H] in
/-- The counit is the unit of the convolution product of forms. -/
theorem toConv_counit : toConv (counit : H →ₗ[k] k) = 1 := by
  rw [LinearMap.convOne_def]
  congr 1

omit [CharZero k] [FiniteDimensional k H] in
/-- The antipode reverses convolution products of forms. -/
theorem convMul_comp_antipode (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ antipode k =
      (toConv (g ∘ₗ antipode k) * toConv (f ∘ₗ antipode k)).ofConv := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.convMul_apply]
  rw [Hopf.comul_antipode_eq_sum (ℛ k x).index (ℛ k x).left (ℛ k x).right (ℛ k x).eq.symm]
  conv_rhs => rw [← (ℛ k x).eq]
  simp [mul_comm]

omit [FiniteDimensional k H] in
include e in
/-- The counit is one of the block traces, and it is the only one that does not vanish at the
normalised integral. -/
theorem exists_counit_eq_blockTrace {Λ : H} (hΛ : Hopf.IsLeftIntegral k Λ)
    (h1 : counit (R := k) Λ = 1) (hSΛ : antipode k Λ = Λ) :
    ∃ i₀, (counit : H →ₗ[k] k) = blockTrace e i₀ ∧ d i₀ = 1 ∧
      ∀ i, blockTrace e i Λ = if i = i₀ then 1 else 0 := by
  classical
  have hε : ∀ x y : H, counit (R := k) (x * y) = counit (R := k) (y * x) := fun x y => by
    simp [mul_comm]
  have hb : ∀ i, blockTrace e i Λ = counit (R := k) (blockUnit e i) := by
    intro i
    rw [← Hopf.convMul_traceForm_antipode_apply e hΛ h1 hε i, toConv_counit, one_mul]
    simp [hSΛ]
  have h01 : ∀ i, blockTrace e i Λ = 0 ∨ blockTrace e i Λ = 1 := fun i => by
    rw [hb]
    simpa using IsIdempotentElem.iff_eq_zero_or_one.1
      ((isIdempotentElem_blockUnit e i).map (Bialgebra.counitAlgHom k H))
  have hsum : ∑ i, blockTrace e i Λ = (1 : k) := by
    conv_rhs => rw [← h1, eq_sum_smul_blockTrace e hε]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ← hb]
    exact Finset.sum_congr rfl fun i _ => by rcases h01 i with h | h <;> simp [h]
  let s := Finset.univ.filter fun i => blockTrace e i Λ = 1
  have hs : s.card = 1 := by
    have : ∑ i, blockTrace e i Λ = (s.card : k) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by rcases h01 i with h | h <;> simp [h]
    exact_mod_cast this.symm.trans hsum
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hs
  have hval : ∀ i, blockTrace e i Λ = if i = i₀ then 1 else 0 := by
    intro i
    have := congrArg (i ∈ ·) hi₀
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
    split_ifs with h
    · exact this.symm ▸ h
    · exact (h01 i).resolve_right fun h' => h (this ▸ h')
  have hcounit : (counit : H →ₗ[k] k) = blockTrace e i₀ := by
    rw [eq_sum_smul_blockTrace e hε]
    simp [← hb, hval]
  refine ⟨i₀, hcounit, ?_, hval⟩
  have := LinearMap.congr_fun hcounit 1
  rw [Bialgebra.counit_one, blockTrace_one] at this
  exact_mod_cast this.symm

/-- The regular trace is `∑ d i • t i`, and on the block `i` it is `d i • t i`. -/
theorem traceFunctional_mul_centralUnit (hS : Hopf.IsInvolutory k H) {Λ : H}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hΛ' : Hopf.IsRightIntegral k Λ)
    (h1 : counit (R := k) Λ = 1) (i : ι) (h : H) :
    Hopf.traceFunctional k H (h * e.symm (Pi.single i 1)) = (d i : k) * blockTrace e i h := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
  have hn : (Module.finrank k H : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hτ : ∀ x y : H, Hopf.traceFunctional k H (x * y) = Hopf.traceFunctional k H (y * x) := by
    intro x y
    simp only [Hopf.traceFunctional_apply, Hopf.antipode_comp_antipode_of_involutive hS,
      LinearMap.comp_id, LinearMap.mulLeft_mul]
    exact LinearMap.trace_comp_comm' _ _
  have hr := Hopf.lid_rTensor_traceFunctional_comul_of_involutive hS hn
  have hunit : ∀ j, Hopf.traceFunctional k H (blockUnit e j) = (d j : k) := by
    intro j
    rw [← Hopf.convMul_traceForm_antipode_apply e hΛ h1 hτ j]
    have hconv : ∀ q : H →ₗ[k] k, (toConv (Hopf.traceFunctional k H) * toConv q).ofConv Λ =
        q (TensorProduct.lid k H ((Hopf.traceFunctional k H).rTensor H (comul Λ))) := by
      intro q
      rw [LinearMap.convMul_apply]
      generalize comul (R := k) Λ = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [hconv, hr, map_smul, Hopf.traceFunctional_apply_of_right_integral hΛ', h1]
    simp [antipode_one, blockTrace_one]
  let P := e.symm (Pi.single i 1)
  let p : Module.Dual k H := Hopf.traceFunctional k H ∘ₗ LinearMap.mulRight k P
  have hPc : ∀ x, x * P = P * x := fun x => e.injective (by
    funext j
    rw [map_mul, map_mul]
    by_cases hj : j = i
    · subst hj; simp [P]
    · simp [P, Pi.single_eq_of_ne hj])
  have hp : ∀ x y, p (x * y) = p (y * x) := fun x y => by
    simp only [p, LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [mul_assoc x y P, hτ x, mul_assoc y P x, ← hPc x, ← mul_assoc]
  have hpu : ∀ j, p (blockUnit e j) = if j = i then (d i : k) else 0 := by
    intro j
    simp only [p, LinearMap.comp_apply, LinearMap.mulRight_apply, P, blockUnit, ← map_mul]
    split_ifs with hj
    · subst hj
      rw [← Pi.single_mul, mul_one]
      exact hunit j
    · have : Pi.single (M := fun l => Matrix (Fin (d l)) (Fin (d l)) k) j
          (Matrix.single 0 0 1) * Pi.single i 1 = 0 := by
        funext l
        by_cases hl : l = i
        · subst hl; simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · simp [Pi.single_eq_of_ne hl]
      rw [this, map_zero, map_zero]
  change p h = _
  rw [eq_sum_smul_blockTrace e hp]
  simp [hpu]

/-- A block trace composed with the antipode is a block trace, of a block of the same size. -/
theorem exists_blockTrace_comp_antipode (hS : Hopf.IsInvolutory k H) {Λ : H}
    (hΛ : Hopf.IsLeftIntegral k Λ) (h1 : counit (R := k) Λ = 1) (i : ι) :
    ∃ j, blockTrace e i ∘ₗ antipode k = blockTrace e j ∧ d j = d i := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
  have hn : (Module.finrank k H : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  set q := blockTrace e i ∘ₗ antipode k with hqdef
  have hq : ∀ x y, q (x * y) = q (y * x) :=
    Hopf.traceForm_comp_antipode (blockTrace_mul_comm e i)
  choose N hN using fun l => exists_intCast_antipode e i l
  have hqN : ∀ l, q (blockUnit e l) = (N l : k) := hN
  have hqS : q ∘ₗ antipode k = blockTrace e i := by
    ext x
    simp [hqdef, hS x]
  have hsymm : (toConv q * toConv (blockTrace e i)).ofConv Λ = 1 := by
    have h := Hopf.convMul_blockTrace_antipode_apply e hΛ h1 i i
    rw [if_pos rfl, LinearMap.convMul_apply,
      ← Hopf.comm_comul_eq_of_isLeftIntegral hS hn hΛ h1] at h
    rw [LinearMap.convMul_apply, ← h, ← hqdef]
    generalize comul (R := k) Λ = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hsq : ∑ l, (N l : k) * (N l : k) = 1 := by
    rw [← hsymm]
    conv_rhs => rw [← hqS]
    have hexp : q ∘ₗ antipode k = ∑ l, (N l : k) • (blockTrace e l ∘ₗ antipode k) := by
      conv_lhs => rw [eq_sum_smul_blockTrace e hq]
      ext x
      simp [hqN]
    rw [hexp, toConv_sum, Finset.mul_sum, ofConv_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [toConv_smul, mul_smul_comm, ofConv_smul, LinearMap.smul_apply,
      Hopf.convMul_traceForm_antipode_apply e hΛ h1 hq l, hqN, smul_eq_mul]
  have hsqZ : ∑ l, N l * N l = 1 := by exact_mod_cast hsq
  obtain ⟨j, hj⟩ : ∃ j, N j ≠ 0 := by
    by_contra! h
    simp [h] at hsqZ
  have hother : ∀ l, l ≠ j → N l = 0 := by
    intro l hl
    by_contra hl0
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, l})
      (fun a _ _ => mul_self_nonneg (N a))
    rw [Finset.sum_pair (Ne.symm hl), hsqZ] at hpair
    have h2 : 0 < N j * N j := mul_self_pos.2 hj
    have h3 : 0 < N l * N l := mul_self_pos.2 hl0
    omega
  have hqj : q = (N j : k) • blockTrace e j := by
    rw [eq_sum_smul_blockTrace e hq, Finset.sum_eq_single j
      (fun l _ hl => by rw [hqN, hother l hl]; simp) (by simp), hqN]
  have hone := LinearMap.congr_fun hqj 1
  rw [hqdef, LinearMap.comp_apply, antipode_one, blockTrace_one, LinearMap.smul_apply,
    blockTrace_one, smul_eq_mul] at hone
  have honeZ : (d i : ℤ) = N j * d j := by exact_mod_cast hone
  have hj1 : N j = 1 := by
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [hother l hl]; simp) (by simp)] at hsqZ
    rcases mul_self_eq_one_iff.1 hsqZ with h | h
    · exact h
    · have := Nat.pos_of_ne_zero (NeZero.ne (d i))
      rw [h] at honeZ
      omega
  refine ⟨j, by rw [hqj, hj1, Int.cast_one, one_smul], ?_⟩
  rw [hj1, one_mul] at honeZ
  exact_mod_cast honeZ.symm

variable [IsAlgClosed k]

/-- Outside the trivial block, the character at the `m`-th Sweedler power of the integral vanishes
for `m` prime to the dimension. -/
theorem blockTrace_convPow_eq_zero (hS : Hopf.IsInvolutory k H) {Λ : H}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hΛ' : Hopf.IsRightIntegral k Λ)
    (h1 : counit (R := k) Λ = 1) (hSΛ : antipode k Λ = Λ) {i : ι}
    (h0 : blockTrace e i Λ = 0) {m : ℕ} (hm : m.Coprime (Module.finrank k H)) :
    blockTrace e i ((toConv (LinearMap.id : H →ₗ[k] H) ^ m).ofConv Λ) = 0 := by
  have h := traceFunctional_convPow_mul_eq_zero hS hΛ h1 hSΛ (E := e.symm (Pi.single i 1))
    (by
      change _ * _ = _
      rw [← map_mul, ← Pi.single_mul, mul_one])
    (by rw [traceFunctional_mul_centralUnit e hS hΛ hΛ' h1, h0, mul_zero]) hm
  rw [traceFunctional_mul_centralUnit e hS hΛ hΛ' h1] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne (d i)))

/-- In odd dimension no block outside the trivial one is self-dual. -/
theorem blockTrace_comp_antipode_ne (hS : Hopf.IsInvolutory k H) {Λ : H}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hΛ' : Hopf.IsRightIntegral k Λ)
    (h1 : counit (R := k) Λ = 1) (hSΛ : antipode k Λ = Λ) (hodd : Odd (Module.finrank k H))
    {i : ι} (h0 : blockTrace e i Λ = 0) : blockTrace e i ∘ₗ antipode k ≠ blockTrace e i := by
  intro hself
  have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
  have hn : (Module.finrank k H : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  let ρ : H →ₐ[k] Module.End k (Fin (d i) → k) :=
    Matrix.toLinAlgEquiv'.toAlgHom.comp (blockHom e i)
  have hρ : ∀ x, LinearMap.trace k _ (ρ x) = blockTrace e i x := fun x =>
    Matrix.trace_toLin'_eq (blockHom e i x)
  set P := Hopf.tensorRep ρ ρ Λ with hP
  set τ := (TensorProduct.comm k (Fin (d i) → k) (Fin (d i) → k)).toLinearMap with hτ
  have htrP : LinearMap.trace k _ P = 1 := by
    rw [← Hopf.convMul_blockTrace_antipode_apply e hΛ h1 i i |>.trans (if_pos rfl), hself, hP,
      Hopf.tensorRep_eq_sum, map_sum, (ℛ k Λ).convMul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.trace_tensorProduct', hρ, hρ]
  have hidem : IsIdempotentElem P :=
    IsIdempotentElem.map (show Λ * Λ = Λ by rw [hΛ, h1, one_smul]) _
  have hzero : LinearMap.trace k _ (τ ∘ₗ P) = 0 := by
    rw [hτ, hP, Hopf.trace_comm_comp_tensorRep, hρ, ← Hopf.convPow_id_two_apply]
    exact blockTrace_convPow_eq_zero e hS hΛ hΛ' h1 hSΛ h0
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd.not_two_dvd_nat)
  have hcomm : ∀ x, τ (P x) = P (τ x) := by
    refine LinearMap.congr_fun (show τ ∘ₗ P = P ∘ₗ τ from ?_)
    rw [hP, Hopf.tensorRep_apply]
    conv_rhs => rw [← Hopf.comm_comul_eq_of_isLeftIntegral hS hn hΛ h1]
    generalize comul (R := k) Λ = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      exact TensorProduct.ext' fun v w => (by simp [hτ, Module.endTensorEndAlgHom_apply])
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  exact trace_involution_comp_ne_zero (fun x => by simp [hτ]) hidem hcomm htrP hzero

include e in
/-- In odd dimension every block has odd size. -/
theorem odd_blockSize (hS : Hopf.IsInvolutory k H) {Λ : H}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hΛ' : Hopf.IsRightIntegral k Λ)
    (h1 : counit (R := k) Λ = 1) (hSΛ : antipode k Λ = Λ) (hodd : Odd (Module.finrank k H))
    (i : ι) : Odd (d i) := by
  obtain ⟨i₀, hε, hd₀, hval⟩ := exists_counit_eq_blockTrace e hΛ h1 hSΛ
  choose σ hσ hdσ using exists_blockTrace_comp_antipode e hS hΛ h1
  have hinj : ∀ a b, blockTrace e a = blockTrace e b → a = b := by
    intro a b h
    have := LinearMap.congr_fun h (blockUnit e a)
    rw [blockTrace_blockUnit, blockTrace_blockUnit, if_pos rfl] at this
    by_contra hab
    rw [if_neg (Ne.symm hab)] at this
    exact one_ne_zero this
  have hinv : ∀ a, σ (σ a) = a := fun a => hinj _ _ (by
    rw [← hσ, ← hσ, LinearMap.comp_assoc, Hopf.antipode_comp_antipode_of_involutive hS,
      LinearMap.comp_id])
  have hnofix : ∀ a, a ≠ i₀ → σ a ≠ a := fun a ha h =>
    blockTrace_comp_antipode_ne e hS hΛ hΛ' h1 hSΛ hodd
      (by rw [hval, if_neg ha]) ((hσ a).trans (by rw [h]))
  have hσ₀ : σ i₀ = i₀ := hinj _ _ (by rw [← hσ, ← hε]; ext x; simp)
  set p := (toConv (blockTrace e i) * toConv (blockTrace e (σ i))).ofConv with hpdef
  have hp : ∀ x y, p (x * y) = p (y * x) :=
    Hopf.traceForm_convMul (blockTrace_mul_comm e _) (blockTrace_mul_comm e _)
  choose N hN using fun l => exists_intCast_convMul e i (σ i) l
  have hpS : p ∘ₗ antipode k = p := by
    rw [hpdef, convMul_comp_antipode, hσ, hσ, hinv]
  have hNσ : ∀ a, N (σ a) = N a := by
    intro a
    refine Int.cast_injective (α := k) ?_
    rw [← hN, ← hN, ← hpdef]
    have hsum := LinearMap.congr_fun (eq_sum_smul_blockTrace e hp) (antipode k (blockUnit e (σ a)))
    rw [LinearMap.sum_apply] at hsum
    have hterm : ∀ b, (p (blockUnit e b) • blockTrace e b) (antipode k (blockUnit e (σ a))) =
        if b = a then p (blockUnit e b) else 0 := fun b => by
      have h := LinearMap.congr_fun (hσ b) (blockUnit e (σ a))
      rw [LinearMap.comp_apply, blockTrace_blockUnit] at h
      rw [LinearMap.smul_apply, smul_eq_mul, h]
      by_cases hb : b = a
      · simp [hb]
      · rw [if_neg fun h => hb (hinv b ▸ hinv a ▸ congrArg σ h), mul_zero, if_neg hb]
    have hS' := LinearMap.congr_fun hpS (blockUnit e (σ a))
    rw [LinearMap.comp_apply] at hS'
    rw [← hS', hsum, Finset.sum_congr rfl fun b _ => hterm b]
    simp
  have hN₀ : N i₀ = 1 := by
    refine Int.cast_injective (α := k) ?_
    rw [← hN, ← Hopf.convMul_traceForm_antipode_apply e hΛ h1 hp, ← hε]
    have hεS : (counit : H →ₗ[k] k) ∘ₗ antipode k = counit := by ext x; simp
    rw [hεS, toConv_counit, mul_one, ofConv_toConv, hpdef, ← hσ i]
    simpa using Hopf.convMul_blockTrace_antipode_apply e hΛ h1 i i
  have hdeg : ((d i : ℤ) * d i : ℤ) = ∑ l, N l * (d l : ℤ) := by
    refine Int.cast_injective (α := k) ?_
    have h := LinearMap.congr_fun (eq_sum_smul_blockTrace e hp) 1
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, blockTrace_one] at h
    simp only [hpdef, hN] at h
    push_cast
    rw [← h]
    simp [LinearMap.convMul_apply, Algebra.TensorProduct.one_def, blockTrace_one, hdσ]
  have hzero : ∑ l ∈ Finset.univ.erase i₀, ((N l * (d l : ℤ) : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun a _ => σ a) ?_ ?_ ?_ ?_
    · intro a _
      rw [hNσ, hdσ, CharTwo.add_self_eq_zero]
    · intro a ha _
      exact hnofix a (Finset.ne_of_mem_erase ha)
    · intro a ha
      refine Finset.mem_erase.2 ⟨fun h => Finset.ne_of_mem_erase ha ?_, Finset.mem_univ _⟩
      rw [← hinv a, h, hσ₀]
    · intro a _
      exact hinv a
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) hdeg
  rw [Int.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hzero, hN₀, hd₀] at h2
  by_contra hcon
  obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.1 hcon
  simp [hr, CharTwo.add_self_eq_zero] at h2

end Blocks

/-- **Kashina, Sommerhäuser and Zhu**: in a semisimple Hopf algebra of odd dimension over an
algebraically closed field of characteristic zero every simple module has odd dimension. -/
theorem odd_finrank_of_odd_finrank (k H : Type*) [Field k] [IsAlgClosed k] [CharZero k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hodd : Odd (Module.finrank k H)) (V : Type*) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] [IsSimpleModule H V] : Odd (Module.finrank k V) := by
  classical
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k H
  obtain ⟨m, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k H
  obtain ⟨Λ, hΛ, hΛ', h1⟩ := Hopf.exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  have h1 : counit (R := k) Λ = 1 := h1
  have hΛ : Hopf.IsLeftIntegral k Λ := hΛ
  have hΛ' : Hopf.IsRightIntegral k Λ := hΛ'
  have hSl : ∀ x : H, x * antipode k Λ = counit (R := k) x • antipode k Λ := by
    intro x
    rw [← hS x, ← antipode_mul_antidistrib, hΛ', map_smul, hS x]
    simp
  have hSΛ : antipode k Λ = Λ := by
    have h3 := hΛ' (antipode k Λ)
    rw [hSl Λ, h1, one_smul] at h3
    simpa [h1] using h3
  obtain ⟨i, hi⟩ := exists_finrank_eq e V
  rw [hi]
  exact odd_blockSize e hS hΛ hΛ' h1 hSΛ hodd i

/-- The sixth conjecture in small odd dimension: a semisimple Hopf algebra of odd dimension below
`25` that is below `9` or a multiple of `3` is of Frobenius type. -/
theorem isOfFrobeniusType_of_odd_finrank_lt (k H : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hodd : Odd (Module.finrank k H)) (hlt : Module.finrank k H < 25)
    (h3 : Module.finrank k H < 9 ∨ 3 ∣ Module.finrank k H) : Algebra.IsOfFrobeniusType k H := by
  classical
  intro V _ _ _ _ hV
  obtain ⟨r, hr⟩ := odd_finrank_of_odd_finrank k H hodd V
  obtain ⟨m, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k H
  obtain ⟨i, hi⟩ := exists_finrank_eq e V
  have hn : Module.finrank k H = ∑ j, d j * d j := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_matrix]
  have hle : d i * d i ≤ Module.finrank k H :=
    hn ▸ Finset.single_le_sum (f := fun j => d j * d j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
  rw [← hi, hr] at hle
  have hr1 : r ≤ 1 := by nlinarith
  rw [hr]
  interval_cases r
  · exact one_dvd _
  · exact h3.resolve_left (by omega)

end ConjectureProofs.Kaplansky
