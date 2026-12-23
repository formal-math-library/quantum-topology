import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsukiBracket
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity
import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Canon.Topology.Knot.Braid


open TensorProduct

def IsYangBaxterOperator {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (R : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) : Prop :=
  (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) * R.toLinearMap.lTensor V *
      (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) =
    R.toLinearMap.lTensor V * (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) *
      R.toLinearMap.lTensor V

namespace TensorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The iterated partial trace `Sp_2 Sp_3 ⋯ Sp_{m+1} : End (V^{⊗(m+1)}) → End (V^{⊗1})` of a
finite-dimensional vector space `V`: the partial traces over the last tensor factor, taken one
after the other, `Sp_{m+1}` first and `Sp_2` last, so that every tensor factor but the first is
traced out. For `m = 0` it is the identity. It sends a tensor product of endomorphisms
`F_0 ⊗ F_1 ⊗ ⋯ ⊗ F_m` of `V` to `tr F_1 ⋯ tr F_m • F_0`.

See more: murakami-murakami-colored-jones-volume p.3
Convention: the `n ≥ 1` factors are `m + 1`, so `m` counts those traced out; the values are endomorphisms of `V^{⊗1}`, which `EnhancedYangBaxterOperator.alexanderTypeOperator` reads on `V`; a field `K` and a finite-dimensional `V` replace `ℂ` and `ℂ^N`. -/
noncomputable def partialTraceToOne :
    (m : ℕ) → Module.End K (⨂[K]^(m + 1) V) →ₗ[K] Module.End K (⨂[K]^1 V)
  | 0 => LinearMap.id
  | m + 1 => partialTraceToOne m ∘ₗ partialTrace (m + 1)

end TensorPower

namespace EnhancedYangBaxterOperator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

noncomputable def turaevInvariant (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) : K :=
  ((S.a ^ (-GeometricBraid.wordWrithe w) * S.b ^ (-(n : ℤ)) : Kˣ) : K) *
    LinearMap.trace K (⨂[K]^n V)
      ((QuantumGroup.braidWordHom S.R n (FreeGroup.mk w)).toLinearMap ∘ₗ
        PiTensorProduct.map fun _ => S.μ.toLinearMap)

/-- The endomorphism `T_{S,1}(ξ)` of `V` that an enhanced Yang–Baxter operator
`S = (R, μ, a, b)` on `V` attaches to a braid `ξ` on `n + 1` strings, given by a word `w` in the
generators `σ_1, …, σ_n` and their inverses:
`T_{S,1}(ξ) = a^{-w(ξ)} b^{-(n+1)} Sp_2 Sp_3 ⋯ Sp_{n+1} (b_R(ξ) ∘ (id ⊗ μ^{⊗n}))`.
Here `w(ξ)` is the sum of the exponents of the word, `b_R(ξ)` is the product, in the order of the
word, of the operators `id^{⊗(i-1)} ⊗ R^{±1} ⊗ id^{⊗(n-i)}` of its letters `σ_i^{±1}`, and the
partial traces close the strings `2, …, n + 1` through `μ`, while the first string stays open.

See more: murakami-murakami-colored-jones-volume p.3
Convention: the braid has `n + 1` strings, the source's `n ≥ 1`, and is given by a word: a list of pairs `(i, ε)`, for `σ_{i+1}` if `ε` is true and its inverse otherwise (numbering from `0`); the endomorphism of `V^{⊗1}` is read on `V`; a field `K` and a finite-dimensional `V` replace `ℂ` and `ℂ^N`. -/
noncomputable def alexanderTypeOperator (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (w : List (Fin n × Bool)) : Module.End K V :=
  ((S.a ^ (-GeometricBraid.wordWrithe w) * S.b ^ (-((n : ℤ) + 1)) : Kˣ) : K) •
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
      (TensorPower.partialTraceToOne n
        ((QuantumGroup.braidWordHom S.R (n + 1) (FreeGroup.mk w)).toLinearMap ∘ₗ
          PiTensorProduct.map fun j => if j = 0 then LinearMap.id else S.μ.toLinearMap))

/-- An enhanced Yang–Baxter operator `S = (R, μ, a, b)` on `V` is of Alexander type if, for
every braid `ξ`, given by a word on any number `n + 1` of strings,

1. the endomorphism `T_{S,1}(ξ)` is a scalar multiple `c(ξ) • id` of the identity of `V`, and
2. `Sp_1(μ) c(ξ) = T_S(ξ)`, where `Sp_1(μ)` is the trace of `μ` and `T_S(ξ)` is Turaev's invariant
   of the braid.

See more: murakami-murakami-colored-jones-volume p.3
Convention: the braids are the words of `EnhancedYangBaxterOperator.alexanderTypeOperator`, on `n + 1` strings for every `n`; a field `K` and a finite-dimensional `V` replace `ℂ` and `ℂ^N`. -/
def IsAlexanderType (S : EnhancedYangBaxterOperator K V) : Prop :=
  ∀ (n : ℕ) (w : List (Fin n × Bool)), ∃ c : K, S.alexanderTypeOperator n w = c • 1 ∧
    LinearMap.trace K V S.μ.toLinearMap * c = S.turaevInvariant (n + 1) w

open Classical in
/-- The scalar `c(ξ)` of an enhanced Yang–Baxter operator `S` of Alexander type on `V ≠ 0` and
of a braid `ξ` on `n + 1` strings, given by a word `w`: the scalar with `T_{S,1}(ξ) = c(ξ) • id`.
It is `T_{S,1}(L)` for the closure `L` of `ξ` whenever it depends on `L` alone. On the zero space
the value is `0`.

See more: murakami-murakami-colored-jones-volume p.3
Convention: the invariant is a function of braid words, and no invariance under the moves between braids with the same closure is part of the definition; for `V = 0`, which the source's `N ≥ 1` excludes and where every scalar `c` has `T_{S,1}(ξ) = c • id`, the value is `0`. -/
noncomputable def alexanderTypeInvariant (S : EnhancedYangBaxterOperator K V)
    (hS : S.IsAlexanderType) (n : ℕ) (w : List (Fin n × Bool)) : K :=
  if Nontrivial V then (hS n w).choose else 0

end EnhancedYangBaxterOperator

namespace AkutsuDeguchiOhtsuki

/-- The operator `X` of the representation `F(p)` on `ℂ^N`, with `f_i` the basis vector
`Pi.single i 1`: `X f_{i+1} = √([2p - i][i + 1]) f_i` for `i + 1 < N`, and `X f_0 = 0`. -/
noncomputable def raising (N : ℕ) (p : ℂ) : Module.End ℂ (Fin N → ℂ) :=
  LinearMap.pi fun i => if h : (i : ℕ) + 1 < N then
    (qBracket N (2 * p - i) * qBracket N (i + 1)) ^ (2⁻¹ : ℂ) • LinearMap.proj ⟨i + 1, h⟩ else 0

/-- The operator `Y` of the representation `F(p)` on `ℂ^N`, with `f_i` the basis vector
`Pi.single i 1`: `Y f_i = √([2p - i][i + 1]) f_{i+1}` for `i + 1 < N`, and `Y f_{N-1} = 0`. -/
noncomputable def lowering (N : ℕ) (p : ℂ) : Module.End ℂ (Fin N → ℂ) :=
  LinearMap.pi fun i => if h : 0 < (i : ℕ) then
    (qBracket N (2 * p - (i - 1)) * qBracket N i) ^ (2⁻¹ : ℂ) • LinearMap.proj ⟨i - 1, by omega⟩
  else 0

/-- The operator `K` of the representation `F(p)` on `ℂ^N`, as a linear equivalence, with
`f_i` the basis vector `Pi.single i 1`: `K f_i = s^{p-i} f_i`. -/
noncomputable def cartan (N : ℕ) (p : ℂ) : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) :=
  LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfUnit (Units.mk0 (sPow N (p - i)) (Complex.exp_ne_zero _))

/-- The representation `F(p)` of Akutsu, Deguchi and Ohtsuki, for an integer `N ≥ 2` and a
complex number `p`: the homomorphism of algebras from the quantum group of `sl(2, ℂ)` at
`s = exp(π√-1/N)` to the endomorphisms of `ℂ^N` under which the generators act on the basis
`f_0, …, f_{N-1}` of `ℂ^N`, with `f_i` the vector `Pi.single i 1`, by
`X f_i = √([2p - i + 1][i]) f_{i-1}`, `Y f_i = √([2p - i][i + 1]) f_{i+1}` and
`K f_i = s^{p-i} f_i`; here `f_{-1}` and `f_N` are zero.

See more: murakami-murakami-colored-jones-volume p.4
See more: murakami-murakami-colored-jones-volume p.3
Convention: the quantum group is `QuantumSl2.UqTilde` at `s`, whose generators `E`, `F`, `kHalf` are the page's `X`, `Y`, `K`, with `kHalfInv` the inverse of `K`; a square root `√z` is the principal value `z ^ (1/2)`, and any other choice of the roots gives the same operators in a basis `± f_i`. -/
noncomputable def representation (N : ℕ) (hN : 2 ≤ N) (p : ℂ) :
    QuantumSl2.UqTilde (Units.mk0 (sPow N 1) (Complex.exp_ne_zero _)) →ₐ[ℂ]
      Module.End ℂ (Fin N → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun
    | .E => raising N p
    | .F => lowering N p
    | .kHalf => (cartan N p).toLinearMap
    | .kHalfInv => (cartan N p).symm.toLinearMap, by
  have hadd (a b : ℂ) : sPow N (a + b) = sPow N a * sPow N b := by
    simp only [sPow, ← Complex.exp_add]; congr 1; ring
  have hneg (a : ℂ) : sPow N (-a) = (sPow N a)⁻¹ := by
    simp only [sPow, ← Complex.exp_neg]; congr 1; ring
  have hs0 (a : ℂ) : sPow N a ≠ 0 := Complex.exp_ne_zero _
  have hD : sPow N 1 - (sPow N 1)⁻¹ ≠ 0 := by
    intro h
    have h2 : sPow N 1 ^ 2 = 1 := by
      have := congrArg (· * sPow N 1) h
      simp only [sub_mul, inv_mul_cancel₀ (hs0 1), zero_mul, sub_eq_zero] at this
      rw [sq, this]
    rw [sPow, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h2
    obtain ⟨n, hn⟩ := h2
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have key : (1 : ℂ) = n * N := by
      have : ((2 : ℕ) : ℂ) * (1 * Real.pi * Complex.I / N) * N =
          n * (2 * Real.pi * Complex.I) * N := by rw [hn]
      field_simp at this
      linear_combination this / 2
    have key' : (1 : ℤ) = n * N := by exact_mod_cast key
    have := Int.eq_one_of_dvd_one (by positivity) (⟨n, by rw [key']; ring⟩ : (N : ℤ) ∣ 1)
    omega
  have hbr (a b : ℂ) : qBracket N a * qBracket N (b + 1) - qBracket N (a + 1) * qBracket N b =
      qBracket N (a - b) := by
    simp only [qBracket, sub_eq_add_neg a b, neg_add, hadd, hneg]
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_div_iff (mul_ne_zero hD hD) hD]
    have := hs0 a; have := hs0 b; have := hs0 1
    field_simp
    ring
  have hN' : qBracket N N = 0 := by
    have h : sPow N N = -1 := by
      rw [sPow, show (N : ℂ) * Real.pi * Complex.I / N = Real.pi * Complex.I by
        field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast (by omega : N ≠ 0)]]
      exact Complex.exp_pi_mul_I
    rw [qBracket, hneg, h]; norm_num
  have h0 : qBracket N 0 = 0 := by simp only [qBracket, neg_zero, sub_self, zero_div]
  have hsq (z : ℂ) : z ^ (2⁻¹ : ℂ) * z ^ (2⁻¹ : ℂ) = z := by
    rw [← sq]; exact_mod_cast Complex.cpow_nat_inv_pow z two_ne_zero
  have hK (v : Fin N → ℂ) (j : Fin N) : cartan N p v j = sPow N (p - (j : ℕ)) * v j := rfl
  have hKi (v : Fin N → ℂ) (j : Fin N) :
      (cartan N p).symm v j = (sPow N (p - (j : ℕ)))⁻¹ * v j := rfl
  have hX (v : Fin N → ℂ) (i : Fin N) : raising N p v i = if h : (i : ℕ) + 1 < N then
      (qBracket N (2 * p - (i : ℕ)) * qBracket N ((i : ℕ) + 1)) ^ (2⁻¹ : ℂ) * v ⟨i + 1, h⟩
      else 0 := by
    unfold raising; rw [LinearMap.pi_apply]; split_ifs <;> rfl
  have hY (v : Fin N → ℂ) (i : Fin N) : lowering N p v i = if h : 0 < (i : ℕ) then
      (qBracket N (2 * p - ((i : ℕ) - 1)) * qBracket N (i : ℕ)) ^ (2⁻¹ : ℂ) *
        v ⟨i - 1, by omega⟩ else 0 := by
    unfold lowering; rw [LinearMap.pi_apply]; split_ifs <;> rfl
  have hq : ((Units.mk0 (sPow N 1) (Complex.exp_ne_zero _) : ℂˣ) : ℂ) = sPow N 1 :=
    Units.val_mk0 _
  have hXY (v : Fin N → ℂ) (i : Fin N) : raising N p (lowering N p v) i =
      qBracket N (2 * p - (i : ℕ)) * qBracket N ((i : ℕ) + 1) * v i := by
    rw [hX]
    split_ifs with h
    · rw [hY, dif_pos (Nat.succ_pos _)]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← mul_assoc, hsq]
      rfl
    · have : (i : ℕ) + 1 = N := by omega
      rw [show ((i : ℕ) : ℂ) + 1 = N by exact_mod_cast this, hN']; ring
  have hYX (v : Fin N → ℂ) (i : Fin N) : lowering N p (raising N p v) i =
      qBracket N (2 * p - (i : ℕ) + 1) * qBracket N (i : ℕ) * v i := by
    rw [hY]
    split_ifs with h
    · rw [hX, dif_pos (show (i : ℕ) - 1 + 1 < N by omega)]
      rw [show ((((i : ℕ) - 1 : ℕ)) : ℂ) = (i : ℕ) - 1 by
          rw [Nat.cast_sub (by omega)]; simp only [Nat.cast_one],
        sub_add_cancel, ← mul_assoc, hsq, show 2 * p - (((i : ℕ) : ℂ) - 1) =
          2 * p - (i : ℕ) + 1 by ring]
      congr 2
      exact Fin.ext (by simp only; omega)
    · have : (i : ℕ) = 0 := by omega
      rw [this]; simp only [CharP.cast_eq_zero, sub_zero, h0, mul_zero, zero_mul]
  intro x y r
  cases r <;> simp only [map_mul, map_one, map_sub, map_smul, map_pow, FreeAlgebra.lift_ι_apply]
  · exact LinearMap.ext fun v => by
      simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        Module.End.one_apply]
  · exact LinearMap.ext fun v => by
      simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Module.End.one_apply]
  · refine LinearMap.ext fun v => funext fun i => ?_
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, Pi.smul_apply,
      smul_eq_mul, hX, hK, Units.val_inv_eq_inv_val, hq]
    split_ifs with h
    · rw [show p - (((i : ℕ) + 1 : ℕ) : ℂ) = p - (i : ℕ) + -1 by push_cast; ring, hadd, hneg]
      field_simp
    · simp only [mul_zero]
  · refine LinearMap.ext fun v => funext fun i => ?_
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, Pi.smul_apply,
      smul_eq_mul, hY, hK, hq]
    split_ifs with h
    · rw [show p - (((i : ℕ) - 1 : ℕ) : ℂ) = p - (i : ℕ) + 1 by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, hadd]
      ring
    · simp only [mul_zero]
  · refine LinearMap.ext fun v => funext fun i => ?_
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, sq,
      LinearEquiv.coe_coe, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hXY, hYX, hK, hKi,
      Units.val_inv_eq_inv_val, hq]
    have hb : qBracket N (2 * p - (i : ℕ) - (i : ℕ)) * (sPow N 1 - (sPow N 1)⁻¹) =
        sPow N (p - (i : ℕ)) * sPow N (p - (i : ℕ)) -
          (sPow N (p - (i : ℕ)))⁻¹ * (sPow N (p - (i : ℕ)))⁻¹ := by
      rw [qBracket, hneg 1, div_mul_cancel₀ _ hD, hneg,
        show 2 * p - (i : ℕ) - (i : ℕ) = (p - (i : ℕ)) + (p - (i : ℕ)) by ring, hadd]
      field_simp
    rw [← hbr] at hb
    linear_combination v i * hb⟩

end AkutsuDeguchiOhtsuki
