/-
Tests for the coproduct of the h-adic quantum group in the convention with `K_i⁻¹` in the
coproduct of `E_i`.
-/
import Canon.QuantumGroup.UhComulInv
import Canon.QuantumGroup.UhCompHopf
import Canon.Lemmas.QuantumGroup.UhCoproductInv
import Canon.Lemmas.QuantumGroup.UhExp

/-!
# Tests for the coproduct `QuantumGroup.UhB.comulInv` of `U_h(𝔤)`

* Values: `Δ(E_i) = E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`, `Δ(F_i) = F_i ⊗̂ K_i + 1 ⊗̂ F_i`,
  `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`; they determine the map; the exponentials of the `H_i`, among
  them `K_i` and `K_i⁻¹`, are group-like, which the source leaves implicit.
* The source's case: at the parameter `t = 1` the unit `K_i` is the exponential `e^{h d_i H_i}`.
* The vector representation of `U_h(𝔰𝔩₂)`: on the tensor square, `Δ(E)` acts by
  `E ⊗ 1 + diag(q⁻¹, q) ⊗ E` and `Δ(F)` by `F ⊗ diag(q, q⁻¹) + 1 ⊗ F`.
* Hopf algebra: with the counit of `U_h(𝔤)` the coproduct satisfies the bialgebra axioms, and
  there is an antipode, which reverses products and has `S(E_i) = -K_i E_i`,
  `S(F_i) = -F_i K_i⁻¹`, `S(H_i) = -H_i`; coassociativity and the two counit laws written out.
* Links: the isomorphism with the algebra at the parameter `-t` that fixes the generators
  carries this coproduct to the coproduct `QuantumGroup.UhB.comul` of that algebra, which is
  also the coproduct `QuantumGroup.UhComp.ofSeries.comul` at the constant family `-t`.
* What it is not: for `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` it is not the coproduct
  `QuantumGroup.UhB.comul` of the same algebra, which has `K` where this has `K⁻¹`, and it is
  not cocommutative.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries Kronecker

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- `Δ(E_i) = E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`. -/
theorem comulInv_E_eq (i : I) : comulInv k C t (E k C t i) =
    Hadic.tmul k (E k C t i) 1 +
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t i) :=
  lift_E _ _ _ _ i

/-- `Δ(F_i) = F_i ⊗̂ K_i + 1 ⊗̂ F_i`. -/
theorem comulInv_F_eq (i : I) : comulInv k C t (F k C t i) =
    Hadic.tmul k (F k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (F k C t i) :=
  lift_F _ _ _ _ i

/-- `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`. -/
theorem comulInv_H_eq (i : I) : comulInv k C t (H k C t i) =
    Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i) :=
  lift_H _ _ _ _ i

/-- The coproduct is the only algebra map to the completed tensor square with its values on the
generators. -/
theorem algHom_eq_comulInv
    (φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (hE : ∀ i, φ (E k C t i) = Hadic.tmul k (E k C t i) 1 +
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t i))
    (hF : ∀ i, φ (F k C t i) = Hadic.tmul k (F k C t i) (K k C t i : UhB k C t) +
      Hadic.tmul k 1 (F k C t i))
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) :
    φ = comulInv k C t :=
  hom_ext (fun i => by rw [hE, comulInv_E_eq]) (fun i => by rw [hF, comulInv_F_eq])
    fun i => by rw [hH, comulInv_H_eq]

/-- The elements `K_i` are group-like, `Δ(K_i) = K_i ⊗̂ K_i`, and so are their inverses,
`Δ(K_i⁻¹) = K_i⁻¹ ⊗̂ K_i⁻¹`: the formulas that the source gives for `U_q(𝔤)` hold in `U_h(𝔤)`. -/
theorem comulInv_K_eq (i : I) :
    comulInv k C t (K k C t i : UhB k C t) =
        Hadic.tmul k (K k C t i : UhB k C t) (K k C t i : UhB k C t) ∧
      comulInv k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
        Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
          (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
  ⟨map_K_of_H _ (comulInv_H_eq k C t) i, map_K_inv_of_H _ (comulInv_H_eq k C t) i⟩

/-- Every exponential `e^{s h H_i}` is group-like: `Δ(e^{s h H_i}) = e^{s h H_i} ⊗̂ e^{s h H_i}`,
which follows from `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`. -/
theorem comulInv_exp_eq (i : I) (s : k⟦X⟧) :
    comulInv k C t (Hadic.exp k ((X * s : k⟦X⟧) • H k C t i)) =
      Hadic.tmul k (Hadic.exp k ((X * s : k⟦X⟧) • H k C t i))
        (Hadic.exp k ((X * s : k⟦X⟧) • H k C t i)) := by
  rw [← cartanEval_exp_eq_exp]
  exact map_cartanEval_exp_of_H _ (comulInv_H_eq k C t) i s

/-- The source's case.  At the parameter `t = 1` there is a unit `L`, the exponential
`e^{h d_i H_i}`, which the source calls `K_i`, with `Δ(E_i) = E_i ⊗̂ 1 + L⁻¹ ⊗̂ E_i`,
`Δ(F_i) = F_i ⊗̂ L + 1 ⊗̂ F_i` and `Δ(L) = L ⊗̂ L`. -/
theorem comulInv_one_eq (i : I) :
    ∃ L : (UhB k C 1)ˣ,
      (L : UhB k C 1) = Hadic.exp k ((X : k⟦X⟧) • (C.d i • H k C 1 i)) ∧
      comulInv k C 1 (E k C 1 i) =
        Hadic.tmul k (E k C 1 i) 1 +
          Hadic.tmul k ((L⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) (E k C 1 i) ∧
      comulInv k C 1 (F k C 1 i) =
        Hadic.tmul k (F k C 1 i) (L : UhB k C 1) + Hadic.tmul k 1 (F k C 1 i) ∧
      comulInv k C 1 (L : UhB k C 1) = Hadic.tmul k (L : UhB k C 1) (L : UhB k C 1) := by
  refine ⟨K k C 1 i, ?_, comulInv_E_eq k C 1 i, comulInv_F_eq k C 1 i, (comulInv_K_eq k C 1 i).1⟩
  rw [K_eq_exp]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul k⟦X⟧ (C.d i) (H k C _ i), smul_smul, nsmul_eq_mul, mul_one]

/-- The tensor square of a vector representation.  Let `ρ` be a representation of `U_h(𝔤)` on
`k⟦X⟧²` in which `E_i` and `H_i` act by the matrices `!![0, 1; 0, 0]` and `!![1, 0; 0, -1]`,
and let `Φ` be its tensor square, `Φ(a ⊗̂ b) = ρ(a) ⊗ ρ(b)`.  Then `Δ(E_i)` acts by
`E ⊗ 1 + K⁻¹ ⊗ E` with `K⁻¹ = diag(q_i⁻¹, q_i)`, where `q_i = e^{d_i t h}`: on `v₀ ⊗ v₁` the
second summand has the coefficient `q_i⁻¹`, not `q_i` and not `1`. -/
theorem map_comulInv_E_vector (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (comulInv k C t (E k C t i)) =
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧) +
        (!![(((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧), 0; 0, ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧)] :
            Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
  rw [comulInv_E_eq, map_add, hΦ, hΦ, hE, map_one, map_K_inv_of_map_H k C t ρ i hH]

/-- In the same tensor square, if `F_i` acts by `!![0, 0; 1, 0]`, then `Δ(F_i)` acts by
`F ⊗ K + 1 ⊗ F` with `K = diag(q_i, q_i⁻¹)`. -/
theorem map_comulInv_F_vector (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hF : ρ (F k C t i) = !![0, 0; 1, 0]) (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (comulInv k C t (F k C t i)) =
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧), 0; 0, (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] :
            Matrix (Fin 2) (Fin 2) k⟦X⟧) +
        (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) := by
  rw [comulInv_F_eq, map_add, hΦ, hΦ, hF, map_one, map_K_of_map_H k C t ρ i hH]

/-- Such a representation and its tensor square exist for `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h`, and
there the coefficient of `v₀ ⊗ v₀` in `Δ(E)(v₀ ⊗ v₁)` is `q⁻¹ = 1 - h + ⋯`. -/
theorem exists_vector_comulInv_E :
    ∃ (ρ : UhB ℚ (CartanDatum.typeA 1) 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
      (Φ : Hadic.completedTensor ℚ (UhB ℚ (CartanDatum.typeA 1) 1)
        (UhB ℚ (CartanDatum.typeA 1) 1) →ₐ[ℚ⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧),
      ρ (E ℚ (CartanDatum.typeA 1) 1 0) = !![0, 1; 0, 0] ∧
        ρ (F ℚ (CartanDatum.typeA 1) 1 0) = !![0, 0; 1, 0] ∧
        ρ (H ℚ (CartanDatum.typeA 1) 1 0) = !![1, 0; 0, -1] ∧
        (∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) ∧
        Φ (comulInv ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0)) (0, 0) (0, 1) =
          (((q ℚ 1)⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) ∧
        coeff 0 (((q ℚ 1)⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) = 1 ∧
        coeff 1 (((q ℚ 1)⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) = -1 := by
  refine ⟨rankOneRep ℚ (CartanDatum.typeA 1) 1,
    Hadic.tensorRep ℚ (rankOneRep ℚ (CartanDatum.typeA 1) 1) (rankOneRep ℚ (CartanDatum.typeA 1) 1),
    rankOneRep_E ℚ _ 1 0, rankOneRep_F ℚ _ 1 0, rankOneRep_H ℚ _ 1 0,
    Hadic.tensorRep_tmul ℚ _ _, ?_, ?_, coeff_one_q_one.2⟩
  · have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    rw [map_comulInv_E_vector ℚ (CartanDatum.typeA 1) 1 0 _ _ (rankOneRep_E ℚ _ 1 0)
      (rankOneRep_H ℚ _ 1 0) (Hadic.tensorRep_tmul ℚ _ _), hd, pow_one]
    simp
  · have h := constantCoeff_q_zpow (k := ℚ) 1 (-1)
    rwa [zpow_neg, zpow_one, ← coeff_zero_eq_constantCoeff_apply] at h

/-- **Hopf algebra.**  With the counit of `U_h(𝔤)`, the coproduct makes `U_h(𝔤)` a topological
Hopf algebra: there is an antipode `S`, a linear map for which the bialgebra axioms and the
antipode axiom `∑ S(x₁) x₂ = ε(x) 1 = ∑ x₁ S(x₂)` hold and which is bijective; it reverses
products and has `S(E_i) = -K_i E_i`, `S(F_i) = -F_i K_i⁻¹`, `S(H_i) = -H_i`. -/
theorem exists_isAntipode_comulInv :
    ∃ S : UhB k C t →ₗ[k⟦X⟧] UhB k C t,
      Hadic.IsAntipode k (comulInv k C t) (counit k C t) S ∧
        (∀ x y, S (x * y) = S y * S x) ∧
        (∀ i, S (E k C t i) = -((K k C t i : UhB k C t) * E k C t i)) ∧
        (∀ i, S (F k C t i) = -(F k C t i * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))) ∧
        ∀ i, S (H k C t i) = -H k C t i :=
  ⟨antipodeNeg k C t,
    isAntipode_antipodeNeg _ (comulInv_E_eq k C t) (comulInv_F_eq k C t) (comulInv_H_eq k C t),
    antipodeNeg_mul k C t, antipodeNeg_E k C t, antipodeNeg_F k C t, antipodeNeg_H k C t⟩

/-- The coproduct and the counit of `U_h(𝔤)` satisfy the bialgebra axioms. -/
theorem isBialgebra_comulInv : Hadic.IsBialgebra k (comulInv k C t) (counit k C t) :=
  (isAntipode_antipodeNeg _ (comulInv_E_eq k C t) (comulInv_F_eq k C t)
    (comulInv_H_eq k C t)).isBialgebra

/-- The coproduct is coassociative: the algebra map `α` from `(U ⊗̂ U) ⊗̂ U` to `U ⊗̂ (U ⊗̂ U)`
with `α((a ⊗̂ b) ⊗̂ c) = a ⊗̂ (b ⊗̂ c)` carries `(Δ ⊗̂ id)(Δ(x))` to `(id ⊗̂ Δ)(Δ(x))`. -/
theorem comulInv_coassoc_eq :
    ∃ α : Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t)) (UhB k C t)
        →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (Hadic.completedTensor k (UhB k C t) (UhB k C t)),
      (∀ a b c : UhB k C t,
        α (Hadic.tmul k (Hadic.tmul k a b) c) = Hadic.tmul k a (Hadic.tmul k b c)) ∧
      ∀ x : UhB k C t,
        α (Hadic.completedTensorMap k (comulInv k C t) (AlgHom.id k⟦X⟧ (UhB k C t))
            (comulInv k C t x)) =
          Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t)) (comulInv k C t)
            (comulInv k C t x) :=
  ⟨Hadic.completedTensorAssoc k (UhB k C t), Hadic.completedTensorAssoc_tmul k (UhB k C t),
    (isBialgebra_comulInv k C t).coassoc.apply k⟩

/-- The two counit laws: `(ε ⊗̂ id)(Δ(x)) = 1 ⊗̂ x` and `(id ⊗̂ ε)(Δ(x)) = x ⊗̂ 1`. -/
theorem counit_comulInv (x : UhB k C t) :
    Hadic.completedTensorMap k (counit k C t) (AlgHom.id k⟦X⟧ (UhB k C t)) (comulInv k C t x) =
        Hadic.tmul k 1 x ∧
      Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t)) (counit k C t) (comulInv k C t x) =
        Hadic.tmul k x 1 :=
  ⟨(isBialgebra_comulInv k C t).counit_comul x, (isBialgebra_comulInv k C t).comul_counit x⟩

/-- The link with the coproduct `UhB.comul`.  The algebras at the parameters `t` and `-t` are
isomorphic by a map `ν` that fixes the generators `E_i`, `F_i`, `H_i`, and every such map
carries the coproduct of this file to the coproduct `UhB.comul` of the algebra at `-t`:
`(ν ⊗̂ ν) ∘ Δ = Δ₋ₜ ∘ ν`. -/
theorem comulInv_eq_comul_neg :
    (∃ ν : UhB k C t →ₐ[k⟦X⟧] UhB k C (-t), Function.Bijective ν ∧
        (∀ i, ν (E k C t i) = E k C (-t) i) ∧ (∀ i, ν (F k C t i) = F k C (-t) i) ∧
        ∀ i, ν (H k C t i) = H k C (-t) i) ∧
      ∀ ν : UhB k C t →ₐ[k⟦X⟧] UhB k C (-t),
        (∀ i, ν (E k C t i) = E k C (-t) i) → (∀ i, ν (F k C t i) = F k C (-t) i) →
        (∀ i, ν (H k C t i) = H k C (-t) i) →
        ∀ x, Hadic.completedTensorMap k ν ν (comulInv k C t x) = comul k C (-t) (ν x) := by
  refine ⟨⟨negHom k C t, negHom_bijective k C t, negHom_E k C t, negHom_F k C t, negHom_H k C t⟩,
    fun ν hE hF hH x => ?_⟩
  obtain rfl : ν = negHom k C t :=
    hom_ext (fun i => by rw [hE, negHom_E]) (fun i => by rw [hF, negHom_F])
      fun i => by rw [hH, negHom_H]
  exact completedTensorMap_negHom_apply _ (comulInv_E_eq k C t) (comulInv_F_eq k C t)
    (comulInv_H_eq k C t) x

/-- The same link with the coproduct `UhComp.ofSeries.comul` of the algebra with a parameter for
each component, at the constant family `-t`, where that algebra is the algebra at `-t`. -/
theorem comulInv_eq_uhComp_comul_neg (ν : UhB k C t →ₐ[k⟦X⟧] UhB k C (-t))
    (hE : ∀ i, ν (E k C t i) = E k C (-t) i) (hF : ∀ i, ν (F k C t i) = F k C (-t) i)
    (hH : ∀ i, ν (H k C t i) = H k C (-t) i) (x : UhB k C t) :
    Hadic.completedTensorMap k ν ν (comulInv k C t x) =
      UhComp.ofSeries.comul k C (fun _ => -t) (ν x) :=
  (comulInv_eq_comul_neg k C t).2 ν hE hF hH x

/-- For `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` the coproduct is not the coproduct `UhB.comul` of the
same algebra, which has `Δ(E) = E ⊗̂ 1 + K ⊗̂ E`. -/
theorem comulInv_ne_comul :
    comulInv ℚ (CartanDatum.typeA 1) 1 ≠ comul ℚ (CartanDatum.typeA 1) 1 := by
  intro h
  have h1 := congrArg (fun φ => Hadic.tensorRep ℚ (rankOneRep ℚ (CartanDatum.typeA 1) 1)
    (rankOneRep ℚ (CartanDatum.typeA 1) 1) (φ (E ℚ (CartanDatum.typeA 1) 1 0)) (0, 0) (0, 1)) h
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  simp only [comulInv_E_eq, comul_E, map_add, Matrix.add_apply, tensorRep_rankOneRep_tmul_apply,
    rankOneRep_E, rankOneRep_K, rankOneRep_K_inv, map_one, hd, pow_one] at h1
  have h2 := congrArg (coeff 1) h1
  simp [coeff_one_q_one.1, coeff_one_q_one.2] at h2
  norm_num at h2

/-- For `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` the coproduct is not cocommutative: the flip of the
completed tensor square moves `Δ(E)`. -/
theorem comulInv_not_cocommutative :
    Hadic.completedTensorComm ℚ _ _
        (comulInv ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0)) ≠
      comulInv ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0) := by
  intro h
  have h1 := congrArg (fun z => Hadic.tensorRep ℚ (rankOneRep ℚ (CartanDatum.typeA 1) 1)
    (rankOneRep ℚ (CartanDatum.typeA 1) 1) z (0, 0) (0, 1)) h
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  simp only [comulInv_E_eq, map_add, Matrix.add_apply, Hadic.completedTensorComm_tmul,
    tensorRep_rankOneRep_tmul_apply, rankOneRep_E, rankOneRep_K_inv, map_one, hd, pow_one] at h1
  have h2 := congrArg (coeff 1) h1
  simp [coeff_one_q_one.2] at h2

end UhB

end QuantumGroup
