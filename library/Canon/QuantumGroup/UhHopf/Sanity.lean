/-
Tests for the coproduct, the counit and the antipode of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhCartan.Sanity
import Canon.Lemmas.QuantumGroup.UhMirror

/-!
# Tests for the Hopf structure maps of `U_h(𝔤)`

* Coproduct: it is injective; the values on `E_i`, `F_i`, `H_i`, which determine it, and their form at the
  parameter `-t` in terms of the inverse of `K_i`; the formulas with `K_i` and `K_i⁻¹` exchanged
  define the coproduct of the algebra at `-t`; the elements `K_i` are group-like;
  coassociativity; the two counit axioms; for `U_h(𝔰𝔩₂)` at `q = e^h` it is not cocommutative.
* Counit: `ε ∘ S = ε`.  Its values and its uniqueness are among the tests in
  `Canon.QuantumGroup.UhHopf.Counit.Sanity`.
* Antipode: the values on the generators and on `K_i`, which determine it among the linear maps
  that reverse products; its square on the generators is conjugation by `K_i`, and is not the
  identity for `U_h(𝔰𝔩₂)` at `q = e^h`; the two antipode axioms; it is bijective, with
  `S⁻¹(E_i) = -E_i K_i⁻¹`, `S⁻¹(F_i) = -K_i F_i`; its square is the conjugation
  `x ↦ K_{2ρ}⁻¹ x K_{2ρ}`, for `𝔰𝔩₂` with `2ρ = α` and for `B₂` with `2ρ = 4α₁ + 3α₂`.
* The homomorphism `φ` of the source, semilinear over `h ↦ -h`, with `φ(E_i) = -F_i K_i`,
  `φ(F_i) = -K_i⁻¹ E_i`, `φ(H_i) = -H_i`: it exists for a parameter that is even in `h`, it
  commutes with the antipode and with the coproduct, and `φ² = S²`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

section Comul

/-- `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i`. -/
theorem comul_E_eq (i : I) : comul k C t (E k C t i) =
    Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i) :=
  comul_E k C t i

/-- `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`. -/
theorem comul_F_eq (i : I) : comul k C t (F k C t i) =
    Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
      Hadic.tmul k 1 (F k C t i) :=
  comul_F k C t i

/-- `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`. -/
theorem comul_H_eq (i : I) : comul k C t (H k C t i) =
    Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i) :=
  comul_H k C t i

/-- The coproduct in the convention with `K_i` inverted: in the algebra at the parameter `-t`
there is a unit `L`, the exponential `e^{d_i t h H_i}`, with
`Δ(E_i) = E_i ⊗̂ 1 + L⁻¹ ⊗̂ E_i` and `Δ(F_i) = F_i ⊗̂ L + 1 ⊗̂ F_i`. -/
theorem comul_neg_eq (i : I) :
    ∃ L : (UhB k C (-t))ˣ,
      (L : UhB k C (-t)) =
        cartanEval k (H k C (-t) i) ((exp (Polynomial k)).subst (cartanArg k (C.d i • t))) ∧
      comul k C (-t) (E k C (-t) i) =
        Hadic.tmul k (E k C (-t) i) 1 +
          Hadic.tmul k ((L⁻¹ : (UhB k C (-t))ˣ) : UhB k C (-t)) (E k C (-t) i) ∧
      comul k C (-t) (F k C (-t) i) =
        Hadic.tmul k (F k C (-t) i) (L : UhB k C (-t)) + Hadic.tmul k 1 (F k C (-t) i) := by
  refine ⟨(K k C (-t) i)⁻¹, ?_, ?_, ?_⟩
  · rw [K_inv_eq_cartanEval, smul_neg, cartanArg, map_neg, mul_neg, neg_neg, cartanArg]
  · rw [inv_inv]
    exact comul_E k C (-t) i
  · exact comul_F k C (-t) i

/-- The coproduct with `K_i` and `K_i⁻¹` exchanged.  The formulas `E_i ↦ E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`,
`F_i ↦ F_i ⊗̂ K_i + 1 ⊗̂ F_i`, `H_i ↦ H_i ⊗̂ 1 + 1 ⊗̂ H_i` define a homomorphism of algebras `Δ'`
on the algebra at `t`, and it is the coproduct of the algebra at `-t`: the identification
`negHom` of the two algebras, which preserves `E_i`, `F_i`, `H_i` and exchanges `K_i` and
`K_i⁻¹`, carries `Δ'` to `Δ`. -/
theorem exists_algHom_comul_neg :
    ∃ Δ' : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t),
      (∀ i, Δ' (E k C t i) = Hadic.tmul k (E k C t i) 1 +
        Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t i)) ∧
      (∀ i, Δ' (F k C t i) = Hadic.tmul k (F k C t i) (K k C t i : UhB k C t) +
        Hadic.tmul k 1 (F k C t i)) ∧
      (∀ i, Δ' (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) ∧
      ∀ x, Hadic.completedTensorMap k (negHom k C t) (negHom k C t) (Δ' x) =
        comul k C (-t) (negHom k C t x) := by
  have hrel := preEval_eq_zero_of_tensor_inv
    (Hadic.toCompletion k (TensorProduct k⟦X⟧ (UhB k C t) (UhB k C t)))
    (fun i => Hadic.tmul k (E k C t i) 1 +
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t i))
    (fun i => Hadic.tmul k (F k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (F k C t i))
    (fun i => Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i))
    (fun _ => (map_add _ _ _).symm) (fun _ => (map_add _ _ _).symm)
    (fun _ => (map_add _ _ _).symm)
  obtain ⟨Δ', hE, hF, hH⟩ :
      ∃ Δ' : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t),
        (∀ i, Δ' (E k C t i) = Hadic.tmul k (E k C t i) 1 +
          Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t i)) ∧
        (∀ i, Δ' (F k C t i) = Hadic.tmul k (F k C t i) (K k C t i : UhB k C t) +
          Hadic.tmul k 1 (F k C t i)) ∧
        (∀ i, Δ' (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) :=
    ⟨lift k C t _ _ _ hrel, fun i => lift_E _ _ _ hrel i, fun i => lift_F _ _ _ hrel i,
      fun i => lift_H _ _ _ hrel i⟩
  refine ⟨Δ', hE, hF, hH, fun x => ?_⟩
  have key : (Hadic.completedTensorMap k (negHom k C t) (negHom k C t)).comp Δ' =
      (comul k C (-t)).comp (negHom k C t) := by
    refine hom_ext (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · simp only [AlgHom.comp_apply, hE, negHom_E, comul_E, map_add,
        Hadic.completedTensorMap_tmul, negHom_K_inv, map_one]
    · simp only [AlgHom.comp_apply, hF, negHom_F, comul_F, map_add,
        Hadic.completedTensorMap_tmul, negHom_K, map_one]
    · simp only [AlgHom.comp_apply, hH, negHom_H, comul_H, map_add,
        Hadic.completedTensorMap_tmul, map_one]
  have h := AlgHom.congr_fun key x
  rwa [AlgHom.comp_apply, AlgHom.comp_apply] at h

/-- The elements `K_i` are group-like: `Δ(K_i) = K_i ⊗̂ K_i`. -/
theorem comul_K_eq (i : I) : comul k C t (K k C t i : UhB k C t) =
    Hadic.tmul k (K k C t i : UhB k C t) (K k C t i : UhB k C t) :=
  comul_K k C t i

/-- The counit axiom `(ε ⊗̂ id) ∘ Δ = id`: the composite of `Δ` with the algebra map
`a ⊗̂ b ↦ ε(a) b` is the identity. -/
theorem counit_comul_left (x : UhB k C t) :
    Hadic.completionLift k
      ((Algebra.TensorProduct.lid k⟦X⟧ (UhB k C t)).toAlgHom.comp
        (Algebra.TensorProduct.map (counit k C t) (AlgHom.id k⟦X⟧ (UhB k C t))))
      (comul k C t x) = x :=
  AlgHom.congr_fun (counitLeft_comp_comul k C t) x

/-- The counit axiom `(id ⊗̂ ε) ∘ Δ = id`: the composite of `Δ` with the algebra map
`a ⊗̂ b ↦ ε(b) a` is the identity. -/
theorem counit_comul_right (x : UhB k C t) :
    Hadic.completionLift k
      ((Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ (UhB k C t)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ (UhB k C t)) (counit k C t)))
      (comul k C t x) = x :=
  AlgHom.congr_fun (counitRight_comp_comul k C t) x

/-- The coproduct is injective: the counit undoes it. -/
theorem comul_injective : Function.Injective (comul k C t) := fun x y h => by
  rw [← counit_comul_left k C t x, h, counit_comul_left k C t y]

/-- On a unit the coproduct respects inverses: `K_i⁻¹` is group-like too. -/
theorem comul_K_inv_mul (i : I) :
    comul k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
      Hadic.tmul k (K k C t i : UhB k C t) (K k C t i : UhB k C t) = 1 := by
  rw [← comul_K_eq k C t i, ← map_mul, Units.inv_mul, map_one]

/-- The coproduct is coassociative: the algebra map `α` from `(U ⊗̂ U) ⊗̂ U` to `U ⊗̂ (U ⊗̂ U)`
with `α((a ⊗̂ b) ⊗̂ c) = a ⊗̂ (b ⊗̂ c)` carries `(Δ ⊗̂ id)(Δ(x))` to `(id ⊗̂ Δ)(Δ(x))`. -/
theorem comul_coassoc_eq :
    ∃ α : Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t)) (UhB k C t)
        →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (Hadic.completedTensor k (UhB k C t) (UhB k C t)),
      (∀ a b c : UhB k C t,
        α (Hadic.tmul k (Hadic.tmul k a b) c) = Hadic.tmul k a (Hadic.tmul k b c)) ∧
      ∀ x : UhB k C t,
        α (Hadic.completedTensorMap k (comul k C t) (AlgHom.id k⟦X⟧ (UhB k C t))
            (comul k C t x)) =
          Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t)) (comul k C t)
            (comul k C t x) :=
  ⟨Hadic.completedTensorAssoc k (UhB k C t), Hadic.completedTensorAssoc_tmul k (UhB k C t),
    (comul_isCoassociative k C t).apply k⟩

/-- The coproduct is the only algebra map to the completed tensor square with its values on
the generators. -/
theorem algHom_eq_comul
    (φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (hE : ∀ i, φ (E k C t i) =
      Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i))
    (hF : ∀ i, φ (F k C t i) =
      Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
        Hadic.tmul k 1 (F k C t i))
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) :
    φ = comul k C t :=
  eq_comul k C t φ hE hF hH

/-- The coproduct of `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` is not cocommutative: the flip of the
completed tensor square moves `Δ(E)`. -/
theorem comul_not_cocommutative :
    Hadic.completedTensorComm ℚ _ _
        (comul ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0)) ≠
      comul ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0) :=
  completedTensorComm_comul_E_ne

end Comul

section Counit

/-- `ε ∘ S = ε`. -/
theorem counit_antipode_eq (x : UhB k C t) :
    counit k C t (antipode k C t x) = counit k C t x :=
  counit_antipode k C t x

end Counit

section Antipode

/-- `S(E_i) = -K_i⁻¹ E_i`. -/
theorem antipode_E_eq (i : I) : antipode k C t (E k C t i) =
    -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) :=
  antipode_E k C t i

/-- `S(F_i) = -F_i K_i`. -/
theorem antipode_F_eq (i : I) : antipode k C t (F k C t i) =
    -(F k C t i * (K k C t i : UhB k C t)) :=
  antipode_F k C t i

/-- `S(H_i) = -H_i`. -/
theorem antipode_H_eq (i : I) : antipode k C t (H k C t i) = -H k C t i :=
  antipode_H k C t i

/-- `S(K_i) = K_i⁻¹`. -/
theorem antipode_K_eq (i : I) : antipode k C t (K k C t i : UhB k C t) =
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
  antipode_K k C t i

/-- `S(1) = 1`. -/
theorem antipode_one_eq : antipode k C t 1 = 1 :=
  antipode_one k C t

/-- The antipode reverses products. -/
theorem antipode_mul_eq (x y : UhB k C t) :
    antipode k C t (x * y) = antipode k C t y * antipode k C t x :=
  antipode_mul k C t x y

/-- The square of the antipode on `E_i` is conjugation by `K_i`: `S²(E_i) = K_i⁻¹ E_i K_i`. -/
theorem antipode_antipode_E_eq (i : I) : antipode k C t (antipode k C t (E k C t i)) =
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i * (K k C t i : UhB k C t) :=
  antipode_antipode_E k C t i

/-- `S²(F_i) = K_i⁻¹ F_i K_i` and `S²(H_i) = H_i`: on all generators the square of the antipode
is conjugation by `K_i`, as `K_i` commutes with `H_i`. -/
theorem antipode_antipode_F_H_eq (i : I) :
    antipode k C t (antipode k C t (F k C t i)) =
        (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * F k C t i * (K k C t i : UhB k C t) ∧
      antipode k C t (antipode k C t (H k C t i)) = H k C t i :=
  ⟨antipode_antipode_F k C t i, antipode_antipode_H k C t i⟩

/-- The antipode axiom `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε` on the generators: the linear map
`a ⊗̂ b ↦ S(a) b` sends `Δ(E_i)`, `Δ(F_i)`, `Δ(H_i)` to `0`. -/
theorem mul_antipode_comul_generators (i : I) :
    Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ
        TensorProduct.map (antipode k C t) LinearMap.id) (comul k C t (E k C t i)) = 0 ∧
      Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ
        TensorProduct.map (antipode k C t) LinearMap.id) (comul k C t (F k C t i)) = 0 ∧
      Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ
        TensorProduct.map (antipode k C t) LinearMap.id) (comul k C t (H k C t i)) = 0 :=
  ⟨antipodeMulLeft_comul_E k C t i, antipodeMulLeft_comul_F k C t i,
    antipodeMulLeft_comul_H k C t i⟩

/-- The antipode axiom `m ∘ (id ⊗̂ S) ∘ Δ = η ∘ ε` on the generators: the linear map
`a ⊗̂ b ↦ a S(b)` sends `Δ(E_i)`, `Δ(F_i)`, `Δ(H_i)` to `0`. -/
theorem mul_comul_antipode_generators (i : I) :
    Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ
        TensorProduct.map LinearMap.id (antipode k C t)) (comul k C t (E k C t i)) = 0 ∧
      Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ
        TensorProduct.map LinearMap.id (antipode k C t)) (comul k C t (F k C t i)) = 0 ∧
      Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ
        TensorProduct.map LinearMap.id (antipode k C t)) (comul k C t (H k C t i)) = 0 :=
  ⟨antipodeMulRight_comul_E k C t i, antipodeMulRight_comul_F k C t i,
    antipodeMulRight_comul_H k C t i⟩

/-- The antipode axiom `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε`: the linear map `a ⊗̂ b ↦ S(a) b` sends
`Δ(x)` to `ε(x) · 1`, for every `x`. -/
theorem mul_antipode_comul (x : UhB k C t) :
    Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ
        TensorProduct.map (antipode k C t) LinearMap.id) (comul k C t x) =
      algebraMap k⟦X⟧ (UhB k C t) (counit k C t x) :=
  antipodeMulLeft_comul k C t x

/-- The antipode axiom `m ∘ (id ⊗̂ S) ∘ Δ = η ∘ ε`: the linear map `a ⊗̂ b ↦ a S(b)` sends
`Δ(x)` to `ε(x) · 1`, for every `x`. -/
theorem mul_comul_antipode (x : UhB k C t) :
    Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ
        TensorProduct.map LinearMap.id (antipode k C t)) (comul k C t x) =
      algebraMap k⟦X⟧ (UhB k C t) (counit k C t x) :=
  antipodeMulRight_comul k C t x

/-- The antipode is the only linear map that sends `1` to `1`, reverses products and has its
values on the generators. -/
theorem linearMap_eq_antipode (S : UhB k C t →ₗ[k⟦X⟧] UhB k C t) (h1 : S 1 = 1)
    (hmul : ∀ x y, S (x * y) = S y * S x)
    (hE : ∀ i, S (E k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i))
    (hF : ∀ i, S (F k C t i) = -(F k C t i * (K k C t i : UhB k C t)))
    (hH : ∀ i, S (H k C t i) = -H k C t i) : S = antipode k C t :=
  eq_antipode k C t S h1 hmul hE hF hH

/-- The antipode is bijective; the source counts the invertibility of the antipode among the
axioms of a Hopf algebra. -/
theorem bijective_antipode : Function.Bijective (antipode k C t) :=
  antipode_bijective k C t

/-- The inverse of the antipode on the generators: `S(-E_i K_i⁻¹) = E_i`, `S(-K_i F_i) = F_i`
and `S(-H_i) = H_i`. -/
theorem antipode_inverse_generators (i : I) :
    antipode k C t (-(E k C t i * (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))) = E k C t i ∧
      antipode k C t (-((K k C t i : UhB k C t) * F k C t i)) = F k C t i ∧
      antipode k C t (-H k C t i) = H k C t i :=
  ⟨by rw [← antipodeInv_E, antipode_antipodeInv], by rw [← antipodeInv_F, antipode_antipodeInv],
    by rw [← antipodeInv_H, antipode_antipodeInv]⟩

/-- Formula (57) of the source, `S²(x) = K_{2ρ}⁻¹ x K_{2ρ}`: for every `γ` in the root lattice
with `(γ, α_j) = (α_j, α_j)` for all `j`, as `2ρ` has, the square of the antipode is the
conjugation `x ↦ K_γ⁻¹ x K_γ`. -/
theorem antipode_antipode_eq_rootK_conj (γ : I →₀ ℤ)
    (hγ : ∀ j, (γ.sum fun i n => n * C.pairing i j) = C.pairing j j) (x : UhB k C t) :
    antipode k C t (antipode k C t x) =
      (((rootK k C t γ)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * x * (rootK k C t γ : UhB k C t) := by
  have hq : ∀ j, q k t ^ C.pairing j j = (q k t ^ C.d j) ^ (2 : ℤ) := fun j => by
    rw [CartanDatum.pairing, C.cartan_diag, zpow_mul, zpow_natCast]
  refine antipode_antipode_eq_conj k C t (rootK k C t γ) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) x
  · rw [UhCartanSanity.rootK_mul_E, hγ, hq]
  · rw [UhCartanSanity.rootK_mul_F, hγ, zpow_neg, hq, ← zpow_neg]
  · rw [UhCartanSanity.rootK_val]
    exact (cartanEval_commute (UhCartanSanity.rootH_commute_H k C t γ i) _).eq

/-- In `U_h(𝔰𝔩₂)`, where `2ρ` is the simple root, `S²(x) = K⁻¹ x K` for every `x`. -/
theorem antipode_antipode_typeA_one (x : UhB k (CartanDatum.typeA 1) t) :
    antipode k (CartanDatum.typeA 1) t (antipode k (CartanDatum.typeA 1) t x) =
      (((K k (CartanDatum.typeA 1) t 0)⁻¹ : (UhB k (CartanDatum.typeA 1) t)ˣ) :
          UhB k (CartanDatum.typeA 1) t) * x * (K k (CartanDatum.typeA 1) t 0 : UhB k _ t) := by
  have h := antipode_antipode_eq_rootK_conj k (CartanDatum.typeA 1) t (Finsupp.single 0 1)
    (fun j => by
      rw [Finsupp.sum_single_index (by rw [zero_mul]), one_mul, Subsingleton.elim j 0]) x
  rwa [UhCartanSanity.rootK_single] at h

/-- In type `B₂`, where `2ρ = 4α₁ + 3α₂` with `α₁` short and `α₂` long,
`S²(x) = (K₁⁴ K₂³)⁻¹ x K₁⁴ K₂³` for every `x`. -/
theorem antipode_antipode_typeB2 (x : UhB k CartanDatum.typeB2 t) :
    antipode k CartanDatum.typeB2 t (antipode k CartanDatum.typeB2 t x) =
      (((K k CartanDatum.typeB2 t 0 ^ 4 * K k CartanDatum.typeB2 t 1 ^ 3)⁻¹ :
          (UhB k CartanDatum.typeB2 t)ˣ) : UhB k CartanDatum.typeB2 t) * x *
        ((K k CartanDatum.typeB2 t 0 ^ 4 * K k CartanDatum.typeB2 t 1 ^ 3 :
          (UhB k CartanDatum.typeB2 t)ˣ) : UhB k CartanDatum.typeB2 t) := by
  have h := antipode_antipode_eq_rootK_conj k CartanDatum.typeB2 t
    (Finsupp.single 0 4 + Finsupp.single 1 3)
    (fun j => by
      rw [Finsupp.sum_add_index' (fun _ => by rw [zero_mul]) (fun _ _ _ => add_mul _ _ _),
        Finsupp.sum_single_index (by rw [zero_mul]),
        Finsupp.sum_single_index (by rw [zero_mul])]
      fin_cases j <;> decide) x
  rwa [UhCartanSanity.rootK_add, UhCartanSanity.rootK_single_zsmul,
    UhCartanSanity.rootK_single_zsmul, zpow_ofNat, zpow_ofNat] at h

/-- The antipode of `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` is not an involution: `S²(E) ≠ E`. -/
theorem antipode_not_involutive :
    antipode ℚ (CartanDatum.typeA 1) 1
        (antipode ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0)) ≠
      E ℚ (CartanDatum.typeA 1) 1 0 :=
  antipode_antipode_E_ne

end Antipode

section Mirror

variable {t}

/-- The homomorphism `φ` of Proposition 3.2 of the source: for a parameter `t` that is even in
`h`, for example a constant, there is a ring homomorphism `φ` of `U_h(𝔤)` that is semilinear
over the substitution `h ↦ -h` of `k⟦X⟧`, with `φ(E_i) = -F_i K_i`, `φ(F_i) = -K_i⁻¹ E_i` and
`φ(H_i) = -H_i`, together with its completed tensor square `φ ⊗̂ φ`, semilinear as well. -/
theorem exists_ringHom_mirror (ht : evalNegHom t = t) :
    ∃ (φ : UhB k C t →+* UhB k C t)
      (φ₂ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →+*
        Hadic.completedTensor k (UhB k C t) (UhB k C t)),
      (∀ (r : k⟦X⟧) (u : UhB k C t), φ (r • u) = evalNegHom r • φ u) ∧
        (∀ i, φ (E k C t i) = -(F k C t i * (K k C t i : UhB k C t))) ∧
          (∀ i, φ (F k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i)) ∧
            (∀ i, φ (H k C t i) = -H k C t i) ∧
              (∀ (r : k⟦X⟧) (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)),
                φ₂ (r • z) = evalNegHom r • φ₂ z) ∧
                ∀ a b : UhB k C t, φ₂ (Hadic.tmul k a b) = Hadic.tmul k (φ a) (φ b) :=
  exists_mirrorHom k C ht

/-- Proposition 3.2 of the source for the antipode: every ring homomorphism `φ` that is
semilinear over `h ↦ -h` with `φ(E_i) = -F_i K_i`, `φ(F_i) = -K_i⁻¹ E_i`, `φ(H_i) = -H_i`
commutes with the antipode, `φ S = S φ`, has `φ² = S²`, and fixes the `K_i`. -/
theorem mirror_antipode_comm (ht : evalNegHom t = t) (φ : UhB k C t →+* UhB k C t)
    (hφ : ∀ (r : k⟦X⟧) (u : UhB k C t), φ (r • u) = evalNegHom r • φ u)
    (hE : ∀ i, φ (E k C t i) = -(F k C t i * (K k C t i : UhB k C t)))
    (hF : ∀ i, φ (F k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i))
    (hH : ∀ i, φ (H k C t i) = -H k C t i) :
    (∀ x, φ (antipode k C t x) = antipode k C t (φ x)) ∧
      (∀ x, φ (φ x) = antipode k C t (antipode k C t x)) ∧
        ∀ i, φ (K k C t i : UhB k C t) = (K k C t i : UhB k C t) :=
  ⟨mirror_antipode φ hφ hE hF hH ht, mirror_mirror φ hφ hE hF hH ht, mirror_K φ hφ hH ht⟩

/-- Proposition 3.2 of the source for the coproduct, `(φ ⊗̂ φ) ∘ Δ = Δ ∘ φ`: for every such `φ`
and every semilinear ring homomorphism `φ₂` of the completed tensor square with
`φ₂(a ⊗̂ b) = φ(a) ⊗̂ φ(b)`. -/
theorem mirror_comul_comm (ht : evalNegHom t = t) (φ : UhB k C t →+* UhB k C t)
    (hφ : ∀ (r : k⟦X⟧) (u : UhB k C t), φ (r • u) = evalNegHom r • φ u)
    (hE : ∀ i, φ (E k C t i) = -(F k C t i * (K k C t i : UhB k C t)))
    (hF : ∀ i, φ (F k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i))
    (hH : ∀ i, φ (H k C t i) = -H k C t i)
    (φ₂ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →+*
      Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (h₂ : ∀ (r : k⟦X⟧) (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)),
      φ₂ (r • z) = evalNegHom r • φ₂ z)
    (hT : ∀ a b : UhB k C t, φ₂ (Hadic.tmul k a b) = Hadic.tmul k (φ a) (φ b)) (x : UhB k C t) :
    φ₂ (comul k C t x) = comul k C t (φ x) :=
  mirror_comul φ hφ hE hF hH ht φ₂ h₂ hT x

end Mirror

end UhB

end QuantumGroup
