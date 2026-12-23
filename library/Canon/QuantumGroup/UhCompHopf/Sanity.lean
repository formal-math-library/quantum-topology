/-
Tests for the coproduct, the counit and the antipode of the h-adic quantum group of a Cartan
datum with several components.
-/
import Canon.QuantumGroup.UhCompHopf
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhComp.Hopf
import Canon.Lemmas.QuantumGroup.UhComp.FormParameter
import Canon.Lemmas.QuantumGroup.UhComp.Antipode
import Canon.Lemmas.QuantumGroup.UhComp.KConjugation
import Canon.Lemmas.QuantumGroup.UhExp

/-!
# Tests for the Hopf structure maps of the quantum group `UhComp`

## The maps `ofSeries.comul`, `ofSeries.counit` and `ofSeries.antipode` on `UhComp.ofSeries k C t`

* Coproduct: the values on `E_i`, `F_i`, `H_i`, which determine it; for a constant family of
  parameters it is the coproduct of `QuantumGroup.UhB`; its form at the family `-t` in terms of
  the inverse of `K_i`; the elements `K_i` are group-like; coassociativity; the two counit
  axioms; the bialgebra axioms; it is not cocommutative for `U_h(𝔰𝔩₂)` at `q = e^h`, and in type
  `A₁ × A₁` the flip fixes `Δ(E_i)` when the parameter of the component of `i` is `0` and moves
  it when that parameter has a constant term, whatever the other parameter.
* Counit: the values on the generators and on `K_i`; for a constant family it is the counit of
  `QuantumGroup.UhB`; it is the only algebra map to `k⟦X⟧`; `ε ∘ S = ε`; it is the identity on
  the scalars `k⟦X⟧`, so that `ε(h) = h ≠ 0`.
* Antipode: the values on the generators and on `K_i`, which determine it among the linear maps
  that reverse products; for a constant family it is the antipode of `QuantumGroup.UhB`; the two
  antipode axioms; it is bijective, with `S⁻¹(E_i) = -E_i K_i⁻¹`, `S⁻¹(F_i) = -K_i F_i`; its
  square on the generators is conjugation by `K_i`, which multiplies `E_i` by `q_i⁻²` and `F_i`
  by `q_i²`, with `q_i = e^{d_i t_i h}` at the parameter of the component of `i`; in type
  `A₁ × A₁` the square is the conjugation `x ↦ (K_0 K_1)⁻¹ x K_0 K_1`, and it fixes `E_i` when
  the parameter of the component of `i` is `0` and moves it when that parameter has a constant
  term.

## The maps `comul` and `antipode` on the algebra `UhComp k C B` of an invariant form

* Coproduct: the formulas of Habiro and Lê on `E_i`, `F_i`, `H_i`, with
  `K_i = e^{h (α_i, α_i) H_i / 4}`; the elements `K_i` are group-like; in terms of the inverse of
  `K_i` it has the form of Lyubashenko; in type `A₁ × A₁` over `ℚ` the flip moves `Δ(E_i)` for
  both vertices, whatever the form.
* Both maps: with a counit they make the algebra a topological Hopf algebra; they are the only
  maps with their values on the generators; the Cartan elements `H_α = ((α, α) / 2) H_i` are
  primitive with `S(H_α) = -H_α`, and `K_α = exp(h H_α / 2)`; for the normalisation
  `(α_i, α_j) = d_i a_ij`, which exists, they are the maps of `UhB` at `1/2`.
* Antipode: the formulas of Habiro and Lê on the generators; its square multiplies `E_i` by
  `v_i⁻²` and `F_i` by `v_i²`, with `v_i = e^{h (α_i, α_i) / 4}`; in type `A₁ × A₁` over `ℚ` its
  square moves `E_i` for both vertices, whatever the form, and it multiplies `E_i` by
  `e^{-2 a h}` exactly when `(α_i, α_i) = 4 a`.
-/

namespace QuantumGroup

namespace UhComp.ofSeries

open PowerSeries CartanDatum

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

section Comul

/-- `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i`. -/
theorem comul_E_eq (i : I) : comul k C t (E k C t i) =
    Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : ofSeries k C t) (E k C t i) :=
  comul_E k C t i

/-- `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`. -/
theorem comul_F_eq (i : I) : comul k C t (F k C t i) =
    Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) +
      Hadic.tmul k 1 (F k C t i) :=
  comul_F k C t i

/-- `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`. -/
theorem comul_H_eq (i : I) : comul k C t (H k C t i) =
    Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i) :=
  comul_H k C t i

/-- For a constant family of parameters, where the algebra is `UhB k C s`, the coproduct is the
coproduct of `UhB k C s`. -/
theorem comul_const (s : k⟦X⟧) : comul k C (fun _ => s) = UhB.comul k C s :=
  rfl

/-- The coproduct in the convention with `K_i` inverted: in the algebra at the family `-t`
there is a unit `L`, the exponential `e^{d_i t_i h H_i}` at the parameter `t_i` of the component
of `i`, with `Δ(E_i) = E_i ⊗̂ 1 + L⁻¹ ⊗̂ E_i` and `Δ(F_i) = F_i ⊗̂ L + 1 ⊗̂ F_i`. -/
theorem comul_neg_eq (i : I) :
    ∃ L : (ofSeries k C (-t))ˣ,
      (L : ofSeries k C (-t)) =
        UhB.cartanEval k (H k C (-t) i)
          ((exp (Polynomial k)).subst (UhB.cartanArg k (C.d i • t (C.component i)))) ∧
      comul k C (-t) (E k C (-t) i) =
        Hadic.tmul k (E k C (-t) i) 1 +
          Hadic.tmul k ((L⁻¹ : (ofSeries k C (-t))ˣ) : ofSeries k C (-t)) (E k C (-t) i) ∧
      comul k C (-t) (F k C (-t) i) =
        Hadic.tmul k (F k C (-t) i) (L : ofSeries k C (-t)) + Hadic.tmul k 1 (F k C (-t) i) := by
  refine ⟨(K k C (-t) i)⁻¹, ?_, ?_, ?_⟩
  · rw [K_inv_eq_cartanEval, Pi.neg_apply, smul_neg, UhB.cartanArg, map_neg, mul_neg, neg_neg,
      UhB.cartanArg]
  · rw [inv_inv]
    exact comul_E k C (-t) i
  · exact comul_F k C (-t) i

/-- The elements `K_i` are group-like: `Δ(K_i) = K_i ⊗̂ K_i`. -/
theorem comul_K_eq (i : I) : comul k C t (K k C t i : ofSeries k C t) =
    Hadic.tmul k (K k C t i : ofSeries k C t) (K k C t i : ofSeries k C t) :=
  comul_K k C t i

/-- The counit axiom `(ε ⊗̂ id) ∘ Δ = id`: the composite of `Δ` with the algebra map
`a ⊗̂ b ↦ ε(a) b` is the identity. -/
theorem counit_comul_left (x : ofSeries k C t) :
    Hadic.completionLift k
      ((Algebra.TensorProduct.lid k⟦X⟧ (ofSeries k C t)).toAlgHom.comp
        (Algebra.TensorProduct.map (counit k C t) (AlgHom.id k⟦X⟧ (ofSeries k C t))))
      (comul k C t x) = x :=
  AlgHom.congr_fun (counitLeft_comp_comul k C t) x

/-- The counit axiom `(id ⊗̂ ε) ∘ Δ = id`: the composite of `Δ` with the algebra map
`a ⊗̂ b ↦ ε(b) a` is the identity. -/
theorem counit_comul_right (x : ofSeries k C t) :
    Hadic.completionLift k
      ((Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ (ofSeries k C t)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ (ofSeries k C t)) (counit k C t)))
      (comul k C t x) = x :=
  AlgHom.congr_fun (counitRight_comp_comul k C t) x

/-- The coproduct is coassociative: the algebra map `α` from `(U ⊗̂ U) ⊗̂ U` to `U ⊗̂ (U ⊗̂ U)`
with `α((a ⊗̂ b) ⊗̂ c) = a ⊗̂ (b ⊗̂ c)` carries `(Δ ⊗̂ id)(Δ(x))` to `(id ⊗̂ Δ)(Δ(x))`. -/
theorem comul_coassoc_eq :
    ∃ α : Hadic.completedTensor k (Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t))
          (ofSeries k C t) →ₐ[k⟦X⟧]
        Hadic.completedTensor k (ofSeries k C t)
          (Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t)),
      (∀ a b c : ofSeries k C t,
        α (Hadic.tmul k (Hadic.tmul k a b) c) = Hadic.tmul k a (Hadic.tmul k b c)) ∧
      ∀ x : ofSeries k C t,
        α (Hadic.completedTensorMap k (comul k C t) (AlgHom.id k⟦X⟧ (ofSeries k C t))
            (comul k C t x)) =
          Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (ofSeries k C t)) (comul k C t)
            (comul k C t x) :=
  ⟨Hadic.completedTensorAssoc k (ofSeries k C t), Hadic.completedTensorAssoc_tmul k
    (ofSeries k C t),
    (comul_isCoassociative k C t).apply k⟩

/-- The coproduct and the counit satisfy the axioms of a topological bialgebra. -/
theorem isBialgebra_comul_counit : Hadic.IsBialgebra k (comul k C t) (counit k C t) :=
  isBialgebra k C t

/-- The coproduct is the only algebra map to the completed tensor square with its values on
the generators. -/
theorem algHom_eq_comul
    (φ : ofSeries k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t))
    (hE : ∀ i, φ (E k C t i) =
      Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : ofSeries k C t) (E k C t i))
    (hF : ∀ i, φ (F k C t i) =
      Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) +
        Hadic.tmul k 1 (F k C t i))
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) :
    φ = comul k C t :=
  eq_comul k C t φ hE hF hH

/-- The coproduct of `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h`, the constant family `1`, is not
cocommutative: the flip of the completed tensor square moves `Δ(E)`. -/
theorem comul_not_cocommutative :
    Hadic.completedTensorComm ℚ _ _
        (comul ℚ (CartanDatum.typeA 1) (fun _ => 1)
          (E ℚ (CartanDatum.typeA 1) (fun _ => 1) 0)) ≠
      comul ℚ (CartanDatum.typeA 1) (fun _ => 1)
        (E ℚ (CartanDatum.typeA 1) (fun _ => 1) 0) :=
  UhB.completedTensorComm_comul_E_ne

/-- The flip of the completed tensor square fixes `Δ(E_i)` when the parameter of the component
of `i` is `0`: then `K_i = 1` and `E_i` is primitive. -/
theorem completedTensorComm_comul_E_of_eq_zero {i : I} (h : t (C.component i) = 0) :
    Hadic.completedTensorComm k _ _ (comul k C t (E k C t i)) =
      comul k C t (E k C t i) := by
  rw [comul_E, K_eq_one_of_eq_zero k C t h, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, add_comm]

/-- In type `A₁ × A₁` over `ℚ` the flip of the completed tensor square moves `Δ(E_i)` when the
parameter of the component of `i` has a constant term, whatever the other parameter. -/
theorem completedTensorComm_comul_E_ne (t : typeA1A1.Component → ℚ⟦X⟧) (i : Fin 2)
    (h : constantCoeff (t (typeA1A1.component i)) ≠ 0) :
    Hadic.completedTensorComm ℚ _ _ (comul ℚ typeA1A1 t (E ℚ typeA1A1 t i)) ≠
      comul ℚ typeA1A1 t (E ℚ typeA1A1 t i) := by
  intro h0
  have h1 := congrArg (antipodeMulLeft ℚ typeA1A1 t) h0
  rw [antipodeMulLeft_comul_E, comul_E, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, map_add, antipodeMulLeft_tmul, antipodeMulLeft_tmul,
    antipode_one, one_mul, antipode_E, neg_mul, add_neg_eq_zero] at h1
  exact K_inv_mul_E_mul_K_ne ℚ t i (mul_ne_zero two_ne_zero h) h1.symm

/-- The two components are deformed separately: in type `A₁ × A₁` over `ℚ` there is a family of
parameters for which `Δ(E_0)` is symmetric and `Δ(E_1)` is not. -/
theorem exists_completedTensorComm_comul_E :
    ∃ t : typeA1A1.Component → ℚ⟦X⟧,
      Hadic.completedTensorComm ℚ _ _ (comul ℚ typeA1A1 t (E ℚ typeA1A1 t 0)) =
        comul ℚ typeA1A1 t (E ℚ typeA1A1 t 0) ∧
      Hadic.completedTensorComm ℚ _ _ (comul ℚ typeA1A1 t (E ℚ typeA1A1 t 1)) ≠
        comul ℚ typeA1A1 t (E ℚ typeA1A1 t 1) := by
  obtain ⟨t, h0, h1⟩ := typeA1A1_exists_family (0 : ℚ⟦X⟧) 1
  refine ⟨t, completedTensorComm_comul_E_of_eq_zero ℚ typeA1A1 t h0,
    completedTensorComm_comul_E_ne t 1 ?_⟩
  rw [h1, map_one]
  exact one_ne_zero

end Comul

section Counit

/-- The counit vanishes on the generators. -/
theorem counit_generators (i : I) : counit k C t (E k C t i) = 0 ∧
    counit k C t (F k C t i) = 0 ∧ counit k C t (H k C t i) = 0 :=
  ⟨counit_E k C t i, counit_F k C t i, counit_H k C t i⟩

/-- `ε(K_i) = 1`. -/
theorem counit_K_eq (i : I) : counit k C t (K k C t i : ofSeries k C t) = 1 :=
  counit_K k C t i

/-- For a constant family of parameters, where the algebra is `UhB k C s`, the counit is the
counit of `UhB k C s`. -/
theorem counit_const (s : k⟦X⟧) : counit k C (fun _ => s) = UhB.counit k C s :=
  rfl

/-- The counit is the only homomorphism of `k⟦X⟧`-algebras from the quantum group to `k⟦X⟧`. -/
theorem algHom_eq_counit (φ : ofSeries k C t →ₐ[k⟦X⟧] k⟦X⟧) : φ = counit k C t :=
  eq_counit k C t φ

/-- `ε ∘ S = ε`. -/
theorem counit_antipode_eq (x : ofSeries k C t) :
    counit k C t (antipode k C t x) = counit k C t x :=
  counit_antipode k C t x

/-- The counit is a retraction of the unit map from `k⟦X⟧`: `ε(r • 1) = r` for every scalar
`r`. -/
theorem counit_algebraMap (r : k⟦X⟧) : counit k C t (algebraMap k⟦X⟧ (ofSeries k C t) r) = r :=
  AlgHom.commutes _ r

/-- The counit takes its values in `k⟦X⟧`, not in the residue ring `k`: it does not kill `h`. -/
theorem counit_X_smul_one_ne_zero [Nontrivial k] :
    counit k C t ((X : k⟦X⟧) • (1 : ofSeries k C t)) ≠ 0 := by
  rw [map_smul, map_one, smul_eq_mul, mul_one]
  exact X_ne_zero

end Counit

section Antipode

/-- `S(E_i) = -K_i⁻¹ E_i`. -/
theorem antipode_E_eq (i : I) : antipode k C t (E k C t i) =
    -((((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i) :=
  antipode_E k C t i

/-- `S(F_i) = -F_i K_i`. -/
theorem antipode_F_eq (i : I) : antipode k C t (F k C t i) =
    -(F k C t i * (K k C t i : ofSeries k C t)) :=
  antipode_F k C t i

/-- `S(H_i) = -H_i`. -/
theorem antipode_H_eq (i : I) : antipode k C t (H k C t i) = -H k C t i :=
  antipode_H k C t i

/-- `S(K_i) = K_i⁻¹`. -/
theorem antipode_K_eq (i : I) : antipode k C t (K k C t i : ofSeries k C t) =
    (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) :=
  antipode_K k C t i

/-- `S(1) = 1`. -/
theorem antipode_one_eq : antipode k C t 1 = 1 :=
  antipode_one k C t

/-- The antipode reverses products. -/
theorem antipode_mul_eq (x y : ofSeries k C t) :
    antipode k C t (x * y) = antipode k C t y * antipode k C t x :=
  antipode_mul k C t x y

/-- For a constant family of parameters, where the algebra is `UhB k C s`, the antipode is the
antipode of `UhB k C s`. -/
theorem antipode_const (s : k⟦X⟧) : antipode k C (fun _ => s) = UhB.antipode k C s :=
  rfl

/-- The square of the antipode on `E_i` is conjugation by `K_i`: `S²(E_i) = K_i⁻¹ E_i K_i`. -/
theorem antipode_antipode_E_eq (i : I) : antipode k C t
    (antipode k C t (E k C t i)) =
    (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i *
      (K k C t i : ofSeries k C t) :=
  antipode_antipode_E k C t i

/-- `S²(F_i) = K_i⁻¹ F_i K_i` and `S²(H_i) = H_i`: on all generators the square of the antipode
is conjugation by `K_i`, as `K_i` commutes with `H_i`. -/
theorem antipode_antipode_F_H_eq (i : I) :
    antipode k C t (antipode k C t (F k C t i)) =
        (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * F k C t i *
          (K k C t i : ofSeries k C t) ∧
      antipode k C t (antipode k C t (H k C t i)) = H k C t i :=
  ⟨antipode_antipode_F k C t i, antipode_antipode_H k C t i⟩

/-- The square of the antipode multiplies `E_i` by `q_i⁻²` and `F_i` by `q_i²`, where
`q_i = e^{d_i t_i h}` is taken at the parameter `t_i` of the component of `i`. -/
theorem antipode_antipode_E_F_smul (i : I) :
    antipode k C t (antipode k C t (E k C t i)) =
        (((UhB.q k (t (C.component i)) ^ C.d i) ^ (-2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • E k C t i ∧
      antipode k C t (antipode k C t (F k C t i)) =
        (((UhB.q k (t (C.component i)) ^ C.d i) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • F k C t i :=
  ⟨by rw [antipode_antipode_E, K_inv_mul_E_mul_K], by rw [antipode_antipode_F, K_inv_mul_F_mul_K]⟩

/-- The antipode axiom `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε` on the generators: the linear map
`a ⊗̂ b ↦ S(a) b` sends `Δ(E_i)`, `Δ(F_i)`, `Δ(H_i)` to `0`. -/
theorem mul_antipode_comul_generators (i : I) :
    Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (ofSeries k C t) ∘ₗ
        TensorProduct.map (antipode k C t) LinearMap.id)
          (comul k C t (E k C t i)) = 0 ∧
      Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (ofSeries k C t) ∘ₗ
        TensorProduct.map (antipode k C t) LinearMap.id)
          (comul k C t (F k C t i)) = 0 ∧
      Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (ofSeries k C t) ∘ₗ
        TensorProduct.map (antipode k C t) LinearMap.id)
          (comul k C t (H k C t i)) = 0 :=
  ⟨antipodeMulLeft_comul_E k C t i, antipodeMulLeft_comul_F k C t i,
    antipodeMulLeft_comul_H k C t i⟩

/-- The antipode axiom `m ∘ (id ⊗̂ S) ∘ Δ = η ∘ ε` on the generators: the linear map
`a ⊗̂ b ↦ a S(b)` sends `Δ(E_i)`, `Δ(F_i)`, `Δ(H_i)` to `0`. -/
theorem mul_comul_antipode_generators (i : I) :
    Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (ofSeries k C t) ∘ₗ
        TensorProduct.map LinearMap.id (antipode k C t))
          (comul k C t (E k C t i)) = 0 ∧
      Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (ofSeries k C t) ∘ₗ
        TensorProduct.map LinearMap.id (antipode k C t))
          (comul k C t (F k C t i)) = 0 ∧
      Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (ofSeries k C t) ∘ₗ
        TensorProduct.map LinearMap.id (antipode k C t))
          (comul k C t (H k C t i)) = 0 :=
  ⟨antipodeMulRight_comul_E k C t i, antipodeMulRight_comul_F k C t i,
    antipodeMulRight_comul_H k C t i⟩

/-- The antipode axiom `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε`: the linear map `a ⊗̂ b ↦ S(a) b` sends
`Δ(x)` to `ε(x) · 1`, for every `x`. -/
theorem mul_antipode_comul (x : ofSeries k C t) :
    Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (ofSeries k C t) ∘ₗ
        TensorProduct.map (antipode k C t) LinearMap.id) (comul k C t x) =
      algebraMap k⟦X⟧ (ofSeries k C t) (counit k C t x) :=
  antipodeMulLeft_comul k C t x

/-- The antipode axiom `m ∘ (id ⊗̂ S) ∘ Δ = η ∘ ε`: the linear map `a ⊗̂ b ↦ a S(b)` sends
`Δ(x)` to `ε(x) · 1`, for every `x`. -/
theorem mul_comul_antipode (x : ofSeries k C t) :
    Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (ofSeries k C t) ∘ₗ
        TensorProduct.map LinearMap.id (antipode k C t)) (comul k C t x) =
      algebraMap k⟦X⟧ (ofSeries k C t) (counit k C t x) :=
  antipodeMulRight_comul k C t x

/-- The antipode is an antipode of the topological bialgebra with the coproduct `comul` and
the counit `counit`: the bialgebra axioms and the antipode axiom hold and it is bijective. -/
theorem isAntipode_comul_counit_antipode :
    Hadic.IsAntipode k (comul k C t) (counit k C t) (antipode k C t) :=
  isAntipode_antipode k C t

/-- The antipode is the only linear map that sends `1` to `1`, reverses products and has its
values on the generators. -/
theorem linearMap_eq_antipode (S : ofSeries k C t →ₗ[k⟦X⟧] ofSeries k C t) (h1 : S 1 = 1)
    (hmul : ∀ x y, S (x * y) = S y * S x)
    (hE : ∀ i, S (E k C t i) =
      -((((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i))
    (hF : ∀ i, S (F k C t i) = -(F k C t i * (K k C t i : ofSeries k C t)))
    (hH : ∀ i, S (H k C t i) = -H k C t i) : S = antipode k C t :=
  eq_antipode k C t S h1 hmul hE hF hH

/-- The antipode is bijective; the source counts the invertibility of the antipode among the
axioms of a Hopf algebra. -/
theorem bijective_antipode : Function.Bijective (antipode k C t) :=
  antipode_bijective k C t

/-- The inverse of the antipode on the generators: `S(-E_i K_i⁻¹) = E_i`, `S(-K_i F_i) = F_i`
and `S(-H_i) = H_i`. -/
theorem antipode_inverse_generators (i : I) :
    antipode k C t
      (-(E k C t i * (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t))) =
        E k C t i ∧
      antipode k C t (-((K k C t i : ofSeries k C t) * F k C t i)) = F k C t i ∧
      antipode k C t (-H k C t i) = H k C t i :=
  ⟨by rw [← antipodeInv_E, antipode_antipodeInv], by rw [← antipodeInv_F, antipode_antipodeInv],
    by rw [← antipodeInv_H, antipode_antipodeInv]⟩

/-- Formula (57) of the source, `S²(x) = K_{2ρ}⁻¹ x K_{2ρ}`, in the form that does not name
`2ρ`: the square of the antipode is the conjugation `x ↦ g⁻¹ x g` for every invertible `g` with
`g E_i = q_i² E_i g`, `g F_i = q_i⁻² F_i g` and `g H_i = H_i g`, where `q_i = e^{d_i t_i h}` is
taken at the parameter `t_i` of the component of `i`. -/
theorem antipode_antipode_eq_conj_of (g : (ofSeries k C t)ˣ)
    (hE : ∀ i, (g : ofSeries k C t) * E k C t i =
      (((UhB.q k (t (C.component i)) ^ C.d i) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t i * g))
    (hF : ∀ i, (g : ofSeries k C t) * F k C t i =
      (((UhB.q k (t (C.component i)) ^ C.d i) ^ (-2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t i * g))
    (hH : ∀ i, (g : ofSeries k C t) * H k C t i = H k C t i * g) (x : ofSeries k C t) :
    antipode k C t (antipode k C t x) =
      ((g⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * x * g :=
  antipode_antipode_eq_conj k C t g hE hF hH x

/-- In type `A₁ × A₁`, where `2ρ` is the sum of the two simple roots, `S²(x) = (K_0 K_1)⁻¹ x
K_0 K_1` for every `x` and every family of parameters. -/
theorem antipode_antipode_typeA1A1 (t : typeA1A1.Component → k⟦X⟧) (x : ofSeries k typeA1A1 t) :
    antipode k typeA1A1 t (antipode k typeA1A1 t x) =
      (((K k typeA1A1 t 0 * K k typeA1A1 t 1)⁻¹ : (ofSeries k typeA1A1 t)ˣ) :
          ofSeries k typeA1A1 t) * x *
        ((K k typeA1A1 t 0 * K k typeA1A1 t 1 : (ofSeries k typeA1A1 t)ˣ) :
          ofSeries k typeA1A1 t) :=
  antipode_antipode_eq_conj k typeA1A1 t _ (K_zero_mul_K_one_mul_E k t)
    (K_zero_mul_K_one_mul_F k t) (K_zero_mul_K_one_mul_H k t) x

/-- The antipode of `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h`, the constant family `1`, is not an
involution: `S²(E) ≠ E`. -/
theorem antipode_not_involutive :
    antipode ℚ (CartanDatum.typeA 1) (fun _ => 1)
        (antipode ℚ (CartanDatum.typeA 1) (fun _ => 1)
          (E ℚ (CartanDatum.typeA 1) (fun _ => 1) 0)) ≠
      E ℚ (CartanDatum.typeA 1) (fun _ => 1) 0 :=
  UhB.antipode_antipode_E_ne

/-- The square of the antipode fixes `E_i` when the parameter of the component of `i` is
`0`. -/
theorem antipode_antipode_E_of_eq_zero {i : I} (h : t (C.component i) = 0) :
    antipode k C t (antipode k C t (E k C t i)) = E k C t i := by
  have hK : K k C t i = 1 := Units.ext (K_eq_one_of_eq_zero k C t h)
  rw [antipode_antipode_E, hK, inv_one, Units.val_one, one_mul, mul_one]

/-- In type `A₁ × A₁` over `ℚ` the square of the antipode moves `E_i` when the parameter of the
component of `i` has a constant term, whatever the other parameter. -/
theorem antipode_antipode_E_ne (t : typeA1A1.Component → ℚ⟦X⟧) (i : Fin 2)
    (h : constantCoeff (t (typeA1A1.component i)) ≠ 0) :
    antipode ℚ typeA1A1 t (antipode ℚ typeA1A1 t (E ℚ typeA1A1 t i)) ≠
      E ℚ typeA1A1 t i := by
  rw [antipode_antipode_E]
  exact K_inv_mul_E_mul_K_ne ℚ t i (mul_ne_zero two_ne_zero h)

/-- The two components are deformed separately: in type `A₁ × A₁` over `ℚ` there is a family of
parameters for which the square of the antipode fixes `E_0` and moves `E_1`. -/
theorem exists_antipode_antipode_E :
    ∃ t : typeA1A1.Component → ℚ⟦X⟧,
      antipode ℚ typeA1A1 t (antipode ℚ typeA1A1 t (E ℚ typeA1A1 t 0)) =
        E ℚ typeA1A1 t 0 ∧
      antipode ℚ typeA1A1 t (antipode ℚ typeA1A1 t (E ℚ typeA1A1 t 1)) ≠
        E ℚ typeA1A1 t 1 := by
  obtain ⟨t, h0, h1⟩ := typeA1A1_exists_family (0 : ℚ⟦X⟧) 1
  refine ⟨t, antipode_antipode_E_of_eq_zero ℚ typeA1A1 t h0, antipode_antipode_E_ne t 1 ?_⟩
  rw [h1, map_one]
  exact one_ne_zero

end Antipode

end UhComp.ofSeries

/-! ### The structure maps on the algebra of an invariant form -/

namespace UhComp

open PowerSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  (B : C.InvariantForm k)

section Comul

/-- The coproduct on the generators of the algebra of an invariant form, the formulas of Habiro
and Lê: `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i`, `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i` and
`Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`, with `K_i = e^{h (α_i, α_i) H_i / 4}`. -/
theorem comul_generators (i : I) :
    comul k C B (genE k C B i) =
        Hadic.tmul k (genE k C B i) 1 +
          Hadic.tmul k (genK k C B i : UhComp k C B) (genE k C B i) ∧
      comul k C B (genF k C B i) =
        Hadic.tmul k (genF k C B i)
            (((genK k C B i)⁻¹ : (UhComp k C B)ˣ) : UhComp k C B) +
          Hadic.tmul k 1 (genF k C B i) ∧
      comul k C B (genH k C B i) =
        Hadic.tmul k (genH k C B i) 1 + Hadic.tmul k 1 (genH k C B i) :=
  ⟨ofSeries.comul_E_eq k C (C.formConstant k B) i,
    ofSeries.comul_F_eq k C (C.formConstant k B) i,
    ofSeries.comul_H_eq k C (C.formConstant k B) i⟩

/-- The elements `K_i` of the algebra of an invariant form are group-like:
`Δ(K_i) = K_i ⊗̂ K_i`. -/
theorem comul_genK (i : I) :
    comul k C B (genK k C B i : UhComp k C B) =
      Hadic.tmul k (genK k C B i : UhComp k C B)
        (genK k C B i : UhComp k C B) :=
  ofSeries.comul_K_eq k C (C.formConstant k B) i

/-- The coproduct in the convention of Lyubashenko, with `K_i` inverted: in terms of the unit
`L = e^{-h (α_i, α_i) H_i / 4}` the formulas are `Δ(E_i) = E_i ⊗̂ 1 + L⁻¹ ⊗̂ E_i` and
`Δ(F_i) = F_i ⊗̂ L + 1 ⊗̂ F_i`; for the negative form `(α_i, α_j) = -2 d_i a_ij` it is his
`K_i = e^{h d_i H_i}`. -/
theorem comul_inv_genK (i : I) :
    ∃ L : (UhComp k C B)ˣ,
      (L : UhComp k C B) =
        Hadic.exp k ((X * PowerSeries.C (-(algebraMap ℚ k 4⁻¹ * B.1 i i)) : k⟦X⟧) •
          genH k C B i) ∧
      comul k C B (genE k C B i) =
        Hadic.tmul k (genE k C B i) 1 +
          Hadic.tmul k ((L⁻¹ : (UhComp k C B)ˣ) : UhComp k C B) (genE k C B i) ∧
      comul k C B (genF k C B i) =
        Hadic.tmul k (genF k C B i) (L : UhComp k C B) +
          Hadic.tmul k 1 (genF k C B i) := by
  have key : ∀ (t' s : C.Component → k⟦X⟧), s = -t' →
      ∃ L : (ofSeries k C s)ˣ,
        (L : ofSeries k C s) =
          Hadic.exp k ((X * (C.d i • t' (C.component i)) : k⟦X⟧) • ofSeries.H k C s i) ∧
        ofSeries.comul k C s (ofSeries.E k C s i) =
          Hadic.tmul k (ofSeries.E k C s i) 1 +
            Hadic.tmul k ((L⁻¹ : (ofSeries k C s)ˣ) : ofSeries k C s) (ofSeries.E k C s i) ∧
        ofSeries.comul k C s (ofSeries.F k C s i) =
          Hadic.tmul k (ofSeries.F k C s i) (L : ofSeries k C s) +
            Hadic.tmul k 1 (ofSeries.F k C s i) := by
    rintro t' s rfl
    obtain ⟨L, hL, hE, hF⟩ := ofSeries.comul_neg_eq k C t' i
    exact ⟨L, by rw [hL, UhB.cartanEval_exp_eq_exp], hE, hF⟩
  obtain ⟨L, hL, hE, hF⟩ := key (-(C.formConstant k B)) (C.formConstant k B) (neg_neg _).symm
  rw [Pi.neg_apply, smul_neg,
    CartanDatum.nsmul_family_of_form k C (C.formConstant k B) B (fun _ => rfl), ← map_neg] at hL
  exact ⟨L, hL, hE, hF⟩

/-- Not cocommutative, and each simple factor with its own form: in type `A₁ × A₁` over `ℚ`
the flip of the completed tensor square moves `Δ(E_i)` for both vertices, whatever the form. -/
theorem completedTensorComm_comul_genE_ne (B : CartanDatum.typeA1A1.InvariantForm ℚ)
    (i : Fin 2) :
    Hadic.completedTensorComm ℚ _ _
        (comul ℚ CartanDatum.typeA1A1 B (genE ℚ CartanDatum.typeA1A1 B i)) ≠
      comul ℚ CartanDatum.typeA1A1 B (genE ℚ CartanDatum.typeA1A1 B i) := by
  refine ofSeries.completedTensorComm_comul_E_ne (CartanDatum.typeA1A1.formConstant ℚ B) i ?_
  obtain ⟨c, hc, hct⟩ := CartanDatum.exists_isUnit_eq_C_of_form ℚ CartanDatum.typeA1A1
    (CartanDatum.typeA1A1.formConstant ℚ B) B (fun _ => rfl)
    (CartanDatum.typeA1A1.component i)
  rw [hct, constantCoeff_C]
  exact hc.ne_zero

/-- One simple factor, the case of the source: for the inner product `(α_i, α_j) = 2 c d_i a_ij`,
for `c = 1/2` that of Habiro and Lê, the coproduct is the coproduct of `UhB k C c`. -/
theorem comul_heq_uhB (c : k)
    (hc : ∀ i j, B.1 i j = 2 * c * (C.d i : k) * (C.cartan i j : k)) :
    HEq (comul k C B) (UhB.comul k C (PowerSeries.C c)) := by
  have key : ∀ t : C.Component → k⟦X⟧, t = (fun _ => PowerSeries.C c) →
      HEq (ofSeries.comul k C t) (UhB.comul k C (PowerSeries.C c)) := by
    rintro _ rfl
    exact heq_of_eq (ofSeries.comul_const k C (PowerSeries.C c))
  exact key _ (funext fun κ => CartanDatum.family_eq_C_of_form_eq k C (C.formConstant k B) B
    (fun _ => rfl) c hc κ)

end Comul

section Antipode

/-- The antipode on the generators of the algebra of an invariant form, the formulas of Habiro
and Lê: `S(E_i) = -K_i⁻¹ E_i`, `S(F_i) = -F_i K_i` and `S(H_i) = -H_i`, with
`K_i = e^{h (α_i, α_i) H_i / 4}`. -/
theorem antipode_generators (i : I) :
    antipode k C B (genE k C B i) =
        -((((genK k C B i)⁻¹ : (UhComp k C B)ˣ) : UhComp k C B) *
          genE k C B i) ∧
      antipode k C B (genF k C B i) =
        -(genF k C B i * (genK k C B i : UhComp k C B)) ∧
      antipode k C B (genH k C B i) = -genH k C B i :=
  ⟨ofSeries.antipode_E_eq k C (C.formConstant k B) i,
    ofSeries.antipode_F_eq k C (C.formConstant k B) i,
    ofSeries.antipode_H_eq k C (C.formConstant k B) i⟩

/-- The square of the antipode multiplies `E_i` by `v_i⁻²` and `F_i` by `v_i²`, where
`v_i = e^{h (α_i, α_i) / 4}`. -/
theorem antipode_antipode_smul (i : I) :
    antipode k C B (antipode k C B (genE k C B i)) =
        ((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i)) ^ (-2 : ℤ) : (k⟦X⟧)ˣ) :
          k⟦X⟧) • genE k C B i ∧
      antipode k C B (antipode k C B (genF k C B i)) =
        ((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i)) ^ (2 : ℤ) : (k⟦X⟧)ˣ) :
          k⟦X⟧) • genF k C B i := by
  have h := ofSeries.antipode_antipode_E_F_smul k C (C.formConstant k B) i
  rw [CartanDatum.q_family_pow k C (C.formConstant k B) B (fun _ => rfl)] at h
  exact h

/-- Not an involution, and each simple factor with its own form: in type `A₁ × A₁` over `ℚ` the
square of the antipode moves `E_i` for both vertices, whatever the form. -/
theorem antipode_antipode_genE_ne (B : CartanDatum.typeA1A1.InvariantForm ℚ)
    (i : Fin 2) :
    antipode ℚ CartanDatum.typeA1A1 B (antipode ℚ CartanDatum.typeA1A1 B
        (genE ℚ CartanDatum.typeA1A1 B i)) ≠ genE ℚ CartanDatum.typeA1A1 B i := by
  refine ofSeries.antipode_antipode_E_ne (CartanDatum.typeA1A1.formConstant ℚ B) i ?_
  obtain ⟨c, hc, hct⟩ := CartanDatum.exists_isUnit_eq_C_of_form ℚ CartanDatum.typeA1A1
    (CartanDatum.typeA1A1.formConstant ℚ B) B (fun _ => rfl)
    (CartanDatum.typeA1A1.component i)
  rw [hct, constantCoeff_C]
  exact hc.ne_zero

/-- The square of the antipode reads off the square length of the simple root `α_i`, and no
other: in type `A₁ × A₁` over `ℚ` it multiplies `E_i` by `e^{-2 a h}` exactly when
`(α_i, α_i) = 4 a`. -/
theorem antipode_antipode_genE_eq_smul_iff (B : CartanDatum.typeA1A1.InvariantForm ℚ)
    (i : Fin 2) (a : ℚ) :
    antipode ℚ CartanDatum.typeA1A1 B (antipode ℚ CartanDatum.typeA1A1 B
        (genE ℚ CartanDatum.typeA1A1 B i)) =
        ((UhB.q ℚ (PowerSeries.C a) ^ (-2 : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) •
          genE ℚ CartanDatum.typeA1A1 B i ↔
      B.1 i i = 4 * a := by
  have ht' : CartanDatum.typeA1A1.formConstant ℚ B (CartanDatum.typeA1A1.component i) =
      PowerSeries.C (4⁻¹ * B.1 i i) := by
    have h := CartanDatum.nsmul_family_of_form ℚ CartanDatum.typeA1A1
      (CartanDatum.typeA1A1.formConstant ℚ B) B (fun _ => rfl) i
    rwa [CartanDatum.typeA1A1_d, one_smul, Algebra.algebraMap_self, RingHom.id_apply] at h
  have hB : B.1 i i = 4 * a ↔ 4⁻¹ * B.1 i i = a := by
    constructor
    · rintro h
      rw [h]
      ring
    · rintro rfl
      ring
  show ofSeries.antipode ℚ CartanDatum.typeA1A1 (CartanDatum.typeA1A1.formConstant ℚ B)
      (ofSeries.antipode ℚ CartanDatum.typeA1A1 (CartanDatum.typeA1A1.formConstant ℚ B)
        (ofSeries.E ℚ CartanDatum.typeA1A1 (CartanDatum.typeA1A1.formConstant ℚ B) i)) =
      ((UhB.q ℚ (PowerSeries.C a) ^ (-2 : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) •
        ofSeries.E ℚ CartanDatum.typeA1A1 (CartanDatum.typeA1A1.formConstant ℚ B) i ↔ _
  rw [hB, ofSeries.antipode_antipode_E, ofSeries.K_inv_mul_E_mul_K,
    CartanDatum.typeA1A1_d, pow_one, ht']
  constructor
  · intro h
    have h1 := ofSeries.eq_one_of_smul_E_eq ℚ (CartanDatum.typeA1A1.formConstant ℚ B) i
      (c := ((UhB.q ℚ (PowerSeries.C (4⁻¹ * B.1 i i)) ^ (-2 : ℤ) :
        (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) - ((UhB.q ℚ (PowerSeries.C a) ^ (-2 : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) + 1)
      (by rw [add_smul, sub_smul, h, sub_self, zero_add, one_smul])
    have h2 := congrArg (coeff 1) h1
    rw [map_add, map_sub, UhB.coeff_one_q_zpow, UhB.coeff_one_q_zpow, constantCoeff_C,
      constantCoeff_C, add_eq_right, sub_eq_zero] at h2
    exact mul_left_cancel₀ (by norm_num) h2
  · intro h
    rw [h]

/-- One simple factor, the case of the source: for the inner product `(α_i, α_j) = 2 c d_i a_ij`,
for `c = 1/2` that of Habiro and Lê, the antipode is the antipode of `UhB k C c`. -/
theorem antipode_heq_uhB (c : k)
    (hc : ∀ i j, B.1 i j = 2 * c * (C.d i : k) * (C.cartan i j : k)) :
    HEq (antipode k C B) (UhB.antipode k C (PowerSeries.C c)) := by
  have key : ∀ t : C.Component → k⟦X⟧, t = (fun _ => PowerSeries.C c) →
      HEq (ofSeries.antipode k C t) (UhB.antipode k C (PowerSeries.C c)) := by
    rintro _ rfl
    exact heq_of_eq (ofSeries.antipode_const k C (PowerSeries.C c))
  exact key _ (funext fun κ => CartanDatum.family_eq_C_of_form_eq k C (C.formConstant k B) B
    (fun _ => rfl) c hc κ)

end Antipode

section Source

/-- The coproduct and the antipode of the algebra of an invariant form make it, with a counit, a
topological Hopf algebra: bialgebra axioms, antipode axiom, bijectivity. -/
theorem exists_isBialgebra_isAntipode :
    ∃ ε : UhComp k C B →ₐ[k⟦X⟧] k⟦X⟧,
      Hadic.IsBialgebra k (comul k C B) ε ∧
        Hadic.IsAntipode k (comul k C B) ε (antipode k C B) :=
  ⟨ofSeries.counit k C (C.formConstant k B),
    ofSeries.isBialgebra k C (C.formConstant k B),
    ofSeries.isAntipode_antipode k C (C.formConstant k B)⟩

/-- The coproduct is the only algebra map to the completed tensor square with these values on
`E_i`, `F_i`, `H_i`. -/
theorem algHom_eq_comul_of_generators
    (φ : UhComp k C B →ₐ[k⟦X⟧] Hadic.completedTensor k (UhComp k C B) (UhComp k C B))
    (hE : ∀ i, φ (genE k C B i) = Hadic.tmul k (genE k C B i) 1 +
      Hadic.tmul k (genK k C B i : UhComp k C B) (genE k C B i))
    (hF : ∀ i, φ (genF k C B i) =
      Hadic.tmul k (genF k C B i) (((genK k C B i)⁻¹ : (UhComp k C B)ˣ) : UhComp k C B) +
        Hadic.tmul k 1 (genF k C B i))
    (hH : ∀ i, φ (genH k C B i) =
      Hadic.tmul k (genH k C B i) 1 + Hadic.tmul k 1 (genH k C B i)) :
    φ = comul k C B :=
  ofSeries.eq_comul k C (C.formConstant k B) φ hE hF hH

/-- The antipode is the only linear map that fixes `1`, reverses products and has these values
on `E_i`, `F_i`, `H_i`. -/
theorem linearMap_eq_antipode_of_generators (S : UhComp k C B →ₗ[k⟦X⟧] UhComp k C B)
    (h1 : S 1 = 1) (hmul : ∀ x y, S (x * y) = S y * S x)
    (hE : ∀ i, S (genE k C B i) =
      -((((genK k C B i)⁻¹ : (UhComp k C B)ˣ) : UhComp k C B) * genE k C B i))
    (hF : ∀ i, S (genF k C B i) = -(genF k C B i * (genK k C B i : UhComp k C B)))
    (hH : ∀ i, S (genH k C B i) = -genH k C B i) : S = antipode k C B :=
  ofSeries.eq_antipode k C (C.formConstant k B) S h1 hmul hE hF hH

/-- The formulas of Habiro and Lê in their own generators: for
`H_α = ((α_i, α_i) / 2) H_i` one has `K_α = exp(h H_α / 2)`,
`Δ(H_α) = H_α ⊗̂ 1 + 1 ⊗̂ H_α` and `S(H_α) = -H_α`. -/
theorem rootGenerator_eq (i : I) :
    (genK k C B i : UhComp k C B) =
        Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) •
          (PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) : k⟦X⟧) • genH k C B i) ∧
      comul k C B ((PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) : k⟦X⟧) • genH k C B i) =
        Hadic.tmul k ((PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) : k⟦X⟧) • genH k C B i) 1 +
          Hadic.tmul k 1
            ((PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) : k⟦X⟧) • genH k C B i) ∧
      antipode k C B ((PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) : k⟦X⟧) • genH k C B i) =
        -((PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) : k⟦X⟧) • genH k C B i) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ofSeries.K_eq_cartanEval k C (C.formConstant k B) i
    rw [UhB.cartanEval_exp_eq_exp,
      CartanDatum.nsmul_family_of_form k C (C.formConstant k B) B (fun _ => rfl)] at h
    rw [smul_smul, mul_assoc X, ← map_mul, ← mul_assoc (algebraMap ℚ k 2⁻¹), ← map_mul,
      show (2⁻¹ : ℚ) * 2⁻¹ = 4⁻¹ by norm_num]
    exact h
  · rw [map_smul, (comul_generators k C B i).2.2, smul_add, Hadic.smul_tmul, Hadic.tmul_smul]
  · rw [map_smul, (antipode_generators k C B i).2.2, smul_neg]

/-- For a family of parameters equal to `s` on every component the structure maps are those of
`UhB k C s`, under an isomorphism matching the generators. -/
theorem exists_algEquiv_comul_antipode_of_const (t : C.Component → k⟦X⟧) (s : k⟦X⟧)
    (h : ∀ κ, t κ = s) :
    ∃ φ : ofSeries k C t ≃ₐ[k⟦X⟧] UhB k C s,
      (∀ i, φ (ofSeries.E k C t i) = UhB.E k C s i ∧ φ (ofSeries.F k C t i) = UhB.F k C s i ∧
        φ (ofSeries.H k C t i) = UhB.H k C s i) ∧
      (∀ x, UhB.comul k C s (φ x) =
        Hadic.completedTensorMap k φ.toAlgHom φ.toAlgHom (ofSeries.comul k C t x)) ∧
      ∀ x, UhB.antipode k C s (φ x) = φ (ofSeries.antipode k C t x) := by
  obtain rfl : t = fun _ => s := funext h
  refine ⟨AlgEquiv.refl, fun i => ⟨rfl, rfl, rfl⟩, fun x => ?_, fun x => rfl⟩
  have e : ofSeries.comul k C (fun _ => s) = UhB.comul k C s := rfl
  rw [e]
  change _ = Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ _) (AlgHom.id k⟦X⟧ _) _
  rw [Hadic.completedTensorMap, Algebra.TensorProduct.map_id, Hadic.completionMap_id]
  rfl

/-- The case of the source: there is an invariant form with `(α_i, α_j) = d_i a_ij`, which is
`2` on short roots for the least symmetrizer, and for every such form the coproduct and the
antipode are those of `U_h(𝔤)` at `v = e^{h/2}`, that is of `UhB k C (1/2)`, under an isomorphism
that matches the generators. -/
theorem exists_form_comul_antipode_eq_uhB_half :
    (∃ B : C.InvariantForm k, ∀ i j, B.1 i j = (C.d i : k) * (C.cartan i j : k)) ∧
      ∀ B : C.InvariantForm k, (∀ i j, B.1 i j = (C.d i : k) * (C.cartan i j : k)) →
        ∃ φ : UhComp k C B ≃ₐ[k⟦X⟧] UhB k C (PowerSeries.C (algebraMap ℚ k 2⁻¹)),
          (∀ i, φ (genE k C B i) = UhB.E k C _ i ∧ φ (genF k C B i) = UhB.F k C _ i ∧
            φ (genH k C B i) = UhB.H k C _ i) ∧
          (∀ x, UhB.comul k C _ (φ x) =
            Hadic.completedTensorMap k φ.toAlgHom φ.toAlgHom (comul k C B x)) ∧
          ∀ x, UhB.antipode k C _ (φ x) = φ (antipode k C B x) := by
  have h2 : 2 * algebraMap ℚ k 2⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  refine ⟨?_, fun B hB => ?_⟩
  · have hu : IsUnit (algebraMap ℚ k 2⁻¹) := (IsUnit.mk0 _ (inv_ne_zero two_ne_zero)).map _
    exact ⟨CartanDatum.formOfScale k C fun _ => hu.unit, fun i j => by
      rw [CartanDatum.formOfScale_const_apply, IsUnit.unit_spec, h2, one_mul]⟩
  · exact exists_algEquiv_comul_antipode_of_const k C (C.formConstant k B) _ fun κ =>
      CartanDatum.family_eq_C_of_form_eq k C (C.formConstant k B) B (fun _ => rfl)
        (algebraMap ℚ k 2⁻¹) (fun i j => by rw [hB, h2, one_mul]) κ

end Source

end UhComp

end QuantumGroup
