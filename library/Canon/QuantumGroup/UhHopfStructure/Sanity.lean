/-
Tests for the Hopf algebra structure of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhHopfStructure
import Canon.QuantumGroup.UhCartan
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.QuantumGroup.UhHopfCop
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for `QuantumGroup.UhB.hopfStructure`

Write `(Δ, ε, S)` for the triple of `hopfStructure k C t`, the value `(hopfStructure k C t).1`
of this element of the type of the triples with the laws `IsHopfStructure`.

* Values: the nine values of `Δ`, `ε`, `S` on the generators `E_i`, `F_i`, `H_i`; the same values
  on the Cartan elements `H_α = d_i • H_i` of the simple roots, the normalisation of the source;
  for `U_h(𝔰𝔩₂)` they are the formulas of the example of the source.
* The source's case: over `ℂ` at `t = 1/2` the element `K_i` in these formulas is
  `exp(h H_α / 2)`.
* Kind: `S` sends `1` to `1` and reverses products; the three maps commute with multiplication by
  `h^n`, so they are continuous for the `h`-adic topologies.
* Laws: the laws `IsHopfStructure` are the axioms `Hadic.IsAntipode` of a topological Hopf
  algebra, from which the anti-homomorphism law follows; for `(Δ, ε, S)` they are written out:
  `Δ` is coassociative, the two counit axioms, the two antipode axioms, `S` is bijective.
* Uniqueness: a triple of maps of the same kinds with the nine values is `(Δ, ε, S)`; a triple
  with the laws whose coproduct has the three values of `Δ` is `(Δ, ε, S)`.
* Properties: the elements `K_i` are group-like, `ε(K_i) = 1`, `S(K_i) = K_i⁻¹`.
* Failures: for `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` the triple with the opposite coproduct and the
  triple with the inverse of the antipode do not have the laws, and are not `(Δ, ε, S)`; the
  triple with both changes, the co-opposite structure, has the laws and is not `(Δ, ε, S)`.
* Links: the three components are `comul`, `counit` and `antipode`.
-/

namespace QuantumGroup

namespace UhB

namespace HopfStructureSanity

open PowerSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

section Values

/-- Value. `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i`. -/
theorem comul_E_eq (i : I) : (hopfStructure k C t).1.1 (E k C t i) =
    Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i) :=
  comul_E k C t i

/-- Value. `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`. -/
theorem comul_F_eq (i : I) : (hopfStructure k C t).1.1 (F k C t i) =
    Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
      Hadic.tmul k 1 (F k C t i) :=
  comul_F k C t i

/-- Value. `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`. -/
theorem comul_H_eq (i : I) : (hopfStructure k C t).1.1 (H k C t i) =
    Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i) :=
  comul_H k C t i

/-- Value. `ε(E_i) = ε(F_i) = ε(H_i) = 0`. -/
theorem counit_generators_eq (i : I) : (hopfStructure k C t).1.2.1 (E k C t i) = 0 ∧
    (hopfStructure k C t).1.2.1 (F k C t i) = 0 ∧ (hopfStructure k C t).1.2.1 (H k C t i) = 0 :=
  ⟨counit_E k C t i, counit_F k C t i, counit_H k C t i⟩

/-- Value. `S(E_i) = -K_i⁻¹ E_i`. -/
theorem antipode_E_eq (i : I) : (hopfStructure k C t).1.2.2 (E k C t i) =
    -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) :=
  antipode_E k C t i

/-- Value. `S(F_i) = -F_i K_i`. -/
theorem antipode_F_eq (i : I) : (hopfStructure k C t).1.2.2 (F k C t i) =
    -(F k C t i * (K k C t i : UhB k C t)) :=
  antipode_F k C t i

/-- Value. `S(H_i) = -H_i`. -/
theorem antipode_H_eq (i : I) : (hopfStructure k C t).1.2.2 (H k C t i) = -H k C t i :=
  antipode_H k C t i

/-- The source's normalisation.  On the Cartan element `H_α = d_i • H_i` of the simple root
`α = α_i` the three maps have the values of the source: `Δ(H_α) = H_α ⊗̂ 1 + 1 ⊗̂ H_α`,
`ε(H_α) = 0` and `S(H_α) = -H_α`. -/
theorem simpleRootH_values (i : I) :
    (hopfStructure k C t).1.1 (simpleRootH k C t i) =
        Hadic.tmul k (simpleRootH k C t i) 1 + Hadic.tmul k 1 (simpleRootH k C t i) ∧
      (hopfStructure k C t).1.2.1 (simpleRootH k C t i) = 0 ∧
        (hopfStructure k C t).1.2.2 (simpleRootH k C t i) = -simpleRootH k C t i := by
  refine ⟨?_, ?_, ?_⟩
  · change comul k C t (C.d i • H k C t i) = _
    rw [simpleRootH, ← Nat.cast_smul_eq_nsmul k⟦X⟧ (C.d i) (H k C t i), map_smul, comul_H,
      Hadic.smul_tmul, Hadic.tmul_smul, smul_add]
  · change counit k C t (C.d i • H k C t i) = 0
    rw [map_nsmul, counit_H, nsmul_zero]
  · change antipode k C t (C.d i • H k C t i) = -(C.d i • H k C t i)
    rw [map_nsmul, antipode_H, nsmul_eq_mul, nsmul_eq_mul, mul_neg]

/-- The source's case.  Over the complex numbers at `t = 1/2` the element `K_i` of the formulas
is `exp(h H_α / 2)`, where `H_α = d_i • H_i`. -/
theorem K_eq_exp_half (i : I) :
    (K ℂ C (PowerSeries.C (1 / 2 : ℂ)) i : UhB ℂ C (PowerSeries.C (1 / 2 : ℂ))) =
      Hadic.exp ℂ ((PowerSeries.C (1 / 2 : ℂ) * X : ℂ⟦X⟧) •
        simpleRootH ℂ C (PowerSeries.C (1 / 2 : ℂ)) i) := by
  rw [K_eq_exp, simpleRootH, ← Nat.cast_smul_eq_nsmul ℂ⟦X⟧ (C.d i) (H ℂ C _ i), smul_smul,
    nsmul_eq_mul]
  congr 2
  ring

/-- Example of the source: `U_h(𝔰𝔩₂)`, with one node.  `Δ(E) = E ⊗̂ 1 + K ⊗̂ E`,
`Δ(F) = F ⊗̂ K⁻¹ + 1 ⊗̂ F`, `S(E) = -K⁻¹ E` and `S(F) = -F K`. -/
theorem typeA_one_values :
    (hopfStructure k (CartanDatum.typeA 1) t).1.1 (E k (CartanDatum.typeA 1) t 0) =
        Hadic.tmul k (E k (CartanDatum.typeA 1) t 0) 1 +
          Hadic.tmul k (K k (CartanDatum.typeA 1) t 0 : UhB k (CartanDatum.typeA 1) t)
            (E k (CartanDatum.typeA 1) t 0) ∧
      (hopfStructure k (CartanDatum.typeA 1) t).1.1 (F k (CartanDatum.typeA 1) t 0) =
        Hadic.tmul k (F k (CartanDatum.typeA 1) t 0)
            (((K k (CartanDatum.typeA 1) t 0)⁻¹ : (UhB k (CartanDatum.typeA 1) t)ˣ) :
              UhB k (CartanDatum.typeA 1) t) +
          Hadic.tmul k 1 (F k (CartanDatum.typeA 1) t 0) ∧
      (hopfStructure k (CartanDatum.typeA 1) t).1.2.2 (E k (CartanDatum.typeA 1) t 0) =
        -((((K k (CartanDatum.typeA 1) t 0)⁻¹ : (UhB k (CartanDatum.typeA 1) t)ˣ) :
          UhB k (CartanDatum.typeA 1) t) * E k (CartanDatum.typeA 1) t 0) ∧
      (hopfStructure k (CartanDatum.typeA 1) t).1.2.2 (F k (CartanDatum.typeA 1) t 0) =
        -(F k (CartanDatum.typeA 1) t 0 *
          (K k (CartanDatum.typeA 1) t 0 : UhB k (CartanDatum.typeA 1) t)) :=
  ⟨comul_E k _ t 0, comul_F k _ t 0, antipode_E k _ t 0, antipode_F k _ t 0⟩

end Values

section Kind

/-- `S(1) = 1`. -/
theorem antipode_one_eq : (hopfStructure k C t).1.2.2 1 = 1 :=
  antipode_one k C t

/-- `S` is an anti-homomorphism: it reverses products. -/
theorem antipode_mul_eq (x y : UhB k C t) :
    (hopfStructure k C t).1.2.2 (x * y) =
      (hopfStructure k C t).1.2.2 y * (hopfStructure k C t).1.2.2 x :=
  antipode_mul k C t x y

/-- Continuity.  The three maps commute with multiplication by `h^n`: they carry the multiples of
`h^n` to multiples of `h^n`, and so are continuous for the `h`-adic topologies. -/
theorem map_X_pow_smul (n : ℕ) (x : UhB k C t) :
    (hopfStructure k C t).1.1 ((X : k⟦X⟧) ^ n • x) =
        (X : k⟦X⟧) ^ n • (hopfStructure k C t).1.1 x ∧
      (hopfStructure k C t).1.2.1 ((X : k⟦X⟧) ^ n • x) =
        (X : k⟦X⟧) ^ n * (hopfStructure k C t).1.2.1 x ∧
      (hopfStructure k C t).1.2.2 ((X : k⟦X⟧) ^ n • x) =
        (X : k⟦X⟧) ^ n • (hopfStructure k C t).1.2.2 x :=
  ⟨map_smul _ _ _, map_smul _ _ _, map_smul _ _ _⟩

end Kind

section Unique

/-- Each map is fixed by its values on the generators: a triple of an algebra map to the
completed tensor square, an algebra map to `k⟦X⟧` and a linear map that sends `1` to `1` and
reverses products, with the values of `Δ` and `S` on the generators, is the Hopf structure.  For
the counit no value is needed. -/
theorem eq_hopfStructure
    (Δ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (ε : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) (S : UhB k C t →ₗ[k⟦X⟧] UhB k C t)
    (hE : ∀ i, Δ (E k C t i) =
      Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i))
    (hF : ∀ i, Δ (F k C t i) =
      Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
        Hadic.tmul k 1 (F k C t i))
    (hH : ∀ i, Δ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i))
    (h1 : S 1 = 1) (hmul : ∀ x y, S (x * y) = S y * S x)
    (hSE : ∀ i, S (E k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i))
    (hSF : ∀ i, S (F k C t i) = -(F k C t i * (K k C t i : UhB k C t)))
    (hSH : ∀ i, S (H k C t i) = -H k C t i) :
    (Δ, ε, S) = (hopfStructure k C t).1 :=
  Prod.ext (eq_comul k C t Δ hE hF hH)
    (Prod.ext (eq_counit k C t ε) (eq_antipode k C t S h1 hmul hSE hSF hSH))

/-- With the laws, the values of the coproduct are enough: a triple `(Δ', ε', S')` with the laws
`IsHopfStructure` whose coproduct has the three values of `Δ` on the generators is the Hopf
structure.  The antipode axiom gives the values of `S'`. -/
theorem eq_hopfStructure_of_isHopfStructure
    (Δ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (ε : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) (S : UhB k C t →ₗ[k⟦X⟧] UhB k C t)
    (h : IsHopfStructure k C t Δ ε S)
    (hE : ∀ i, Δ (E k C t i) =
      Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i))
    (hF : ∀ i, Δ (F k C t i) =
      Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
        Hadic.tmul k 1 (F k C t i))
    (hH : ∀ i, Δ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) :
    (Δ, ε, S) = (hopfStructure k C t).1 := by
  obtain rfl := eq_comul k C t Δ hE hF hH
  obtain rfl := eq_counit k C t ε
  have hK : ∀ i, S (K k C t i : UhB k C t) = (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
    intro i
    have h0 := h.1.mul_antipode_comul (K k C t i : UhB k C t)
    rw [comul_K, Hadic.mulMap_tmul, LinearMap.id_apply, counit_K, map_one] at h0
    calc S (K k C t i : UhB k C t)
        = S (K k C t i : UhB k C t) * ((K k C t i : UhB k C t) *
            (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) := by rw [Units.mul_inv, mul_one]
      _ = (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by rw [← mul_assoc, h0, one_mul]
  refine Prod.ext rfl (Prod.ext rfl (eq_antipode k C t S h.2.1 h.2.2 (fun i => ?_) (fun i => ?_)
    fun i => ?_))
  · have h0 := h.1.mul_antipode_comul (E k C t i)
    rw [comul_E, map_add, Hadic.mulMap_tmul, Hadic.mulMap_tmul, LinearMap.id_apply,
      LinearMap.id_apply, mul_one, counit_E, map_zero, hK] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · have h0 := h.1.mul_antipode_comul (F k C t i)
    rw [comul_F, map_add, Hadic.mulMap_tmul, Hadic.mulMap_tmul, LinearMap.id_apply,
      LinearMap.id_apply, h.2.1, one_mul, counit_F, map_zero] at h0
    have h2 := congrArg (· * (K k C t i : UhB k C t)) (eq_neg_of_add_eq_zero_left h0)
    simpa only [mul_assoc, Units.inv_mul, mul_one, neg_mul] using h2
  · have h0 := h.1.mul_antipode_comul (H k C t i)
    rw [comul_H, map_add, Hadic.mulMap_tmul, Hadic.mulMap_tmul, LinearMap.id_apply,
      LinearMap.id_apply, h.2.1, one_mul, mul_one, counit_H, map_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0

end Unique

section Laws

/-- The laws are the axioms of a topological Hopf algebra: for every triple, `IsHopfStructure`
holds exactly when `S` is an antipode for `Δ` and `ε`.  The anti-homomorphism law follows from
these axioms. -/
theorem isHopfStructure_iff_isAntipode
    (Δ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (ε : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) (S : UhB k C t →ₗ[k⟦X⟧] UhB k C t) :
    IsHopfStructure k C t Δ ε S ↔ Hadic.IsAntipode k Δ ε S :=
  ⟨fun h => h.1, fun h => ⟨h, h.map_one, h.map_mul⟩⟩

/-- `Δ` is coassociative: the algebra map `α` from `(U ⊗̂ U) ⊗̂ U` to `U ⊗̂ (U ⊗̂ U)` with
`α((a ⊗̂ b) ⊗̂ c) = a ⊗̂ (b ⊗̂ c)` carries `(Δ ⊗̂ id)(Δ(x))` to `(id ⊗̂ Δ)(Δ(x))`. -/
theorem comul_coassoc :
    ∃ α : Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t)) (UhB k C t)
        →ₐ[k⟦X⟧]
          Hadic.completedTensor k (UhB k C t) (Hadic.completedTensor k (UhB k C t) (UhB k C t)),
      (∀ a b c : UhB k C t,
        α (Hadic.tmul k (Hadic.tmul k a b) c) = Hadic.tmul k a (Hadic.tmul k b c)) ∧
      ∀ x : UhB k C t,
        α (Hadic.completedTensorMap k (hopfStructure k C t).1.1 (AlgHom.id k⟦X⟧ (UhB k C t))
            ((hopfStructure k C t).1.1 x)) =
          Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t)) (hopfStructure k C t).1.1
            ((hopfStructure k C t).1.1 x) :=
  ⟨Hadic.completedTensorAssoc k (UhB k C t), Hadic.completedTensorAssoc_tmul k (UhB k C t),
    (comul_isCoassociative k C t).apply k⟩

/-- The counit axioms `(ε ⊗̂ id) ∘ Δ = id = (id ⊗̂ ε) ∘ Δ`: the composites of `Δ` with the algebra
maps `a ⊗̂ b ↦ ε(a) b` and `a ⊗̂ b ↦ ε(b) a` are the identity. -/
theorem counit_comul (x : UhB k C t) :
    Hadic.completionLift k
        ((Algebra.TensorProduct.lid k⟦X⟧ (UhB k C t)).toAlgHom.comp
          (Algebra.TensorProduct.map (hopfStructure k C t).1.2.1 (AlgHom.id k⟦X⟧ (UhB k C t))))
        ((hopfStructure k C t).1.1 x) = x ∧
      Hadic.completionLift k
        ((Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ (UhB k C t)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ (UhB k C t)) (hopfStructure k C t).1.2.1))
        ((hopfStructure k C t).1.1 x) = x :=
  ⟨AlgHom.congr_fun (counitLeft_comp_comul k C t) x,
    AlgHom.congr_fun (counitRight_comp_comul k C t) x⟩

/-- The antipode axioms `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε = m ∘ (id ⊗̂ S) ∘ Δ`: the linear maps
`a ⊗̂ b ↦ S(a) b` and `a ⊗̂ b ↦ a S(b)` send `Δ(x)` to `ε(x) · 1`, for every `x`. -/
theorem antipode_comul (x : UhB k C t) :
    Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ
          TensorProduct.map (hopfStructure k C t).1.2.2 LinearMap.id)
        ((hopfStructure k C t).1.1 x) =
          algebraMap k⟦X⟧ (UhB k C t) ((hopfStructure k C t).1.2.1 x) ∧
      Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ (UhB k C t) ∘ₗ
          TensorProduct.map LinearMap.id (hopfStructure k C t).1.2.2)
        ((hopfStructure k C t).1.1 x) =
          algebraMap k⟦X⟧ (UhB k C t) ((hopfStructure k C t).1.2.1 x) :=
  ⟨antipodeMulLeft_comul k C t x, antipodeMulRight_comul k C t x⟩

/-- The antipode is bijective. -/
theorem antipode_bijective_eq : Function.Bijective (hopfStructure k C t).1.2.2 :=
  antipode_bijective k C t

end Laws

section Properties

/-- The elements `K_i` are group-like, with `ε(K_i) = 1` and `S(K_i) = K_i⁻¹`. -/
theorem K_values (i : I) :
    (hopfStructure k C t).1.1 (K k C t i : UhB k C t) =
        Hadic.tmul k (K k C t i : UhB k C t) (K k C t i : UhB k C t) ∧
      (hopfStructure k C t).1.2.1 (K k C t i : UhB k C t) = 1 ∧
        (hopfStructure k C t).1.2.2 (K k C t i : UhB k C t) =
          (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
  ⟨comul_K k C t i, counit_K k C t i, antipode_K k C t i⟩

end Properties

section Failures

/-- Failure.  For `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` the triple with the opposite coproduct
`τ ∘ Δ`, where `τ` is the flip of the completed tensor square, does not have the laws of a Hopf
structure: the antipode axiom fails at `E`, where `S(1) E + S(E) K = E - K⁻¹ E K` is not `0`. -/
theorem not_isHopfStructure_completedTensorComm_comp :
    ¬ IsHopfStructure ℚ (CartanDatum.typeA 1) 1
      ((Hadic.completedTensorComm ℚ (UhB ℚ (CartanDatum.typeA 1) 1)
        (UhB ℚ (CartanDatum.typeA 1) 1)).comp (hopfStructure ℚ (CartanDatum.typeA 1) 1).1.1)
      (hopfStructure ℚ (CartanDatum.typeA 1) 1).1.2.1
      (hopfStructure ℚ (CartanDatum.typeA 1) 1).1.2.2 := by
  intro h
  have h0 := h.1.mul_antipode_comul (E ℚ (CartanDatum.typeA 1) 1 0)
  change Hadic.mulMap ℚ (antipode ℚ (CartanDatum.typeA 1) 1) LinearMap.id
      (Hadic.completedTensorComm ℚ _ _
        (comul ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0))) =
    algebraMap ℚ⟦X⟧ _ (counit ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0)) at h0
  rw [comul_E, map_add, Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul, map_add,
    Hadic.mulMap_tmul, Hadic.mulMap_tmul, LinearMap.id_apply, LinearMap.id_apply, antipode_one,
    one_mul, antipode_E, counit_E, map_zero, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact K_inv_mul_E_mul_K_ne h0.symm

/-- Failure.  For `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` the triple with the inverse of the antipode
in the place of `S`, an anti-homomorphism of algebras too, does not have the laws of a Hopf
structure: the antipode axiom fails at `E`, where `S⁻¹(E) + S⁻¹(K) E = -E K⁻¹ + K⁻¹ E` is not
`0`. -/
theorem not_isHopfStructure_antipodeInv :
    ¬ IsHopfStructure ℚ (CartanDatum.typeA 1) 1 (hopfStructure ℚ (CartanDatum.typeA 1) 1).1.1
      (hopfStructure ℚ (CartanDatum.typeA 1) 1).1.2.1 (antipodeInv ℚ (CartanDatum.typeA 1) 1) := by
  intro h
  have h0 := h.1.mul_antipode_comul (E ℚ (CartanDatum.typeA 1) 1 0)
  change Hadic.mulMap ℚ (antipodeInv ℚ (CartanDatum.typeA 1) 1) LinearMap.id
      (comul ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0)) =
    algebraMap ℚ⟦X⟧ _ (counit ℚ (CartanDatum.typeA 1) 1 (E ℚ (CartanDatum.typeA 1) 1 0)) at h0
  rw [comul_E, map_add, Hadic.mulMap_tmul, Hadic.mulMap_tmul, LinearMap.id_apply,
    LinearMap.id_apply, mul_one, antipodeInv_E, antipodeInv_K, counit_E, map_zero,
    neg_add_eq_zero] at h0
  apply K_inv_mul_E_mul_K_ne
  rw [← h0, mul_assoc, Units.inv_mul, mul_one]

/-- The laws do not fix the triple: with the opposite coproduct `τ ∘ Δ` and the inverse of the
antipode together, the triple has the laws of a Hopf structure.  It is the structure of the
co-opposite Hopf algebra, with `Δ(E_i) = 1 ⊗̂ E_i + E_i ⊗̂ K_i` and `S(E_i) = -E_i K_i⁻¹`, and
the values on the generators tell it from the Hopf structure. -/
theorem isHopfStructure_completedTensorComm_comp_antipodeInv :
    IsHopfStructure k C t
      ((Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).comp (hopfStructure k C t).1.1)
      (hopfStructure k C t).1.2.1 (antipodeInv k C t) :=
  ⟨isAntipode_antipodeInv_cop k C t, antipodeInv_one k C t, antipodeInv_mul k C t⟩

/-- Failure.  For `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` the triple with the opposite coproduct
`τ ∘ Δ`, where `τ` is the flip of the completed tensor square, is not the triple of the Hopf
structure. -/
theorem completedTensorComm_comp_ne :
    (((Hadic.completedTensorComm ℚ (UhB ℚ (CartanDatum.typeA 1) 1)
          (UhB ℚ (CartanDatum.typeA 1) 1)).comp (hopfStructure ℚ (CartanDatum.typeA 1) 1).1.1,
        (hopfStructure ℚ (CartanDatum.typeA 1) 1).1.2) :
      (UhB ℚ (CartanDatum.typeA 1) 1 →ₐ[ℚ⟦X⟧] Hadic.completedTensor ℚ
          (UhB ℚ (CartanDatum.typeA 1) 1) (UhB ℚ (CartanDatum.typeA 1) 1)) ×
        (UhB ℚ (CartanDatum.typeA 1) 1 →ₐ[ℚ⟦X⟧] ℚ⟦X⟧) ×
          (UhB ℚ (CartanDatum.typeA 1) 1 →ₗ[ℚ⟦X⟧] UhB ℚ (CartanDatum.typeA 1) 1)) ≠
      (hopfStructure ℚ (CartanDatum.typeA 1) 1).1 := fun h =>
  completedTensorComm_comul_E_ne
    (AlgHom.congr_fun (congrArg Prod.fst h) (E ℚ (CartanDatum.typeA 1) 1 0))

/-- Failure.  For `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` the antipode is not an involution:
`S(S(E)) ≠ E`.  So the inverse of `S` is not `S`. -/
theorem antipode_antipode_E_ne_E :
    (hopfStructure ℚ (CartanDatum.typeA 1) 1).1.2.2
        ((hopfStructure ℚ (CartanDatum.typeA 1) 1).1.2.2 (E ℚ (CartanDatum.typeA 1) 1 0)) ≠
      E ℚ (CartanDatum.typeA 1) 1 0 :=
  antipode_antipode_E_ne

end Failures

section Links

/-- Link. The components of the triple of the Hopf structure are the coproduct, the counit and
the antipode of `UhB`. -/
theorem hopfStructure_eq :
    (hopfStructure k C t).1.1 = comul k C t ∧ (hopfStructure k C t).1.2.1 = counit k C t ∧
      (hopfStructure k C t).1.2.2 = antipode k C t :=
  ⟨rfl, rfl, rfl⟩

end Links

end HopfStructureSanity

end UhB

end QuantumGroup
