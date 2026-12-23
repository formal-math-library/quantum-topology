/-
Tests for the standard pivotal structure of `Rep_q(G)` and the exponents of its twist.
-/
import Canon.Published3.QuantumGroup.StandardPivotal
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiRRankOne
import Canon.QuantumGroup.LusztigRepDual.Sanity
import Canon.QuantumGroup.LusztigRepRibbon.Sanity

/-!
# Tests for the standard pivotal structure

* The character `q ^ (2ρ, x)`: it is `q ^ (α_i, α_i)` at a simple root, it is the action of `K_2ρ`
  on the vectors of weight `x`, and it is `q ^ B (x, 2ρ)` for the form of every ribbon structure.
  For `SL₂` it is `q ^ x`, and at the first fundamental weight of `SL₃` it is `q ^ 2`.
* The pivotal structure is `v ↦ (f ↦ f (K_2ρ v))`, and the dimension of the vector representation of
  `SL₂` is `q + q⁻¹`.
* The twist of the ribbon category `Rep_q(G)` multiplies highest weight vectors of weight `x` by the
  power of `q ^ (1/d)` with the exponent `twistExponent D x`, up to the sign of `φ`.  For `SL₂` and
  `d = 2` the exponent is `x (x + 2)`.
-/

noncomputable section

namespace Published3.QuantumGroup.StandardPivotalSanity

universe u

open _root_.QuantumGroup CategoryTheory MonoidalCategory TensorProduct ReductiveDatum LusztigRep

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) {k : Type u} [CommRing k] (q : kˣ)

/-- Value: at a simple root the character is `q ^ (α_i, α_i)`, where `(α_i, α_i) = 2 d_i`. -/
theorem twoRhoCharacter_root (i : I) :
    twoRhoCharacter G q (G.root i) = q ^ (2 * (G.cartan.d i : ℤ)) :=
  congrArg (q ^ ·) (G.twoRhoCoweight_root i)

variable {G q}

/-- Property: the element `K_2ρ` of the quantum group multiplies the vectors of weight `x` of every
object of `Rep_q(G)` by `q ^ (2ρ, x)`. -/
theorem K_twoRho_apply (V : LusztigRep G k q) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.ρ (RestrictedUq.K G.latticeDatum k q G.twoRhoCoweight) v =
      (twoRhoCharacter G q x : k) • v :=
  V.K_apply _ x v hv

/-- Property: conjugation by `K_2ρ` is the square of the antipode. -/
theorem antipode_antipode (a : RestrictedUq G.latticeDatum k q) :
    RestrictedUq.antipodeHom G.latticeDatum k q
        (RestrictedUq.antipodeHom G.latticeDatum k q a).unop =
      MulOpposite.op (RestrictedUq.K G.latticeDatum k q G.twoRhoCoweight * a *
        RestrictedUq.K G.latticeDatum k q (-G.twoRhoCoweight)) :=
  RestrictedUq.antipodeHom_antipodeHom _ k q _ (fun i => G.twoRhoCoweight_root i) a

/-- Link: for the form `B` of every ribbon structure of `Rep_q(G)` the character is
`q ^ B (x, 2ρ)`. -/
theorem bicharacter_twoRho (D : RibbonDatum G k q) (x : Λ) :
    D.bicharacter x G.twoRho = twoRhoCharacter G q x := by
  rw [RibbonDatum.bicharacter, ReductiveDatum.twoRho, map_sum]
  have h : ∑ i, D.form x (G.cartan.twoRho i • G.root i) = D.denom * G.twoRhoCoweight x := by
    rw [G.twoRhoCoweight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, D.form_root, rootPairing, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [h, zpow_mul, D.qRoot_zpow]
  rfl

/-! ### The pivotal structure -/

/-- Value: the isomorphism from `V` to its double dual sends `v` to the functional
`f ↦ f (K_2ρ v)`. -/
theorem pivotalIso_apply (V : FreeLusztigRep G k q) (v : V.obj.V) (f : Module.Dual k V.obj.V) :
    (show Module.Dual k (Module.Dual k V.obj.V) from
        ((standardPivotal G k q).pivotalIso V).hom.hom.1 v) f =
      f (V.obj.ρ (RestrictedUq.K G.latticeDatum k q G.twoRhoCoweight) v) := by
  have h : V.obj.pivot 0 = V.obj.ρ (RestrictedUq.K G.latticeDatum k q G.twoRhoCoweight) := by
    rw [V.obj.rho_K_eq_scale, LusztigRep.pivot]
    refine congrArg V.obj.scale (funext fun x => ?_)
    rw [pivotUnit, weightSign, AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero, one_mul]
  rw [← h]
  rfl

/-- Value: on the vectors of weight `x` the isomorphism is `v ↦ (f ↦ q ^ (2ρ, x) f v)`. -/
theorem pivotalIso_apply_of_mem (V : FreeLusztigRep G k q) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) (f : Module.Dual k V.obj.V) :
    (show Module.Dual k (Module.Dual k V.obj.V) from
        ((standardPivotal G k q).pivotalIso V).hom.hom.1 v) f =
      (twoRhoCharacter G q x : k) * f v := by
  rw [pivotalIso_apply, K_twoRho_apply V.obj hv, map_smul, smul_eq_mul]

/-! ### The twist -/

/-- The exponent is `(x, x) + (2ρ, x)`. -/
theorem twistExponent_eq (D : RibbonDatum G k q) (x : Λ) :
    twistExponent D x = D.form x x + D.form G.twoRho x := by
  rw [twistExponent, map_add, D.form_symm x G.twoRho]

end General

section Laurent

open scoped LaurentPolynomial

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}

/-- Property: the twist of the ribbon category `Rep_q(G)` multiplies a highest weight vector of
weight `x` by the power of `q ^ (1/d)` with the exponent `twistExponent D x`, up to the sign of the
homomorphism `φ : Λ → ℤ/2` of the data. -/
theorem twist_apply (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (V : FreeLusztigRep G ℤ[T;T⁻¹] q) {x : Λ}
    {v : V.obj.V} (hv : v ∈ V.obj.weight x)
    (h : ∀ (i : I) (n : ℕ), n ≠ 0 →
      V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q i n) v = 0) :
    ((D.laurentRibbon hD).twist.hom.app V).hom.1 v =
      (((-1) ^ (D.parity x).val * D.qRoot ^ twistExponent D x : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • v :=
  D.laurentRibbon_twist_apply hD V hv h

end Laurent

/-! ### Examples -/

section Examples

variable {k : Type u} [CommRing k] (q : kˣ)

/-- Value: for `SL₂`, with weight lattice `ℤ`, the character is `x ↦ q ^ x`. -/
theorem sl2_twoRhoCharacter (x : ℤ) : twoRhoCharacter sl2 q x = q ^ x := by
  have h : sl2.twoRhoCoweight 1 = 1 := by
    have h2 : sl2.twoRhoCoweight 2 = 2 := sl2.twoRhoCoweight_root 0
    have h1 := map_add sl2.twoRhoCoweight 1 1
    rw [one_add_one_eq_two, h2] at h1
    omega
  change q ^ sl2.twoRhoCoweight x = q ^ x
  rw [← mul_one x, ← smul_eq_mul, map_zsmul, h]

/-- Value: at the first fundamental weight of `SL₃` and `q = 2` the character is `4 = q ^ 2`. -/
theorem sl3_twoRhoCharacter :
    (twoRhoCharacter sl3 (Units.mk0 (2 : ℚ) two_ne_zero) ![1, 0] : ℚ) = 4 := by
  have h0 := sl3.twoRhoCoweight_root 0
  have h1 := sl3.twoRhoCoweight_root 1
  have h : sl3.twoRhoCoweight ![1, 0] = 2 := by
    have e : (3 : ℤ) • (![1, 0] : Fin 2 → ℤ) = 2 • sl3.root 0 + sl3.root 1 := by decide
    have := congrArg sl3.twoRhoCoweight e
    rw [map_zsmul, map_add, map_nsmul, h0, h1] at this
    have hd : ∀ i, sl3.cartan.d i = 1 := by decide
    simp only [hd, smul_eq_mul, nsmul_eq_mul] at this
    omega
  change (((Units.mk0 (2 : ℚ) two_ne_zero) ^ sl3.twoRhoCoweight ![1, 0] : ℚˣ) : ℚ) = 4
  rw [h]
  norm_num

/-- Value: for `SL₂` and `q = 2` the isomorphism from an object to its double dual sends a vector
`v` of weight `1` to the functional `f ↦ 2 f v`. -/
theorem sl2_pivotalIso_apply (V : FreeLusztigRep sl2 ℚ (Units.mk0 (2 : ℚ) two_ne_zero))
    {v : V.obj.V} (hv : v ∈ V.obj.weight 1) (f : Module.Dual ℚ V.obj.V) :
    (show Module.Dual ℚ (Module.Dual ℚ V.obj.V) from
      ((standardPivotal sl2 ℚ _).pivotalIso V).hom.hom.1 v) f = 2 * f v := by
  rw [pivotalIso_apply_of_mem V hv, sl2_twoRhoCharacter, zpow_one, Units.val_mk0]

/-- Value: for `SL₂` and `d = 2`, with the form `x y / 2`, the exponent is `x (x + 2)`, the exponent
of `q ^ (1/2)`. -/
theorem sl2_twistExponent (s : kˣ) (x : ℤ) : twistExponent (sl2RibbonDatum k s) x = x * (x + 2) :=
  congrArg (fun y => x * (x + y)) sl2_sum_twoRho_smul_root

/-- Value: the twist of the vector representation of `SL₂` has the exponent `3`. -/
theorem sl2_twistExponent_one : twistExponent (sl2RibbonDatum ℚ 1) 1 = 3 :=
  sl2_twistExponent 1 1

open DualSanity in
/-- Value: the dimension of the vector representation of `SL₂`, the trace of `K_2ρ`, is
`q + q⁻¹`. -/
theorem dim_vectorRep :
    letI := standardPivotal sl2 k q
    (PivotalCategoryB.rightTrace (𝟙 (vectorRep k q))).hom.1 (1 : k) =
      (q : k) + ((q⁻¹ : kˣ) : k) := by
  let _ := standardPivotal sl2 k q
  have h0 : (Pi.single 0 1 : Fin 2 → k) ∈ sl2.weylDegree k 1 1 1 :=
    sl2.single_mem_weylDegree k 1 1 0 1
  have h1 : (Pi.single 1 1 : Fin 2 → k) ∈ sl2.weylDegree k 1 1 (-1) :=
    sl2.single_mem_weylDegree k 1 1 1 1
  have hp (a : Fin 2) : (LinearMap.proj a : Module.Dual k (Fin 2 → k)) (Pi.single a 1) = 1 :=
    Pi.single_eq_same (M := fun _ => k) a 1
  have e (a : Fin 2) {x : ℤ} (hx : (Pi.single a 1 : Fin 2 → k) ∈ sl2.weylDegree k 1 1 x) :=
    (pivotalIso_apply_of_mem (vectorRep k q) hx (LinearMap.proj a)).trans
      ((congrArg₂ (fun (c : kˣ) (z : k) => (c : k) * z) (sl2_twoRhoCharacter q x) (hp a)).trans
        (mul_one _))
  let T : (vectorRep k q ⊗ (vectorRep k q)ᘁ).obj.V →ₗ[k] k :=
    (ε_ ((vectorRep k q)ᘁ) (((vectorRep k q)ᘁ)ᘁ)).hom.1 ∘ₗ
      ((PivotalCategoryB.pivotalIso (vectorRep k q)).hom ▷ (vectorRep k q)ᘁ).hom.1
  rw [PivotalCategoryB.rightTrace, Category.id_comp]
  refine (congrArg T (coevaluation_vectorRep k q)).trans ((map_add T _ _).trans ?_)
  refine (congrArg₂ (· + ·) (e 0 h0) (e 1 h1)).trans ?_
  rw [zpow_one, zpow_neg_one]

end Examples

end Published3.QuantumGroup.StandardPivotalSanity

end
