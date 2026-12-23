import Canon.RingTheory.HopfAlgebra.Spherical
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Algebra.QOscillatorChebyshev
import Canon.Lemmas.Hopf.AntipodeOfAntiHom
import Canon.Lemmas.QuantumGroup.UnrolledClosure
import Canon.Lemmas.QuantumGroup.UnrolledPresentation
import Canon.Lemmas.QuantumSl2Unrolled.FundamentalMatrices
import Canon.Lemmas.RingTheory.HopfAlgebra.GroupAlgebraPivotal
import Canon.QuantumGroup.UnrolledHopf
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Tests for the definitions of `Canon.RingTheory.HopfAlgebra.Spherical`

## Spherical elements (`HopfAlgebra.SphericalSanity`)

* `exists_val_eq_iff`: the definition in the source's own words, for an invertible `w`.
* `exists_val_eq_one_iff`: `w = 1` is spherical exactly for an involutive antipode.
* `exists_val_eq_iff_isSphericalElem`: the elements carrying a spherical structure are those that
  `Hopf.IsSphericalElem` singles out with the coordinate modules `kⁿ`.
* The source's examples in the group algebra `ℚ[ℤ/2]`: `w = 1` and `w = [g]`.
* A pivotal element that is not spherical: the generator of the group algebra of `ℤ/3`.

## The restricted unrolled quantum group of `sl(2)` (`QuantumSl2.RestrictedSanity`)

* `natCard_generatorH`: there are five generators.
* `gen_relations`, `existsUnique_algHom`: the eleven relations hold and nothing more is imposed:
  the algebra has the universal property of the presentation.
* `exists_algHom_matrix`, `gen_ne`: the action on `k ^ 2`, and what it detects.
* `ofUnrolled`, `existsUnique_comp_ofUnrolled`, `ker_ofUnrolled`: the algebra is the quotient of
  the unrolled quantum group `QuantumGroup.UnrolledSl2` by the two-sided ideal of `E ^ r`, `F ^ r`.
* `subsingleton_of_r_eq_zero`, `gen_eq_zero_of_r_eq_one`, `gen_E_mul_gen_F_of_sq_eq_one`: the
  cases outside the range of the sources.
* `restrictedAt_commutator`, `restrictedAt_gen_ne`, `restrictedAt_rootQ`,
  `restrictedAt_zmod_five`: the range of the sources, over `ℂ` at `q = exp (π i / r)` and over
  the field with five elements at `q = 2`, `r = 2`;
  `smul_commutator_ne_of_isPrimitiveRoot_two`: what fails for a root of unity of order `2`.
* `nonempty_hopfStructure_of_isPrimitiveRoot`, `nonempty_hopfStructure_rootQ`,
  `nonempty_hopfStructure_zmod_five`: the Hopf structure exists in that range;
  `subsingleton_hopfStructure`: it is unique; `hopfStructure_comp_ofUnrolled`: it is the one
  inherited from the unrolled quantum group; `isEmpty_hopfStructure_rat`: at `q = 2`, `r = 2`
  over `ℚ` there is none.
-/

namespace HopfAlgebra.SphericalSanity

open MonoidAlgebra Coalgebra
open scoped TensorProduct

section General

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] [Module.Finite k U]

/-- The source's own form of the definition: the elements `v` that carry a spherical structure are
the units `w` with `γ(γ(a)) = w a w⁻¹` for all `a`, with `Δ(w) = w ⊗ w`, and with
`tr(θ w) = tr(θ w⁻¹)` on every finite-dimensional module, for every module endomorphism `θ`. -/
theorem exists_val_eq_iff (v : U) :
    (∃ w : SphericalElement k U, w.val = v) ↔
      ∃ u : Uˣ, (u : U) = v ∧ (∀ a : U, antipode k (antipode k a) = u * a * ↑u⁻¹) ∧
        comul (R := k) (u : U) = (u : U) ⊗ₜ[k] (u : U) ∧
        ∀ (X : FDRep k U) (θ : X ⟶ X), LinearMap.trace k X (θ.toLinearMap ∘ₗ X.ρ u) =
          LinearMap.trace k X (θ.toLinearMap ∘ₗ X.ρ ↑u⁻¹) := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 := w.isGroupLikeElem.mul_antipode_cancel
    have h2 := w.isGroupLikeElem.antipode_mul_cancel
    refine ⟨⟨w.val, antipode k w.val, h1, h2⟩, rfl, w.antipode_antipode,
      w.isGroupLikeElem.comul_eq_tmul_self, w.trace_comp_eq⟩
  · rintro ⟨u, rfl, hS, hΔ, htr⟩
    have hε : counit (R := k) (u : U) = 1 := by
      have h := Coalgebra.rTensor_counit_comul (R := k) (u : U)
      rw [hΔ, LinearMap.rTensor_tmul] at h
      have h' := congrArg (TensorProduct.lid k U) h
      rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at h'
      have h'' := congrArg (fun x => counit (R := k) (x * (↑u⁻¹ : U))) h'
      simp only [smul_mul_assoc, Units.mul_inv, map_smul, Bialgebra.counit_one, smul_eq_mul,
        mul_one] at h''
      exact h''
    have hg : IsGroupLikeElem k (u : U) := ⟨hε, hΔ⟩
    have hinv : antipode k (u : U) = ↑u⁻¹ := by
      rw [← Units.mul_right_inj u, Units.mul_inv]
      exact hg.mul_antipode_cancel
    refine ⟨⟨⟨u, hg, fun a => by rw [hS a, hinv]⟩, fun X θ => by rw [htr X θ, hinv]⟩, rfl⟩

/-- The unit is spherical exactly when the antipode is an involution. -/
theorem exists_val_eq_one_iff :
    (∃ w : SphericalElement k U, w.val = 1) ↔ ∀ x : U, antipode k (antipode k x) = x := by
  constructor
  · rintro ⟨w, hw⟩ x
    have h := w.antipode_antipode x
    rwa [hw, antipode_one, one_mul, mul_one] at h
  · intro h
    exact ⟨⟨⟨1, IsGroupLikeElem.one, fun x => by rw [h, antipode_one, one_mul, mul_one]⟩,
      fun X θ =>
        congrArg (fun z => LinearMap.trace k X (θ.toLinearMap ∘ₗ X.ρ z)) antipode_one.symm⟩, rfl⟩

/-- Agreement with `Hopf.IsSphericalElem`, which tests the twisted traces on the coordinate
modules `kⁿ` only: an element of `U` carries a spherical structure exactly when it is a spherical
element in that sense. Every finite-dimensional module is isomorphic to some `kⁿ`, and the
trace does not change along such an isomorphism. -/
theorem exists_val_eq_iff_isSphericalElem (a : U) :
    (∃ w : SphericalElement k U, w.val = a) ↔ Hopf.IsSphericalElem k a := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨w.isGroupLikeElem, w.antipode_antipode⟩, fun n ρ θ hθ => ?_⟩
    have h := w.trace_comp_eq ⟨Fin n → k, ρ⟩ ⟨θ, hθ⟩
    change LinearMap.trace k (Fin n → k) (θ * ρ w.val) =
      LinearMap.trace k (Fin n → k) (θ * ρ (antipode k w.val)) at h
    rw [LinearMap.trace_mul_comm k θ, LinearMap.trace_mul_comm k θ] at h
    exact h
  · intro h
    refine ⟨⟨⟨a, h.isGroupLikeElem, h.antipode_antipode⟩, fun X θ => ?_⟩, rfl⟩
    let e : X ≃ₗ[k] (Fin (Module.finrank k X) → k) := (Module.finBasis k X).equivFun
    let c := e.conjAlgEquiv k
    have hθ : ∀ b : U, c θ.toLinearMap ∘ₗ c.toAlgHom.comp X.ρ b =
        c.toAlgHom.comp X.ρ b ∘ₗ c θ.toLinearMap := fun b => by
      change c θ.toLinearMap * c (X.ρ b) = c (X.ρ b) * c θ.toLinearMap
      rw [← map_mul, ← map_mul]
      exact congrArg c (θ.comm b)
    have key := h.quantumTrace_eq _ (c.toAlgHom.comp X.ρ) (c θ.toLinearMap) hθ
    change LinearMap.trace k _ (c (X.ρ a) * c θ.toLinearMap) =
      LinearMap.trace k _ (c (X.ρ (antipode k a)) * c θ.toLinearMap) at key
    rw [← map_mul, ← map_mul] at key
    change LinearMap.trace k _ (e.conj (X.ρ a * θ.toLinearMap)) =
      LinearMap.trace k _ (e.conj (X.ρ (antipode k a) * θ.toLinearMap)) at key
    rw [LinearMap.trace_conj', LinearMap.trace_conj', LinearMap.trace_mul_comm k (X.ρ a),
      LinearMap.trace_mul_comm k (X.ρ (antipode k a))] at key
    exact key

end General

section GroupAlgebras

/-- The source's first example: in the group algebra `ℚ[ℤ/2]` the unit is spherical. -/
theorem exists_val_eq_one_zmod_two :
    ∃ w : SphericalElement ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))), w.val = 1 := by
  rw [exists_val_eq_one_iff]
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g c => simp [MonoidAlgebra.antipode_single]

/-- The source's second example: in `ℚ[ℤ/2]` the generator `[g]`, with `g² = 1`, is spherical,
and it is not the unit. -/
theorem exists_val_eq_generator_zmod_two :
    (∃ w : SphericalElement ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))),
        w.val = single (Multiplicative.ofAdd 1) 1) ∧
      (single (Multiplicative.ofAdd 1) 1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ≠ 1 := by
  refine ⟨⟨⟨PivotalElement.ofCommGroup ℚ (Multiplicative.ofAdd (1 : ZMod 2)), fun X θ => ?_⟩,
    rfl⟩, fun h => ?_⟩
  · change _ = LinearMap.trace ℚ X (θ.toLinearMap ∘ₗ
      X.ρ (antipode ℚ (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ))))
    rw [MonoidAlgebra.antipode_single]
    rfl
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.single_left_inj one_ne_zero] at h
    exact absurd h (by decide)

/-- A pivotal element that is not spherical: over a field in which `3 ≠ 0`, the generator `[g]`
of the group algebra of `ℤ/3` is pivotal, but on the regular representation, with `θ`
multiplication by `[g]`, the trace of `θ [g]` is `0` and the trace of `θ [g]⁻¹` is `3`. -/
theorem not_exists_val_eq_generator_zmod_three (k : Type) [Field k] (h3 : (3 : k) ≠ 0) :
    (∃ w : PivotalElement k (MonoidAlgebra k (Multiplicative (ZMod 3))),
        w.val = single (Multiplicative.ofAdd 1) 1) ∧
      ¬ ∃ w : SphericalElement k (MonoidAlgebra k (Multiplicative (ZMod 3))),
        w.val = single (Multiplicative.ofAdd 1) 1 := by
  refine ⟨⟨PivotalElement.ofCommGroup k _, rfl⟩, ?_⟩
  rintro ⟨w, hw⟩
  have h := w.trace_comp_eq (FDRep.regular k _) (FDRep.regularMul k _ w.val)
  rw [hw, MonoidAlgebra.antipode_single] at h
  change LinearMap.trace k _ (Algebra.lmul k (MonoidAlgebra k (Multiplicative (ZMod 3))) _ *
      Algebra.lmul k (MonoidAlgebra k (Multiplicative (ZMod 3))) _) =
    LinearMap.trace k _ (Algebra.lmul k (MonoidAlgebra k (Multiplicative (ZMod 3))) _ *
      Algebra.lmul k (MonoidAlgebra k (Multiplicative (ZMod 3))) _) at h
  rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    antipode_one, mul_one, trace_lmul_single, trace_lmul_single, if_neg (by decide),
    if_pos (by decide), Fintype.card_multiplicative, ZMod.card] at h
  exact h3 (by exact_mod_cast h.symm)

end GroupAlgebras

end HopfAlgebra.SphericalSanity

namespace QuantumSl2.RestrictedSanity

open Restricted QuantumGroup
open scoped TensorProduct

/-! ### The five generators -/

/-- Every generator is one of `E`, `F`, `K`, `K⁻¹`, `H`. -/
theorem generatorH_eq (g : GeneratorH) :
    g = .E ∨ g = .F ∨ g = .K ∨ g = .Kinv ∨ g = .H := by
  cases g <;> simp

/-- There are exactly five generators. -/
theorem natCard_generatorH : Nat.card GeneratorH = 5 := by
  have e : GeneratorH ≃ Fin 5 :=
    { toFun := fun g => match g with | .E => 0 | .F => 1 | .K => 2 | .Kinv => 3 | .H => 4
      invFun := fun i => match i with | 0 => .E | 1 => .F | 2 => .K | 3 => .Kinv | 4 => .H
      left_inv := fun g => by cases g <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-! ### The relations and the universal property -/

/-- The eleven defining relations hold between the generators `E`, `F`, `K`, `K⁻¹`, `H` of the
restricted quantum group, in the form in which the sources print them. -/
theorem gen_relations (k : Type) [Field k] (q : kˣ) (r : ℕ) (E F K K' H : Restricted k q r)
    (hE : E = gen .E) (hF : F = gen .F) (hK : K = gen .K) (hK' : K' = gen .Kinv)
    (hH : H = gen .H) :
    H * K = K * H ∧ H * K' = K' * H ∧ H * E - E * H = (2 : k) • E ∧
      H * F - F * H = (-2 : k) • F ∧ K * K' = 1 ∧ K' * K = 1 ∧
      K * E * K' = ((q : k) ^ 2) • E ∧ K * F * K' = ((q : k)⁻¹ ^ 2) • F ∧
      E * F - F * E = ((q : k) - (q : k)⁻¹)⁻¹ • (K - K') ∧ E ^ r = 0 ∧ F ^ r = 0 := by
  subst hE hF hK hK' hH
  have mk {a b} (h : RestrictedRel k q r a b) :=
    RingQuot.mkAlgHom_rel k h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [gen, map_mul] using mk .hK
  · simpa only [gen, map_mul] using mk .hKinv
  · simpa only [gen, map_mul, map_sub, map_smul] using mk .hE
  · have h4 : (gen .H * gen .F - gen .F * gen .H : Restricted k q r) = -((2 : k) • gen .F) := by
      simpa only [gen, map_mul, map_sub, map_smul, map_neg] using mk .hF
    exact h4.trans (neg_smul (2 : k) (gen .F : Restricted k q r)).symm
  · simpa only [gen, map_mul, map_one] using mk .kKinv
  · simpa only [gen, map_mul, map_one] using mk .kinvK
  · simpa only [gen, map_mul, map_smul] using mk .kE
  · simpa only [gen, map_mul, map_smul, Units.val_inv_eq_inv_val] using mk .kF
  · simpa only [gen, map_mul, map_sub, map_smul, Units.val_inv_eq_inv_val] using mk .eF
  · simpa only [gen, map_pow, map_zero] using mk .ePow
  · simpa only [gen, map_pow, map_zero] using mk .fPow

/-- The universal property of the restricted quantum group: five elements `e`, `f`, `κ`, `κ'`,
`h` of a `k`-algebra `B` that satisfy the nine relations of the unrolled quantum group and
`e ^ r = f ^ r = 0` are the images of `E`, `F`, `K`, `K⁻¹`, `H` under exactly one algebra map. -/
theorem existsUnique_algHom (k : Type) [Field k] (q : kˣ) (r : ℕ) (B : Type) [Ring B]
    [Algebra k B] (e f κ κ' h : B) (hK : h * κ = κ * h) (hK' : h * κ' = κ' * h)
    (hE : h * e - e * h = (2 : k) • e) (hF : h * f - f * h = (-2 : k) • f)
    (hκ : κ * κ' = 1) (hκ' : κ' * κ = 1) (hKE : κ * e * κ' = ((q : k) ^ 2) • e)
    (hKF : κ * f * κ' = ((q : k)⁻¹ ^ 2) • f)
    (hEF : e * f - f * e = ((q : k) - (q : k)⁻¹)⁻¹ • (κ - κ')) (he : e ^ r = 0)
    (hf : f ^ r = 0) :
    ∃! φ : Restricted k q r →ₐ[k] B, φ (gen .E) = e ∧ φ (gen .F) = f ∧ φ (gen .K) = κ ∧
      φ (gen .Kinv) = κ' ∧ φ (gen .H) = h := by
  let v : GeneratorH → B := fun g => match g with
    | .E => e | .F => f | .K => κ | .Kinv => κ' | .H => h
  have hv : ∀ ⦃a b⦄, RestrictedRel k q r a b → FreeAlgebra.lift k v a = FreeAlgebra.lift k v b := by
    intro a b hab
    cases hab
    · simpa [v] using hK
    · simpa [v] using hK'
    · simpa [v] using hE
    · simpa [v] using hF
    · simpa [v] using hκ
    · simpa [v] using hκ'
    · simpa [v] using hKE
    · simpa [v] using hKF
    · simpa [v] using hEF
    · simpa [v] using he
    · simpa [v] using hf
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k v, hv⟩, ?_, ?_⟩
  · simp [gen, v]
  · rintro ψ ⟨h1, h2, h3, h4, h5⟩
    refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
    cases g <;> simpa [gen, v] using ‹_›

/-! ### The fundamental representation, and what it detects -/

/-- For `q ^ 2 ≠ 1` and `r ≥ 2` the restricted quantum group acts on `k ^ 2`: `E` and `F` by the
two matrix units, `K` by `diag (q, q⁻¹)` and `H` by `diag (1, -1)`. -/
theorem exists_algHom_matrix (k : Type) [Field k] (q : kˣ) (r : ℕ) (hq : (q : k) ^ 2 ≠ 1)
    (hr : 2 ≤ r) :
    ∃ φ : Restricted k q r →ₐ[k] Matrix (Fin 2) (Fin 2) k,
      φ (gen .E) = !![0, 1; 0, 0] ∧ φ (gen .F) = !![0, 0; 1, 0] ∧
      φ (gen .K) = !![(q : k), 0; 0, (q : k)⁻¹] ∧ φ (gen .Kinv) = !![(q : k)⁻¹, 0; 0, (q : k)] ∧
      φ (gen .H) = !![1, 0; 0, -1] :=
  (existsUnique_algHom k q r _ _ _ _ _ _ (FundamentalMatrix.H_mul_K _)
    (FundamentalMatrix.H_mul_Kinv _) FundamentalMatrix.H_mul_E_sub FundamentalMatrix.H_mul_F_sub
    (FundamentalMatrix.K_mul_Kinv q.ne_zero) (FundamentalMatrix.Kinv_mul_K q.ne_zero)
    (FundamentalMatrix.K_mul_E_mul_Kinv _) (FundamentalMatrix.K_mul_F_mul_Kinv _)
    (FundamentalMatrix.E_mul_F_sub q.ne_zero hq) (FundamentalMatrix.E_pow hr)
    (FundamentalMatrix.F_pow hr)).exists

/-- For `q ^ 2 ≠ 1` and `r ≥ 2` the presentation does not collapse: `E` and `F` are not zero and
do not commute, `K` is not its own inverse, and `H` does not commute with `E` unless `2 = 0`. -/
theorem gen_ne (k : Type) [Field k] (q : kˣ) (r : ℕ) (hq : (q : k) ^ 2 ≠ 1) (hr : 2 ≤ r) :
    (gen .E : Restricted k q r) ≠ 0 ∧ (gen .F : Restricted k q r) ≠ 0 ∧
      (gen .E * gen .F : Restricted k q r) ≠ gen .F * gen .E ∧
      (gen .K : Restricted k q r) ≠ gen .Kinv ∧
      ((2 : k) ≠ 0 → (gen .H * gen .E : Restricted k q r) ≠ gen .E * gen .H) := by
  obtain ⟨φ, hE, hF, hK, hK', hH⟩ := exists_algHom_matrix k q r hq hr
  have h0 : (q : k) ≠ 0 := q.ne_zero
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h2 h => ?_⟩
  · have := congrFun (congrFun (hE.symm.trans ((congrArg φ h).trans (map_zero φ))) 0) 1
    simp at this
  · have := congrFun (congrFun (hF.symm.trans ((congrArg φ h).trans (map_zero φ))) 1) 0
    simp at this
  · have := congrArg φ h
    rw [map_mul, map_mul, hE, hF] at this
    have := congrFun (congrFun this 0) 0
    simp at this
  · have := congrFun (congrFun (hK.symm.trans ((congrArg φ h).trans hK')) 0) 0
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      at this
    apply hq
    field_simp at this
    linear_combination this
  · have := congrArg φ h
    rw [map_mul, map_mul, hE, hH] at this
    have := congrFun (congrFun this 0) 1
    simp at this
    exact h2 (by linear_combination this)

/-! ### Outside the range of the sources -/

/-- For `r = 0` the relation `E ^ 0 = 0` makes the algebra the zero ring. -/
theorem subsingleton_of_r_eq_zero (k : Type) [Field k] (q : kˣ) :
    Subsingleton (Restricted k q 0) := by
  have h := (gen_relations k q 0 _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.2.2.2.2.2.2.1
  rw [pow_zero] at h
  exact subsingleton_of_zero_eq_one h.symm

/-- For `r = 1` the generators `E` and `F` are zero, whatever `q` is: the range of `RestrictedAt`
cannot admit `r = 1`. -/
theorem gen_eq_zero_of_r_eq_one (k : Type) [Field k] (q : kˣ) (E F : Restricted k q 1)
    (hE : E = gen .E) (hF : F = gen .F) : E = 0 ∧ F = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hE', hF'⟩ :=
    gen_relations k q 1 E F _ _ _ hE hF rfl rfl rfl
  exact ⟨by simpa using hE', by simpa using hF'⟩

/-- For `r = 1` the generators `E` and `F` coincide: the exponent of the nilpotency relations is
`r` itself, not the order `2 r` of the root of unity of the sources, for which `E ≠ F`. -/
theorem gen_E_eq_gen_F_of_r_eq_one (k : Type) [Field k] (q : kˣ) :
    (gen .E : Restricted k q 1) = gen .F :=
  (gen_eq_zero_of_r_eq_one k q _ _ rfl rfl).1.trans
    (gen_eq_zero_of_r_eq_one k q _ _ rfl rfl).2.symm

/-- For `q ^ 2 = 1` the field's inverse of `q - q⁻¹ = 0` is `0`, and `E` and `F` commute: the
range of `RestrictedAt` cannot admit a square root of `1`, as a primitive `r`-th root of unity is
for `r = 2`. -/
theorem gen_E_mul_gen_F_of_sq_eq_one (k : Type) [Field k] (q : kˣ) (r : ℕ)
    (hq : (q : k) ^ 2 = 1) : (gen .E * gen .F : Restricted k q r) = gen .F * gen .E := by
  have h := (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.2.2.2.2.2.1
  have h0 : (q : k) - (q : k)⁻¹ = 0 := by
    have := q.ne_zero
    field_simp
    linear_combination hq
  rw [h0, inv_zero] at h
  exact sub_eq_zero.mp (h.trans (zero_smul k _))

/-! ### The quotient of the unrolled quantum group -/

/-- The algebra map from the unrolled quantum group `U_q^H sl(2)` to the restricted quantum
group that sends each of `E`, `F`, `K`, `K⁻¹`, `H` to the generator of the same name. -/
noncomputable def ofUnrolled (k : Type) [Field k] (q : kˣ) (r : ℕ) :
    UnrolledSl2 k q →ₐ[k] Restricted k q r :=
  UnrolledSl2.lift (gen .E) (gen .F) (gen .K) (gen .Kinv) (gen .H)
    (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).1
    (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.1
    (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.1
    (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.1
    (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.2.1
    (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.2.2.1
    (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.2.2.2.1
    (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.2.2.2.2.1
    (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.2.2.2.2.2.1

section OfUnrolled

variable (k : Type) [Field k] (q : kˣ) (r : ℕ)

theorem ofUnrolled_E : ofUnrolled k q r UnrolledSl2.E = gen .E := UnrolledSl2.lift_E ..

theorem ofUnrolled_F : ofUnrolled k q r UnrolledSl2.F = gen .F := UnrolledSl2.lift_F ..

theorem ofUnrolled_K : ofUnrolled k q r UnrolledSl2.K = gen .K := UnrolledSl2.lift_K ..

theorem ofUnrolled_Kinv : ofUnrolled k q r UnrolledSl2.Kinv = gen .Kinv :=
  UnrolledSl2.lift_Kinv ..

theorem ofUnrolled_H : ofUnrolled k q r UnrolledSl2.H = gen .H := UnrolledSl2.lift_H ..

/-- The restricted quantum group is a quotient of the unrolled quantum group. -/
theorem ofUnrolled_surjective : Function.Surjective (ofUnrolled k q r) := by
  intro x
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (RestrictedRel k q r) x
  induction a using FreeAlgebra.induction with
  | grade0 c => exact ⟨algebraMap k _ c, by simp⟩
  | grade1 g =>
    cases g
    · exact ⟨_, ofUnrolled_E k q r⟩
    · exact ⟨_, ofUnrolled_F k q r⟩
    · exact ⟨_, ofUnrolled_K k q r⟩
    · exact ⟨_, ofUnrolled_Kinv k q r⟩
    · exact ⟨_, ofUnrolled_H k q r⟩
  | mul a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x * y, by rw [map_mul, hx, hy, map_mul]⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩

/-- The universal property in the words of the sources: an algebra map out of the unrolled
quantum group that kills `E ^ r` and `F ^ r` factors through the restricted quantum group, in
exactly one way. -/
theorem existsUnique_comp_ofUnrolled (B : Type) [Ring B] [Algebra k B]
    (f : UnrolledSl2 k q →ₐ[k] B) (hE : f UnrolledSl2.E ^ r = 0)
    (hF : f UnrolledSl2.F ^ r = 0) :
    ∃! g : Restricted k q r →ₐ[k] B, g.comp (ofUnrolled k q r) = f := by
  obtain ⟨g, ⟨h1, h2, h3, h4, h5⟩, huniq⟩ := existsUnique_algHom k q r B (f UnrolledSl2.E)
    (f UnrolledSl2.F) (f UnrolledSl2.K) (f UnrolledSl2.Kinv) (f UnrolledSl2.H)
    (by rw [← map_mul, ← map_mul, UnrolledSl2.H_mul_K])
    (by rw [← map_mul, ← map_mul, UnrolledSl2.H_mul_Kinv])
    (by rw [← map_mul, ← map_mul, ← map_sub, UnrolledSl2.H_mul_E_sub, map_smul])
    (by rw [← map_mul, ← map_mul, ← map_sub, UnrolledSl2.H_mul_F_sub, map_smul])
    (by rw [← map_mul, UnrolledSl2.K_mul_Kinv, map_one])
    (by rw [← map_mul, UnrolledSl2.Kinv_mul_K, map_one])
    (by rw [← map_mul, ← map_mul, UnrolledSl2.K_mul_E_mul_Kinv, map_smul])
    (by rw [← map_mul, ← map_mul, UnrolledSl2.K_mul_F_mul_Kinv, map_smul])
    (by rw [← map_mul, ← map_mul, ← map_sub, UnrolledSl2.E_mul_F_sub, map_smul, map_sub])
    hE hF
  refine ⟨g, UnrolledSl2.hom_ext ?_ ?_ ?_ ?_ ?_, fun g' hg' => huniq g' ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [AlgHom.comp_apply, ofUnrolled_E, h1]
  · rw [AlgHom.comp_apply, ofUnrolled_F, h2]
  · rw [AlgHom.comp_apply, ofUnrolled_K, h3]
  · rw [AlgHom.comp_apply, ofUnrolled_Kinv, h4]
  · rw [AlgHom.comp_apply, ofUnrolled_H, h5]
  · rw [← ofUnrolled_E k q r, ← AlgHom.comp_apply, hg']
  · rw [← ofUnrolled_F k q r, ← AlgHom.comp_apply, hg']
  · rw [← ofUnrolled_K k q r, ← AlgHom.comp_apply, hg']
  · rw [← ofUnrolled_Kinv k q r, ← AlgHom.comp_apply, hg']
  · rw [← ofUnrolled_H k q r, ← AlgHom.comp_apply, hg']

/-- The restricted quantum group is the quotient of the unrolled quantum group by the smallest
two-sided ideal that contains `E ^ r` and `F ^ r`: this ideal is the kernel of the quotient
map. -/
theorem ker_ofUnrolled :
    TwoSidedIdeal.ker (ofUnrolled k q r) =
      TwoSidedIdeal.span {(UnrolledSl2.E : UnrolledSl2 k q) ^ r, UnrolledSl2.F ^ r} := by
  refine le_antisymm (fun u hu => ?_) (TwoSidedIdeal.span_le.mpr ?_)
  · have hmem (x : UnrolledSl2 k q)
        (hx : x ∈ TwoSidedIdeal.span {(UnrolledSl2.E : UnrolledSl2 k q) ^ r, UnrolledSl2.F ^ r}) :
        RingCon.mkₐ (α := k) (TwoSidedIdeal.span
          {(UnrolledSl2.E : UnrolledSl2 k q) ^ r, UnrolledSl2.F ^ r}).ringCon x = 0 := by
      have := (TwoSidedIdeal.ker_ringCon_mk' (TwoSidedIdeal.span
        {(UnrolledSl2.E : UnrolledSl2 k q) ^ r, UnrolledSl2.F ^ r})).symm ▸ hx
      exact (TwoSidedIdeal.mem_ker _).mp this
    obtain ⟨g, hg, -⟩ := existsUnique_comp_ofUnrolled k q r _ (RingCon.mkₐ (α := k)
      (TwoSidedIdeal.span {(UnrolledSl2.E : UnrolledSl2 k q) ^ r, UnrolledSl2.F ^ r}).ringCon)
      (by rw [← map_pow]; exact hmem _ (TwoSidedIdeal.subset_span (by simp)))
      (by rw [← map_pow]; exact hmem _ (TwoSidedIdeal.subset_span (by simp)))
    have h0 : ofUnrolled k q r u = 0 := (TwoSidedIdeal.mem_ker _).mp hu
    have h1 := congrArg (fun φ => φ u) hg
    simp only [AlgHom.comp_apply, h0, map_zero] at h1
    rw [← TwoSidedIdeal.ker_ringCon_mk' (TwoSidedIdeal.span
      {(UnrolledSl2.E : UnrolledSl2 k q) ^ r, UnrolledSl2.F ^ r})]
    exact (TwoSidedIdeal.mem_ker _).mpr h1.symm
  · rintro x (rfl | rfl)
    · exact (TwoSidedIdeal.mem_ker _).mpr (by
        rw [map_pow, ofUnrolled_E,
          (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.2.2.2.2.2.2.1])
    · exact (TwoSidedIdeal.mem_ker _).mpr (by
        rw [map_pow, ofUnrolled_F,
          (gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.2.2.2.2.2.2.2])

end OfUnrolled

/-! ### The range of the sources -/

/-- A primitive `2r`-th root of unity with `r ≥ 2` is not a square root of `1`. -/
theorem sq_ne_one_of_isPrimitiveRoot {k : Type} [Field k] {q : k} {r : ℕ} (hr : r ≥ 2)
    (hq : IsPrimitiveRoot q (2 * r)) : q ^ 2 ≠ 1 :=
  hq.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)

/-- In the range of the sources the denominator `q - q⁻¹` can be cleared:
`(q - q⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem restrictedAt_commutator (k : Type) [Field k] (q : kˣ) (r : ℕ) (hr : r ≥ 2)
    (hq : IsPrimitiveRoot (q : k) (2 * r)) (E F K K' : RestrictedAt k q r hr hq)
    (hE : E = gen .E) (hF : F = gen .F) (hK : K = gen .K) (hK' : K' = gen .Kinv) :
    ((q : k) - (q : k)⁻¹) • (E * F - F * E) = K - K' := by
  have h := (gen_relations k q r E F K K' _ hE hF hK hK' rfl).2.2.2.2.2.2.2.2.1
  have hc := FundamentalMatrix.sub_inv_ne_zero q.ne_zero (sq_ne_one_of_isPrimitiveRoot hr hq)
  calc ((q : k) - (q : k)⁻¹) • (E * F - F * E)
      = ((q : k) - (q : k)⁻¹) • (((q : k) - (q : k)⁻¹)⁻¹ • (K - K')) :=
        congrArg (fun x : Restricted k q r => ((q : k) - (q : k)⁻¹) • x) h
    _ = (((q : k) - (q : k)⁻¹) * ((q : k) - (q : k)⁻¹)⁻¹) • (K - K') := smul_smul _ _ _
    _ = K - K' := by
        rw [mul_inv_cancel₀ hc]
        exact one_smul k _

/-- In the range of the sources the algebra does not collapse: `E`, `F` are nilpotent of order
at most `r` and not zero, they do not commute, and `K ≠ K⁻¹`. The hypotheses `hr` and `hq` are
the two that `RestrictedAt` asks for, whatever they are: the statement, as we read and formalise it, fails in Lean as soon as the
range admits `r = 1`, where `E = 0` (`gen_eq_zero_of_r_eq_one`), or a square root `q` of `1`,
such as a primitive `r`-th root of unity at `r = 2`, where `E` and `F` commute
(`gen_E_mul_gen_F_of_sq_eq_one`). -/
theorem restrictedAt_gen_ne (k : Type) [Field k] (q : kˣ) (r : ℕ) (hr) (hq)
    (E F K K' : RestrictedAt k q r hr hq) (hE : E = gen .E) (hF : F = gen .F)
    (hK : K = gen .K) (hK' : K' = gen .Kinv) :
    E ≠ 0 ∧ E ^ r = 0 ∧ F ≠ 0 ∧ F ^ r = 0 ∧ E * F ≠ F * E ∧ K ≠ K' := by
  subst hE hF hK hK'
  have h := gen_ne k q r (sq_ne_one_of_isPrimitiveRoot hr hq) hr
  have g := gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl
  exact ⟨h.1, g.2.2.2.2.2.2.2.2.2.1, h.2.1, g.2.2.2.2.2.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

/-- Why the root of unity has order `2r` with `r ≥ 2`: a primitive second root of unity `q`,
which is a primitive `2r`-th root for `r = 1` and a primitive `r`-th root for `r = 2`, has
`q - q⁻¹ = 0`, and the identity of `restrictedAt_commutator` fails for it, as `K ≠ K⁻¹`
whenever `r ≠ 0`. -/
theorem smul_commutator_ne_of_isPrimitiveRoot_two (q : ℚˣ) (hq : IsPrimitiveRoot (q : ℚ) 2)
    (r : ℕ) (hr : r ≠ 0) (E F K K' : Restricted ℚ q r) (hE : E = gen .E) (hF : F = gen .F)
    (hK : K = gen .K) (hK' : K' = gen .Kinv) :
    ((q : ℚ) - (q : ℚ)⁻¹) • (E * F - F * E) ≠ K - K' := by
  subst hE hF hK hK'
  have h0 : (q : ℚ) - (q : ℚ)⁻¹ = 0 := by
    rw [hq.eq_neg_one_of_two_right]
    norm_num
  obtain ⟨φ, ⟨-, -, hφK, hφK', -⟩, -⟩ := existsUnique_algHom ℚ q r ℚ 0 0 2 2⁻¹ 0
    (by simp) (by simp) (by simp) (by simp) (by norm_num) (by norm_num) (by simp) (by simp)
    (by rw [h0]; simp) (zero_pow hr) (zero_pow hr)
  intro h
  rw [h0, zero_smul] at h
  have h1 := congrArg φ h
  rw [map_zero, map_sub, hφK, hφK'] at h1
  norm_num at h1

/-- The parameter of the sources: `exp (π i / r)` is a primitive `2r`-th root of unity for
`r ≥ 2`, so the algebra of Costantino, Geer and Patureau-Mirand over `ℂ` is in the range, and
it is not the zero ring. -/
theorem restrictedAt_rootQ (r : ℕ) (hr : r ≥ 2) :
    ∃ hq : IsPrimitiveRoot ((UnrolledSl2.rootQ r : ℂˣ) : ℂ) (2 * r),
      Nontrivial (RestrictedAt ℂ (UnrolledSl2.rootQ r) r hr hq) := by
  have hq : IsPrimitiveRoot ((UnrolledSl2.rootQ r : ℂˣ) : ℂ) (2 * r) := by
    rw [UnrolledSl2.val_rootQ_eq_exp]
    have h := Complex.isPrimitiveRoot_exp (2 * r) (by omega)
    convert h using 2
    push_cast
    have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  exact ⟨hq, ⟨⟨gen .E, 0, (restrictedAt_gen_ne ℂ _ r hr hq _ _ _ _ rfl rfl rfl rfl).1⟩⟩⟩

/-- In `ℤ/5` the element `2` has multiplicative order `4`, inverse `3`, and `2² = 3² = -1`. -/
theorem two_pow_zmod_five :
    (2 : ZMod 5) ^ 4 = 1 ∧ (∀ l < 4, 0 < l → (2 : ZMod 5) ^ l ≠ 1) ∧ (2 : ZMod 5) * 3 = 1 ∧
      (2 : ZMod 5) ^ 2 = -1 ∧ (3 : ZMod 5) ^ 2 = -1 ∧ (2 : ZMod 5) - 3 = -1 := by
  decide

/-- The example of the page: over the field with five elements `q = 2` is a primitive fourth
root of unity, and the algebra at `r = 2` has `K E K⁻¹ = -E`, `K F K⁻¹ = -F`,
`E F - F E = K⁻¹ - K` and `E ^ 2 = F ^ 2 = 0`, with `E ≠ 0` and `F ≠ 0`. -/
theorem restrictedAt_zmod_five [Fact (Nat.Prime 5)] (q : (ZMod 5)ˣ) (h2 : (q : ZMod 5) = 2) :
    ∃ hq : IsPrimitiveRoot (q : ZMod 5) (2 * 2),
      ∀ E F K K' : RestrictedAt (ZMod 5) q 2 le_rfl hq,
        E = gen .E → F = gen .F → K = gen .K → K' = gen .Kinv →
          K * E * K' = -E ∧ K * F * K' = -F ∧ E * F - F * E = K' - K ∧ E ^ 2 = 0 ∧ F ^ 2 = 0 ∧
            E ≠ 0 ∧ F ≠ 0 := by
  have hq : IsPrimitiveRoot (q : ZMod 5) (2 * 2) := by
    rw [h2]
    exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) two_pow_zmod_five.1
      fun l h0 hl => two_pow_zmod_five.2.1 l hl h0
  refine ⟨hq, ?_⟩
  rintro E F K K' rfl rfl rfl rfl
  have g := gen_relations (ZMod 5) q 2 _ _ _ _ _ rfl rfl rfl rfl rfl
  have n := restrictedAt_gen_ne (ZMod 5) q 2 le_rfl hq _ _ _ _ rfl rfl rfl rfl
  have hinv : (q : ZMod 5)⁻¹ = 3 := by
    rw [h2]
    exact inv_eq_of_mul_eq_one_right two_pow_zmod_five.2.2.1
  have e1 : (q : ZMod 5) ^ 2 = -1 := by rw [h2]; exact two_pow_zmod_five.2.2.2.1
  have e2 : (q : ZMod 5)⁻¹ ^ 2 = -1 := by rw [hinv]; exact two_pow_zmod_five.2.2.2.2.1
  have e3 : ((q : ZMod 5) - (q : ZMod 5)⁻¹)⁻¹ = -1 := by
    rw [hinv, h2, show (2 : ZMod 5) - 3 = -1 from two_pow_zmod_five.2.2.2.2.2, inv_neg_one]
  refine ⟨?_, ?_, ?_, g.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2, n.1, n.2.2.1⟩
  · exact (g.2.2.2.2.2.2.1.trans (congrArg (fun c : ZMod 5 => c • (gen .E :
      Restricted (ZMod 5) q 2)) e1)).trans
        (neg_one_smul (ZMod 5) (gen .E : Restricted (ZMod 5) q 2))
  · exact (g.2.2.2.2.2.2.2.1.trans (congrArg (fun c : ZMod 5 => c • (gen .F :
      Restricted (ZMod 5) q 2)) e2)).trans
        (neg_one_smul (ZMod 5) (gen .F : Restricted (ZMod 5) q 2))
  · exact (g.2.2.2.2.2.2.2.2.1.trans (congrArg (fun c : ZMod 5 => c • (gen .K - gen .Kinv :
      Restricted (ZMod 5) q 2)) e3)).trans
        ((neg_one_smul (ZMod 5) (gen .K - gen .Kinv : Restricted (ZMod 5) q 2)).trans
          (neg_sub _ _))

/-! ### The Hopf structure -/

section Hopf

variable {k : Type} [Field k] {q : kˣ} {r : ℕ}

/-- Two algebra maps out of the restricted quantum group that agree on the five generators are
equal. -/
theorem algHom_ext {B : Type} [Semiring B] [Algebra k B] {f g : Restricted k q r →ₐ[k] B}
    (h : ∀ x : GeneratorH, f (gen x) = g (gen x)) : f = g :=
  RingQuot.ringQuot_ext' k f g (FreeAlgebra.hom_ext (funext fun x => h x))

/-- The left antipode identity `∑ S(x₁) x₂ = ε(x)` holds on the restricted quantum group as soon
as it holds on the five generators. -/
theorem antipode_left_of_gen (Δ : Restricted k q r →ₐ[k] Restricted k q r ⊗[k] Restricted k q r)
    (ε : Restricted k q r →ₐ[k] k) (S : Restricted k q r →ₐ[k] (Restricted k q r)ᵐᵒᵖ)
    (h : ∀ g : GeneratorH, LinearMap.mul' k (Restricted k q r)
      ((Hopf.antiHomLinear S).rTensor _ (Δ (gen g))) = algebraMap k _ (ε (gen g)))
    (x : Restricted k q r) :
    LinearMap.mul' k (Restricted k q r) ((Hopf.antiHomLinear S).rTensor _ (Δ x)) =
      algebraMap k _ (ε x) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (RestrictedRel k q r) x
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact Hopf.antipode_left_algebraMap _ _ _ c
  | grade1 g => exact h g
  | mul a b ha hb =>
    rw [map_mul]
    exact Hopf.antipode_left_mul _ _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The right antipode identity `∑ x₁ S(x₂) = ε(x)` holds on the restricted quantum group as
soon as it holds on the five generators. -/
theorem antipode_right_of_gen (Δ : Restricted k q r →ₐ[k] Restricted k q r ⊗[k] Restricted k q r)
    (ε : Restricted k q r →ₐ[k] k) (S : Restricted k q r →ₐ[k] (Restricted k q r)ᵐᵒᵖ)
    (h : ∀ g : GeneratorH, LinearMap.mul' k (Restricted k q r)
      ((Hopf.antiHomLinear S).lTensor _ (Δ (gen g))) = algebraMap k _ (ε (gen g)))
    (x : Restricted k q r) :
    LinearMap.mul' k (Restricted k q r) ((Hopf.antiHomLinear S).lTensor _ (Δ x)) =
      algebraMap k _ (ε x) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (RestrictedRel k q r) x
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact Hopf.antipode_right_algebraMap _ _ _ c
  | grade1 g => exact h g
  | mul a b ha hb =>
    rw [map_mul]
    exact Hopf.antipode_right_mul _ _ _ ha hb
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The Hopf structure of the unrolled quantum group descends to the restricted quantum group
as soon as the coproducts of `E ^ r` and `F ^ r` vanish there, which they do when a sum of two
`q²`-commuting elements with vanishing `r`-th powers has vanishing `r`-th power. -/
theorem nonempty_hopfStructure_of_add_pow (hr : r ≠ 0)
    (hadd : ∀ x y : Restricted k q r ⊗[k] Restricted k q r,
      y * x = ((q : k) ^ 2) • (x * y) → x ^ r = 0 → y ^ r = 0 → (x + y) ^ r = 0) :
    Nonempty (HopfStructure k q r) := by
  obtain ⟨-, -, -, -, hKK', hK'K, -, -, -, hEr, hFr⟩ :=
    gen_relations k q r _ _ _ _ _ rfl rfl rfl rfl rfl
  have hKE : (gen .K * gen .E : Restricted k q r) = ((q : k) ^ 2) • (gen .E * gen .K) := by
    have h := congrArg (ofUnrolled k q r) (UnrolledSl2.K_mul_E (k := k) (q := q))
    simpa only [map_mul, map_smul, ofUnrolled_K, ofUnrolled_E] using h
  have hK'F : (gen .Kinv * gen .F : Restricted k q r) = ((q : k) ^ 2) • (gen .F * gen .Kinv) := by
    have h := congrArg (fun x => ((q : k) ^ 2) • ofUnrolled k q r x)
      (UnrolledSl2.F_mul_Kinv (k := k) (q := q))
    simp only [map_mul, map_smul, ofUnrolled_Kinv, ofUnrolled_F, smul_smul] at h
    rw [← mul_pow, mul_inv_cancel₀ q.ne_zero, one_pow, one_smul] at h
    exact h.symm
  -- the coproduct
  obtain ⟨Δ, hΔ, -⟩ := existsUnique_comp_ofUnrolled k q r
    (Restricted k q r ⊗[k] Restricted k q r)
    ((Algebra.TensorProduct.map (ofUnrolled k q r) (ofUnrolled k q r)).comp
      UnrolledSl2.comulAlgHom)
    (by
      simp only [AlgHom.comp_apply, UnrolledSl2.comulAlgHom_E, map_add,
        Algebra.TensorProduct.map_tmul, map_one, ofUnrolled_E, ofUnrolled_K]
      refine hadd _ _ ?_ ?_ ?_
      · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, hKE, TensorProduct.tmul_smul]
      · rw [Algebra.TensorProduct.tmul_pow, hEr, one_pow, TensorProduct.tmul_zero]
      · rw [Algebra.TensorProduct.tmul_pow, hEr, TensorProduct.zero_tmul])
    (by
      simp only [AlgHom.comp_apply, UnrolledSl2.comulAlgHom_F, map_add,
        Algebra.TensorProduct.map_tmul, map_one, ofUnrolled_F, ofUnrolled_Kinv]
      rw [add_comm]
      refine hadd _ _ ?_ ?_ ?_
      · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, hK'F, TensorProduct.smul_tmul']
      · rw [Algebra.TensorProduct.tmul_pow, hFr, one_pow, TensorProduct.zero_tmul]
      · rw [Algebra.TensorProduct.tmul_pow, hFr, TensorProduct.tmul_zero])
  -- the counit
  obtain ⟨ε, hε, -⟩ := existsUnique_comp_ofUnrolled k q r k UnrolledSl2.counitAlgHom
    (by rw [UnrolledSl2.counitAlgHom_E, zero_pow hr])
    (by rw [UnrolledSl2.counitAlgHom_F, zero_pow hr])
  -- the antipode
  obtain ⟨S, hS, -⟩ := existsUnique_comp_ofUnrolled k q r (Restricted k q r)ᵐᵒᵖ
    ((AlgHom.op (ofUnrolled k q r)).comp UnrolledSl2.antipodeAlgHom)
    (by
      rw [← map_pow, AlgHom.comp_apply, map_pow, UnrolledSl2.antipodeAlgHom_E,
        ← MulOpposite.op_pow, neg_pow, UnrolledSl2.E_mul_Kinv_pow]
      apply MulOpposite.unop_injective
      simp [ofUnrolled_E, hEr])
    (by
      rw [← map_pow, AlgHom.comp_apply, map_pow, UnrolledSl2.antipodeAlgHom_F,
        ← MulOpposite.op_pow, neg_pow, UnrolledSl2.K_mul_F_pow]
      apply MulOpposite.unop_injective
      simp [ofUnrolled_F, hFr])
  -- their values on the generators
  have ΔE : Δ (gen .E) = 1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K := by
    have := DFunLike.congr_fun hΔ UnrolledSl2.E
    simpa [ofUnrolled_E, ofUnrolled_K] using this
  have ΔF : Δ (gen .F) = gen .Kinv ⊗ₜ gen .F + gen .F ⊗ₜ 1 := by
    have := DFunLike.congr_fun hΔ UnrolledSl2.F
    simpa [ofUnrolled_F, ofUnrolled_Kinv] using this
  have ΔK : Δ (gen .K) = gen .K ⊗ₜ gen .K := by
    have := DFunLike.congr_fun hΔ UnrolledSl2.K
    simpa [ofUnrolled_K] using this
  have ΔK' : Δ (gen .Kinv) = gen .Kinv ⊗ₜ gen .Kinv := by
    have := DFunLike.congr_fun hΔ UnrolledSl2.Kinv
    simpa [ofUnrolled_Kinv] using this
  have ΔH : Δ (gen .H) = gen .H ⊗ₜ 1 + 1 ⊗ₜ gen .H := by
    have := DFunLike.congr_fun hΔ UnrolledSl2.H
    simpa [ofUnrolled_H] using this
  have εE : ε (gen .E) = 0 := by simpa [ofUnrolled_E] using DFunLike.congr_fun hε UnrolledSl2.E
  have εF : ε (gen .F) = 0 := by simpa [ofUnrolled_F] using DFunLike.congr_fun hε UnrolledSl2.F
  have εK : ε (gen .K) = 1 := by simpa [ofUnrolled_K] using DFunLike.congr_fun hε UnrolledSl2.K
  have εK' : ε (gen .Kinv) = 1 := by
    simpa [ofUnrolled_Kinv] using DFunLike.congr_fun hε UnrolledSl2.Kinv
  have εH : ε (gen .H) = 0 := by simpa [ofUnrolled_H] using DFunLike.congr_fun hε UnrolledSl2.H
  have SE : S (gen .E) = .op (-(gen .E * gen .Kinv)) := by
    have := DFunLike.congr_fun hS UnrolledSl2.E
    simpa [ofUnrolled_E, ofUnrolled_Kinv] using this
  have SF : S (gen .F) = .op (-(gen .K * gen .F)) := by
    have := DFunLike.congr_fun hS UnrolledSl2.F
    simpa [ofUnrolled_F, ofUnrolled_K] using this
  have SK : S (gen .K) = .op (gen .Kinv) := by
    have := DFunLike.congr_fun hS UnrolledSl2.K
    simpa [ofUnrolled_K, ofUnrolled_Kinv] using this
  have SK' : S (gen .Kinv) = .op (gen .K) := by
    have := DFunLike.congr_fun hS UnrolledSl2.Kinv
    simpa [ofUnrolled_K, ofUnrolled_Kinv] using this
  have SH : S (gen .H) = .op (-gen .H) := by
    have := DFunLike.congr_fun hS UnrolledSl2.H
    simpa [ofUnrolled_H] using this
  refine ⟨⟨Δ, ε, S, ΔE, ΔF, ΔK, ΔK', ΔH, εE, εF, εK, εK', εH, SE, SF, SK, SK', SH, ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · refine algHom_ext fun x => ?_
    cases x <;> simp [ΔE, ΔF, ΔK, ΔK', ΔH, TensorProduct.tmul_add, TensorProduct.add_tmul,
      Algebra.TensorProduct.one_def, add_assoc]
  · refine algHom_ext fun x => ?_
    cases x <;> simp [ΔE, ΔF, ΔK, ΔK', ΔH, εE, εF, εK, εK', εH]
  · refine algHom_ext fun x => ?_
    cases x <;> simp [ΔE, ΔF, ΔK, ΔK', ΔH, εE, εF, εK, εK', εH]
  · refine LinearMap.ext fun x => antipode_left_of_gen Δ ε S (fun g => ?_) x
    cases g <;> simp [ΔE, ΔF, ΔK, ΔK', ΔH, εE, εF, εK, εK', εH, SE, SF, SK, SK', SH, hKK',
      hK'K]
    exact (congrArg (fun y : Restricted k q r => gen .E + y)
      ((neg_mul (gen .E * gen .Kinv) (gen .K)).trans
        (congrArg (fun y : Restricted k q r => -y)
          ((mul_assoc _ _ _).trans
            ((congrArg (fun y : Restricted k q r => gen .E * y) hK'K).trans (mul_one _)))))).trans
      (add_neg_cancel _)
  · refine LinearMap.ext fun x => antipode_right_of_gen Δ ε S (fun g => ?_) x
    cases g <;> simp [ΔE, ΔF, ΔK, ΔK', ΔH, εE, εF, εK, εK', εH, SE, SF, SK, SK', SH, hKK',
      hK'K]
    exact (congrArg (fun y : Restricted k q r => y + gen .F)
      ((mul_neg (gen .Kinv) (gen .K * gen .F)).trans
        (congrArg (fun y : Restricted k q r => -y)
          (((mul_assoc _ _ _).symm.trans
            (congrArg (fun y : Restricted k q r => y * gen .F) hK'K)).trans (one_mul _))))).trans
      (neg_add_cancel _)

/-- The Hopf structure of Costantino, Geer and Patureau-Mirand exists over `ℂ` at
`q = exp (π i / r)` for every `r ≥ 2`: the case of the sources. -/
theorem nonempty_hopfStructure_rootQ (r : ℕ) (hr : 2 ≤ r) :
    Nonempty (HopfStructure ℂ (UnrolledSl2.rootQ r) r) :=
  nonempty_hopfStructure_of_add_pow (by omega) fun _ _ h hx hy =>
    UnrolledSl2.add_pow_eq_zero_of_qcomm
      (A := Restricted ℂ (UnrolledSl2.rootQ r) r ⊗[ℂ] Restricted ℂ (UnrolledSl2.rootQ r) r)
      h hx hy

/-- The example of the page: the Hopf structure exists over the field with five elements at
`q = 2` and `r = 2`. -/
theorem nonempty_hopfStructure_zmod_five [Fact (Nat.Prime 5)] (q : (ZMod 5)ˣ)
    (h2 : (q : ZMod 5) = 2) : Nonempty (HopfStructure (ZMod 5) q 2) :=
  nonempty_hopfStructure_of_add_pow two_ne_zero fun x y h hx hy => by
    have e1 : (q : ZMod 5) ^ 2 = -1 := by rw [h2]; exact two_pow_zmod_five.2.2.2.1
    have h' : y * x = -(x * y) := by
      rw [h, e1]
      exact neg_one_smul (ZMod 5) (x * y)
    rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, hx, hy, h']
    abel

/-- The Hopf structure exists in the whole range of `RestrictedAt`: for `r ≥ 2` and a primitive
`2r`-th root of unity `q`, the square `q ^ 2` is a primitive `r`-th root of unity, and then
`(x + y) ^ r = x ^ r + y ^ r` whenever `y x = q² x y`. -/
theorem nonempty_hopfStructure_of_isPrimitiveRoot (k : Type) [Field k] (q : kˣ) (r : ℕ)
    (hr : r ≥ 2) (hq : IsPrimitiveRoot (q : k) (2 * r)) : Nonempty (HopfStructure k q r) :=
  nonempty_hopfStructure_of_add_pow (by omega) fun x y h hx hy => by
    have hp : IsPrimitiveRoot ((q : k) ^ 2) r := hq.pow (by omega) rfl
    rw [QOscillator.add_pow_of_isPrimitiveRoot (B := Restricted k q r ⊗[k] Restricted k q r) h hp
      (by omega), hx, hy, add_zero]

/-- There is at most one Hopf structure: the three maps are fixed by their values on the
generators. -/
theorem subsingleton_hopfStructure (k : Type) [Field k] (q : kˣ) (r : ℕ) :
    Subsingleton (HopfStructure k q r) := by
  refine ⟨fun S T => ?_⟩
  have hc : S.comul = T.comul := algHom_ext fun x => by
    cases x <;> simp only [S.comul_E, T.comul_E, S.comul_F, T.comul_F, S.comul_K, T.comul_K,
      S.comul_Kinv, T.comul_Kinv, S.comul_H, T.comul_H]
  have he : S.counit = T.counit := algHom_ext fun x => by
    cases x <;> simp only [S.counit_E, T.counit_E, S.counit_F, T.counit_F, S.counit_K,
      T.counit_K, S.counit_Kinv, T.counit_Kinv, S.counit_H, T.counit_H]
  have hs : S.antipode = T.antipode := algHom_ext fun x => by
    cases x <;> simp only [S.antipode_E, T.antipode_E, S.antipode_F, T.antipode_F,
      S.antipode_K, T.antipode_K, S.antipode_Kinv, T.antipode_Kinv, S.antipode_H,
      T.antipode_H]
  cases S
  cases T
  simp only [HopfStructure.mk.injEq]
  exact ⟨hc, he, hs⟩

/-- A Hopf structure on the restricted quantum group is the one inherited from the unrolled
quantum group: the quotient map commutes with the coproducts, the counits and the antipodes. -/
theorem hopfStructure_comp_ofUnrolled (k : Type) [Field k] (q : kˣ) (r : ℕ)
    (S : HopfStructure k q r) :
    S.comul.comp (ofUnrolled k q r) =
        (Algebra.TensorProduct.map (ofUnrolled k q r) (ofUnrolled k q r)).comp
          UnrolledSl2.comulAlgHom ∧
      S.counit.comp (ofUnrolled k q r) = UnrolledSl2.counitAlgHom ∧
      S.antipode.comp (ofUnrolled k q r) =
        (AlgHom.op (ofUnrolled k q r)).comp UnrolledSl2.antipodeAlgHom := by
  refine ⟨UnrolledSl2.hom_ext (B := Restricted k q r ⊗[k] Restricted k q r) ?_ ?_ ?_ ?_ ?_,
    UnrolledSl2.hom_ext (B := k) ?_ ?_ ?_ ?_ ?_,
    UnrolledSl2.hom_ext (B := (Restricted k q r)ᵐᵒᵖ) ?_ ?_ ?_ ?_ ?_⟩ <;>
  simp [ofUnrolled_E, ofUnrolled_F, ofUnrolled_K, ofUnrolled_Kinv, ofUnrolled_H, S.comul_E,
    S.comul_F, S.comul_K, S.comul_Kinv, S.comul_H, S.counit_E, S.counit_F, S.counit_K,
    S.counit_Kinv, S.counit_H, S.antipode_E, S.antipode_F, S.antipode_K, S.antipode_Kinv,
    S.antipode_H]

/-- Outside the range of the sources the structure need not exist: over `ℚ` at `q = 2` and
`r = 2` the coproduct of `E ^ 2 = 0` would be `(q + q⁻¹) E ⊗ E K ≠ 0`. -/
theorem isEmpty_hopfStructure_rat (q : ℚˣ) (h2 : (q : ℚ) = 2) :
    IsEmpty (HopfStructure ℚ q 2) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨φ, hE, hF, hK, hK', hH⟩ :=
    exists_algHom_matrix ℚ q 2 (by rw [h2]; norm_num) le_rfl
  have h0 : S.comul (gen .E) * S.comul (gen .E) = 0 := by
    rw [← map_mul, ← sq, (gen_relations ℚ q 2 _ _ _ _ _ rfl rfl rfl rfl rfl).2.2.2.2.2.2.2.2.2.1,
      map_zero]
  rw [S.comul_E] at h0
  have h1 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2) ∘ₗ φ.toLinearMap)
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2) ∘ₗ φ.toLinearMap)) h0
  simp [add_mul, mul_add, hE, hK, h2] at h1
  norm_num at h1

end Hopf

end QuantumSl2.RestrictedSanity
