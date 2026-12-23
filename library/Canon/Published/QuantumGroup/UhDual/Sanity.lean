/-
Tests for the dual of a representation of the h-adic quantum group.
-/
import Canon.Published.QuantumGroup.UhDual
import Canon.Lemmas.QuantumGroup.UhStandardRep
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Tests for the dual of a representation of `U_h(𝔤)`

* The dual is the only representation on the linear forms for which the evaluation is invariant
  under the coproduct.
* The two-dimensional representation of rank one is isomorphic to its dual, by a map that sends
  the highest weight vector to the linear form of the lowest one; the dual is not the
  representation by transposes of the inverse antipode.
* The double dual is the given representation composed with the square of the antipode.
-/

namespace Published.QuantumGroup

open PowerSeries

open _root_.QuantumGroup

section General

variable {I k V : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  [AddCommGroup V] [Module k⟦X⟧ V]

/-- The evaluation of forms on vectors is invariant under `E_i`, whose coproduct is
`E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem uhDualRep_E_evaluation (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (i : I)
    (φ : Module.Dual k⟦X⟧ V) (v : V) :
    uhDualRep ρ (UhB.E k C t i) φ v +
      uhDualRep ρ (UhB.K k C t i : UhB k C t) φ (ρ (UhB.E k C t i) v) = 0 := by
  change φ (ρ (UhB.antipode k C t (UhB.E k C t i)) v) +
    φ (ρ (UhB.antipode k C t (UhB.K k C t i : UhB k C t)) (ρ (UhB.E k C t i) v)) = 0
  rw [UhB.antipode_E, UhB.antipode_K, map_neg, map_mul, LinearMap.neg_apply, map_neg,
    Module.End.mul_apply, neg_add_cancel]

/-- The evaluation of forms on vectors is invariant under `F_i`, whose coproduct is
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem uhDualRep_F_evaluation (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (i : I)
    (φ : Module.Dual k⟦X⟧ V) (v : V) :
    uhDualRep ρ (UhB.F k C t i) φ (ρ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) v) +
      φ (ρ (UhB.F k C t i) v) = 0 := by
  change φ (ρ (UhB.antipode k C t (UhB.F k C t i))
    (ρ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) v)) + φ (ρ (UhB.F k C t i) v) = 0
  rw [← Module.End.mul_apply, ← map_mul, UhB.antipode_F, neg_mul, mul_assoc, Units.mul_inv,
    mul_one, map_neg, LinearMap.neg_apply, map_neg, neg_add_cancel]

/-- The evaluation of forms on vectors is invariant under `H_i`, whose coproduct is
`H_i ⊗ 1 + 1 ⊗ H_i`. -/
theorem uhDualRep_H_evaluation (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (i : I)
    (φ : Module.Dual k⟦X⟧ V) (v : V) :
    uhDualRep ρ (UhB.H k C t i) φ v + φ (ρ (UhB.H k C t i) v) = 0 := by
  change φ (ρ (UhB.antipode k C t (UhB.H k C t i)) v) + φ (ρ (UhB.H k C t i) v) = 0
  rw [UhB.antipode_H, map_neg, LinearMap.neg_apply, map_neg, neg_add_cancel]

/-- The evaluation of forms on vectors is invariant under the group-like element `K_i`. -/
theorem uhDualRep_K_evaluation (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (i : I)
    (φ : Module.Dual k⟦X⟧ V) (v : V) :
    uhDualRep ρ (UhB.K k C t i : UhB k C t) φ (ρ (UhB.K k C t i : UhB k C t) v) = φ v := by
  change φ (ρ (UhB.antipode k C t (UhB.K k C t i : UhB k C t))
    (ρ (UhB.K k C t i : UhB k C t) v)) = φ v
  rw [← Module.End.mul_apply, ← map_mul, UhB.antipode_K, Units.inv_mul, map_one,
    Module.End.one_apply]

omit [Algebra ℚ k] in
/-- The algebra of endomorphisms of the module of linear forms is separated. -/
private theorem isHausdorff_end_dual :
    IsHausdorff (Ideal.span {(X : k⟦X⟧)}) (Module.End k⟦X⟧ (Module.Dual k⟦X⟧ V)) := by
  have h0 : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) k⟦X⟧ := inferInstance
  refine ⟨fun x hx => LinearMap.ext fun φ => LinearMap.ext fun v => h0.haus' _ fun n => ?_⟩
  have h := (hx n).map (LinearMap.applyₗ v ∘ₗ LinearMap.applyₗ φ :
    Module.End k⟦X⟧ (Module.Dual k⟦X⟧ V) →ₗ[k⟦X⟧] k⟦X⟧)
  rw [map_zero] at h
  refine h.mono ?_
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

/-- The dual is the only representation on the linear forms for which the evaluation is invariant
under the coproduct. -/
theorem eq_uhDualRep {ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V}
    {σ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ (Module.Dual k⟦X⟧ V)}
    (hE : ∀ i φ v, σ (UhB.E k C t i) φ v +
      σ (UhB.K k C t i : UhB k C t) φ (ρ (UhB.E k C t i) v) = 0)
    (hF : ∀ i φ v,
      σ (UhB.F k C t i) φ (ρ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) v) +
        φ (ρ (UhB.F k C t i) v) = 0)
    (hH : ∀ i φ v, σ (UhB.H k C t i) φ v + φ (ρ (UhB.H k C t i) v) = 0)
    (hK : ∀ i φ v, σ (UhB.K k C t i : UhB k C t) φ (ρ (UhB.K k C t i : UhB k C t) v) = φ v) :
    σ = uhDualRep ρ := by
  have := isHausdorff_end_dual (k := k) (V := V)
  have h1 (i) (v : V) : v = ρ (UhB.K k C t i : UhB k C t)
      (ρ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) v) := by
    rw [← Module.End.mul_apply, ← map_mul, Units.mul_inv, map_one, Module.End.one_apply]
  have h2 (i) (v : V) : v = ρ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
      (ρ (UhB.K k C t i : UhB k C t) v) := by
    rw [← Module.End.mul_apply, ← map_mul, Units.inv_mul, map_one, Module.End.one_apply]
  have h3 (i) : σ (UhB.K k C t i : UhB k C t) = uhDualRep ρ (UhB.K k C t i : UhB k C t) := by
    refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
    rw [h1 i v, hK, uhDualRep_K_evaluation]
  refine UhB.hom_ext (B' := Module.End k⟦X⟧ (Module.Dual k⟦X⟧ V)) (fun i => ?_) (fun i => ?_)
    fun i => ?_
  · refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
    have h4 := uhDualRep_E_evaluation ρ i φ v
    rw [← h3] at h4
    exact add_right_cancel ((hE i φ v).trans h4.symm)
  · refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
    rw [h2 i v]
    exact add_right_cancel ((hF i φ _).trans (uhDualRep_F_evaluation ρ i φ _).symm)
  · refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
    exact add_right_cancel ((hH i φ v).trans (uhDualRep_H_evaluation ρ i φ v).symm)

/-- An element acts on the double dual of a representation as its image under the square of the
antipode acts on the representation. -/
theorem uhDualRep_uhDualRep (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (x : UhB k C t) (v : V) :
    uhDualRep (uhDualRep ρ) x (Module.Dual.eval k⟦X⟧ V v) =
      Module.Dual.eval k⟦X⟧ V (ρ (UhB.antipode k C t (UhB.antipode k C t x)) v) :=
  rfl

end General

section RankOne

variable {k I : Type*} [Field k] [CharZero k] [Subsingleton I] (C : CartanDatum I) {t : k⟦X⟧}
  (ht : constantCoeff t ≠ 0) (i : I)

/-- The matrices of the two-dimensional representation. -/
private theorem stdEnd_one_apply (v : Fin 2 → k⟦X⟧) :
    UhB.stdEnd k C t 1 ht (UhB.E k C t i) v = ![v 1, 0] ∧
      UhB.stdEnd k C t 1 ht (UhB.F k C t i) v = ![0, v 0] ∧
      UhB.stdEnd k C t 1 ht (UhB.H k C t i) v = ![v 0, -v 1] ∧
      UhB.stdEnd k C t 1 ht (UhB.K k C t i : UhB k C t) v =
        ![((UhB.q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) * v 0,
          (((UhB.q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) * v 1] ∧
      UhB.stdEnd k C t 1 ht (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) v =
        ![(((UhB.q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) * v 0,
          ((UhB.q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) * v 1] := by
  simp only [UhB.stdEnd_apply, UhB.stdRep_E, UhB.stdRep_F, UhB.stdRep_H, UhB.stdRep_K]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext a <;> fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, UhB.stdE, UhB.stdF, UhB.stdH, Matrix.diagonal_apply]
  linear_combination (-v 1) * map_ofNat (PowerSeries.C (R := k)) 2

/-- On the two-dimensional representation `E` and `F` act on the dual basis with the parameter of
the antipode: `E e⁰ = -q⁻¹ e¹` and `F e¹ = -q e⁰`. -/
theorem uhDualRep_stdEnd_one_proj (v : Fin 2 → k⟦X⟧) :
    uhDualRep (UhB.stdEnd k C t 1 ht) (UhB.E k C t i) (LinearMap.proj 0) v =
        -((((UhB.q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) * v 1) ∧
      uhDualRep (UhB.stdEnd k C t 1 ht) (UhB.F k C t i) (LinearMap.proj 1) v =
        -(((UhB.q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) * v 0) := by
  constructor
  · change (UhB.stdEnd k C t 1 ht (UhB.antipode k C t (UhB.E k C t i)) v) 0 = _
    rw [UhB.antipode_E, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply,
      (stdEnd_one_apply C ht i _).1, (stdEnd_one_apply C ht i _).2.2.2.2]
    simp
  · change (UhB.stdEnd k C t 1 ht (UhB.antipode k C t (UhB.F k C t i)) v) 1 = _
    rw [UhB.antipode_F, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply,
      (stdEnd_one_apply C ht i _).2.2.2.1, (stdEnd_one_apply C ht i _).2.1]
    simp

/-- The two-dimensional representation of rank one is isomorphic to its dual: the map that sends
`e₀` to `e¹` and `e₁` to `-q e⁰` is an isomorphism of representations. -/
theorem exists_equiv_uhDualRep_stdEnd_one :
    ∃ J : (Fin 2 → k⟦X⟧) ≃ₗ[k⟦X⟧] Module.Dual k⟦X⟧ (Fin 2 → k⟦X⟧),
      (∀ v w, J v w = v 0 * w 1 - ((UhB.q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) * (v 1 * w 0)) ∧
      ∀ x v, J (UhB.stdEnd k C t 1 ht x v) = uhDualRep (UhB.stdEnd k C t 1 ht) x (J v) := by
  let q : (k⟦X⟧)ˣ := UhB.q k t ^ C.d i
  let f : (Fin 2 → k⟦X⟧) →ₗ[k⟦X⟧] Module.Dual k⟦X⟧ (Fin 2 → k⟦X⟧) :=
    LinearMap.mk₂ k⟦X⟧ (fun v w => v 0 * w 1 - (q : k⟦X⟧) * (v 1 * w 0))
      (fun _ _ _ => by simp only [Pi.add_apply]; ring)
      (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ => by simp only [Pi.add_apply]; ring)
      (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let g : Module.Dual k⟦X⟧ (Fin 2 → k⟦X⟧) →ₗ[k⟦X⟧] (Fin 2 → k⟦X⟧) :=
    { toFun φ := ![φ (Pi.single 1 1), -((q⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) * φ (Pi.single 0 1)]
      map_add' φ ψ := by ext a : 1; fin_cases a <;> simp [mul_add]
      map_smul' c φ := by ext a : 1; fin_cases a <;> simp [mul_left_comm] }
  have hf (v w) : f v w = v 0 * w 1 - (q : k⟦X⟧) * (v 1 * w 0) := rfl
  have hfg : f ∘ₗ g = LinearMap.id := by
    refine LinearMap.ext fun φ => LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_
    fin_cases a <;> simp [hf, g]
  have hgf : g ∘ₗ f = LinearMap.id := by
    refine LinearMap.ext fun v => funext fun a => ?_
    fin_cases a <;> simp [hf, g]
  have := isHausdorff_end_dual (k := k) (V := Fin 2 → k⟦X⟧)
  let J : (Fin 2 → k⟦X⟧) ≃ₗ[k⟦X⟧] Module.Dual k⟦X⟧ (Fin 2 → k⟦X⟧) :=
    .ofLinearMap f g hfg hgf
  have key : (J.conjAlgEquiv k⟦X⟧).toAlgHom.comp (UhB.stdEnd k C t 1 ht) =
      uhDualRep (UhB.stdEnd k C t 1 ht) := by
    have h (x : UhB k C t) (hx : ∀ v w, f (UhB.stdEnd k C t 1 ht x v) w =
        f v (UhB.stdEnd k C t 1 ht (UhB.antipode k C t x) w)) :
        (J.conjAlgEquiv k⟦X⟧).toAlgHom.comp (UhB.stdEnd k C t 1 ht) x =
          uhDualRep (UhB.stdEnd k C t 1 ht) x := by
      refine LinearMap.ext fun φ => LinearMap.ext fun w => (hx (g φ) w).trans ?_
      exact congrArg (fun ψ : Module.Dual k⟦X⟧ (Fin 2 → k⟦X⟧) =>
        ψ (UhB.stdEnd k C t 1 ht (UhB.antipode k C t x) w)) (LinearMap.congr_fun hfg φ)
    refine UhB.hom_ext (B' := Module.End k⟦X⟧ (Module.Dual k⟦X⟧ (Fin 2 → k⟦X⟧)))
      (fun j => h _ fun v w => ?_) (fun j => h _ fun v w => ?_) fun j => h _ fun v w => ?_ <;>
      rw [Subsingleton.elim j i]
    · rw [UhB.antipode_E, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply,
        (stdEnd_one_apply C ht i _).1, (stdEnd_one_apply C ht i w).1,
        (stdEnd_one_apply C ht i _).2.2.2.2, hf, hf]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Matrix.cons_val_fin_one]
      linear_combination (-(v 1 * w 1)) * q.mul_inv
    · rw [UhB.antipode_F, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply,
        (stdEnd_one_apply C ht i _).2.2.2.1, (stdEnd_one_apply C ht i _).2.1,
        (stdEnd_one_apply C ht i _).2.1, hf, hf]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Matrix.cons_val_fin_one]
      ring
    · rw [UhB.antipode_H, map_neg, LinearMap.neg_apply,
        (stdEnd_one_apply C ht i _).2.2.1, (stdEnd_one_apply C ht i _).2.2.1, hf, hf]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Matrix.cons_val_fin_one]
      ring
  refine ⟨J, hf, fun x v => ?_⟩
  rw [← key]
  exact congrArg (fun u => f (UhB.stdEnd k C t 1 ht x u)) (LinearMap.congr_fun hgf v).symm

end RankOne

end Published.QuantumGroup
