/-
Tests for the bar involution of a quantum group as a linear map and the conjugate comultiplication.
-/
import Canon.Lemmas.Links3.QuantumGroup.BarComultiplication
import Canon.Lemmas.QuantumGroup.RankOneVectorRep
import Canon.Lemmas.QuantumGroup.RMatrix.Graded
import Canon.Published3.QuantumGroup.BarComultiplication
import Canon.QuantumGroup.UqBar

/-!
# Tests for the bar involution as a linear map and the conjugate comultiplication

* The bar map has the stated values.  Over `ℚ(q)` the bar involution `ψ` of the library is this map
  followed by the semilinear map from the quantum group at `q⁻¹` that fixes the generators.
* The conjugate comultiplication `Δ̄` has the stated values, over `ℚ(q)` it is `(ψ ⊗ ψ) Δ ψ`, and it
  is not `Δ`.
* On the tensor square of the vector representation of quantum `sl₂` the quasi-R-matrix `Θ`
  satisfies `Δ(u) Θ = Θ Δ̄(u)`.
-/

noncomputable section

namespace Published3.QuantumGroup.BarComultiplicationSanity

open _root_.QuantumGroup
open scoped TensorProduct

variable {k : Type*} [Field k] {q : kˣ} {I : Type*} {Λ : Type*} [AddCommGroup Λ]
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- Value: the bar map on the generators. -/
theorem bar_generators :
    (∀ i, barEquiv k q R (Uq.E k q R i) = Uq.E k q⁻¹ R i) ∧
      (∀ i, barEquiv k q R (Uq.F k q R i) = Uq.F k q⁻¹ R i) ∧
      ∀ μ, barEquiv k q R (Uq.K k q R μ) = Uq.K k q⁻¹ R (-μ) :=
  ⟨barEquiv_E, barEquiv_F, barEquiv_K⟩

/-- Link: over `ℚ(q)` the bar involution `ψ` is the bar map followed by the semilinear map from the
quantum group at `q⁻¹` that fixes the generators. -/
theorem exists_barInvolution_eq :
    ∃ θ : Uq (RatFunc ℚ) Udot.indeterminate⁻¹ R →+* Uq (RatFunc ℚ) Udot.indeterminate R,
      (∀ (f : RatFunc ℚ) (x), θ (f • x) = ratFuncBar f • θ x) ∧
        (∀ i, θ (Uq.E _ _ R i) = Uq.E _ _ R i) ∧ (∀ i, θ (Uq.F _ _ R i) = Uq.F _ _ R i) ∧
        (∀ μ, θ (Uq.K _ _ R μ) = Uq.K _ _ R μ) ∧
        ∀ x, Uq.barInvolution R x = θ (barEquiv _ _ R x) := by
  obtain ⟨-, h, hE, hF, hK⟩ := (Uq.existsUnique_bar R).choose_spec.1
  refine ⟨(Uq.barInvolution R).comp (barEquiv (RatFunc ℚ) Udot.indeterminate R).symm.toRingHom,
    fun f x => ?_, fun i => ?_, fun i => ?_, fun μ => ?_, fun x => ?_⟩
  · exact (congrArg (Uq.barInvolution R) (map_smul (barEquiv _ _ R).symm f x)).trans (h f _)
  · exact (congrArg (Uq.barInvolution R) (barEquiv_symm_E i)).trans (hE i)
  · exact (congrArg (Uq.barInvolution R) (barEquiv_symm_F i)).trans (hF i)
  · exact (congrArg (Uq.barInvolution R) (barEquiv_symm_K μ)).trans
      ((hK _).trans (by rw [neg_neg]))
  · exact congrArg (Uq.barInvolution R) ((barEquiv _ _ R).symm_apply_apply x).symm

/-- Value: the conjugate comultiplication on the generators. -/
theorem barComul_generators :
    (∀ i, barComul k q R (Uq.E k q R i) =
        Uq.E k q R i ⊗ₜ[k] 1 + Uq.K k q R (-R.root i) ⊗ₜ[k] Uq.E k q R i) ∧
      (∀ i, barComul k q R (Uq.F k q R i) =
        Uq.F k q R i ⊗ₜ[k] Uq.K k q R (R.root i) + 1 ⊗ₜ[k] Uq.F k q R i) ∧
      ∀ μ, barComul k q R (Uq.K k q R μ) = Uq.K k q R μ ⊗ₜ[k] Uq.K k q R μ :=
  ⟨barComul_E, barComul_F, barComul_K⟩

/-- Link: with the factors exchanged it is the conjugate comultiplication `Uq.comulBar`, which
belongs to the opposite convention for `Δ`. -/
theorem barComul_eq_comm_comulBar (x : Uq k q R) :
    barComul k q R x = TensorProduct.comm k _ _ (Uq.comulBar k q R x) := by
  have h : barComul k q R =
      (Algebra.TensorProduct.comm k (Uq k q R) (Uq k q R)).toAlgHom.comp (Uq.comulBar k q R) := by
    refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
    · simp [Uq.comulBar_E, add_comm]
    · simp [Uq.comulBar_F, add_comm]
    · simp [Uq.comulBar_K]
  exact DFunLike.congr_fun h x

/-- Link: over `ℚ(q)` it is conjugate to the comultiplication `Δ` under the bar involution `ψ`, that
is `Δ̄ (ψ x) = (ψ ⊗ ψ) (Δ x)`. -/
theorem barComul_barInvolution
    (ψ : Uq (RatFunc ℚ) Udot.indeterminate R →ₛₗ[ratFuncBar] Uq (RatFunc ℚ) Udot.indeterminate R)
    (hψ : ∀ x, ψ x = Uq.barInvolution R x) (x : Uq (RatFunc ℚ) Udot.indeterminate R) :
    barComul _ _ R (ψ x) =
      TensorProduct.map ψ ψ ((Uq.bialgebraCop (RatFunc ℚ) Udot.indeterminate R).comul x) := by
  obtain ⟨-, h, hE, hF, hK⟩ := (Uq.existsUnique_bar R).choose_spec.1
  have hE' : ∀ i, ψ (Uq.E _ _ R i) = Uq.E _ _ R i := fun i => (hψ _).trans (hE i)
  have hF' : ∀ i, ψ (Uq.F _ _ R i) = Uq.F _ _ R i := fun i => (hψ _).trans (hF i)
  have hK' : ∀ μ, ψ (Uq.K _ _ R μ) = Uq.K _ _ R (-μ) := fun μ => (hψ _).trans (hK μ)
  have h1 : ψ 1 = 1 := (hψ 1).trans (map_one _)
  have hm : ∀ s t, ψ (s * t) = ψ s * ψ t := fun s t => by rw [hψ, hψ, hψ, map_mul]
  have hmul : ∀ s t, TensorProduct.map ψ ψ (s * t) =
      TensorProduct.map ψ ψ s * TensorProduct.map ψ ψ t := fun s t => by
    induction s with
    | zero => simp
    | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
    | tmul a b =>
      induction t with
      | zero => simp
      | add c d hc hd => rw [mul_add, map_add, hc, hd, map_add, mul_add]
      | tmul c d => simp [hm]
  change _ = TensorProduct.map ψ ψ (Uq.comulOp _ _ R x)
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smulₛₗ, h1, map_smul, map_one, map_smul,
      map_one, LinearMap.map_smulₛₗ, Algebra.TensorProduct.one_def, TensorProduct.map_tmul, h1]
  | E i => simp [hE', hK', h1]
  | F i => simp [hF', hK', h1]
  | K μ => simp [hK']
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => rw [hm, map_mul, map_mul, hmul, hx, hy]

/-- The conjugate comultiplication is not `Δ`. -/
theorem barComul_ne (i : I) (hr : R.root i ≠ -R.root i)
    (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) :
    barComul k q R (Uq.E k q R i) ≠ (Uq.bialgebraCop k q R).comul (Uq.E k q R i) := by
  change _ ≠ Uq.comulOp k q R (Uq.E k q R i)
  rw [barComul_E, Uq.comulOp_E, Ne, add_right_inj]
  intro h
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k (Uq.E_ne_zero_of_root_ne R i hr hq)
  have h' := congrArg (fun t => TensorProduct.rid k _ (LinearMap.lTensor _ f t)) h
  simp only [LinearMap.lTensor_tmul, hf, TensorProduct.rid_tmul, one_smul] at h'
  exact hr (Uq.K_injective k q R h').symm

/-- Property: on the tensor square of the vector representation `ρ` of quantum `sl₂` the
quasi-R-matrix `Θ = 1 - (p - p⁻¹) F ⊗ E`, `p = q ^ (2 m + 2)`, satisfies `Δ(u) Θ = Θ Δ̄(u)`. -/
theorem quasi_rMatrix_mul (m : ℕ) (hq : (q : k) ^ (4 * (m + 1)) ≠ 1)
    (u : Uq k q (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1)))) :
    let ρ := Uq.vectorRep k q m hq
    let Θ : Matrix (Fin 2) (Fin 2) k ⊗[k] Matrix (Fin 2) (Fin 2) k :=
      1 - ((q : k) ^ (2 * m + 2) - ((q : k) ^ (2 * m + 2))⁻¹) •
        (!![0, 0; 1, 0] ⊗ₜ[k] !![0, 1; 0, 0])
    Algebra.TensorProduct.map ρ ρ ((Uq.bialgebraCop k q _).comul u) * Θ =
      Θ * Algebra.TensorProduct.map ρ ρ (barComul k q _ u) := by
  have h : ∀ x : Matrix (Fin 2) (Fin 2) k, x = !![0, 1; 0, 0] ∨ x = !![0, 0; 1, 0] → x * x = 0 := by
    rintro x (rfl | rfl) <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hd : ((q ^ (CartanDatum.rankOneFin (2 * m + 1)).d 0 : kˣ) : k) = (q : k) ^ (2 * m + 2) := rfl
  refine comulOp_mul_eq_mul_barComul 0 (Uq.vectorRep k q m hq) (h _ (.inl (Uq.vectorRep_E ..)))
    (h _ (.inr (Uq.vectorRep_F ..))) ?_ ?_ u
  · rw [Units.val_inv_eq_inv_val, hd]
    exact Uq.pow_symmetrizer_sub_inv_ne_zero k q m hq
  · rw [Units.val_inv_eq_inv_val, hd, Uq.vectorRep_E, Uq.vectorRep_F]

end Published3.QuantumGroup.BarComultiplicationSanity

end
