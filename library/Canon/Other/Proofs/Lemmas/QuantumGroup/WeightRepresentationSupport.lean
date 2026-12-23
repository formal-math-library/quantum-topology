import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Opposite

/-!
# Weights and Cartan operators of weight representations

A weight representation has finitely many weights; the projections on its weight spaces sum to the
identity, and the operators `K i`, `K i⁻¹` are inverse to each other and twist the `E j`, `F j`.

## Main results

* `Canon.WeightRepresentation.exists_weights`
* `Canon.WeightRepresentation.sum_weightProj`
-/

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

namespace WeightRepresentation

variable (V : WeightRepresentation R q)

/-- Outside a finite set of weights every weight space is zero. -/
theorem exists_weights : ∃ s : Finset X, ∀ μ ∉ s, V.weightSpace μ = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
    ((Submodule.fg_iff_compact _).1 (Module.Finite.fg_top (R := S) (M := V.space))) V.weightSpace
    V.iSup_weightSpace.ge
  refine ⟨s, fun μ hμ => le_bot_iff.1 ?_⟩
  refine le_trans (le_inf le_rfl ?_) (V.weightSpace_indep μ).le_bot
  exact le_top.trans (hs.trans (iSup₂_le fun ν hν =>
    le_iSup₂_of_le ν (fun e => hμ (e ▸ hν)) le_rfl))

open Classical in
/-- The projection on the weight space of `μ`. -/
def weightProj (μ : X) : Module.End S V.space :=
  V.weightScalar fun ν => if ν = μ then 1 else 0

theorem weightProj_self {μ : X} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.weightProj μ v = v := by
  simp [weightProj, V.weightScalar_apply _ hv]

theorem weightProj_ne {μ ν : X} (h : ν ≠ μ) {v : V.space} (hv : v ∈ V.weightSpace ν) :
    V.weightProj μ v = 0 := by
  simp [weightProj, V.weightScalar_apply _ hv, h]

theorem weightProj_mem (μ : X) (v : V.space) : V.weightProj μ v ∈ V.weightSpace μ := by
  refine (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun
    (V.ext_weight (f := (V.weightSpace μ).mkQ ∘ₗ V.weightProj μ) (g := 0) fun ν x hx => ?_) v)
  rcases eq_or_ne ν μ with rfl | h
  · simpa [V.weightProj_self hx] using (Submodule.Quotient.mk_eq_zero _).2 hx
  · simp [V.weightProj_ne h hx]

/-- The projections on the weight spaces of a set that contains every weight sum to the identity. -/
theorem sum_weightProj {s : Finset X} (hs : ∀ μ ∉ s, V.weightSpace μ = ⊥) :
    ∑ μ ∈ s, V.weightProj μ = 1 := by
  refine V.ext_weight fun ν v hv => ?_
  simp only [LinearMap.sum_apply, Module.End.one_apply]
  by_cases hν : ν ∈ s
  · rw [Finset.sum_eq_single ν (fun μ _ h => V.weightProj_ne h.symm hv)
      (fun h => (h hν).elim), V.weightProj_self hv]
  · rw [hs ν hν, Submodule.mem_bot] at hv
    simp [hv]

theorem Kinv_mul_K (i : I) : V.Kinv i * V.K i = 1 :=
  V.ext_weight fun μ v hv => by
    simp [V.K_apply i hv, V.Kinv_apply i hv, smul_smul]

theorem K_mul_Kinv (i : I) : V.K i * V.Kinv i = 1 :=
  V.ext_weight fun μ v hv => by
    simp [V.K_apply i hv, V.Kinv_apply i hv, smul_smul]

theorem Kinv_mul_E (i j : I) :
    V.Kinv i * V.E j = (((q ^ D.d i) ^ (-D.a i j) : Sˣ) : S) • (V.E j * V.Kinv i) :=
  V.ext_weight fun μ v hv => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, V.Kinv_apply i hv, map_smul,
      V.Kinv_apply i (V.E_mem j μ v hv), smul_smul, KValue_add, KValue_root, mul_inv,
      ← Units.val_mul, zpow_neg, mul_comm]

theorem K_mul_F (i j : I) :
    V.K i * V.F j = (((q ^ D.d i) ^ (-D.a i j) : Sˣ) : S) • (V.F j * V.K i) :=
  V.ext_weight fun μ v hv => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, V.K_apply i hv, map_smul,
      V.K_apply i (V.F_mem j μ v hv), smul_smul, sub_eq_add_neg, KValue_add, KValue_neg,
      KValue_root, ← Units.val_mul, zpow_neg, mul_comm]

end WeightRepresentation

/-- The transpose, as a homomorphism to the opposite of the endomorphisms of the dual. -/
def transposeAlgHom (S : Type u) [CommRing S] (M : Type*) [AddCommGroup M] [Module S M] :
    Module.End S M →ₐ[S] (Module.End S (Module.Dual S M))ᵐᵒᵖ :=
  AlgHom.ofLinearMap
    ((MulOpposite.opLinearEquiv S).toLinearMap ∘ₗ Module.Dual.transpose) rfl fun _ _ => rfl

theorem transposeAlgHom_apply {M : Type*} [AddCommGroup M] [Module S M] (f : Module.End S M) :
    transposeAlgHom S M f = MulOpposite.op f.dualMap := rfl

end Canon

end
