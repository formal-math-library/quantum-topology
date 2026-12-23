import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.Commutation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.Evaluation

/-!
# The Drinfeld–Jimbo R-matrix at a pair of actions by series

Two actions by series with commuting images which correspond to representations of the quantum
group over a field send `Δᵒᵖ(x) R - R Δ(x)` to zero for the Drinfeld–Jimbo comultiplication and
R-matrix.

## Main results

* `Canon.FormalQuantumGroup.Evaluates.isPairEvaluation`: the pair of actions as an evaluation.
* `Canon.FormalQuantumGroup.Evaluates.flip_comul_mul_eq_zero`: the vanishing.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

/-- Half the doubled scaling is the symmetriser. -/
theorem half_doubledScaling (D : CartanDatum I) (i : I) :
    half (D.doubledScaling k) i = (D.d i : k) := by
  rw [half, CartanDatum.doubledScaling, Units.coe_map]
  change algebraMap ℚ k (1 / 2) * algebraMap ℚ k (2 * (D.d i : ℚ)) = (D.d i : k)
  rw [← map_mul, show (1 / 2 : ℚ) * (2 * (D.d i : ℚ)) = D.d i by ring, map_natCast]

variable [Fintype I] [DecidableEq I] {L : Type*} [Field L] {B : Type*} [Ring B] [Algebra k B]
  {A : Type*} [Ring A] [Algebra L A] {D : CartanDatum I} {q : Lˣ} {σ : PowerSeries k →+* L}
  {ι : PowerSeries B →+* A} {φ φ' : Free I k →ₐ[k] PowerSeries B}
  {π π' : QuantumGroup D.rootLattice q →ₐ[L] A} {h h' : I → B}

omit [Fintype I] [DecidableEq I] in
/-- A pair of actions with commuting images that kill the relations is an evaluation at the pair of
representations. -/
theorem Evaluates.isPairEvaluation {d : I → kˣ} (hev : Evaluates D d q σ ι φ π h)
    (hev' : Evaluates D d q σ ι φ' π' h') (hc : ∀ x y, Commute (φ x) (φ' y))
    (hφ : ∀ r, Rel d D.a r → HAdic.extend φ r = 0)
    (hφ' : ∀ r, Rel d D.a r → HAdic.extend φ' r = 0) :
    IsPairEvaluation d (ι.comp (HAdic.extend (pairEval φ φ' hc)).toRingHom) π π' := by
  have hC : ∀ (ψ : Free I k →ₐ[k] PowerSeries B) (x : Free I k),
      HAdic.extend ψ (C x) = ψ x := HAdic.extend_apply_C
  have hk : ∀ (ψ : Free I k →ₐ[k] PowerSeries B) (g : I → B),
      (∀ i, ψ (freeH i) = C (g i)) → ∀ i,
      HAdic.extend ψ (kSeries d i (freeH i)) = expSeries (k := k) (half d i • g i) :=
    fun ψ g hg i ↦ extend_expSeries_of_apply ψ (by
      rw [map_smul, hg]
      exact (map_smul (constSeries k B) _ _).symm)
  have h0 := fun u ↦ (pairEval_legSeries φ φ' hc u).1
  have h1 := fun u ↦ (pairEval_legSeries φ φ' hc u).2
  refine ⟨fun x hx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · suffices HAdic.extend (pairEval φ φ' hc) x = 0 by simp [this]
    refine HAdic.extend_eq_zero_of_mem_closedSpan _ (fun y hy ↦ ?_) hx
    obtain ⟨i, r, hr, rfl⟩ := hy
    fin_cases i
    · exact (h0 r).trans (hφ r hr)
    · exact (h1 r).trans (hφ' r hr)
  all_goals simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · rw [h0, hC, hev.map_E]
  · rw [h0, hC, hev.map_F]
  · rw [h0, hk φ h hev.action_H, hev.map_Ki]
  · rw [h1, hC, hev'.map_E]
  · rw [h1, hC, hev'.map_F]
  · rw [h1, hk φ' h' hev'.action_H, hev'.map_Ki]

/-- Actions corresponding to representations over a field send `Δᵒᵖ(x) R - R Δ(x)` to zero. -/
theorem Evaluates.flip_comul_mul_eq_zero (hev : Evaluates D (D.doubledScaling k) q σ ι φ π h)
    (hev' : Evaluates D (D.doubledScaling k) q σ ι φ' π' h') (hc : ∀ x y, Commute (φ x) (φ' y))
    (hφ : ∀ r, Rel (D.doubledScaling k) D.a r → HAdic.extend φ r = 0)
    (hφ' : ∀ r, Rel (D.doubledScaling k) D.a r → HAdic.extend φ' r = 0)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType) {w : List I}
    (hw : D.IsLongestWord w) (hι : Function.Injective ι) {N : ℕ}
    (hN : QuantumGroup.IsRootNilpotent π π' N w) (hπ : ∀ x y, Commute (π x) (π' y))
    (x : Free I k) :
    HAdic.extend (pairEval φ φ' hc)
        (HAdic.flip (drinfeldJimboComul (D.doubledScaling k) x) * drinfeldJimboRSeries k D w -
          drinfeldJimboRSeries k D w * drinfeldJimboComul (D.doubledScaling k) x) = 0 := by
  refine hι ((map_zero ι).symm ▸ ?_)
  refine (hev.isPairEvaluation hev' hc hφ hφ').flip_comul_mul
    (c := drinfeldJimboCartan k D)
    (fun j m ↦ by rw [half_doubledScaling]; exact (drinfeldJimboCartan_apply k D hD j).1 m)
    (fun j l ↦ by rw [half_doubledScaling]; exact (drinfeldJimboCartan_apply k D hD j).2 l)
    hq hD hw hπ hN ?_ x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hev.map_drinfeldJimboRSeries hev' hq hc hι hN hπ]
  refine congrArg _ (congrArg ι (extend_expSeries_of_apply _ ?_).symm)
  simp only [cartanPairExponent, cartanPair, map_sum, map_smul, map_mul, pairEval_single,
    Matrix.cons_val_zero, Matrix.cons_val_one, hev.action_H, hev'.action_H]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_mul C, drinfeldJimboCartan, map_mul (algebraMap ℚ k), map_mul (algebraMap ℚ k)]
  exact (map_smul (constSeries k B) _ _).symm

end Canon.FormalQuantumGroup

end
