import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPowerCoproduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralFormWords

/-!
# The comultiplication of the integral form of `f`

`r` maps `_A f` to the image of `_A f ⊗ _A f`, as the image is closed under the twisted product and
contains `r` of every divided power. If the inclusion of `_A f ⊗ _A f` is injective, `_A f` thus
has a unique comultiplication that restricts `r`.

## Main results

* `Canon.NegativeHalf.existsUnique_isIntegralCoproduct`
-/

noncomputable section

open scoped TensorProduct
open Finset (antidiagonal)

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

@[simp] lemma integralTensorInclusion_tmul (a b : integralForm D) :
    integralTensorInclusion D (a ⊗ₜ b) = (a : NegativeHalf D) ⊗ₜ[RatFunc ℚ] (b : NegativeHalf D) :=
  rfl

lemma integralTensorInclusion_smul (p : LaurentPolynomial ℤ)
    (t : integralForm D ⊗[LaurentPolynomial ℤ] integralForm D) :
    integralTensorInclusion D (p • t) = integralLaurentHom p • integralTensorInclusion D t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.smul_tmul', integralTensorInclusion_tmul, integralTensorInclusion_tmul,
      SetLike.val_smul, laurent_smul_def, TensorProduct.smul_tmul']
  | add s t hs ht => simp only [smul_add, map_add, hs, ht]

lemma smul_mem_mrange (p : LaurentPolynomial ℤ)
    {u : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D}
    (hu : u ∈ AddMonoidHom.mrange (integralTensorInclusion D)) :
    integralLaurentHom p • u ∈ AddMonoidHom.mrange (integralTensorInclusion D) := by
  obtain ⟨t, rfl⟩ := hu
  exact ⟨p • t, integralTensorInclusion_smul p t⟩

lemma qVar_zpow_smul_mem_mrange (m : ℤ) {u : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D}
    (hu : u ∈ AddMonoidHom.mrange (integralTensorInclusion D)) :
    ((qVar ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u ∈
      AddMonoidHom.mrange (integralTensorInclusion D) := by
  rw [← integralLaurentHom_T]
  exact smul_mem_mrange _ hu

/-- The image of `_A f ⊗ _A f` is closed under the twisted product. -/
lemma twistedMul_mem_mrange {u v : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D}
    (hu : u ∈ AddMonoidHom.mrange (integralTensorInclusion D))
    (hv : v ∈ AddMonoidHom.mrange (integralTensorInclusion D)) :
    twistedMul D u v ∈ AddMonoidHom.mrange (integralTensorInclusion D) := by
  set R := AddMonoidHom.mrange (integralTensorInclusion D)
  obtain ⟨s, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hv
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' =>
    simp only [map_add, LinearMap.add_apply]
    exact add_mem hs hs'
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' =>
      simp only [map_add]
      exact add_mem ht ht'
    | tmul c d =>
      suffices key : ∀ x ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedWord D)),
          ∀ y ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedWord D)),
            twistedMul D ((a : NegativeHalf D) ⊗ₜ[RatFunc ℚ] x)
              (y ⊗ₜ[RatFunc ℚ] (d : NegativeHalf D)) ∈ R from
        key _ (span_dividedWord.ge b.2) _ (span_dividedWord.ge c.2)
      intro x hx y hy
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem x y hx hy =>
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨w, rfl⟩ := hy
        rw [twistedMul_tmul_of_mem (dividedWord_mem_weightSpace v)
          (dividedWord_mem_weightSpace w)]
        exact qVar_zpow_smul_mem_mrange _ ⟨⟨_, mul_mem a.2 (dividedWord_mem w)⟩ ⊗ₜ
          ⟨_, mul_mem (dividedWord_mem v) d.2⟩, rfl⟩
      | zero_left y hy => simp
      | zero_right x hx => simp
      | add_left x y z _ _ _ hx hy =>
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
        exact add_mem hx hy
      | add_right x y z _ _ _ hx hy =>
        simp only [TensorProduct.add_tmul, map_add]
        exact add_mem hx hy
      | smul_left p x y _ _ h =>
        simp only [laurent_smul_def, TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply]
        exact smul_mem_mrange p h
      | smul_right p x y _ _ h =>
        simp only [laurent_smul_def, ← TensorProduct.smul_tmul', map_smul]
        exact smul_mem_mrange p h

/-- `r` maps `_A f` into the image of `_A f ⊗ _A f`. -/
lemma coproduct_mem_mrange {x : NegativeHalf D} (hx : x ∈ integralForm D) :
    coproduct D x ∈ AddMonoidHom.mrange (integralTensorInclusion D) := by
  have h1 : coproduct D 1 ∈ AddMonoidHom.mrange (integralTensorInclusion D) :=
    ⟨1 ⊗ₜ 1, by simp⟩
  unfold integralForm at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    rw [coproduct_dividedPower]
    refine sum_mem fun p _ => ?_
    rw [← zpow_natCast qVar (D.d i), ← zpow_mul]
    exact qVar_zpow_smul_mem_mrange _ ⟨⟨_, dividedPower_mem_integralForm i p.1⟩ ⊗ₜ
      ⟨_, dividedPower_mem_integralForm i p.2⟩, rfl⟩
  | algebraMap p =>
    rw [Algebra.algebraMap_eq_smul_one, laurent_smul_def, map_smul]
    exact smul_mem_mrange p h1
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [coproduct_mul]
    exact twistedMul_mem_mrange hx hy

/-- `r` restricts in a unique way to a comultiplication of `_A f`, if `_A f ⊗ _A f` embeds in
`f ⊗ f`. -/
theorem existsUnique_isIntegralCoproduct
    (hinj : Function.Injective (integralTensorInclusion D)) :
    ∃! r, IsIntegralCoproduct D r := by
  choose r hr using fun x : integralForm D => coproduct_mem_mrange x.2
  refine ⟨{ toFun := r, map_add' := fun x y => hinj ?_, map_smul' := fun p x => hinj ?_ }, hr,
    fun r' hr' => LinearMap.ext fun x => hinj ((hr' x).trans (hr x).symm)⟩
  · simp [hr]
  · simp [hr, integralTensorInclusion_smul, laurent_smul_def]

end Canon.NegativeHalf

end
