import Canon.RingTheory.HopfAlgebra.QuasiHopf.Reassociator
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Rat.Star
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Tactic.Linarith

/-!
# Tests for re-associators

* General consequences of the laws: a re-associator absorbs the threefold coproducts of the
  unit, its quasi-inverse can be normalised and is then unique, and for a unital coproduct it is
  an honest inverse.  A bialgebra has the re-associator `1`.
* A weak example, the functions on the partial monoid `{1, a}` with `a * a` undefined, where
  `Δ(e) ≠ e ⊗ e`; changed elements which violate exactly one law.
* A quasi example, the functions on `ℤ/2` with the non-trivial 3-cocycle.
* A non-commutative weak example on `ℚ × M₂(ℚ)`, in which `φ` and its quasi-inverse do not
  commute and the two threefold coproducts of the unit differ.
-/

noncomputable section

open scoped TensorProduct
open NonUnitalAlgHom

namespace NonUnitalAlgHom.Sanity

section General

variable {k G : Type*} [Field k] [Ring G] [Algebra k G] {Δ : G →ₙₐ[k] G ⊗[k] G} {ε : G →ₐ[k] k}
  {φ ψ : G ⊗[k] (G ⊗[k] G)}

/-- A re-associator is fixed by right multiplication with `(Δ ⊗ id)Δ(e)`. -/
theorem mul_comul_comul_one (h : Δ.IsReassociator ε φ ψ) :
    φ * TensorProduct.assoc k G G G ((Δ : G →ₗ[k] G ⊗[k] G).rTensor G (Δ 1)) = φ := by
  rw [← h.quasiInv_mul, ← mul_assoc, h.mul_quasiInv_mul]

/-- A re-associator is fixed by left multiplication with `(id ⊗ Δ)Δ(e)`. -/
theorem comul_comul_one_mul (h : Δ.IsReassociator ε φ ψ) :
    (Δ : G →ₗ[k] G ⊗[k] G).lTensor G (Δ 1) * φ = φ := by
  rw [← h.mul_quasiInv, h.mul_quasiInv_mul]

/-- For a unital coproduct a re-associator is invertible, with inverse its quasi-inverse:
Drinfel'd's associator. -/
theorem mul_eq_one_of_comul_one (h : Δ.IsReassociator ε φ ψ) (h1 : Δ 1 = 1) :
    φ * ψ = 1 ∧ ψ * φ = 1 := by
  have hl : (Δ : G →ₗ[k] G ⊗[k] G) 1 = 1 := h1
  constructor
  · simp [h.mul_quasiInv, h1, hl, Algebra.TensorProduct.one_def]
  · simp [h.quasiInv_mul, h1, hl, Algebra.TensorProduct.one_def]

/-- The quasi-inverse can be normalised: `ψφψ` is again a quasi-inverse of `φ`. -/
theorem isReassociator_mul_mul (h : Δ.IsReassociator ε φ ψ) :
    Δ.IsReassociator ε φ (ψ * φ * ψ) :=
  { h with
    mul_quasiInv_mul := by
      rw [← mul_assoc, ← mul_assoc, h.mul_quasiInv_mul, h.mul_quasiInv_mul]
    mul_quasiInv := by rw [← mul_assoc, ← mul_assoc, h.mul_quasiInv_mul, h.mul_quasiInv]
    quasiInv_mul := by rw [mul_assoc, mul_assoc, ← mul_assoc φ, h.mul_quasiInv_mul, h.quasiInv_mul] }

/-- A normalised quasi-inverse, one with `ψφψ = ψ`, is determined by the re-associator. -/
theorem quasiInv_eq_of_mul_mul {ψ' : G ⊗[k] (G ⊗[k] G)} (h : Δ.IsReassociator ε φ ψ)
    (h' : Δ.IsReassociator ε φ ψ') (hψ : ψ * φ * ψ = ψ) (hψ' : ψ' * φ * ψ' = ψ') : ψ = ψ' :=
  calc ψ = ψ * φ * ψ := hψ.symm
    _ = ψ' * φ * ψ := by rw [h.quasiInv_mul, ← h'.quasiInv_mul]
    _ = ψ' * (φ * ψ) := mul_assoc _ _ _
    _ = ψ' * (φ * ψ') := by rw [h.mul_quasiInv, ← h'.mul_quasiInv]
    _ = ψ' := by rw [← mul_assoc, hψ']

/-- A bialgebra with the trivial re-associator `1 ⊗ 1 ⊗ 1`. -/
theorem isReassociator_one_of_bialgebra (k H : Type*) [Field k] [Ring H] [Bialgebra k H] :
    (Bialgebra.comulAlgHom k H).toNonUnitalAlgHom.IsReassociator
      (Bialgebra.counitAlgHom k H) 1 1 where
  counit_comul ξ := by
    change TensorProduct.lid k H ((Coalgebra.counit (R := k) (A := H)).rTensor H
      (Coalgebra.comul (R := k) ξ)) = ξ
    simp
  comul_counit ξ := by
    change TensorProduct.rid k H ((Coalgebra.counit (R := k) (A := H)).lTensor H
      (Coalgebra.comul (R := k) ξ)) = ξ
    simp
  mul_comul_comul ξ := by
    rw [one_mul, mul_one]
    exact Coalgebra.coassoc_apply ξ
  counit_mid := by
    change (TensorProduct.lid k H ∘ₗ (Coalgebra.counit (R := k) (A := H)).rTensor H).lTensor H 1 =
      Coalgebra.comul (R := k) (1 : H)
    simp [Algebra.TensorProduct.one_def]
  mul_quasiInv_mul := by simp
  mul_quasiInv := by
    change (1 : H ⊗[k] (H ⊗[k] H)) * 1 =
      (Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul (R := k) (1 : H))
    simp [Algebra.TensorProduct.one_def]
  quasiInv_mul := by
    change (1 : H ⊗[k] (H ⊗[k] H)) * 1 = TensorProduct.assoc k H H H
      ((Coalgebra.comul (R := k) (A := H)).rTensor H (Coalgebra.comul (R := k) (1 : H)))
    simp [Algebra.TensorProduct.one_def]
  pentagon := by
    change ((Coalgebra.comul (R := k) (A := H)).lTensor H).lTensor H 1 *
        TensorProduct.assoc k H H (H ⊗[k] H)
          ((Coalgebra.comul (R := k) (A := H)).rTensor (H ⊗[k] H) 1) =
      (1 : H) ⊗ₜ[k] (1 : H ⊗[k] (H ⊗[k] H)) *
          (TensorProduct.assoc k H H H).toLinearMap.lTensor H
            (((Coalgebra.comul (R := k) (A := H)).rTensor H).lTensor H 1) *
        (TensorProduct.assoc k H H H).toLinearMap.lTensor H
          (TensorProduct.assoc k H (H ⊗[k] H) H ((1 : H ⊗[k] (H ⊗[k] H)) ⊗ₜ[k] (1 : H)))
    simp [Algebra.TensorProduct.one_def]

end General

section Truncated

/-- The functional `x ⊗ y ⊗ z ↦ f(x) g(y) h(z)` on a threefold tensor power. -/
def coeff₃ {V : Type*} [AddCommGroup V] [Module ℚ V] (f g h : V →ₗ[ℚ] ℚ) :
    V ⊗[ℚ] (V ⊗[ℚ] V) →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map f (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map g h)

theorem coeff₃_tmul {V : Type*} [AddCommGroup V] [Module ℚ V] (f g h : V →ₗ[ℚ] ℚ) (x y z : V) :
    coeff₃ f g h (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z)) = f x * (g y * h z) := by
  simp [coeff₃]

set_option maxSynthPendingDepth 3 in
/-- The coproduct of the functions on the partial monoid `{1, a}`, `a * a` undefined:
`Δ(δ₁) = δ₁ ⊗ δ₁` and `Δ(δₐ) = δ₁ ⊗ δₐ + δₐ ⊗ δ₁`, where `δ₁ = (1, 0)` and `δₐ = (0, 1)`. -/
def truncComul : ℚ × ℚ →ₙₐ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) where
  toFun x := x.1 • ((1, 0) ⊗ₜ[ℚ] (1, 0)) + x.2 • ((1, 0) ⊗ₜ[ℚ] (0, 1) + (0, 1) ⊗ₜ[ℚ] (1, 0))
  map_smul' r x := by simp [mul_smul, smul_add]
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_mul' x y := by
    simp [add_mul, mul_add, smul_add, Algebra.TensorProduct.tmul_mul_tmul, smul_smul, mul_comm,
      Prod.mk_zero_zero]

theorem truncComul_apply (x : ℚ × ℚ) : truncComul x =
    x.1 • ((1, 0) ⊗ₜ[ℚ] (1, 0)) + x.2 • ((1, 0) ⊗ₜ[ℚ] (0, 1) + (0, 1) ⊗ₜ[ℚ] (1, 0)) := rfl

theorem truncComul_coe_apply (x : ℚ × ℚ) :
    (truncComul : ℚ × ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) x =
      x.1 • ((1, 0) ⊗ₜ[ℚ] (1, 0)) + x.2 • ((1, 0) ⊗ₜ[ℚ] (0, 1) + (0, 1) ⊗ₜ[ℚ] (1, 0)) := rfl

/-- The sum of `δ_g ⊗ δ_h ⊗ δ_k` over the composable triples `(g, h, k)` of `{1, a}`, those
with at most one entry `a`. -/
def truncAssoc : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) :=
  (1, 0) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (1, 0)) + (1, 0) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (0, 1)) +
    (1, 0) ⊗ₜ[ℚ] ((0, 1) ⊗ₜ[ℚ] (1, 0)) + (0, 1) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (1, 0))

/-- The truncated coproduct is not unital: `Δ(e) = e ⊗ e - δₐ ⊗ δₐ`. -/
theorem truncComul_one_ne_one : truncComul 1 ≠ 1 := fun h => by
  have h' := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ
    TensorProduct.map (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)) h
  simp [truncComul_apply, Algebra.TensorProduct.one_def] at h'

set_option maxSynthPendingDepth 3 in
/-- A weak example, with `Δ(e) ≠ e ⊗ e`: on the functions on the partial monoid `{1, a}` the
indicator of the composable triples is a re-associator, and its own quasi-inverse. -/
theorem isReassociator_trunc :
    truncComul.IsReassociator (AlgHom.fst ℚ ℚ ℚ) truncAssoc truncAssoc where
  counit_comul ξ := by simp [truncComul_apply]
  comul_counit ξ := by simp [truncComul_apply]
  mul_comul_comul ξ := by
    simp [truncComul_apply, truncComul_coe_apply, truncAssoc, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero, TensorProduct.tmul_add,
      TensorProduct.add_tmul, smul_add]
    abel
  counit_mid := by
    simp [truncComul_apply, truncAssoc, smul_add]
    abel
  mul_quasiInv_mul := by
    simp [truncAssoc, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero]
  mul_quasiInv := by
    simp [truncComul_apply, truncComul_coe_apply, truncAssoc, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero, TensorProduct.tmul_add, smul_add]
    abel
  quasiInv_mul := by
    simp [truncComul_apply, truncComul_coe_apply, truncAssoc, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero, TensorProduct.add_tmul, smul_add]
    abel
  pentagon := by
    simp [truncComul_coe_apply, truncAssoc, TensorProduct.tmul_add, TensorProduct.add_tmul,
      smul_add, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero]
    abel

set_option maxSynthPendingDepth 3 in
theorem truncAssoc_mul_self : truncAssoc * truncAssoc = truncAssoc := by
  simp [truncAssoc, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero]

/-- The quasi-inverse is not unique: `1` is another quasi-inverse of the re-associator of the
truncated example, and it does not satisfy `ψφψ = ψ`. -/
theorem isReassociator_trunc_one :
    truncComul.IsReassociator (AlgHom.fst ℚ ℚ ℚ) truncAssoc 1 :=
  { isReassociator_trunc with
    mul_quasiInv_mul := by rw [mul_one, truncAssoc_mul_self]
    mul_quasiInv := by
      rw [mul_one, ← isReassociator_trunc.mul_quasiInv, truncAssoc_mul_self]
    quasiInv_mul := by
      rw [one_mul, ← isReassociator_trunc.quasiInv_mul, truncAssoc_mul_self] }

theorem coeff₃_snd_truncAssoc :
    coeff₃ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) truncAssoc = 0 := by
  simp [truncAssoc, coeff₃_tmul]

/-- In the truncated example `1` is not a re-associator: `φ` cannot be invertible. -/
theorem not_isReassociator_trunc_one_one :
    ¬ truncComul.IsReassociator (AlgHom.fst ℚ ℚ ℚ) 1 1 := fun h => by
  have h1 := h.mul_quasiInv
  rw [← isReassociator_trunc.mul_quasiInv, truncAssoc_mul_self] at h1
  have h2 := congrArg (coeff₃ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)) h1
  rw [coeff₃_snd_truncAssoc] at h2
  simp [Algebra.TensorProduct.one_def, coeff₃_tmul] at h2

set_option maxSynthPendingDepth 3 in
/-- The law `φψφ = φ` is needed: adding to `φ` the indicator of the triple `(a, a, a)`, which is
not composable, keeps all the other laws (with the old quasi-inverse) and breaks this one. -/
theorem not_isReassociator_trunc_add :
    ¬ truncComul.IsReassociator (AlgHom.fst ℚ ℚ ℚ)
      (truncAssoc + (0, 1) ⊗ₜ[ℚ] ((0, 1) ⊗ₜ[ℚ] (0, 1))) truncAssoc := fun h => by
  have h1 := h.mul_quasiInv_mul
  have h2 := congrArg (coeff₃ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)) h1
  simp [truncAssoc, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero,
    coeff₃_tmul] at h2

set_option maxSynthPendingDepth 3 in
/-- The products `φψ` and `ψφ` are prescribed: with the indicator of `(a, a, a)` added to both
`φ` and `ψ` they are no longer the threefold coproducts of the unit. -/
theorem not_isReassociator_trunc_add_add :
    ¬ truncComul.IsReassociator (AlgHom.fst ℚ ℚ ℚ)
      (truncAssoc + (0, 1) ⊗ₜ[ℚ] ((0, 1) ⊗ₜ[ℚ] (0, 1)))
      (truncAssoc + (0, 1) ⊗ₜ[ℚ] ((0, 1) ⊗ₜ[ℚ] (0, 1))) := fun h => by
  have h1 := h.mul_quasiInv
  rw [← isReassociator_trunc.mul_quasiInv, truncAssoc_mul_self] at h1
  have h2 := congrArg (coeff₃ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)) h1
  simp [truncAssoc, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero,
    coeff₃_tmul] at h2

/-- The indicator of the composable triples with the sign of `(a, 1, 1)` changed. -/
def truncAssocNeg : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) :=
  (1, 0) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (1, 0)) + (1, 0) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (0, 1)) +
    (1, 0) ⊗ₜ[ℚ] ((0, 1) ⊗ₜ[ℚ] (1, 0)) - (0, 1) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (1, 0))

/-- The normalisation `(id ⊗ ε ⊗ id)(φ) = Δ(e)` is needed: changing the sign of the re-associator
of the truncated example on the triple `(a, 1, 1)` keeps all the other laws and breaks it. -/
theorem not_isReassociator_truncAssocNeg :
    ¬ truncComul.IsReassociator (AlgHom.fst ℚ ℚ ℚ) truncAssocNeg truncAssocNeg := fun h => by
  have h1 := h.counit_mid
  have h2 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ
    TensorProduct.map (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ)) h1
  simp [truncAssocNeg, truncComul_apply] at h2
  norm_num at h2

/-- The counit is part of the notion: with the character `snd` in place of the counit `fst`
nothing is a re-associator for the truncated coproduct. -/
theorem not_isReassociator_trunc_snd (φ ψ : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))) :
    ¬ truncComul.IsReassociator (AlgHom.snd ℚ ℚ ℚ) φ ψ := fun h => by
  have h1 := h.counit_comul (1, 0)
  simp [truncComul_apply, Prod.ext_iff] at h1

end Truncated

section Sign

set_option maxSynthPendingDepth 3 in
/-- The coproduct of the functions on the group `ℤ/2`, `Δ(δ_s) = ∑_{g + h = s} δ_g ⊗ δ_h`, where
`δ₀ = (1, 0)` and `δ₁ = (0, 1)`. -/
def signComul : ℚ × ℚ →ₙₐ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) where
  toFun x := x.1 • ((1, 0) ⊗ₜ[ℚ] (1, 0) + (0, 1) ⊗ₜ[ℚ] (0, 1)) +
    x.2 • ((1, 0) ⊗ₜ[ℚ] (0, 1) + (0, 1) ⊗ₜ[ℚ] (1, 0))
  map_smul' r x := by simp [mul_smul, smul_add]
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_mul' x y := by
    simp [add_mul, mul_add, smul_add, Algebra.TensorProduct.tmul_mul_tmul, smul_smul, mul_comm,
      Prod.mk_zero_zero]

theorem signComul_apply (x : ℚ × ℚ) : signComul x =
    x.1 • ((1, 0) ⊗ₜ[ℚ] (1, 0) + (0, 1) ⊗ₜ[ℚ] (0, 1)) +
      x.2 • ((1, 0) ⊗ₜ[ℚ] (0, 1) + (0, 1) ⊗ₜ[ℚ] (1, 0)) := rfl

theorem signComul_coe_apply (x : ℚ × ℚ) :
    (signComul : ℚ × ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) x =
      x.1 • ((1, 0) ⊗ₜ[ℚ] (1, 0) + (0, 1) ⊗ₜ[ℚ] (0, 1)) +
        x.2 • ((1, 0) ⊗ₜ[ℚ] (0, 1) + (0, 1) ⊗ₜ[ℚ] (1, 0)) := rfl

/-- The element `∑ ω(g, h, k) δ_g ⊗ δ_h ⊗ δ_k` for the function `ω` on triples of `ℤ/2` with
`ω(1, 1, 1) = c` and the value `1` elsewhere. -/
def signAssoc (c : ℚ) : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) :=
  (1, 0) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (1, 0)) + (1, 0) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (0, 1)) +
    (1, 0) ⊗ₜ[ℚ] ((0, 1) ⊗ₜ[ℚ] (1, 0)) + (1, 0) ⊗ₜ[ℚ] ((0, 1) ⊗ₜ[ℚ] (0, 1)) +
    (0, 1) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (1, 0)) + (0, 1) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (0, 1)) +
    (0, 1) ⊗ₜ[ℚ] ((0, 1) ⊗ₜ[ℚ] (1, 0)) + c • (0, 1) ⊗ₜ[ℚ] ((0, 1) ⊗ₜ[ℚ] (0, 1))

theorem one_eq_add : (1 : ℚ × ℚ) = (1, 0) + (0, 1) := by simp [Prod.ext_iff]

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1000000 in
/-- A quasi example with a non-trivial associator: the functions on `ℤ/2` with the re-associator
of the 3-cocycle `ω(g, h, k) = (-1)^{ghk}`, which is its own inverse. -/
theorem isReassociator_signAssoc_neg_one :
    signComul.IsReassociator (AlgHom.fst ℚ ℚ ℚ) (signAssoc (-1)) (signAssoc (-1)) where
  counit_comul ξ := by simp [signComul_apply]
  comul_counit ξ := by simp [signComul_apply]
  mul_comul_comul ξ := by
    simp [signComul_apply, signComul_coe_apply, signAssoc, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero, TensorProduct.tmul_add,
      TensorProduct.add_tmul, smul_add]
    abel
  counit_mid := by
    rw [one_eq_add]
    simp [signComul_apply, signAssoc, smul_add]
    abel
  mul_quasiInv_mul := by
    simp [signAssoc, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero]
  mul_quasiInv := by
    rw [one_eq_add]
    simp [signComul_apply, signComul_coe_apply, signAssoc, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero, TensorProduct.tmul_add, smul_add]
    abel
  quasiInv_mul := by
    rw [one_eq_add]
    simp [signComul_apply, signComul_coe_apply, signAssoc, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero, TensorProduct.add_tmul, smul_add]
    abel
  pentagon := by
    simp [signComul_coe_apply, signAssoc, TensorProduct.tmul_add, TensorProduct.add_tmul,
      smul_add, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_zero_zero,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    abel

set_option maxSynthPendingDepth 3 in
/-- The value at the point `(1, 1, 1, 1)` of a function on `(ℤ/2)⁴`, as a character of the
fourfold tensor power of the functions on `ℤ/2`. -/
def eval₄ : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))) →ₐ[ℚ] ℚ :=
  Algebra.TensorProduct.lift (AlgHom.snd ℚ ℚ ℚ)
    (Algebra.TensorProduct.lift (AlgHom.snd ℚ ℚ ℚ)
      (Algebra.TensorProduct.lift (AlgHom.snd ℚ ℚ ℚ) (AlgHom.snd ℚ ℚ ℚ) fun _ _ => .all _ _)
      fun _ _ => .all _ _) fun _ _ => .all _ _

set_option maxSynthPendingDepth 3 in
theorem eval₄_tmul (a b c d : ℚ × ℚ) :
    eval₄ (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] d))) = a.2 * (b.2 * (c.2 * d.2)) := by
  simp [eval₄]

set_option maxSynthPendingDepth 3 in
/-- The pentagon relation at the point `(1, 1, 1, 1)` of `(ℤ/2)⁴`: a re-associator of the shape
`signAssoc c` has `c² = 1`, whatever its quasi-inverse. -/
theorem mul_self_eq_one_of_isReassociator_signAssoc {c : ℚ}
    {ψ : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))}
    (h : signComul.IsReassociator (AlgHom.fst ℚ ℚ ℚ) (signAssoc c) ψ) : c * c = 1 := by
  have h5 := congrArg eval₄ h.pentagon
  rw [map_mul, map_mul, map_mul] at h5
  simp [signComul_coe_apply, signAssoc, TensorProduct.tmul_add, TensorProduct.add_tmul,
    smul_add, eval₄_tmul, TensorProduct.smul_tmul'] at h5
  linarith

/-- The function with the value `2` at `(1, 1, 1)` is not a 3-cocycle. -/
theorem not_isReassociator_signAssoc_two (ψ : (ℚ × ℚ) ⊗[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))) :
    ¬ signComul.IsReassociator (AlgHom.fst ℚ ℚ ℚ) (signAssoc 2) ψ := fun h => by
  have := mul_self_eq_one_of_isReassociator_signAssoc h
  norm_num at this

end Sign

section Matrix

/-- The matrix unit `E_{ij}` in the second factor of `ℚ × M₂(ℚ)`. -/
def matUnit (i j : Fin 2) : ℚ × Matrix (Fin 2) (Fin 2) ℚ := (0, Matrix.single i j 1)

theorem one_zero_mul_matUnit (i j : Fin 2) :
    ((1, 0) : ℚ × Matrix (Fin 2) (Fin 2) ℚ) * matUnit i j = 0 := by simp [matUnit]

theorem matUnit_mul_one_zero (i j : Fin 2) :
    matUnit i j * ((1, 0) : ℚ × Matrix (Fin 2) (Fin 2) ℚ) = 0 := by simp [matUnit]

theorem matUnit_mul_matUnit (i j l m : Fin 2) :
    matUnit i j * matUnit l m = if j = l then matUnit i m else 0 := by
  by_cases h : j = l
  · subst h; simp [matUnit]
  · simp [matUnit, h, Matrix.single_mul_single_of_ne]

theorem zero_one_eq : ((0, 1) : ℚ × Matrix (Fin 2) (Fin 2) ℚ) = matUnit 0 0 + matUnit 1 1 := by
  simp only [matUnit, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem one_eq : (1 : ℚ × Matrix (Fin 2) (Fin 2) ℚ) = (1, 0) + matUnit 0 0 + matUnit 1 1 := by
  rw [add_assoc, ← zero_one_eq]; simp [Prod.ext_iff]

theorem linearMap_ext_mat {V : Type*} [AddCommGroup V] [Module ℚ V]
    {f g : ℚ × Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] V} (h0 : f (1, 0) = g (1, 0))
    (h : ∀ i j, f (matUnit i j) = g (matUnit i j)) : f = g := by
  apply LinearMap.prod_ext
  · ext; simpa using h0
  · apply Matrix.ext_linearMap
    intro i j
    ext
    simpa [matUnit] using h i j

/-- The linear map underlying `matComul`. -/
def matComulLin : ℚ × Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ]
    (ℚ × Matrix (Fin 2) (Fin 2) ℚ) ⊗[ℚ] (ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
  (LinearMap.fst ℚ ℚ _).smulRight ((1, 0) ⊗ₜ[ℚ] (1, 0) + matUnit 0 0 ⊗ₜ[ℚ] matUnit 0 0) +
    (TensorProduct.mk ℚ _ _ (1, 0) ∘ₗ LinearMap.inr ℚ ℚ _ ∘ₗ LinearMap.snd ℚ ℚ _ +
      (TensorProduct.mk ℚ _ _).flip (1, 0) ∘ₗ LinearMap.inr ℚ ℚ _ ∘ₗ LinearMap.snd ℚ ℚ _)

theorem matComulLin_one_zero :
    matComulLin (1, 0) = (1, 0) ⊗ₜ[ℚ] (1, 0) + matUnit 0 0 ⊗ₜ[ℚ] matUnit 0 0 := by
  simp [matComulLin, Prod.mk_zero_zero]

theorem matComulLin_matUnit (i j : Fin 2) :
    matComulLin (matUnit i j) = (1, 0) ⊗ₜ[ℚ] matUnit i j + matUnit i j ⊗ₜ[ℚ] (1, 0) := by
  simp [matComulLin, matUnit]

set_option maxSynthPendingDepth 3 in
theorem matComulLin_mul (x y : ℚ × Matrix (Fin 2) (Fin 2) ℚ) :
    matComulLin (x * y) = matComulLin x * matComulLin y := by
  have key : (LinearMap.mul ℚ _).compr₂ matComulLin =
      ((LinearMap.mul ℚ _).comp matComulLin).compl₂ matComulLin := by
    apply linearMap_ext_mat
    · apply linearMap_ext_mat
      · simp [matComulLin_one_zero, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
          one_zero_mul_matUnit, matUnit_mul_one_zero, matUnit_mul_matUnit]
      · intro i j
        simp [matComulLin_one_zero, matComulLin_matUnit, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, one_zero_mul_matUnit, matUnit_mul_one_zero,
          matUnit_mul_matUnit]
    · intro i j
      apply linearMap_ext_mat
      · simp [matComulLin_one_zero, matComulLin_matUnit, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, one_zero_mul_matUnit, matUnit_mul_one_zero,
          matUnit_mul_matUnit]
      · intro l m
        by_cases h : j = l
        · subst h
          simp [matComulLin_matUnit, mul_add,
            Algebra.TensorProduct.tmul_mul_tmul, one_zero_mul_matUnit, matUnit_mul_one_zero,
            matUnit_mul_matUnit]
        · simp [matComulLin_matUnit, mul_add, h,
            Algebra.TensorProduct.tmul_mul_tmul, one_zero_mul_matUnit, matUnit_mul_one_zero,
            matUnit_mul_matUnit]
  exact LinearMap.congr_fun₂ key x y

/-- The coproduct on `ℚ × M₂(ℚ)`. -/
def matComul : ℚ × Matrix (Fin 2) (Fin 2) ℚ →ₙₐ[ℚ]
    (ℚ × Matrix (Fin 2) (Fin 2) ℚ) ⊗[ℚ] (ℚ × Matrix (Fin 2) (Fin 2) ℚ) where
  toFun := matComulLin
  map_smul' r x := map_smul matComulLin r x
  map_zero' := map_zero matComulLin
  map_add' := map_add matComulLin
  map_mul' := matComulLin_mul

theorem matComul_apply (x : ℚ × Matrix (Fin 2) (Fin 2) ℚ) : matComul x = matComulLin x := rfl

theorem matComul_coe : (matComul : ℚ × Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] _) = matComulLin := rfl

/-- The counit of `ℚ × M₂(ℚ)`: the first projection. -/
abbrev matCounit : ℚ × Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] ℚ := AlgHom.fst ℚ ℚ _

/-- The part of the re-associator of `ℚ × M₂(ℚ)` on which it is the identity. -/
def matProj : (ℚ × Matrix (Fin 2) (Fin 2) ℚ) ⊗[ℚ]
    ((ℚ × Matrix (Fin 2) (Fin 2) ℚ) ⊗[ℚ] (ℚ × Matrix (Fin 2) (Fin 2) ℚ)) :=
  (1, 0) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (1, 0)) + matUnit 0 0 ⊗ₜ[ℚ] (matUnit 0 0 ⊗ₜ[ℚ] (1, 0)) +
    (1, 0) ⊗ₜ[ℚ] (matUnit 0 0 ⊗ₜ[ℚ] matUnit 0 0) +
    matUnit 0 0 ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] matUnit 0 0) + (1, 0) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (0, 1)) +
    (1, 0) ⊗ₜ[ℚ] ((0, 1) ⊗ₜ[ℚ] (1, 0)) + (0, 1) ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] (1, 0))

/-- The re-associator of `ℚ × M₂(ℚ)`. -/
def matAssoc : (ℚ × Matrix (Fin 2) (Fin 2) ℚ) ⊗[ℚ]
    ((ℚ × Matrix (Fin 2) (Fin 2) ℚ) ⊗[ℚ] (ℚ × Matrix (Fin 2) (Fin 2) ℚ)) :=
  matProj + (matUnit 0 0 ⊗ₜ[ℚ] (matUnit 0 0 ⊗ₜ[ℚ] matUnit 0 0) +
    matUnit 1 0 ⊗ₜ[ℚ] (matUnit 0 0 ⊗ₜ[ℚ] matUnit 0 1))

/-- The quasi-inverse of the re-associator of `ℚ × M₂(ℚ)`. -/
def matQuasiInv : (ℚ × Matrix (Fin 2) (Fin 2) ℚ) ⊗[ℚ]
    ((ℚ × Matrix (Fin 2) (Fin 2) ℚ) ⊗[ℚ] (ℚ × Matrix (Fin 2) (Fin 2) ℚ)) :=
  matProj + (matUnit 0 0 ⊗ₜ[ℚ] (matUnit 0 0 ⊗ₜ[ℚ] matUnit 0 0) +
    matUnit 0 1 ⊗ₜ[ℚ] (matUnit 0 0 ⊗ₜ[ℚ] matUnit 1 0))

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- A weak example which is neither commutative nor coassociative: on `ℚ × M₂(ℚ)` with
`Δ(1, 0) = (1, 0) ⊗ (1, 0) + E₀₀ ⊗ E₀₀` and `Δ(E) = (1, 0) ⊗ E + E ⊗ (1, 0)` on matrices, the
element `matAssoc` is a re-associator with quasi-inverse `matQuasiInv`.  Here
`φψ ≠ ψφ`, so this example tells the two sides of the laws (1), (2) and (5) apart. -/
theorem isReassociator_mat : matComul.IsReassociator matCounit matAssoc matQuasiInv where
  counit_comul ξ := by
    have key : (TensorProduct.lid ℚ _).toLinearMap ∘ₗ matCounit.toLinearMap.rTensor _ ∘ₗ
        matComulLin = LinearMap.id := by
      apply linearMap_ext_mat
      · simp [matComulLin_one_zero, matUnit]
      · intro i j; simp [matComulLin_matUnit]; simp [matUnit]
    exact LinearMap.congr_fun key ξ
  comul_counit ξ := by
    have key : (TensorProduct.rid ℚ _).toLinearMap ∘ₗ matCounit.toLinearMap.lTensor _ ∘ₗ
        matComulLin = LinearMap.id := by
      apply linearMap_ext_mat
      · simp [matComulLin_one_zero, matUnit]
      · intro i j; simp [matComulLin_matUnit]; simp [matUnit]
    exact LinearMap.congr_fun key ξ
  mul_comul_comul ξ := by
    have key : LinearMap.mulLeft ℚ matAssoc ∘ₗ (TensorProduct.assoc ℚ _ _ _).toLinearMap ∘ₗ
        matComulLin.rTensor _ ∘ₗ matComulLin =
        LinearMap.mulRight ℚ matAssoc ∘ₗ matComulLin.lTensor _ ∘ₗ matComulLin := by
      apply linearMap_ext_mat
      · simp [matAssoc, matProj, zero_one_eq, matComulLin_one_zero, matComulLin_matUnit, add_mul,
          mul_add, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add,
          TensorProduct.add_tmul, one_zero_mul_matUnit, matUnit_mul_one_zero, matUnit_mul_matUnit]
        abel
      · intro i j
        fin_cases i <;> fin_cases j <;>
        · simp [matAssoc, matProj, zero_one_eq, matComulLin_one_zero, matComulLin_matUnit, add_mul,
            mul_add, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add,
            TensorProduct.add_tmul, one_zero_mul_matUnit, matUnit_mul_one_zero,
            matUnit_mul_matUnit]
          abel
    exact LinearMap.congr_fun key ξ
  counit_mid := by
    rw [matComul_apply, one_eq]
    simp [matAssoc, matProj, zero_one_eq, matComulLin_one_zero, matComulLin_matUnit,
      TensorProduct.tmul_add, TensorProduct.add_tmul]
    simp [matUnit, Prod.mk_zero_zero]
    abel
  mul_quasiInv_mul := by
    simp [matAssoc, matQuasiInv, matProj, zero_one_eq, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul,
      one_zero_mul_matUnit, matUnit_mul_one_zero, matUnit_mul_matUnit]
  mul_quasiInv := by
    rw [matComul_apply, matComul_coe, one_eq]
    simp [matAssoc, matQuasiInv, matProj, zero_one_eq, matComulLin_one_zero, matComulLin_matUnit,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add,
      TensorProduct.add_tmul, one_zero_mul_matUnit, matUnit_mul_one_zero, matUnit_mul_matUnit]
    abel
  quasiInv_mul := by
    rw [matComul_apply, matComul_coe, one_eq]
    simp [matAssoc, matQuasiInv, matProj, zero_one_eq, matComulLin_one_zero, matComulLin_matUnit,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add,
      TensorProduct.add_tmul, one_zero_mul_matUnit, matUnit_mul_one_zero, matUnit_mul_matUnit]
    abel
  pentagon := by
    rw [matComul_coe, one_eq]
    simp [matAssoc, matProj, zero_one_eq, matComulLin_one_zero, matComulLin_matUnit, add_mul,
      mul_add, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul,
      one_zero_mul_matUnit, matUnit_mul_one_zero, matUnit_mul_matUnit]
    abel

end Matrix

end NonUnitalAlgHom.Sanity

end
