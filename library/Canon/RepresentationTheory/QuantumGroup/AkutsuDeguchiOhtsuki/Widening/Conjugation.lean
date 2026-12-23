import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.TwistedPrimitive
import Canon.Lemmas.YangBaxter.OpenStrand

/-!
# Conjugation of braid words and the open-strand operator

The operator `T_{S,1}(ξ) = a^{-w(ξ)} b^{-n} Sp_2 ⋯ Sp_n (b_R(ξ) (id ⊗ μ^{⊗(n-1)}))` of a braid word
`ξ` is compared with the operator of a conjugate word `η ξ η⁻¹`: the closures are the same link,
cut open at another place.

* `AkutsuDeguchiOhtsukiConjugation.alexanderTypeOperator_conj_succ`: for every enhanced
  Yang–Baxter operator, conjugation by a word `η` that avoids the first strand does not change
  `T_{S,1}`, by the cyclicity of the trace over the closed strands.
* `AkutsuDeguchiOhtsukiConjugation.alexanderTypeOperator_conj_zero`: conjugation by `σ_1^{±1}`
  does not change `T_{S,1}` as soon as the operator `Sp_3 ⋯ Sp_n (b_R(ξ) (id ⊗ id ⊗ μ^{⊗(n-2)}))`
  on the first two strands commutes with `R`.
* `AkutsuDeguchiOhtsukiConjugation.commute_partialTraceToTwo_siteSum`: a twisted-primitive
  symmetry of `R` passes to that operator on the first two strands.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open TensorProduct

namespace AkutsuDeguchiOhtsukiConjugation

/-! ### Conjugate words -/

section Words

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The exponent sum of a concatenation. -/
theorem wordWrithe_append {m : ℕ} (u w : List (Fin m × Bool)) :
    GeometricBraid.wordWrithe (u ++ w) =
      GeometricBraid.wordWrithe u + GeometricBraid.wordWrithe w := by
  simp [GeometricBraid.wordWrithe]

/-- The exponent sum of the inverse word is the opposite. -/
theorem wordWrithe_invRev {m : ℕ} (u : List (Fin m × Bool)) :
    GeometricBraid.wordWrithe (FreeGroup.invRev u) = -GeometricBraid.wordWrithe u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have h : FreeGroup.invRev (a :: u) = FreeGroup.invRev u ++ [(a.1, !a.2)] := by
      simp [FreeGroup.invRev]
    rw [h, wordWrithe_append, ih]
    simp only [GeometricBraid.wordWrithe, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    cases a.2 <;> simp

/-- Conjugation of a word by a word does not change the exponent sum. -/
theorem wordWrithe_conj {m : ℕ} (u w : List (Fin m × Bool)) :
    GeometricBraid.wordWrithe (u ++ w ++ FreeGroup.invRev u) = GeometricBraid.wordWrithe w := by
  rw [wordWrithe_append, wordWrithe_append, wordWrithe_invRev]
  ring

/-- The operator of a conjugate word is the conjugate operator. -/
theorem braidWordHom_mk_conj (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (m : ℕ)
    (u w : List (Fin (m - 1) × Bool)) :
    QuantumGroup.braidWordHom c m (FreeGroup.mk (u ++ w ++ FreeGroup.invRev u)) =
      QuantumGroup.braidWordHom c m (FreeGroup.mk u) *
        QuantumGroup.braidWordHom c m (FreeGroup.mk w) *
        (QuantumGroup.braidWordHom c m (FreeGroup.mk u))⁻¹ := by
  rw [← map_inv, FreeGroup.inv_mk, ← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk]

end Words

/-! ### Conjugation by words that avoid the first strand -/

section FirstFactor

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Through `V ⊗ V^{⊗(k+1)} ≃ V^{⊗(k+2)}`, the iterated partial trace `Sp_2 ⋯ Sp_{k+2}` is the
partial trace over the second factor `V^{⊗(k+1)}`. -/
theorem conj_partialTraceToOne_firstSplit (k : ℕ) (Y : Module.End K (V ⊗[K] ⨂[K]^(k + 1) V)) :
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
        (TensorPower.partialTraceToOne (k + 1)
          ((AkutsuDeguchiOhtsukiStrandMoves.firstSplit K V (k + 1)).conj Y)) =
      LinearMap.partialTrace K V (⨂[K]^(k + 1) V) Y := by
  induction Y using TuraevBraid.end_tensor_induction with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hmap f g =>
    rw [AkutsuDeguchiOhtsukiStrandMoves.iterated_firstSplit_conj_map
        (P := TensorPower.partialTraceToOne) rfl (fun _ => rfl), map_smul,
      OpenStrand.subsingletonEquiv_conj_map, TuraevBraid.partialTrace_map]

/-- Conjugation by a word that avoids the first strand: for a word `u` on `k + 1` strands, read
on the strands `2, …, k + 2`, the braid words `u w u⁻¹` and `w` on `k + 2` strands have the same
`T_{S,1}`. -/
theorem alexanderTypeOperator_conj_succ (S : EnhancedYangBaxterOperator K V) (k : ℕ)
    (u : List (Fin k × Bool)) (w : List (Fin (k + 1) × Bool)) :
    S.alexanderTypeOperator (k + 1)
        ((u.map fun x => (x.1.succ, x.2)) ++ w ++
          FreeGroup.invRev (u.map fun x => (x.1.succ, x.2))) =
      S.alexanderTypeOperator (k + 1) w := by
  set F := AkutsuDeguchiOhtsukiStrandMoves.firstSplit K V (k + 1) with hF
  set g := QuantumGroup.braidWordHom S.R (k + 1) (FreeGroup.mk u) with hg
  have hU : (QuantumGroup.braidWordHom S.R (k + 2)
      (FreeGroup.mk (u.map fun x => (x.1.succ, x.2)))).toLinearMap =
        F.conj (g.toLinearMap.lTensor V) :=
    AkutsuDeguchiOhtsukiStrandMoves.braidWordHom_map_succ S.R k u
  have hUinv : ((QuantumGroup.braidWordHom S.R (k + 2)
      (FreeGroup.mk (u.map fun x => (x.1.succ, x.2))))⁻¹).toLinearMap =
        F.conj (g.symm.toLinearMap.lTensor V) := by
    refine AkutsuDeguchiOhtsukiStrandMoves.inv_toLinearMap_eq _ _ ?_
    rw [hU, ← LinearEquiv.conj_comp, ← LinearMap.lTensor_comp, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id,
      LinearEquiv.conj_id]
  have hM : (PiTensorProduct.map fun j : Fin (k + 2) =>
        if j = 0 then LinearMap.id else S.μ.toLinearMap) =
      F.conj ((PiTensorProduct.map fun _ : Fin (k + 1) => S.μ.toLinearMap).lTensor V) := by
    rw [AkutsuDeguchiOhtsukiStrandMoves.map_eq_firstSplit_conj, if_pos rfl]
    have hfam : (fun i : Fin (k + 1) =>
        if i.succ = 0 then (LinearMap.id : Module.End K V) else S.μ.toLinearMap) =
        fun _ => S.μ.toLinearMap := funext fun i => if_neg (Fin.succ_ne_zero i)
    rw [hfam]
    rfl
  have hcomm : Commute g.symm.toLinearMap
      (PiTensorProduct.map fun _ : Fin (k + 1) => S.μ.toLinearMap) :=
    TuraevBraid.commute_symm_toLinearMap
      (AkutsuDeguchiOhtsukiFlipExample.commute_braidWordHom S.R S.μ S.commute_map_μ (k + 1)
        (FreeGroup.mk u))
  set X := F.symm.conj (QuantumGroup.braidWordHom S.R (k + 2) (FreeGroup.mk w)).toLinearMap
    with hX
  have hW : (QuantumGroup.braidWordHom S.R (k + 2) (FreeGroup.mk w)).toLinearMap = F.conj X := by
    rw [hX, LinearEquiv.conj_conj_symm]
  have key : (QuantumGroup.braidWordHom S.R (k + 2) (FreeGroup.mk
        ((u.map fun x => (x.1.succ, x.2)) ++ w ++
          FreeGroup.invRev (u.map fun x => (x.1.succ, x.2))))).toLinearMap ∘ₗ
        (PiTensorProduct.map fun j : Fin (k + 2) =>
          if j = 0 then LinearMap.id else S.μ.toLinearMap) =
      F.conj (g.toLinearMap.lTensor V *
        (X * (PiTensorProduct.map fun _ : Fin (k + 1) => S.μ.toLinearMap).lTensor V) *
        g.symm.toLinearMap.lTensor V) := by
    rw [braidWordHom_mk_conj]
    show (_ * _ * _ : Module.End K _) * _ = _
    rw [hU, hUinv, hW, hM, ← TuraevBraid.conj_mul, ← TuraevBraid.conj_mul,
      ← TuraevBraid.conj_mul]
    congr 1
    have h2 : g.symm.toLinearMap.lTensor V *
        (PiTensorProduct.map fun _ : Fin (k + 1) => S.μ.toLinearMap).lTensor V =
        (PiTensorProduct.map fun _ : Fin (k + 1) => S.μ.toLinearMap).lTensor V *
          g.symm.toLinearMap.lTensor V := by
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.lTensor_comp,
        ← LinearMap.lTensor_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hcomm.eq]
    rw [mul_assoc, mul_assoc, h2, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator,
    EnhancedYangBaxterOperator.alexanderTypeOperator, wordWrithe_conj, key, hW, hM,
    ← LinearEquiv.conj_comp, conj_partialTraceToOne_firstSplit,
    conj_partialTraceToOne_firstSplit,
    AkutsuDeguchiOhtsukiFlipExample.partialTrace_lTensor_conj]
  rfl

end FirstFactor

/-! ### Conjugation by the first generator -/

section FirstTwo

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The iterated partial trace `Sp_3 ⋯ Sp_{m+2} : End (V^{⊗(m+2)}) → End (V^{⊗2})`: every tensor
factor but the first two is traced out, the last one first. -/
noncomputable def partialTraceToTwo :
    (m : ℕ) → Module.End K (⨂[K]^(m + 2) V) →ₗ[K] Module.End K (⨂[K]^2 V)
  | 0 => LinearMap.id
  | m + 1 => partialTraceToTwo m ∘ₗ TensorPower.partialTrace (m + 2)

/-- `Sp_2 ⋯ Sp_{m+2}` is `Sp_2` after `Sp_3 ⋯ Sp_{m+2}`. -/
theorem partialTraceToOne_succ : ∀ m : ℕ,
    (TensorPower.partialTraceToOne (m + 1) :
        Module.End K (⨂[K]^(m + 2) V) →ₗ[K] Module.End K (⨂[K]^1 V)) =
      TensorPower.partialTrace 1 ∘ₗ partialTraceToTwo m
  | 0 => rfl
  | m + 1 => by
    show TensorPower.partialTraceToOne (m + 1) ∘ₗ TensorPower.partialTrace (m + 2) = _
    rw [partialTraceToOne_succ m]
    rfl

omit [FiniteDimensional K V] in
/-- An endomorphism of the first two tensor factors, placed on `V^{⊗(m+2)}`. -/
noncomputable def onFirstTwo :
    (m : ℕ) → Module.End K (⨂[K]^2 V) → Module.End K (⨂[K]^(m + 2) V)
  | 0, h => h
  | m + 1, h => (TuraevBraid.lastSplit (m + 2)).conj ((onFirstTwo m h).rTensor V)

omit [FiniteDimensional K V] in
/-- Placing on the first two factors is multiplicative. -/
theorem onFirstTwo_mul : ∀ (m : ℕ) (h h' : Module.End K (⨂[K]^2 V)),
    onFirstTwo m (h * h') = onFirstTwo m h * onFirstTwo m h'
  | 0, _, _ => rfl
  | m + 1, h, h' => by
    show (TuraevBraid.lastSplit (m + 2)).conj ((onFirstTwo m (h * h')).rTensor V) =
      (TuraevBraid.lastSplit (m + 2)).conj ((onFirstTwo m h).rTensor V) *
        (TuraevBraid.lastSplit (m + 2)).conj ((onFirstTwo m h').rTensor V)
    rw [onFirstTwo_mul m, ← TuraevBraid.conj_mul, Module.End.mul_eq_comp, LinearMap.rTensor_comp]
    rfl

/-- An endomorphism of the first two factors passes through `Sp_3 ⋯ Sp_{m+2}` on the left. -/
theorem partialTraceToTwo_onFirstTwo_mul : ∀ (m : ℕ) (h : Module.End K (⨂[K]^2 V))
    (X : Module.End K (⨂[K]^(m + 2) V)),
    partialTraceToTwo m (onFirstTwo m h * X) = h * partialTraceToTwo m X
  | 0, _, _ => rfl
  | m + 1, h, X => by
    show partialTraceToTwo m (TensorPower.partialTrace (m + 2)
      ((TuraevBraid.lastSplit (m + 2)).conj ((onFirstTwo m h).rTensor V) * X)) = _
    rw [TuraevBraid.tensorPower_partialTrace_rTensor_mul, partialTraceToTwo_onFirstTwo_mul m]
    rfl

/-- An endomorphism of the first two factors passes through `Sp_3 ⋯ Sp_{m+2}` on the right. -/
theorem partialTraceToTwo_mul_onFirstTwo : ∀ (m : ℕ) (h : Module.End K (⨂[K]^2 V))
    (X : Module.End K (⨂[K]^(m + 2) V)),
    partialTraceToTwo m (X * onFirstTwo m h) = partialTraceToTwo m X * h
  | 0, _, _ => rfl
  | m + 1, h, X => by
    show partialTraceToTwo m (TensorPower.partialTrace (m + 2)
      (X * (TuraevBraid.lastSplit (m + 2)).conj ((onFirstTwo m h).rTensor V))) = _
    rw [TuraevBraid.tensorPower_partialTrace_mul_rTensor, partialTraceToTwo_mul_onFirstTwo m]
    rfl

omit [FiniteDimensional K V] in
/-- The identity of the first two factors is placed as the identity. -/
theorem onFirstTwo_one : ∀ m : ℕ, onFirstTwo m (1 : Module.End K (⨂[K]^2 V)) = 1
  | 0 => rfl
  | m + 1 => by
    show (TuraevBraid.lastSplit (m + 2)).conj ((onFirstTwo m 1).rTensor V) = 1
    rw [onFirstTwo_one m, Module.End.one_eq_id, LinearMap.rTensor_id, LinearEquiv.conj_id]
    rfl

omit [FiniteDimensional K V] in
/-- The first generator, or its inverse, on `m + 2` strands acts by its operator on two strands,
placed on the first two factors. -/
theorem braidWordHom_mk_zero (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (ε : Bool) : ∀ m : ℕ,
    (QuantumGroup.braidWordHom c (m + 2)
        (FreeGroup.mk ([(0, ε)] : List (Fin (m + 1) × Bool)))).toLinearMap =
      onFirstTwo m (QuantumGroup.braidWordHom c 2
        (FreeGroup.mk ([(0, ε)] : List (Fin 1 × Bool)))).toLinearMap
  | 0 => rfl
  | m + 1 => by
    have h := AkutsuDeguchiOhtsukiStrandMoves.braidWordHom_mk_map_castSucc c (m + 1)
      ([(0, ε)] : List (Fin (m + 1) × Bool))
    rw [braidWordHom_mk_zero c ε m] at h
    exact h

omit [FiniteDimensional K V] in
/-- The operator that is `μ` on every factor but the first two, on `m + 3` factors, is the same
operator on `m + 2` factors tensored with `μ`. -/
theorem map_ite_lt_two_succ (μ : Module.End K V) (m : ℕ) :
    (PiTensorProduct.map fun j : Fin (m + 3) => if (j : ℕ) < 2 then LinearMap.id else μ) =
      (TuraevBraid.lastSplit (m + 2)).conj (TensorProduct.map
        (PiTensorProduct.map fun j : Fin (m + 2) => if (j : ℕ) < 2 then LinearMap.id else μ)
        μ) := by
  rw [AkutsuDeguchiOhtsukiStrandMoves.map_eq_lastSplit_conj]
  congr 2

omit [FiniteDimensional K V] in
/-- On two factors the operator that is `μ` on every factor but the first two is the
identity. -/
theorem map_ite_lt_two_zero (μ : Module.End K V) :
    (PiTensorProduct.map fun j : Fin 2 => if (j : ℕ) < 2 then LinearMap.id else μ) = 1 := by
  have h : (fun j : Fin 2 => if (j : ℕ) < 2 then (LinearMap.id : Module.End K V) else μ) =
      fun _ => LinearMap.id := funext fun j => if_pos j.isLt
  rw [h, PiTensorProduct.map_id]
  rfl

omit [FiniteDimensional K V] in
/-- An endomorphism of the first two factors commutes with `μ` on the other factors. -/
theorem commute_onFirstTwo_map_ite (μ : Module.End K V) :
    ∀ (m : ℕ) (h : Module.End K (⨂[K]^2 V)), Commute (onFirstTwo m h)
      (PiTensorProduct.map fun j : Fin (m + 2) => if (j : ℕ) < 2 then LinearMap.id else μ)
  | 0, h => by
    rw [map_ite_lt_two_zero]
    exact Commute.one_right _
  | m + 1, h => by
    rw [map_ite_lt_two_succ]
    refine AkutsuDeguchiOhtsukiTwistedPrimitive.commute_conj _ ?_
    show _ * _ = _ * _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp_map,
      LinearMap.map_comp_rTensor, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
      (commute_onFirstTwo_map_ite μ m h).eq]

omit [FiniteDimensional K V] in
/-- The operator `id ⊗ μ ⊗ ⋯ ⊗ μ` is `id ⊗ μ` on the first two factors times `μ` on the
others. -/
theorem map_ite_eq_onFirstTwo_mul (μ : Module.End K V) : ∀ m : ℕ,
    (PiTensorProduct.map fun j : Fin (m + 2) => if j = 0 then LinearMap.id else μ) =
      onFirstTwo m (PiTensorProduct.map fun j : Fin 2 => if j = 0 then LinearMap.id else μ) *
        PiTensorProduct.map fun j : Fin (m + 2) => if (j : ℕ) < 2 then LinearMap.id else μ
  | 0 => by
    rw [map_ite_lt_two_zero, mul_one]
    rfl
  | m + 1 => by
    rw [AkutsuDeguchiOhtsukiStrandMoves.map_ite_succ, map_ite_eq_onFirstTwo_mul μ m,
      map_ite_lt_two_succ]
    show _ = (TuraevBraid.lastSplit (m + 2)).conj ((onFirstTwo m _).rTensor V) * _
    rw [← TuraevBraid.conj_mul, Module.End.mul_eq_comp ((onFirstTwo m _).rTensor V),
      LinearMap.rTensor_comp_map]
    rfl

/-- The symmetry survives the partial traces down to two strands: if `X` on `V^{⊗(m+2)}` commutes
with `∑_j λ^{⊗j} ⊗ x ⊗ κ^{⊗(m+1-j)}` and with `λ^{⊗(m+2)}`, where `μ = κ ν = ν κ`,
`λ ν x = x ν λ` and `μ` commutes with `λ`, then `Sp_3 ⋯ Sp_{m+2}(X (id ⊗ id ⊗ μ^{⊗m}))` commutes
with `x ⊗ κ + λ ⊗ x` and with `λ ⊗ λ`. -/
theorem commute_partialTraceToTwo_siteSum (x kap nu mu : Module.End K V) (lam : V ≃ₗ[K] V)
    (h1 : kap * nu = mu) (h2 : nu * kap = mu)
    (h3 : lam.toLinearMap * nu * x = x * nu * lam.toLinearMap)
    (hmu : Commute mu lam.toLinearMap) :
    ∀ (m : ℕ) (X : Module.End K (⨂[K]^(m + 2) V)),
      Commute X (AkutsuDeguchiOhtsukiTwistedPrimitive.siteSum lam.toLinearMap x kap (m + 2)) →
      Commute X (PiTensorProduct.map fun _ : Fin (m + 2) => lam.toLinearMap) →
      Commute (partialTraceToTwo m (X * PiTensorProduct.map fun j : Fin (m + 2) =>
            if (j : ℕ) < 2 then LinearMap.id else mu))
          (AkutsuDeguchiOhtsukiTwistedPrimitive.siteSum lam.toLinearMap x kap 2) ∧
        Commute (partialTraceToTwo m (X * PiTensorProduct.map fun j : Fin (m + 2) =>
            if (j : ℕ) < 2 then LinearMap.id else mu))
          (PiTensorProduct.map fun _ : Fin 2 => lam.toLinearMap)
  | 0, X, hX, hL => by
    rw [map_ite_lt_two_zero, mul_one]
    exact ⟨hX, hL⟩
  | m + 1, X, hX, hL => by
    have hsplit : (PiTensorProduct.map fun j : Fin (m + 3) =>
          if (j : ℕ) < 2 then (LinearMap.id : Module.End K V) else mu) =
        (TuraevBraid.lastSplit (m + 2)).conj (mu.lTensor (⨂[K]^(m + 2) V)) *
          (TuraevBraid.lastSplit (m + 2)).conj ((PiTensorProduct.map fun j : Fin (m + 2) =>
            if (j : ℕ) < 2 then (LinearMap.id : Module.End K V) else mu).rTensor V) := by
      rw [map_ite_lt_two_succ, ← TuraevBraid.conj_mul]
      congr 1
      rw [Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor]
    have key : partialTraceToTwo (m + 1) (X * PiTensorProduct.map fun j : Fin (m + 3) =>
          if (j : ℕ) < 2 then (LinearMap.id : Module.End K V) else mu) =
        partialTraceToTwo m (TensorPower.partialTrace (m + 2)
            (X * (TuraevBraid.lastSplit (m + 2)).conj (mu.lTensor (⨂[K]^(m + 2) V))) *
          PiTensorProduct.map fun j : Fin (m + 2) =>
            if (j : ℕ) < 2 then (LinearMap.id : Module.End K V) else mu) := by
      rw [hsplit, ← mul_assoc, ← TuraevBraid.tensorPower_partialTrace_mul_rTensor]
      rfl
    rw [key]
    exact commute_partialTraceToTwo_siteSum x kap nu mu lam h1 h2 h3 hmu m _
      (AkutsuDeguchiOhtsukiTwistedPrimitive.commute_tensorPowerPartialTrace_siteSum x kap nu mu
        lam h1 h2 h3 (m + 2) X hX hL)
      (AkutsuDeguchiOhtsukiTwistedPrimitive.commute_tensorPowerPartialTrace_map mu lam hmu
        (m + 2) X hL)

/-- Conjugation by the first generator: if the operator `Sp_3 ⋯ Sp_{m+2}(b_R(ξ) (id ⊗ id ⊗ μ^{⊗m}))`
on the first two strands commutes with the operator of `σ_1^{±1}` on two strands, the braid words
`σ_1^{±1} ξ σ_1^{∓1}` and `ξ` on `m + 2` strands have the same `T_{S,1}`. -/
theorem alexanderTypeOperator_conj_zero (S : EnhancedYangBaxterOperator K V) (m : ℕ) (ε : Bool)
    (w : List (Fin (m + 1) × Bool))
    (hY : Commute
      (partialTraceToTwo m ((QuantumGroup.braidWordHom S.R (m + 2) (FreeGroup.mk w)).toLinearMap *
        PiTensorProduct.map fun j : Fin (m + 2) =>
          if (j : ℕ) < 2 then LinearMap.id else S.μ.toLinearMap))
      (QuantumGroup.braidWordHom S.R 2
        (FreeGroup.mk ([(0, ε)] : List (Fin 1 × Bool)))).toLinearMap) :
    S.alexanderTypeOperator (m + 1) ([(0, ε)] ++ w ++ FreeGroup.invRev [(0, ε)]) =
      S.alexanderTypeOperator (m + 1) w := by
  set g := QuantumGroup.braidWordHom S.R 2 (FreeGroup.mk ([(0, ε)] : List (Fin 1 × Bool)))
    with hg
  set N : Module.End K (⨂[K]^2 V) :=
    PiTensorProduct.map fun j : Fin 2 => if j = 0 then LinearMap.id else S.μ.toLinearMap with hN
  set M' : Module.End K (⨂[K]^(m + 2) V) := PiTensorProduct.map fun j : Fin (m + 2) =>
    if (j : ℕ) < 2 then LinearMap.id else S.μ.toLinearMap with hM'
  set X := (QuantumGroup.braidWordHom S.R (m + 2) (FreeGroup.mk w)).toLinearMap with hX
  have hG : (QuantumGroup.braidWordHom S.R (m + 2)
      (FreeGroup.mk ([(0, ε)] : List (Fin (m + 1) × Bool)))).toLinearMap =
        onFirstTwo m g.toLinearMap := braidWordHom_mk_zero S.R ε m
  have hgg : g.toLinearMap * g.symm.toLinearMap = 1 := by
    refine LinearMap.ext fun v => ?_
    simp
  have hGinv : ((QuantumGroup.braidWordHom S.R (m + 2)
      (FreeGroup.mk ([(0, ε)] : List (Fin (m + 1) × Bool))))⁻¹).toLinearMap =
        onFirstTwo m g.symm.toLinearMap := by
    refine AkutsuDeguchiOhtsukiStrandMoves.inv_toLinearMap_eq _ _ ?_
    rw [hG, ← Module.End.mul_eq_comp, ← onFirstTwo_mul, hgg, onFirstTwo_one]
    rfl
  have hMeq : (PiTensorProduct.map fun j : Fin (m + 2) =>
      if j = 0 then LinearMap.id else S.μ.toLinearMap) = onFirstTwo m N * M' :=
    map_ite_eq_onFirstTwo_mul S.μ.toLinearMap m
  have key : (QuantumGroup.braidWordHom S.R (m + 2) (FreeGroup.mk
        ([(0, ε)] ++ w ++ FreeGroup.invRev [(0, ε)]))).toLinearMap ∘ₗ
        (PiTensorProduct.map fun j : Fin (m + 2) =>
          if j = 0 then LinearMap.id else S.μ.toLinearMap) =
      onFirstTwo m g.toLinearMap * (X * M') * onFirstTwo m (g.symm.toLinearMap * N) := by
    rw [braidWordHom_mk_conj]
    show (_ * _ * _ : Module.End K _) * _ = _
    rw [hG, hGinv, hMeq]
    calc onFirstTwo m g.toLinearMap * X * onFirstTwo m g.symm.toLinearMap * (onFirstTwo m N * M')
        = onFirstTwo m g.toLinearMap * X * (onFirstTwo m (g.symm.toLinearMap * N) * M') := by
          rw [onFirstTwo_mul]
          simp only [mul_assoc]
      _ = onFirstTwo m g.toLinearMap * (X * M') * onFirstTwo m (g.symm.toLinearMap * N) := by
          rw [(commute_onFirstTwo_map_ite S.μ.toLinearMap m (g.symm.toLinearMap * N)).eq]
          simp only [mul_assoc]
          rfl
  have key' : (QuantumGroup.braidWordHom S.R (m + 2) (FreeGroup.mk w)).toLinearMap ∘ₗ
        (PiTensorProduct.map fun j : Fin (m + 2) =>
          if j = 0 then LinearMap.id else S.μ.toLinearMap) =
      X * M' * onFirstTwo m N := by
    show X * _ = _
    rw [hMeq, (commute_onFirstTwo_map_ite S.μ.toLinearMap m N).eq, mul_assoc]
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator,
    EnhancedYangBaxterOperator.alexanderTypeOperator, wordWrithe_conj, key, key',
    partialTraceToOne_succ, LinearMap.comp_apply, LinearMap.comp_apply,
    partialTraceToTwo_mul_onFirstTwo, partialTraceToTwo_onFirstTwo_mul,
    partialTraceToTwo_mul_onFirstTwo, ← hY.eq, mul_assoc, ← mul_assoc g.toLinearMap, hgg,
    one_mul]

end FirstTwo

/-! ### Two strands -/

section TwoStrands

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- On two factors the operator `∑_j l^{⊗j} ⊗ x ⊗ k^{⊗(1-j)}` is `x ⊗ k + l ⊗ x`, read through
`V ⊗ V ≃ V^{⊗2}`. -/
theorem siteSum_two (l x k : Module.End K V) :
    AkutsuDeguchiOhtsukiTwistedPrimitive.siteSum l x k 2 =
      TensorPower.tensorSquareEquiv.conj (TensorProduct.map x k + TensorProduct.map l x) := by
  have h0 : AkutsuDeguchiOhtsukiTwistedPrimitive.siteFamily l x k (0 : Fin 2) =
      fun j : Fin (1 + 1) => if j = 0 then x else k := by
    funext j
    fin_cases j <;> simp [AkutsuDeguchiOhtsukiTwistedPrimitive.siteFamily]
  have h1 : AkutsuDeguchiOhtsukiTwistedPrimitive.siteFamily l x k (1 : Fin 2) =
      fun j : Fin (1 + 1) => if j = 0 then l else x := by
    funext j
    fin_cases j <;> simp [AkutsuDeguchiOhtsukiTwistedPrimitive.siteFamily]
  rw [AkutsuDeguchiOhtsukiTwistedPrimitive.siteSum, Fin.sum_univ_two, map_add,
    OpenStrand.tensorSquareEquiv_conj_map, OpenStrand.tensorSquareEquiv_conj_map, h0, h1]

/-- On two factors `l ⊗ l` is `l ⊗ l`, read through `V ⊗ V ≃ V^{⊗2}`. -/
theorem map_two (l : Module.End K V) :
    (PiTensorProduct.map fun _ : Fin 2 => l) =
      TensorPower.tensorSquareEquiv.conj (TensorProduct.map l l) := by
  rw [OpenStrand.tensorSquareEquiv_conj_map]
  congr 1
  funext j
  split_ifs <;> rfl

end TwoStrands

end AkutsuDeguchiOhtsukiConjugation
