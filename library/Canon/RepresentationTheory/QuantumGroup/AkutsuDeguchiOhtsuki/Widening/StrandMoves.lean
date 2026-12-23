import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.FreeStrand

/-!
# Moves of a braid whose first strand is left open

Lemmas on the operator `Sp_2 ⋯ Sp_{n+1} (b_R(ξ) ∘ (id ⊗ μ^{⊗n}))` of a braid word `ξ` on `n + 1`
strands, for an automorphism `R` of `V ⊗ V` and an endomorphism `μ` of `V`, under two changes of
the word that involve a new strand.

* `AkutsuDeguchiOhtsukiStrandMoves.tensorPower_partialTrace_stabilise`: a new last strand that is
  braided once with its neighbour, after the word, is closed to the factor `s` whenever the
  partial trace of `X ∘ (id ⊗ μ)` is `s • id`, for the operator `X` of the new letter.
* `AkutsuDeguchiOhtsukiStrandMoves.iterated_succ`: a new first strand that no letter touches
  stays open, and the old word is closed to its full trace.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open TensorProduct

namespace AkutsuDeguchiOhtsukiStrandMoves

/-! ### Words -/

section Words

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The operator of a word followed by a letter is the operator of the word times the operator
of the letter. -/
theorem braidWordHom_mk_append (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (m : ℕ)
    (u w : List (Fin (m - 1) × Bool)) :
    QuantumGroup.braidWordHom c m (FreeGroup.mk (u ++ w)) =
      QuantumGroup.braidWordHom c m (FreeGroup.mk u) *
        QuantumGroup.braidWordHom c m (FreeGroup.mk w) := by
  rw [← map_mul, FreeGroup.mul_mk]

/-- The inverse of an automorphism `e` is the endomorphism `g` as soon as `e ∘ g` is the
identity. -/
theorem inv_toLinearMap_eq {M : Type*} [AddCommGroup M] [Module K M] (e : M ≃ₗ[K] M)
    (g : Module.End K M) (h : e.toLinearMap ∘ₗ g = LinearMap.id) : e⁻¹.toLinearMap = g := by
  refine LinearMap.ext fun v => e.injective ?_
  exact (e.apply_symm_apply v).trans (LinearMap.congr_fun h v).symm

/-- The exponent sum of a word does not change when its generators are renamed. -/
theorem wordWrithe_map {m m' : ℕ} (f : Fin m → Fin m') (w : List (Fin m × Bool)) :
    GeometricBraid.wordWrithe (w.map fun x => (f x.1, x.2)) = GeometricBraid.wordWrithe w := by
  simp only [GeometricBraid.wordWrithe, List.map_map]
  rfl

/-- The exponent sum of a word followed by a letter. -/
theorem wordWrithe_append_singleton {m : ℕ} (w : List (Fin m × Bool)) (x : Fin m × Bool) :
    GeometricBraid.wordWrithe (w ++ [x]) =
      GeometricBraid.wordWrithe w + if x.2 then 1 else -1 := by
  simp [GeometricBraid.wordWrithe]

end Words

/-! ### A new last strand -/

section LastStrand

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A tensor product of endomorphisms of `V` on `V^{⊗(k+1)}` is the tensor product of its first
`k` factors tensored with the last factor, read through `V^{⊗k} ⊗ V ≃ V^{⊗(k+1)}`. -/
theorem map_eq_lastSplit_conj (k : ℕ) (F : Fin (k + 1) → Module.End K V) :
    PiTensorProduct.map F = (TuraevBraid.lastSplit k).conj
      (TensorProduct.map (PiTensorProduct.map fun i : Fin k => F i.castSucc) (F (Fin.last k))) := by
  refine (YangBaxter.conj_eq_of_comp_eq (YangBaxter.joinLast K V k) _ _
    (YangBaxter.hom_ext_tprod_tmul fun a x => ?_)).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    PiTensorProduct.map_tprod, YangBaxter.joinLast_tprod_tmul]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- The family that is the identity at the first strand and `μ` at the others, restricted to
the first `n + 1` of `n + 2` strands, is the family of the same kind. -/
theorem ite_castSucc (n : ℕ) (μ : Module.End K V) :
    (fun i : Fin (n + 1) => if i.castSucc = 0 then (LinearMap.id : Module.End K V) else μ) =
      fun j => if j = 0 then LinearMap.id else μ :=
  funext fun i => by simp only [Fin.castSucc_eq_zero_iff]

/-- The operator that is the identity on the first strand and `μ` on the others, on `n + 2`
strands, is the same operator on the first `n + 1` strands tensored with `μ`. -/
theorem map_ite_succ (n : ℕ) (μ : Module.End K V) :
    (PiTensorProduct.map fun j : Fin (n + 2) => if j = 0 then LinearMap.id else μ) =
      (TuraevBraid.lastSplit (n + 1)).conj (TensorProduct.map
        (PiTensorProduct.map fun j : Fin (n + 1) => if j = 0 then LinearMap.id else μ) μ) := by
  rw [map_eq_lastSplit_conj, if_neg (Fin.last_pos' (n := n + 1)).ne', ite_castSucc]

/-- A word on `n + 1` strands, read on `n + 2` strands with a new last strand that no letter
touches, acts by its operator on the first `n + 1` factors and by the identity on the last. -/
theorem braidWordHom_mk_map_castSucc (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (n : ℕ)
    (w : List (Fin n × Bool)) :
    (QuantumGroup.braidWordHom c (n + 2)
        (FreeGroup.mk (w.map fun x => (x.1.castSucc, x.2)))).toLinearMap =
      (TuraevBraid.lastSplit (n + 1)).conj
        ((QuantumGroup.braidWordHom c (n + 1) (FreeGroup.mk w)).toLinearMap.rTensor V) := by
  have hw : FreeGroup.mk (w.map fun x : Fin n × Bool => (x.1.castSucc, x.2)) =
      FreeGroup.map Fin.castSucc (FreeGroup.mk w) := rfl
  rw [hw, AkutsuDeguchiOhtsukiFreeStrand.braidWordHom_map_castSucc,
    AkutsuDeguchiOhtsukiFreeStrand.extendRight_toLinearMap]

/-- The last generator `σ_{n+1}` on `n + 2` strands acts by `c` on the last two factors. -/
theorem braidGeneratorAction_last_toLinearMap (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (n : ℕ) :
    (QuantumGroup.braidGeneratorAction c (n + 2) (Fin.last n : Fin (n + 2 - 1))).toLinearMap =
      (TuraevBraid.lastTwoSplit n).conj (c.toLinearMap.lTensor (⨂[K]^n V)) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (TuraevBraid.lastTwoSplit (K := K) (V := V) n).surjective v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x t =>
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TuraevBraid.lastTwoSplit_tmul, TuraevBraid.lastTwoSplit_tmul,
      TuraevBraid.braidGeneratorAction_last_mulEquiv]
    rfl

/-- The letter `σ_{n+1}^{±1}` on `n + 2` strands acts by `c^{±1}` on the last two factors. -/
theorem braidWordHom_mk_last (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (n : ℕ) (ε : Bool) :
    (QuantumGroup.braidWordHom c (n + 2)
        (FreeGroup.mk [((Fin.last n : Fin (n + 2 - 1)), ε)])).toLinearMap =
      (TuraevBraid.lastTwoSplit n).conj
        ((if ε then c else c.symm).toLinearMap.lTensor (⨂[K]^n V)) := by
  have hof : QuantumGroup.braidWordHom c (n + 2) (FreeGroup.of (Fin.last n : Fin (n + 2 - 1))) =
      QuantumGroup.braidGeneratorAction c (n + 2) (Fin.last n : Fin (n + 2 - 1)) :=
    FreeGroup.lift_apply_of
  cases ε
  · have h : FreeGroup.mk [((Fin.last n : Fin (n + 2 - 1)), false)] =
        (FreeGroup.of (Fin.last n : Fin (n + 2 - 1)))⁻¹ := rfl
    rw [h, map_inv, hof]
    refine inv_toLinearMap_eq _ _ ?_
    have h2 : c.toLinearMap ∘ₗ c.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun z => c.apply_symm_apply z
    rw [braidGeneratorAction_last_toLinearMap, ← LinearEquiv.conj_comp]
    show (TuraevBraid.lastTwoSplit n).conj
      (c.toLinearMap.lTensor (⨂[K]^n V) ∘ₗ c.symm.toLinearMap.lTensor (⨂[K]^n V)) = LinearMap.id
    rw [← LinearMap.lTensor_comp, h2, LinearMap.lTensor_id, LinearEquiv.conj_id]
  · have h : FreeGroup.mk [((Fin.last n : Fin (n + 2 - 1)), true)] =
        FreeGroup.of (Fin.last n : Fin (n + 2 - 1)) := rfl
    rw [h, hof, braidGeneratorAction_last_toLinearMap]
    rfl

/-- An endomorphism of the last factor of `V^{⊗(n+2)}`, placed through the splitting of the last
factor or through the splitting of the last two factors. -/
theorem lastSplit_conj_lTensor (n : ℕ) (μ : Module.End K V) :
    (TuraevBraid.lastSplit (n + 1)).conj (μ.lTensor (⨂[K]^(n + 1) V)) =
      (TuraevBraid.lastTwoSplit n).conj ((μ.lTensor V).lTensor (⨂[K]^n V)) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (TuraevBraid.lastTwoSplit (K := K) (V := V) n).surjective v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul a b => simp [TuraevBraid.lastTwoSplit, LinearEquiv.conj_apply_apply]

end LastStrand

section LastStrandTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Closing a new last strand that is braided once with its neighbour after the word: if the
partial trace of `c^{±1} ∘ (id ⊗ μ)` is `s • id`, the partial trace over the last factor of the
operator of the word followed by `σ_{n+1}^{±1}` on `n + 2` strands, with `μ` on every strand but
the first, is `s` times the operator of the word on `n + 1` strands. -/
theorem tensorPower_partialTrace_stabilise (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (μ : Module.End K V)
    (n : ℕ) (w : List (Fin n × Bool)) (ε : Bool) (s : K)
    (hs : LinearMap.partialTrace K V V
      ((if ε then c else c.symm).toLinearMap * μ.lTensor V) = s • 1) :
    TensorPower.partialTrace (n + 1)
        ((QuantumGroup.braidWordHom c (n + 2) (FreeGroup.mk
            ((w.map fun x => (x.1.castSucc, x.2)) ++ [(Fin.last n, ε)]))).toLinearMap ∘ₗ
          PiTensorProduct.map fun j : Fin (n + 2) => if j = 0 then LinearMap.id else μ) =
      s • ((QuantumGroup.braidWordHom c (n + 1) (FreeGroup.mk w)).toLinearMap ∘ₗ
          PiTensorProduct.map fun j : Fin (n + 1) => if j = 0 then LinearMap.id else μ) := by
  have hM : (PiTensorProduct.map fun j : Fin (n + 2) => if j = 0 then LinearMap.id else μ) =
      (TuraevBraid.lastTwoSplit n).conj ((μ.lTensor V).lTensor (⨂[K]^n V)) *
        (TuraevBraid.lastSplit (n + 1)).conj ((PiTensorProduct.map fun j : Fin (n + 1) =>
          if j = 0 then LinearMap.id else μ).rTensor V) := by
    rw [map_ite_succ, ← lastSplit_conj_lTensor, ← TuraevBraid.conj_mul, Module.End.mul_eq_comp,
      LinearMap.lTensor_comp_rTensor]
  have hX : (TuraevBraid.lastTwoSplit n).conj
        ((if ε then c else c.symm).toLinearMap.lTensor (⨂[K]^n V)) *
      (TuraevBraid.lastTwoSplit n).conj ((μ.lTensor V).lTensor (⨂[K]^n V)) =
      (TuraevBraid.lastTwoSplit n).conj
        (((if ε then c else c.symm).toLinearMap * μ.lTensor V).lTensor (⨂[K]^n V)) := by
    rw [← TuraevBraid.conj_mul, Module.End.mul_eq_comp, ← LinearMap.lTensor_comp]
    rfl
  rw [braidWordHom_mk_append, LinearEquiv.coe_toLinearMap_mul, braidWordHom_mk_map_castSucc,
    braidWordHom_mk_last, hM, ← Module.End.mul_eq_comp, ← mul_assoc, mul_assoc
      ((TuraevBraid.lastSplit (n + 1)).conj _), hX,
    TuraevBraid.tensorPower_partialTrace_mul_rTensor,
    TuraevBraid.tensorPower_partialTrace_rTensor_mul_lTensor, hs, LinearMap.lTensor_smul,
    map_smul, mul_smul_comm, smul_mul_assoc, Module.End.one_eq_id, LinearMap.lTensor_id,
    LinearEquiv.conj_id]
  rfl

end LastStrandTrace

/-! ### A new first strand -/

section FirstStrand

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The isomorphism `V ⊗ V^{⊗m} ≃ V^{⊗(m+1)}` that puts a vector in front of a tensor: it sends
`x ⊗ (v₀ ⊗ ⋯ ⊗ v_{m-1})` to `x ⊗ v₀ ⊗ ⋯ ⊗ v_{m-1}`. -/
noncomputable def firstSplit (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (m : ℕ) :
    V ⊗[K] ⨂[K]^m V ≃ₗ[K] ⨂[K]^(m + 1) V :=
  TensorProduct.congr (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).symm
      (LinearEquiv.refl K _) ≪≫ₗ
    TensorPower.mulEquiv ≪≫ₗ TensorPower.cast K V (Nat.add_comm 1 m)

/-- `firstSplit` on pure tensors: the new vector is put in front of the family. -/
theorem firstSplit_tmul_tprod (m : ℕ) (x : V) (f : Fin m → V) :
    firstSplit K V m (x ⊗ₜ[K] PiTensorProduct.tprod K f) =
      PiTensorProduct.tprod K (Fin.cons x f : Fin (m + 1) → V) := by
  simp only [firstSplit, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, PiTensorProduct.subsingletonEquiv_symm_apply',
    TuraevBraid.mulEquiv_tmul_tprod, TensorPower.cast_tprod, Fin.append_left_eq_cons]
  congr 1

/-- Two linear maps out of `V ⊗ V^{⊗m}` that agree on the tensors `x ⊗ (⨂ f)` are equal. -/
theorem hom_ext_tmul_tprod {m : ℕ} {N : Type*} [AddCommGroup N] [Module K N]
    {φ ψ : V ⊗[K] ⨂[K]^m V →ₗ[K] N}
    (h : ∀ (x : V) (f : Fin m → V),
      φ (x ⊗ₜ[K] PiTensorProduct.tprod K f) = ψ (x ⊗ₜ[K] PiTensorProduct.tprod K f)) : φ = ψ := by
  refine TensorProduct.ext (LinearMap.ext fun x => PiTensorProduct.ext ?_)
  exact MultilinearMap.ext fun f => h x f

/-- A tensor product of endomorphisms of `V` on `V^{⊗(k+1)}` is its first factor tensored with
the tensor product of the others, read through `V ⊗ V^{⊗k} ≃ V^{⊗(k+1)}`. -/
theorem map_eq_firstSplit_conj (k : ℕ) (F : Fin (k + 1) → Module.End K V) :
    PiTensorProduct.map F = (firstSplit K V k).conj
      (TensorProduct.map (F 0) (PiTensorProduct.map fun i : Fin k => F i.succ)) := by
  refine (YangBaxter.conj_eq_of_comp_eq (firstSplit K V k) _ _
    (hom_ext_tmul_tprod fun x f => ?_)).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    PiTensorProduct.map_tprod, firstSplit_tmul_tprod]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- Replacing two neighbouring entries of a family commutes with putting a vector in front. -/
theorem insertPair_succ_cons {n : ℕ} (i : Fin n) (x : V) (f : Fin (n + 1) → V) (t : V ⊗[K] V) :
    TuraevBraid.insertPair (n + 2) (i.succ : Fin (n + 2 - 1)) (Fin.cons x f : Fin (n + 2) → V) t =
      firstSplit K V (n + 1)
        (x ⊗ₜ[K] TuraevBraid.insertPair (n + 1) (i : Fin (n + 1 - 1)) f t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | tmul a b =>
    rw [TuraevBraid.insertPair_tmul', TuraevBraid.insertPair_tmul', firstSplit_tmul_tprod]
    congr 1
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [TuraevBraid.upd2, TuraevBraid.lo, TuraevBraid.hi, Fin.ext_iff]
    · simp only [TuraevBraid.upd2, Function.update_apply, TuraevBraid.lo, TuraevBraid.hi,
        Fin.ext_iff, Fin.val_succ, Fin.cons_succ]
      split_ifs <;> first | rfl | omega

/-- The generator `σ_{i+2}` on `n + 2` strands acts on `x ⊗ y`, with `x` on the first strand, by
the generator `σ_{i+1}` on the `n + 1` other strands. -/
theorem braidGeneratorAction_succ_firstSplit (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) {n : ℕ} (i : Fin n)
    (x : V) (y : ⨂[K]^(n + 1) V) :
    QuantumGroup.braidGeneratorAction c (n + 2) (i.succ : Fin (n + 2 - 1))
        (firstSplit K V (n + 1) (x ⊗ₜ[K] y)) =
      firstSplit K V (n + 1)
        (x ⊗ₜ[K] QuantumGroup.braidGeneratorAction c (n + 1) (i : Fin (n + 1 - 1)) y) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [TensorProduct.tmul_smul, map_smul]
    rw [firstSplit_tmul_tprod, TuraevBraid.braidGeneratorAction_tprod,
      TuraevBraid.braidGeneratorAction_tprod, insertPair_succ_cons]
    rfl
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

/-- A word on `n + 1` strands, read on `n + 2` strands with a new first strand that no letter
touches, acts by the identity on the first factor and by its operator on the `n + 1` others. -/
theorem braidWordHom_map_succ (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (n : ℕ) (w : List (Fin n × Bool)) :
    (QuantumGroup.braidWordHom c (n + 2)
        (FreeGroup.mk (w.map fun x => (x.1.succ, x.2)))).toLinearMap =
      (firstSplit K V (n + 1)).conj
        ((QuantumGroup.braidWordHom c (n + 1) (FreeGroup.mk w)).toLinearMap.lTensor V) := by
  have key : ∀ g : FreeGroup (Fin n),
      (QuantumGroup.braidWordHom c (n + 2) (FreeGroup.map Fin.succ g)).toLinearMap =
        (firstSplit K V (n + 1)).conj
          ((QuantumGroup.braidWordHom c (n + 1) g).toLinearMap.lTensor V) := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 =>
      rw [map_one, map_one, map_one]
      show LinearMap.id = (firstSplit K V (n + 1)).conj ((LinearMap.id).lTensor V)
      rw [LinearMap.lTensor_id, LinearEquiv.conj_id]
    | of i =>
      refine LinearMap.ext fun v => ?_
      obtain ⟨u, rfl⟩ := (firstSplit K V (n + 1)).surjective v
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul x y =>
        rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul]
        exact braidGeneratorAction_succ_firstSplit c i x y
    | inv_of i hi =>
      rw [map_inv, map_inv, map_inv]
      refine inv_toLinearMap_eq _ _ ?_
      have h2 : (QuantumGroup.braidWordHom c (n + 1) (FreeGroup.of i)).toLinearMap ∘ₗ
          (QuantumGroup.braidWordHom c (n + 1) (FreeGroup.of i))⁻¹.toLinearMap = LinearMap.id :=
        LinearMap.ext fun z =>
          (QuantumGroup.braidWordHom c (n + 1) (FreeGroup.of i)).apply_symm_apply z
      rw [hi, ← LinearEquiv.conj_comp, ← LinearMap.lTensor_comp, h2, LinearMap.lTensor_id,
        LinearEquiv.conj_id]
    | mul a b ha hb =>
      rw [map_mul, map_mul, map_mul, LinearEquiv.coe_toLinearMap_mul,
        LinearEquiv.coe_toLinearMap_mul, ha, hb, ← TuraevBraid.conj_mul, Module.End.mul_eq_comp,
        ← LinearMap.lTensor_comp]
      rfl
  have h := key (FreeGroup.mk w)
  rw [FreeGroup.map.mk] at h
  exact h

end FirstStrand

section FirstStrandTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- An induction principle for the endomorphisms of a tensor power `V^{⊗m}`: a property that holds
at `0`, is closed under sums and scalar multiples and holds for every tensor product of
endomorphisms of `V` holds for every endomorphism. -/
theorem end_tensorPower_induction {m : ℕ} {P : Module.End K (⨂[K]^m V) → Prop}
    (Z : Module.End K (⨂[K]^m V)) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : K) (x), P x → P (r • x))
    (hmap : ∀ G : Fin m → Module.End K V, P (PiTensorProduct.map G)) : P Z := by
  induction m with
  | zero =>
    have hfin : Module.finrank K (⨂[K]^0 V) = 1 := by
      rw [LinearEquiv.finrank_eq
        (PiTensorProduct.isEmptyEquiv (R := K) (s := fun _ : Fin 0 => V) _), Module.finrank_self]
    obtain ⟨r, hr⟩ := (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hfin Z).exists
    have h1 := hmap fun _ => LinearMap.id
    rw [PiTensorProduct.map_id] at h1
    rw [hr]
    exact hsmul r _ h1
  | succ m ih =>
    have hZ : Z = (TuraevBraid.lastSplit m).conj ((TuraevBraid.lastSplit m).symm.conj Z) :=
      (LinearEquiv.conj_conj_symm _ _).symm
    rw [hZ]
    generalize (TuraevBraid.lastSplit m).symm.conj Z = Z'
    induction Z' using TuraevBraid.end_tensor_induction with
    | h0 => rw [map_zero]; exact h0
    | hadd x y hx hy => rw [map_add]; exact hadd _ _ hx hy
    | hmap f g =>
      refine ih (P := fun f => P ((TuraevBraid.lastSplit m).conj (TensorProduct.map f g))) f
        ?_ ?_ ?_ ?_
      · show P ((TuraevBraid.lastSplit m).conj (TensorProduct.map 0 g))
        rw [TensorProduct.map_zero_left, map_zero]
        exact h0
      · intro x y hx hy
        show P ((TuraevBraid.lastSplit m).conj (TensorProduct.map (x + y) g))
        rw [TensorProduct.map_add_left, map_add]
        exact hadd _ _ hx hy
      · intro r x hx
        show P ((TuraevBraid.lastSplit m).conj (TensorProduct.map (r • x) g))
        rw [TensorProduct.map_smul_left, map_smul]
        exact hsmul r _ hx
      · intro G
        show P ((TuraevBraid.lastSplit m).conj (TensorProduct.map (PiTensorProduct.map G) g))
        have h1 := hmap (Fin.snoc (α := fun _ => Module.End K V) G g)
        rw [map_eq_lastSplit_conj] at h1
        simpa using h1

/-- The trace of a tensor product of endomorphisms of `V` is the product of their traces. -/
theorem trace_piTensorProduct_map : ∀ (m : ℕ) (G : Fin m → Module.End K V),
    LinearMap.trace K (⨂[K]^m V) (PiTensorProduct.map G) = ∏ j, LinearMap.trace K V (G j)
  | 0, G => by
    have h : G = fun _ => LinearMap.id := funext fun j => j.elim0
    rw [h, PiTensorProduct.map_id, LinearMap.trace_id, Finset.univ_eq_empty, Finset.prod_empty,
      LinearEquiv.finrank_eq (PiTensorProduct.isEmptyEquiv (R := K) (s := fun _ : Fin 0 => V) _),
      Module.finrank_self, Nat.cast_one]
  | m + 1, G => by
    rw [map_eq_lastSplit_conj, LinearMap.trace_conj', LinearMap.trace_tensorProduct',
      trace_piTensorProduct_map m, Fin.prod_univ_castSucc]

variable {P : (m : ℕ) → Module.End K (⨂[K]^(m + 1) V) →ₗ[K] Module.End K (⨂[K]^1 V)}

/-- A family `P m : End (V^{⊗(m+1)}) → End (V^{⊗1})` that starts with the identity and traces out
the last tensor factor at each step sends `A ⊗ Z`, for an endomorphism `A` of the first factor
and an endomorphism `Z` of the tensor product of the others, to `tr Z • A`. -/
theorem iterated_firstSplit_conj_map (h0 : P 0 = LinearMap.id)
    (hs : ∀ m, P (m + 1) = P m ∘ₗ TensorPower.partialTrace (m + 1)) (k : ℕ)
    (A : Module.End K V) (Z : Module.End K (⨂[K]^(k + 1) V)) :
    P (k + 1) ((firstSplit K V (k + 1)).conj (TensorProduct.map A Z)) =
      LinearMap.trace K (⨂[K]^(k + 1) V) Z • PiTensorProduct.map fun _ : Fin 1 => A := by
  induction Z using end_tensorPower_induction with
  | h0 => rw [TensorProduct.map_zero_right, map_zero, map_zero, map_zero, zero_smul]
  | hadd x y hx hy => rw [TensorProduct.map_add_right, map_add, map_add, hx, hy, map_add, add_smul]
  | hsmul r x hx =>
    rw [TensorProduct.map_smul_right, map_smul, map_smul, hx, map_smul, smul_smul, smul_eq_mul]
  | hmap G =>
    have h1 := map_eq_firstSplit_conj (k + 1) (Fin.cons (α := fun _ => Module.End K V) A G)
    simp only [Fin.cons_zero, Fin.cons_succ] at h1
    rw [← h1, OpenStrand.iterated_map h0 hs, trace_piTensorProduct_map]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- A new first strand that no letter touches stays open while the old word is closed entirely:
such a family `P` sends the operator of the word on `n + 2` strands, with `μ` on every strand but
the first, to the trace of the operator of the word on `n + 1` strands with `μ` on every strand,
times the identity. -/
theorem iterated_succ (h0 : P 0 = LinearMap.id)
    (hs : ∀ m, P (m + 1) = P m ∘ₗ TensorPower.partialTrace (m + 1))
    (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (μ : Module.End K V) (n : ℕ) (w : List (Fin n × Bool)) :
    P (n + 1) ((QuantumGroup.braidWordHom c (n + 2)
          (FreeGroup.mk (w.map fun x => (x.1.succ, x.2)))).toLinearMap ∘ₗ
        PiTensorProduct.map fun j : Fin (n + 2) => if j = 0 then LinearMap.id else μ) =
      LinearMap.trace K (⨂[K]^(n + 1) V)
          ((QuantumGroup.braidWordHom c (n + 1) (FreeGroup.mk w)).toLinearMap ∘ₗ
            PiTensorProduct.map fun _ : Fin (n + 1) => μ) • 1 := by
  have hM : (PiTensorProduct.map fun j : Fin (n + 2) => if j = 0 then LinearMap.id else μ) =
      (firstSplit K V (n + 1)).conj
        ((PiTensorProduct.map fun _ : Fin (n + 1) => μ).lTensor V) := by
    rw [map_eq_firstSplit_conj, if_pos rfl]
    have hF : (fun i : Fin (n + 1) => if i.succ = 0 then (LinearMap.id : Module.End K V) else μ) =
        fun _ => μ := funext fun i => if_neg (Fin.succ_ne_zero i)
    rw [hF]
    rfl
  rw [braidWordHom_map_succ, hM, ← LinearEquiv.conj_comp, ← LinearMap.lTensor_comp]
  show P (n + 1) ((firstSplit K V (n + 1)).conj (TensorProduct.map LinearMap.id _)) = _
  rw [iterated_firstSplit_conj_map h0 hs, PiTensorProduct.map_id]
  rfl

end FirstStrandTrace

end AkutsuDeguchiOhtsukiStrandMoves
