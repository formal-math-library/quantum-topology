import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.ExampleFlipOperators
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.StrandMoves

/-!
# Twisted-primitive symmetries of the open-strand operator

Let `R` be an automorphism of `V ⊗ V` and `x`, `κ`, `λ` endomorphisms of `V` such that `R` commutes
with `x ⊗ κ + λ ⊗ x`, with `κ ⊗ κ` and with `λ ⊗ λ`: the shape of the action of a generator of a
quantum group with the coproduct `Δ x = x ⊗ κ + λ ⊗ x`, for group-like `κ` and `λ`. Then every
braid word operator on `V^{⊗m}` commutes with `∑_j λ^{⊗j} ⊗ x ⊗ κ^{⊗(m-1-j)}`, and the symmetry
survives the partial traces that close all strands but the first through `μ`, as soon as
`μ = κ ν = ν κ`, `λ` is invertible and commutes with `μ`, and `λ ν x = x ν λ`.

* `AkutsuDeguchiOhtsukiTwistedPrimitive.commute_braidWordHom_siteSum`: braid word operators
  commute with `∑_j λ^{⊗j} ⊗ x ⊗ κ^{⊗(m-1-j)}`.
* `AkutsuDeguchiOhtsukiTwistedPrimitive.commute_partialTrace_twisted`: one partial trace.
* `AkutsuDeguchiOhtsukiTwistedPrimitive.commute_alexanderTypeOperator_of_twistedPrimitive`: the
  operator `T_{S,1}(ξ)` of every braid word commutes with `x`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open TensorProduct

namespace AkutsuDeguchiOhtsukiTwistedPrimitive

/-! ### Site operators and braid generators -/

section Site

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The family `(l, …, l, x, k, …, k)` of endomorphisms of `V` on `m` tensor factors, with `x` at
the site `j`, `l` at the sites before it and `k` at the sites after it. -/
def siteFamily (l x k : Module.End K V) {m : ℕ} (j i : Fin m) : Module.End K V :=
  if i < j then l else if i = j then x else k

/-- The operator `∑_j l^{⊗j} ⊗ x ⊗ k^{⊗(m-1-j)}` on `V^{⊗m}`: the action of an element with the
coproduct `x ⊗ k + l ⊗ x`, for group-like `k` and `l`, on the `m`-fold tensor power. -/
noncomputable def siteSum (l x k : Module.End K V) (m : ℕ) : Module.End K (⨂[K]^m V) :=
  ∑ j : Fin m, PiTensorProduct.map (siteFamily l x k j)

/-- A tensor product of endomorphisms acts on a tensor with a pair inserted at the sites `i` and
`i + 1` through its two factors at these sites. -/
theorem map_insertPair {m : ℕ} (G : Fin m → Module.End K V) (i : Fin (m - 1)) (f : Fin m → V)
    (t : V ⊗[K] V) :
    PiTensorProduct.map G (TuraevBraid.insertPair m i f t) =
      TuraevBraid.insertPair m i (fun k => G k (f k))
        (TensorProduct.map (G (TuraevBraid.lo i)) (G (TuraevBraid.hi i)) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [TuraevBraid.insertPair_tmul', PiTensorProduct.map_tprod, TensorProduct.map_tmul,
      TuraevBraid.insertPair_tmul']
    congr 1
    funext k
    simp only [TuraevBraid.upd2, Function.update_apply]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · rfl

/-- The insertion of a pair at the sites `i` and `i + 1` depends on the other sites alone. -/
theorem insertPair_congr {m : ℕ} (i : Fin (m - 1)) (f f' : Fin m → V)
    (h : ∀ k, k ≠ TuraevBraid.lo i → k ≠ TuraevBraid.hi i → f k = f' k) :
    TuraevBraid.insertPair (F := K) m i f = TuraevBraid.insertPair m i f' := by
  refine TensorProduct.ext' fun z w => ?_
  rw [TuraevBraid.insertPair_tmul', TuraevBraid.insertPair_tmul']
  congr 1
  funext k
  simp only [TuraevBraid.upd2, Function.update_apply]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact h k h2 h1

/-- The operator of the Artin generator `σ_i` commutes with a tensor product of endomorphisms as
soon as `c` commutes with the tensor product of its two factors at the sites `i` and `i + 1`. -/
theorem commute_braidGeneratorAction_map (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) {m : ℕ} (i : Fin (m - 1))
    (G : Fin m → Module.End K V)
    (hc : Commute c.toLinearMap
      (TensorProduct.map (G (TuraevBraid.lo i)) (G (TuraevBraid.hi i)))) :
    Commute (QuantumGroup.braidGeneratorAction c m i).toLinearMap (PiTensorProduct.map G) := by
  show _ * _ = _ * _
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, TuraevBraid.braidGeneratorAction_tprod, map_insertPair]
  congr 1
  rw [← TensorProduct.map_tmul]
  exact LinearMap.congr_fun hc.eq _

/-- The operator of the Artin generator `σ_i` commutes with the sum of two tensor products of
endomorphisms that agree away from the sites `i` and `i + 1`, as soon as `c` commutes with the
sum of the tensor products of their two factors at these sites. -/
theorem commute_braidGeneratorAction_map_add (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) {m : ℕ}
    (i : Fin (m - 1)) (G₁ G₂ : Fin m → Module.End K V)
    (hoff : ∀ k, k ≠ TuraevBraid.lo i → k ≠ TuraevBraid.hi i → G₁ k = G₂ k)
    (hc : Commute c.toLinearMap
      (TensorProduct.map (G₁ (TuraevBraid.lo i)) (G₁ (TuraevBraid.hi i)) +
        TensorProduct.map (G₂ (TuraevBraid.lo i)) (G₂ (TuraevBraid.hi i)))) :
    Commute (QuantumGroup.braidGeneratorAction c m i).toLinearMap
      (PiTensorProduct.map G₁ + PiTensorProduct.map G₂) := by
  show _ * _ = _ * _
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, LinearEquiv.coe_coe,
    LinearMap.add_apply, map_add, PiTensorProduct.map_tprod,
    TuraevBraid.braidGeneratorAction_tprod, map_insertPair]
  have h := LinearMap.congr_fun hc.eq (f (TuraevBraid.lo i) ⊗ₜ[K] f (TuraevBraid.hi i))
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
    TensorProduct.map_tmul] at h
  rw [insertPair_congr i (fun k => G₂ k (f k)) (fun k => G₁ k (f k))
    (fun k h1 h2 => by rw [hoff k h1 h2]), ← map_add, ← map_add, ← map_add, h]

/-- The operator of the Artin generator `σ_i` commutes with `∑_j l^{⊗j} ⊗ x ⊗ k^{⊗(m-1-j)}` as
soon as `c` commutes with `x ⊗ k + l ⊗ x`, with `k ⊗ k` and with `l ⊗ l`. -/
theorem commute_braidGeneratorAction_siteSum (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V)
    (l x k : Module.End K V)
    (hx : Commute c.toLinearMap (TensorProduct.map x k + TensorProduct.map l x))
    (hk : Commute c.toLinearMap (TensorProduct.map k k))
    (hl : Commute c.toLinearMap (TensorProduct.map l l)) (m : ℕ) (i : Fin (m - 1)) :
    Commute (QuantumGroup.braidGeneratorAction c m i).toLinearMap (siteSum l x k m) := by
  have hne : TuraevBraid.lo i ≠ TuraevBraid.hi i := TuraevBraid.lo_ne_hi i
  have hv : (TuraevBraid.hi i : ℕ) = (TuraevBraid.lo i : ℕ) + 1 := rfl
  rw [siteSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (TuraevBraid.lo i)),
    ← Finset.add_sum_erase (Finset.univ.erase (TuraevBraid.lo i)) _
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩), ← add_assoc]
  refine Commute.add_right ?_ (Commute.sum_right _ _ _ fun j hj => ?_)
  · refine commute_braidGeneratorAction_map_add c i _ _ (fun a h1 h2 => ?_) ?_
    · have h1' : (a : ℕ) ≠ TuraevBraid.lo i := fun h => h1 (Fin.ext h)
      have h2' : (a : ℕ) ≠ TuraevBraid.hi i := fun h => h2 (Fin.ext h)
      simp only [siteFamily, Fin.lt_def, Fin.ext_iff]
      rcases Nat.lt_or_gt_of_ne h1' with h | h
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg (by omega), if_neg h1', if_neg (by omega), if_neg h2']
    · have e1 : siteFamily l x k (TuraevBraid.lo i) (TuraevBraid.lo i) = x := by
        simp [siteFamily]
      have e2 : siteFamily l x k (TuraevBraid.lo i) (TuraevBraid.hi i) = k := by
        simp only [siteFamily, Fin.lt_def, Fin.ext_iff]
        rw [if_neg (by omega), if_neg (by omega)]
      have e3 : siteFamily l x k (TuraevBraid.hi i) (TuraevBraid.lo i) = l := by
        simp only [siteFamily, Fin.lt_def, Fin.ext_iff]
        rw [if_pos (by omega)]
      have e4 : siteFamily l x k (TuraevBraid.hi i) (TuraevBraid.hi i) = x := by
        simp [siteFamily]
      rw [e1, e2, e3, e4]
      exact hx
  · have hj1 : (j : ℕ) ≠ TuraevBraid.hi i := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
    have hj2 : (j : ℕ) ≠ TuraevBraid.lo i :=
      fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1 (Fin.ext h)
    refine commute_braidGeneratorAction_map c i _ ?_
    rcases Nat.lt_or_gt_of_ne hj2 with h | h
    · have e1 : siteFamily l x k j (TuraevBraid.lo i) = k := by
        simp only [siteFamily, Fin.lt_def, Fin.ext_iff]
        rw [if_neg (by omega), if_neg (by omega)]
      have e2 : siteFamily l x k j (TuraevBraid.hi i) = k := by
        simp only [siteFamily, Fin.lt_def, Fin.ext_iff]
        rw [if_neg (by omega), if_neg (by omega)]
      rw [e1, e2]
      exact hk
    · have e1 : siteFamily l x k j (TuraevBraid.lo i) = l := by
        simp only [siteFamily, Fin.lt_def, Fin.ext_iff]
        rw [if_pos (by omega)]
      have e2 : siteFamily l x k j (TuraevBraid.hi i) = l := by
        simp only [siteFamily, Fin.lt_def, Fin.ext_iff]
        rw [if_pos (by omega)]
      rw [e1, e2]
      exact hl

/-- Every braid word operator commutes with `∑_j l^{⊗j} ⊗ x ⊗ k^{⊗(m-1-j)}` as soon as `c`
commutes with `x ⊗ k + l ⊗ x`, with `k ⊗ k` and with `l ⊗ l`. -/
theorem commute_braidWordHom_siteSum (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (l x k : Module.End K V)
    (hx : Commute c.toLinearMap (TensorProduct.map x k + TensorProduct.map l x))
    (hk : Commute c.toLinearMap (TensorProduct.map k k))
    (hl : Commute c.toLinearMap (TensorProduct.map l l)) (m : ℕ)
    (g : FreeGroup (Fin (m - 1))) :
    Commute (QuantumGroup.braidWordHom c m g).toLinearMap (siteSum l x k m) := by
  refine TuraevBraid.commute_of_closure _ _ (FreeGroup.closure_range_of _) (fun y hy => ?_) g
  obtain ⟨i, rfl⟩ := hy
  rw [QuantumGroup.braidWordHom, FreeGroup.lift_apply_of]
  exact commute_braidGeneratorAction_siteSum c l x k hx hk hl m i

/-- On one tensor factor the operator `∑_j l^{⊗j} ⊗ x ⊗ k^{⊗(m-1-j)}` is `x`. -/
theorem siteSum_one (l x k : Module.End K V) :
    siteSum l x k 1 = PiTensorProduct.map fun _ : Fin 1 => x := by
  rw [siteSum, Fin.sum_univ_one]
  congr 1
  funext i
  simp [siteFamily, Subsingleton.elim i 0]

/-- The operator `∑_j l^{⊗j} ⊗ x ⊗ k^{⊗(m-1-j)}` on `n + 1` factors is
`(∑_j l^{⊗j} ⊗ x ⊗ k^{⊗(n-1-j)}) ⊗ k + l^{⊗n} ⊗ x`, read through `V^{⊗n} ⊗ V ≃ V^{⊗(n+1)}`. -/
theorem siteSum_succ (l x k : Module.End K V) (n : ℕ) :
    siteSum l x k (n + 1) = (TuraevBraid.lastSplit n).conj
      (TensorProduct.map (siteSum l x k n) k +
        TensorProduct.map (PiTensorProduct.map fun _ : Fin n => l) x) := by
  have hsum : ∀ s : Finset (Fin n),
      TensorProduct.map (∑ j ∈ s, PiTensorProduct.map (siteFamily l x k j)) k =
        ∑ j ∈ s, TensorProduct.map (PiTensorProduct.map (siteFamily l x k j)) k := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, TensorProduct.map_add_left, ih]
  rw [siteSum, Fin.sum_univ_castSucc, map_add, siteSum, hsum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [AkutsuDeguchiOhtsukiStrandMoves.map_eq_lastSplit_conj]
    congr 3
    · funext i
      simp [siteFamily]
    · simp [siteFamily, Fin.lt_def, Fin.ext_iff, j.isLt.le, j.isLt.ne']
  · rw [AkutsuDeguchiOhtsukiStrandMoves.map_eq_lastSplit_conj]
    congr 3
    · funext i
      simp [siteFamily, Fin.castSucc_lt_last]
    · simp [siteFamily]

end Site

/-! ### Partial traces -/

section PartialTrace

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Cyclicity in the traced factor: `Tr₂((id ⊗ y) X) = Tr₂(X (id ⊗ y))`. -/
theorem partialTrace_lTensor_mul (y : Module.End K V) (X : Module.End K (A ⊗[K] V)) :
    LinearMap.partialTrace K A V (y.lTensor A * X) =
      LinearMap.partialTrace K A V (X * y.lTensor A) := by
  induction X using TuraevBraid.end_tensor_induction with
  | h0 => simp
  | hadd X Y hX hY => simp only [mul_add, add_mul, map_add, hX, hY]
  | hmap f h =>
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.lTensor_comp_map,
      LinearMap.map_comp_lTensor, TuraevBraid.partialTrace_map, TuraevBraid.partialTrace_map,
      LinearMap.trace_comp_comm']

/-- `Tr₂((F ⊗ y) X (id ⊗ z)) = F ∘ Tr₂(X (id ⊗ z y))`. -/
theorem partialTrace_map_mul_mul_lTensor (F : Module.End K A) (y z : Module.End K V)
    (X : Module.End K (A ⊗[K] V)) :
    LinearMap.partialTrace K A V (TensorProduct.map F y * X * z.lTensor A) =
      F * LinearMap.partialTrace K A V (X * (z * y).lTensor A) := by
  have hmap : TensorProduct.map F y = F.rTensor V * y.lTensor A := by
    rw [Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor]
  have hzy : (z * y).lTensor A = z.lTensor A * y.lTensor A := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.lTensor_comp]
  rw [hmap, mul_assoc, mul_assoc, TuraevBraid.partialTrace_rTensor_mul, partialTrace_lTensor_mul,
    hzy, mul_assoc]

/-- The partial trace of an operator with a twisted-primitive symmetry: if `X` on `A ⊗ V`
commutes with `F ⊗ κ + L ⊗ x` and with `L ⊗ λ`, where `λ` is invertible, `μ = κ ν = ν κ` and
`λ ν x = x ν λ`, then `Tr₂(X (id ⊗ μ))` commutes with `F`. -/
theorem commute_partialTrace_twisted (F L : Module.End K A) (x kap nu mu : Module.End K V)
    (lam : V ≃ₗ[K] V) (X : Module.End K (A ⊗[K] V))
    (hX : Commute X (TensorProduct.map F kap + TensorProduct.map L x))
    (hL : Commute X (TensorProduct.map L lam.toLinearMap))
    (h1 : kap * nu = mu) (h2 : nu * kap = mu)
    (h3 : lam.toLinearMap * nu * x = x * nu * lam.toLinearMap) :
    Commute (LinearMap.partialTrace K A V (X * mu.lTensor A)) F := by
  have e1 : mu.lTensor A * F.rTensor V = TensorProduct.map F kap * nu.lTensor A := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor,
      LinearMap.map_comp_lTensor, ← Module.End.mul_eq_comp, h1]
  have e2 : TensorProduct.map L x * nu.lTensor A =
      TensorProduct.map L lam.toLinearMap * (lam.symm.toLinearMap * x * nu).lTensor A := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.map_comp_lTensor,
      LinearMap.map_comp_lTensor, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
      ← mul_assoc, ← mul_assoc]
    congr 2
    refine LinearMap.ext fun v => ?_
    simp
  have e3 : lam.symm.toLinearMap * x * nu * lam.toLinearMap = nu * x := by
    rw [mul_assoc, mul_assoc, ← mul_assoc x, ← h3]
    refine LinearMap.ext fun v => ?_
    simp
  show _ * _ = _ * _
  have key : X * TensorProduct.map F kap =
      TensorProduct.map F kap * X + TensorProduct.map L x * X - X * TensorProduct.map L x := by
    rw [← add_mul, ← hX.eq, mul_add, add_sub_cancel_right]
  rw [← TuraevBraid.partialTrace_mul_rTensor, mul_assoc, e1, ← mul_assoc, key, sub_mul, add_mul,
    map_sub, map_add, partialTrace_map_mul_mul_lTensor, partialTrace_map_mul_mul_lTensor, h2,
    mul_assoc X, e2, ← mul_assoc X, hL.eq, partialTrace_map_mul_mul_lTensor, e3,
    add_sub_cancel_right]

end PartialTrace

/-! ### Tensor powers -/

section TensorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- Conjugation by a linear equivalence preserves commutation. -/
theorem commute_conj {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (e : M ≃ₗ[K] N) {f g : Module.End K M} (h : Commute f g) : Commute (e.conj f) (e.conj g) := by
  show _ * _ = _ * _
  rw [← TuraevBraid.conj_mul, ← TuraevBraid.conj_mul, h.eq]

/-- One partial trace: if `X` on `V^{⊗(n+1)}` commutes with the operator
`∑_j λ^{⊗j} ⊗ x ⊗ κ^{⊗(n-j)}` and with `λ^{⊗(n+1)}`, where `μ = κ ν = ν κ` and `λ ν x = x ν λ`,
then `Tr_{n+1}(X (id ⊗ μ))` commutes with `∑_j λ^{⊗j} ⊗ x ⊗ κ^{⊗(n-1-j)}`. -/
theorem commute_tensorPowerPartialTrace_siteSum (x kap nu mu : Module.End K V) (lam : V ≃ₗ[K] V)
    (h1 : kap * nu = mu) (h2 : nu * kap = mu)
    (h3 : lam.toLinearMap * nu * x = x * nu * lam.toLinearMap) (n : ℕ)
    (X : Module.End K (⨂[K]^(n + 1) V))
    (hX : Commute X (siteSum lam.toLinearMap x kap (n + 1)))
    (hL : Commute X (PiTensorProduct.map fun _ : Fin (n + 1) => lam.toLinearMap)) :
    Commute (TensorPower.partialTrace n
        (X * (TuraevBraid.lastSplit n).conj (mu.lTensor (⨂[K]^n V))))
      (siteSum lam.toLinearMap x kap n) := by
  rw [TuraevBraid.tensorPower_partialTrace_eq, TuraevBraid.conj_mul, LinearEquiv.conj_symm_conj]
  refine commute_partialTrace_twisted _ (PiTensorProduct.map fun _ : Fin n => lam.toLinearMap)
    x kap nu mu lam _ ?_ ?_ h1 h2 h3
  · have h := commute_conj (TuraevBraid.lastSplit n).symm hX
    rwa [siteSum_succ, LinearEquiv.conj_symm_conj] at h
  · have h := commute_conj (TuraevBraid.lastSplit n).symm hL
    rwa [TuraevBraid.map_succ_eq_conj, LinearEquiv.conj_symm_conj] at h

/-- One partial trace: if `X` on `V^{⊗(n+1)}` commutes with `λ^{⊗(n+1)}` and `μ` with `λ`, then
`Tr_{n+1}(X (id ⊗ μ))` commutes with `λ^{⊗n}`. -/
theorem commute_tensorPowerPartialTrace_map (mu : Module.End K V) (lam : V ≃ₗ[K] V)
    (hmu : Commute mu lam.toLinearMap) (n : ℕ) (X : Module.End K (⨂[K]^(n + 1) V))
    (hL : Commute X (PiTensorProduct.map fun _ : Fin (n + 1) => lam.toLinearMap)) :
    Commute (TensorPower.partialTrace n
        (X * (TuraevBraid.lastSplit n).conj (mu.lTensor (⨂[K]^n V))))
      (PiTensorProduct.map fun _ : Fin n => lam.toLinearMap) := by
  refine AkutsuDeguchiOhtsukiFlipExample.commute_tensorPowerPartialTrace lam n _
    (hL.mul_left ?_)
  rw [TuraevBraid.map_succ_eq_conj]
  refine commute_conj _ ?_
  show _ * _ = _ * _
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.lTensor_comp_map,
    LinearMap.map_comp_lTensor, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hmu.eq]

/-- All partial traces: if `X` on `V^{⊗(n+1)}` commutes with `∑_j λ^{⊗j} ⊗ x ⊗ κ^{⊗(n-j)}` and
with `λ^{⊗(n+1)}`, where `μ = κ ν = ν κ`, `λ ν x = x ν λ` and `μ` commutes with `λ`, then
`Sp_2 ⋯ Sp_{n+1}(X (id ⊗ μ^{⊗n}))` commutes with `x`. -/
theorem commute_partialTraceToOne_siteSum (x kap nu mu : Module.End K V) (lam : V ≃ₗ[K] V)
    (h1 : kap * nu = mu) (h2 : nu * kap = mu)
    (h3 : lam.toLinearMap * nu * x = x * nu * lam.toLinearMap)
    (hmu : Commute mu lam.toLinearMap) :
    ∀ (n : ℕ) (X : Module.End K (⨂[K]^(n + 1) V)),
      Commute X (siteSum lam.toLinearMap x kap (n + 1)) →
      Commute X (PiTensorProduct.map fun _ : Fin (n + 1) => lam.toLinearMap) →
      Commute (TensorPower.partialTraceToOne n
          (X * PiTensorProduct.map fun j : Fin (n + 1) => if j = 0 then LinearMap.id else mu))
        (siteSum lam.toLinearMap x kap 1)
  | 0, X, hX, _ => by
    have hfam : (fun j : Fin 1 => if j = 0 then (LinearMap.id : Module.End K V) else mu) =
        fun _ => LinearMap.id := funext fun j => by simp [Subsingleton.elim j 0]
    have hone : (PiTensorProduct.map fun j : Fin 1 =>
        if j = 0 then (LinearMap.id : Module.End K V) else mu) = 1 := by
      rw [hfam, PiTensorProduct.map_id]
      rfl
    rw [hone, mul_one]
    exact hX
  | n + 1, X, hX, hL => by
    have hsplit : (PiTensorProduct.map fun j : Fin (n + 2) =>
          if j = 0 then (LinearMap.id : Module.End K V) else mu) =
        (TuraevBraid.lastSplit (n + 1)).conj (mu.lTensor (⨂[K]^(n + 1) V)) *
          (TuraevBraid.lastSplit (n + 1)).conj ((PiTensorProduct.map fun j : Fin (n + 1) =>
            if j = 0 then (LinearMap.id : Module.End K V) else mu).rTensor V) := by
      rw [AkutsuDeguchiOhtsukiStrandMoves.map_ite_succ, ← TuraevBraid.conj_mul]
      congr 1
      rw [Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor]
    show Commute (TensorPower.partialTraceToOne n (TensorPower.partialTrace (n + 1) _)) _
    rw [hsplit, ← mul_assoc, TuraevBraid.tensorPower_partialTrace_mul_rTensor]
    exact commute_partialTraceToOne_siteSum x kap nu mu lam h1 h2 h3 hmu n _
      (commute_tensorPowerPartialTrace_siteSum x kap nu mu lam h1 h2 h3 (n + 1) X hX hL)
      (commute_tensorPowerPartialTrace_map mu lam hmu (n + 1) X hL)

/-- A twisted-primitive symmetry of an enhanced Yang–Baxter operator `S = (R, μ, a, b)` passes to
the operators `T_{S,1}(ξ)` of all braids: if `R` commutes with `x ⊗ κ + λ ⊗ x`, with `κ ⊗ κ` and
with `λ ⊗ λ`, where `λ` is invertible and commutes with `μ`, `μ = κ ν = ν κ` and
`λ ν x = x ν λ`, then `T_{S,1}(ξ)` commutes with `x`, for every braid word `ξ`. -/
theorem commute_alexanderTypeOperator_of_twistedPrimitive (S : EnhancedYangBaxterOperator K V)
    (x kap nu : Module.End K V) (lam : V ≃ₗ[K] V)
    (hx : Commute S.R.toLinearMap
      (TensorProduct.map x kap + TensorProduct.map lam.toLinearMap x))
    (hk : Commute S.R.toLinearMap (TensorProduct.map kap kap))
    (hl : Commute S.R.toLinearMap (TensorProduct.map lam.toLinearMap lam.toLinearMap))
    (h1 : kap * nu = S.μ.toLinearMap) (h2 : nu * kap = S.μ.toLinearMap)
    (h3 : lam.toLinearMap * nu * x = x * nu * lam.toLinearMap)
    (hmu : Commute S.μ.toLinearMap lam.toLinearMap) (n : ℕ) (w : List (Fin n × Bool)) :
    Commute (S.alexanderTypeOperator n w) x := by
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator]
  refine Commute.smul_left ?_ _
  have h := commute_partialTraceToOne_siteSum x kap nu S.μ.toLinearMap lam h1 h2 h3 hmu n _
    (commute_braidWordHom_siteSum S.R lam.toLinearMap x kap hx hk hl (n + 1) (FreeGroup.mk w))
    (AkutsuDeguchiOhtsukiFlipExample.commute_braidWordHom S.R lam hl (n + 1) (FreeGroup.mk w))
  have h' := commute_conj (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0) h
  rwa [siteSum_one, AkutsuDeguchiOhtsukiFlipExample.subsingletonEquiv_conj_map] at h'

end TensorPower

end AkutsuDeguchiOhtsukiTwistedPrimitive
