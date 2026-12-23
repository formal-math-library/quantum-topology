import Canon.Other.Proofs.QuantumInvariant.StateSum.Contraction

/-!
# Dual bases under a pairing and independence of the contraction from the bases
-/

namespace Canon

universe v w

variable {k : Type*} [Field k]

section Single

variable {H H' : Type v} [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H']
  {κ : Type*} [Fintype κ] [DecidableEq κ] (B : H →ₗ[k] H' →ₗ[k] k)
  (hB : Function.Bijective B.flip)

/-- Pairing with a dual vector gives the coordinate. -/
theorem pairing_apply_pairingDualBasis (b : Module.Basis κ k H) (x : H) (j : κ) :
    B x (pairingDualBasis B hB b j) = b.repr x j := by
  rw [← LinearMap.flip_apply]
  simp only [pairingDualBasis, Module.Basis.map_apply, Module.Basis.coe_dualBasis]
  rw [show B.flip ((LinearEquiv.ofBijective B.flip hB).symm (b.coord j)) = b.coord j from
    (LinearEquiv.ofBijective B.flip hB).apply_symm_apply _]
  rfl

/-- The pairing of a basis with its dual family is the identity matrix. -/
theorem pairing_pairingDualBasis (b : Module.Basis κ k H) (i j : κ) :
    B (b i) (pairingDualBasis B hB b j) = if i = j then 1 else 0 := by
  rw [pairing_apply_pairingDualBasis, Module.Basis.repr_self, Finsupp.single_apply]

/-- A dual vector of one basis in terms of the dual vectors of another. -/
theorem pairingDualBasis_eq_sum {μ : Type*} [Fintype μ] [DecidableEq μ] (e : Module.Basis μ k H)
    (b : Module.Basis κ k H) (a : μ) :
    pairingDualBasis B hB e a = ∑ l, e.repr (b l) a • pairingDualBasis B hB b l := by
  refine hB.1 (b.ext fun i => ?_)
  rw [map_sum, LinearMap.sum_apply, LinearMap.flip_apply, pairing_apply_pairingDualBasis]
  simp only [map_smul, LinearMap.smul_apply, LinearMap.flip_apply, pairing_pairingDualBasis]
  simp

/-- The dual basis is determined by its pairing with the basis. -/
theorem eq_pairingDualBasis (b : Module.Basis κ k H) (j : κ) (y : H')
    (h : ∀ i, B (b i) y = if i = j then 1 else 0) : y = pairingDualBasis B hB b j :=
  hB.1 (b.ext fun i => by
    rw [LinearMap.flip_apply, LinearMap.flip_apply, h, pairing_pairingDualBasis])

end Single

section Family

variable {σ : Type*} [Fintype σ] {H H' : σ → Type v}
  [∀ s, AddCommGroup (H s)] [∀ s, Module k (H s)] [∀ s, Module.Finite k (H s)]
  [∀ s, AddCommGroup (H' s)] [∀ s, Module k (H' s)]

open Classical in
/-- For a multilinear function the contraction may be computed in any bases. -/
theorem pairingContraction_eq_sum {κ : σ → Type w} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
    (B : ∀ s, H s →ₗ[k] H' s →ₗ[k] k) (hB : ∀ s, Function.Bijective (B s).flip)
    (F : MultilinearMap k H (MultilinearMap k H' k)) (b : ∀ s, Module.Basis (κ s) k (H s)) :
    pairingContraction B hB (fun x y => F x y) =
      ∑ j : ∀ s, κ s, F (fun s => b s (j s))
        (fun s => pairingDualBasis (B s) (hB s) (b s) (j s)) := by
  classical
  unfold pairingContraction
  set e := fun s => Module.finBasis k (H s)
  have hx : ∀ i : ∀ s, Fin (Module.finrank k (H s)), (fun s => e s (i s)) =
      fun s => ∑ j, (b s).repr (e s (i s)) j • b s j := fun i =>
    funext fun s => ((b s).sum_repr _).symm
  have hy : ∀ i : ∀ s, Fin (Module.finrank k (H s)),
      (fun s => pairingDualBasis (B s) (hB s) (e s) (i s)) =
      fun s => ∑ l, (e s).repr (b s l) (i s) • pairingDualBasis (B s) (hB s) (b s) l := fun i =>
    funext fun s => pairingDualBasis_eq_sum _ _ _ _ _
  have hexp : ∀ i : ∀ s, Fin (Module.finrank k (H s)),
      F (fun s => e s (i s)) (fun s => pairingDualBasis (B s) (hB s) (e s) (i s)) =
        ∑ j : ∀ s, κ s, ∑ l : ∀ s, κ s,
          (∏ s, (b s).repr (e s (i s)) (j s) * (e s).repr (b s (l s)) (i s)) *
            F (fun s => b s (j s)) (fun s => pairingDualBasis (B s) (hB s) (b s) (l s)) := by
    intro i
    rw [hx i, hy i, MultilinearMap.map_sum F, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MultilinearMap.map_smul_univ F, smul_apply, MultilinearMap.map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_smul, smul_eq_mul, Finset.prod_mul_distrib]
  refine (Finset.sum_congr rfl fun i _ => hexp i).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · rw [← Finset.sum_mul, ← Fintype.prod_sum fun s a =>
      (b s).repr (e s a) (j s) * (e s).repr (b s (j s)) a]
    rw [Finset.prod_eq_one fun s _ => ?_, one_mul]
    have h := congrArg (fun v => (b s).repr v (j s)) ((e s).sum_repr (b s (j s)))
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same] at h
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · intro l _ hl
    rw [← Finset.sum_mul, ← Fintype.prod_sum fun s a =>
      (b s).repr (e s a) (j s) * (e s).repr (b s (l s)) a]
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hl
    rw [Finset.prod_eq_zero (Finset.mem_univ s), zero_mul]
    have h := congrArg (fun v => (b s).repr v (j s)) ((e s).sum_repr (b s (l s)))
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_of_ne hs.symm] at h
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · simp

/-- For a multilinear function the two sides of the pairings may be exchanged: the dual of a dual
basis is the basis. -/
theorem pairingContraction_comm [∀ s, Module.Finite k (H' s)]
    (B : ∀ s, H s →ₗ[k] H' s →ₗ[k] k) (hB : ∀ s, Function.Bijective (B s).flip)
    (B' : ∀ s, H' s →ₗ[k] H s →ₗ[k] k) (hB' : ∀ s, Function.Bijective (B' s).flip)
    (hBB' : ∀ s x y, B' s y x = B s x y) (F : MultilinearMap k H (MultilinearMap k H' k)) :
    pairingContraction B' hB' (fun y x => F x y) = pairingContraction B hB (fun x y => F x y) := by
  classical
  let F' : MultilinearMap k H' (MultilinearMap k H k) :=
    { toFun := fun y =>
        { toFun := fun x => F x y
          map_update_add' := fun x s a b => by
            rw [F.map_update_add, add_apply]
          map_update_smul' := fun x s c a => by
            rw [F.map_update_smul, smul_apply] }
      map_update_add' := fun y s a b => MultilinearMap.ext fun x => (F x).map_update_add y s a b
      map_update_smul' := fun y s c a => MultilinearMap.ext fun x => (F x).map_update_smul y s c a }
  set e := fun s => Module.finBasis k (H s)
  refine (pairingContraction_eq_sum B' hB' F' fun s => pairingDualBasis (B s) (hB s) (e s)).trans
    ((Finset.sum_congr rfl fun j _ => ?_).trans (pairingContraction_eq_sum B hB F e).symm)
  refine congrArg (fun x => F x fun s => pairingDualBasis (B s) (hB s) (e s) (j s))
    (funext fun s => ?_)
  refine (eq_pairingDualBasis (B' s) (hB' s) _ (j s) (e s (j s)) fun i => ?_).symm
  rw [hBB', pairing_pairingDualBasis]
  simp [eq_comm]

end Family

end Canon
