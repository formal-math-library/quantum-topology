import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super
import Canon.RingTheory.Frobenius.Basic

noncomputable section

open scoped TensorProduct DirectSum

namespace LieSuperWeightSanity

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
  (𝓛 : ZMod 2 → Submodule k L) [DirectSum.Decomposition 𝓛]

/-- If every graded piece other than `𝓛 q` vanishes, every vector lies in `𝓛 q`. -/
theorem mem_of_forall_ne_eq_bot {q : ZMod 2} (h : ∀ i, i ≠ q → 𝓛 i = ⊥) (x : L) : x ∈ 𝓛 q := by
  induction x using DirectSum.Decomposition.inductionOn 𝓛 with
  | zero => exact zero_mem _
  | @homogeneous i m =>
    obtain ⟨y, hy⟩ := m
    change y ∈ 𝓛 q
    by_cases hi : i = q
    · subst hi; exact hy
    · have hy0 : y ∈ (⊥ : Submodule k L) := h i hi ▸ hy
      rw [Submodule.mem_bot] at hy0
      rw [hy0]; exact zero_mem _
  | add x y hx hy => exact add_mem hx hy

/-- The supercommutator on homogeneous elements: `[x, y] = xy - (-1)^{|x||y|} yx`. -/
theorem supercommutator_of_mem {A : Type*} [Ring A] [Algebra k A] (𝒜 : ZMod 2 → Submodule k A)
    [Superalgebra 𝒜] {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    Superalgebra.supercommutator 𝒜 x y = x * y - (-1 : k) ^ (i.val * j.val) • (y * x) := by
  have two : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
  have odd : ∀ (l : ZMod 2) (z : A), z ∈ 𝒜 l →
      ((DirectSum.decompose 𝒜 z 1 : 𝒜 1) : A) = if l = 1 then z else 0 := fun l z hz => by
    split_ifs with hl
    · exact DirectSum.decompose_of_mem_same 𝒜 (hl ▸ hz)
    · exact DirectSum.decompose_of_mem_ne 𝒜 hz hl
  simp only [Superalgebra.supercommutator, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, Submodule.coe_subtype]
  erw [odd i x hx, odd j y hy]
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;>
    simp [two_smul, ZMod.val_one]

/-- `S(u ⊗ v) = (-1)^{|u||v|} v ⊗ u` for homogeneous `u ∈ 𝓛ᵢ`, `v ∈ 𝓛ⱼ`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_tmul {i j : ZMod 2} {u v : L} (hu : u ∈ 𝓛 i) (hv : v ∈ 𝓛 j) :
    TensorProduct.superSwap 𝓛 (u ⊗ₜ v) = (((-1 : ℤˣ) ^ (j * i) : ℤˣ) : ℤ) • (v ⊗ₜ[k] u) := by
  simp only [TensorProduct.superSwap, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝓛 hu,
    DirectSum.decompose_of_mem 𝓛 hv]
  have hs : ∀ {l : ZMod 2} {w : L} (hw : w ∈ 𝓛 l), (DirectSum.decomposeLinearEquiv 𝓛).symm
      (DirectSum.lof k (ZMod 2) (fun i => 𝓛 i) l ⟨w, hw⟩) = w := fun hw => by
    rw [LinearEquiv.symm_apply_eq, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_of_mem 𝓛 hw, DirectSum.lof_eq_of]
  rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k, TensorProduct.gradedComm_of_tmul_of,
    Units.smul_def, map_zsmul, TensorProduct.congr_symm_tmul, hs hu, hs hv]

/-- Two odd vectors anticommute under `S`: `S(u ⊗ v) = -(v ⊗ u)`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_tmul_of_odd {u v : L} (hu : u ∈ 𝓛 1) (hv : v ∈ 𝓛 1) :
    TensorProduct.superSwap 𝓛 (u ⊗ₜ v) = -(v ⊗ₜ[k] u) := by
  rw [superSwap_tmul 𝓛 hu hv]; simp

/-- An even vector passes any homogeneous vector without sign: `S(u ⊗ v) = v ⊗ u`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_tmul_of_even_left {j : ZMod 2} {u v : L} (hu : u ∈ 𝓛 0) (hv : v ∈ 𝓛 j) :
    TensorProduct.superSwap 𝓛 (u ⊗ₜ v) = v ⊗ₜ[k] u := by
  rw [superSwap_tmul 𝓛 hu hv]; simp

/-- If the odd part is zero, `S` is the ordinary swap of tensor factors.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_eq_comm_of_odd_eq_bot (h : 𝓛 1 = ⊥) :
    TensorProduct.superSwap 𝓛 = TensorProduct.comm k L L := by
  have hev := mem_of_forall_ne_eq_bot 𝓛 (q := 0) fun i hi =>
    (show i = 1 by revert i; decide) ▸ h
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun u v => ?_)
  simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  exact superSwap_tmul_of_even_left 𝓛 (hev u) (hev v)

/-- `S` is an involution: `S (S x) = x` for every `x` of `L ⊗ L`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_superSwap (x : L ⊗[k] L) :
    TensorProduct.superSwap 𝓛 (TensorProduct.superSwap 𝓛 x) = x :=
  (TensorProduct.superSwap 𝓛).symm_apply_apply x

/-- On homogeneous factors `vₐ ∈ 𝓛_{q a}`, `σ` moves `vₐ` to slot `σ a` with the Koszul sign.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superPermAction_tprod {m : ℕ} (σ : Equiv.Perm (Fin m)) (q : Fin m → ZMod 2)
    (v : Fin m → L) (hv : ∀ a, v a ∈ 𝓛 (q a)) :
    TensorPower.superPermAction 𝓛 σ (PiTensorProduct.tprod k v) =
      (((σ.superKoszulSign q : ℤˣ) : ℤ) : k) • PiTensorProduct.tprod k (fun b => v (σ.symm b)) := by
  rw [TensorPower.superPermAction, LinearMap.sum_apply, Finset.sum_eq_single q]
  · have hM : PiTensorProduct.map (fun a => (𝓛 (q a)).subtype ∘ₗ
        DirectSum.component k (ZMod 2) (fun i => 𝓛 i) (q a) ∘ₗ
          (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap) (PiTensorProduct.tprod k v) =
        PiTensorProduct.tprod k v := by
      rw [PiTensorProduct.map_tprod]
      exact congrArg (PiTensorProduct.tprod k)
        (funext fun a => DirectSum.decompose_of_mem_same 𝓛 (hv a))
    erw [LinearMap.smul_apply]
    refine congrArg (fun x : ⨂[k]^m L => (((σ.superKoszulSign q : ℤˣ) : ℤ) : k) • x) ?_
    rw [LinearMap.comp_apply]
    erw [hM]
    rw [LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  · intro p _ hp
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hp
    have hz : ((𝓛 (p a)).subtype ∘ₗ DirectSum.component k (ZMod 2) (fun i => 𝓛 i) (p a) ∘ₗ
        (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap) (v a) = 0 :=
      DirectSum.decompose_of_mem_ne 𝓛 (hv a) (Ne.symm ha)
    erw [LinearMap.smul_apply]
    rw [LinearMap.comp_apply, PiTensorProduct.map_tprod,
      (PiTensorProduct.tprod k).map_coord_zero a hz]
    simp
  · intro h; exact absurd (Finset.mem_univ q) h

/-- If all of `𝔤` has parity `q`, `σ` acts as the plain permutation times one Koszul sign. -/
theorem superPermAction_of_forall_mem {m : ℕ} (σ : Equiv.Perm (Fin m)) (q : ZMod 2)
    (h : ∀ x : L, x ∈ 𝓛 q) :
    TensorPower.superPermAction 𝓛 σ = (((σ.superKoszulSign fun _ => q : ℤˣ) : ℤ) : k) •
      ((PiTensorProduct.reindex k (fun _ => L) σ).toLinearMap : Module.End k (⨂[k]^m L)) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    superPermAction_tprod 𝓛 σ (fun _ => q) v (fun a => h (v a))]
  erw [LinearMap.smul_apply]
  refine congrArg (fun x : ⨂[k]^m L => (((σ.superKoszulSign fun _ => q : ℤˣ) : ℤ) : k) • x) ?_
  rw [LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]

/-- The Koszul sign ignores even factors: the transposition of an even and an odd factor has sign
`+1` (the ordinary sign of the permutation would be `-1`).
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superKoszulSign_swap_even_odd : (Equiv.swap (0 : Fin 2) 1).superKoszulSign ![0, 1] = 1 := by
  decide

/-- If the odd part of `𝔤` is zero, `S_m` simply permutes the tensor factors.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superPermAction_eq_reindex_of_odd_eq_bot (h : 𝓛 1 = ⊥) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    TensorPower.superPermAction 𝓛 σ =
      ((PiTensorProduct.reindex k (fun _ => L) σ).toLinearMap : Module.End k (⨂[k]^m L)) := by
  rw [superPermAction_of_forall_mem 𝓛 σ 0 (mem_of_forall_ne_eq_bot 𝓛 fun i hi =>
    (show i = 1 by revert i; decide) ▸ h)]
  simp [Equiv.Perm.superKoszulSign]

/-- For a purely odd `𝔤`, the transposition of two factors of `𝔤 ⊗ 𝔤` acts as `-1` times the swap.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superPermAction_swap_of_even_eq_bot (h : 𝓛 0 = ⊥) :
    TensorPower.superPermAction 𝓛 (Equiv.swap (0 : Fin 2) 1) =
      -((PiTensorProduct.reindex k (fun _ => L) (Equiv.swap (0 : Fin 2) 1)).toLinearMap :
        Module.End k (⨂[k]^2 L)) := by
  rw [superPermAction_of_forall_mem 𝓛 _ 1 (mem_of_forall_ne_eq_bot 𝓛 fun i hi =>
    (show i = 0 by revert i; decide) ▸ h)]
  have hs : (Equiv.swap (0 : Fin 2) 1).superKoszulSign (fun _ => 1) = -1 := by decide
  rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  exact neg_one_smul k ((PiTensorProduct.reindex k (fun _ => L)
    (Equiv.swap (0 : Fin 2) 1)).toLinearMap :
    Module.End k (⨂[k]^2 L))

/-- The degenerate case: `S_0` acts trivially on `𝔤^{⊗0}`.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superPermAction_fin_zero (σ : Equiv.Perm (Fin 0)) (x : ⨂[k]^0 L) :
    TensorPower.superPermAction 𝓛 σ x = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    have hf : (fun b => f (σ.symm b)) = f := funext fun b => b.elim0
    rw [map_smul, superPermAction_tprod 𝓛 σ (fun _ => 0) f (fun a => a.elim0), hf]
    simp [Equiv.Perm.superKoszulSign]
  | add x y hx hy => rw [map_add, hx, hy]

/-- The Koszul sign of the transposition of two factors of parities `i, j` is `(-1)^{ij}`, the sign
of the super swap. -/
theorem superKoszulSign_swap (i j : ZMod 2) :
    (Equiv.swap (0 : Fin 2) 1).superKoszulSign ![i, j] = (-1 : ℤˣ) ^ (j * i) := by
  revert i j; decide

/-- The transposition of two odd factors has Koszul sign `-1`.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superKoszulSign_swap_odd_odd :
    (Equiv.swap (0 : Fin 2) 1).superKoszulSign ![1, 1] = -1 := by
  decide

/-- The Koszul sign is a cocycle on `S_3`, `ε(στ, p) = ε(σ, p ∘ τ⁻¹) ε(τ, p)`: the identity
behind the homomorphism property of the action.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superKoszulSign_mul_fin_three : ∀ (σ τ : Equiv.Perm (Fin 3)) (p : Fin 3 → ZMod 2),
    (σ * τ).superKoszulSign p = σ.superKoszulSign (p ∘ τ.symm) * τ.superKoszulSign p := by
  decide

/-- The identification `𝔤 ⊗ 𝔤 ≃ 𝔤^{⊗2}` sends `u ⊗ v` to `tprod ![u, v]`. -/
theorem mulEquiv_map_subsingletonEquiv_tmul (u v : L) :
    TensorPower.mulEquiv (R := k) (M := L) (n := 1) (m := 1)
      (TensorProduct.map (PiTensorProduct.subsingletonEquiv 0).symm.toLinearMap
        (PiTensorProduct.subsingletonEquiv 0).symm.toLinearMap (u ⊗ₜ v)) =
      PiTensorProduct.tprod k ![u, v] := by
  rw [TensorProduct.map_tmul]
  erw [PiTensorProduct.subsingletonEquiv_symm_apply',
    PiTensorProduct.subsingletonEquiv_symm_apply']
  refine (TensorPower.tprod_mul_tprod k _ _).trans (congrArg _ (funext fun a => ?_))
  fin_cases a <;> rfl

/-- The source's defining clause for `m = 2`: under `𝔤 ⊗ 𝔤 ≃ 𝔤^{⊗2}`, the transposition acts as
the super swap `S`.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superPermAction_swap_comp_eq_comp_superSwap :
    TensorPower.superPermAction 𝓛 (Equiv.swap (0 : Fin 2) 1) ∘ₗ
      ((TensorPower.mulEquiv (R := k) (M := L) (n := 1) (m := 1)).toLinearMap ∘ₗ
        TensorProduct.map (PiTensorProduct.subsingletonEquiv 0).symm.toLinearMap
          (PiTensorProduct.subsingletonEquiv 0).symm.toLinearMap) =
    ((TensorPower.mulEquiv (R := k) (M := L) (n := 1) (m := 1)).toLinearMap ∘ₗ
        TensorProduct.map (PiTensorProduct.subsingletonEquiv 0).symm.toLinearMap
          (PiTensorProduct.subsingletonEquiv 0).symm.toLinearMap) ∘ₗ
      (TensorProduct.superSwap 𝓛).toLinearMap := by
  refine TensorProduct.ext' fun u v => ?_
  induction u using DirectSum.Decomposition.inductionOn 𝓛 with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu']
  | @homogeneous i a =>
    induction v using DirectSum.Decomposition.inductionOn 𝓛 with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add v v' hv hv' => simp only [TensorProduct.tmul_add, map_add, hv, hv']
    | @homogeneous j b =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [mulEquiv_map_subsingletonEquiv_tmul, superSwap_tmul 𝓛 a.2 b.2, map_zsmul, map_zsmul,
        mulEquiv_map_subsingletonEquiv_tmul,
        superPermAction_tprod 𝓛 _ ![i, j] ![a, b] (fun x => by fin_cases x; exacts [a.2, b.2]),
        superKoszulSign_swap, ← Int.cast_smul_eq_zsmul k]
      congr 2
      funext x; fin_cases x <;> rfl

/-- The Koszul sign as a product of signs over pairs `a < b` of odd input positions: `-1` for
each pair that `σ` crosses, `1` for the others.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superKoszulSign_eq_prod {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : Fin m → ZMod 2) :
    σ.superKoszulSign p = ∏ ab ∈ Finset.univ.filter (fun ab : Fin m × Fin m =>
      ab.1 < ab.2 ∧ p ab.1 = 1 ∧ p ab.2 = 1), (if σ ab.2 < σ ab.1 then -1 else 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_filter,
    Equiv.Perm.superKoszulSign]
  congr 2
  ext ab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- The Koszul cocycle for every `m`: `ε(στ, p) = ε(σ, p ∘ τ⁻¹) ε(τ, p)`, where `p` holds the
parities of the input positions and a permutation sends position `a` to position `σ a`.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superKoszulSign_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (p : Fin m → ZMod 2) :
    (σ * τ).superKoszulSign p = σ.superKoszulSign (p ∘ τ.symm) * τ.superKoszulSign p := by
  rw [superKoszulSign_eq_prod, superKoszulSign_eq_prod, superKoszulSign_eq_prod]
  have e : ∏ ab ∈ Finset.univ.filter (fun ab : Fin m × Fin m =>
        ab.1 < ab.2 ∧ p ab.1 = 1 ∧ p ab.2 = 1),
        (fun cd : Fin m × Fin m => if σ cd.2 < σ cd.1 then (-1 : ℤˣ) else 1)
          (if τ ab.1 < τ ab.2 then (τ ab.1, τ ab.2) else (τ ab.2, τ ab.1)) =
      ∏ cd ∈ Finset.univ.filter (fun cd : Fin m × Fin m =>
        cd.1 < cd.2 ∧ (p ∘ τ.symm) cd.1 = 1 ∧ (p ∘ τ.symm) cd.2 = 1),
        (if σ cd.2 < σ cd.1 then (-1 : ℤˣ) else 1) := by
    refine Finset.prod_nbij' (fun ab => if τ ab.1 < τ ab.2 then (τ ab.1, τ ab.2)
        else (τ ab.2, τ ab.1))
      (fun cd => if τ.symm cd.1 < τ.symm cd.2 then (τ.symm cd.1, τ.symm cd.2)
        else (τ.symm cd.2, τ.symm cd.1)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      have hne : τ a ≠ τ b := τ.injective.ne h.1.ne
      split_ifs with h'
      · simp [h', h.2.1, h.2.2]
      · simp [lt_of_le_of_ne (not_lt.mp h') hne.symm, h.2.1, h.2.2]
    · rintro ⟨c, d⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at h
      have hne : τ.symm c ≠ τ.symm d := τ.symm.injective.ne h.1.ne
      split_ifs with h'
      · simp [h', h.2.1, h.2.2]
      · simp [lt_of_le_of_ne (not_lt.mp h') hne.symm, h.2.1, h.2.2]
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      by_cases h' : τ a < τ b
      · simp [h', h.1]
      · simp [h', not_lt.mpr h.1.le]
    · rintro ⟨c, d⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      by_cases h' : τ.symm c < τ.symm d
      · simp [h', h.1]
      · simp [h', not_lt.mpr h.1.le]
  rw [← e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ab hab => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
  have hne : σ (τ ab.1) ≠ σ (τ ab.2) := (σ * τ).injective.ne hab.1.ne
  simp only [Equiv.Perm.mul_apply]
  rcases lt_trichotomy (τ ab.1) (τ ab.2) with h | h | h
  · simp [h, lt_asymm h]
    exact if_congr Iff.rfl rfl rfl
  · exact absurd (τ.injective h) hab.1.ne
  · rcases lt_or_gt_of_ne hne with h' | h'
    · simp [h, lt_asymm h, h', lt_asymm h']
    · simp [h, lt_asymm h, h', lt_asymm h']

/-- An adjacent transposition of positions `i, i + 1` has Koszul sign `-1` exactly when the
factors in both positions are odd.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superKoszulSign_swap_castSucc_succ {n : ℕ} (i : Fin n) (p : Fin (n + 1) → ZMod 2) :
    (Equiv.swap i.castSucc i.succ).superKoszulSign p = -1 ↔
      p i.castSucc = 1 ∧ p i.succ = 1 := by
  have key : ∀ a b : Fin (n + 1), a < b →
      Equiv.swap i.castSucc i.succ b < Equiv.swap i.castSucc i.succ a →
        a = i.castSucc ∧ b = i.succ := by
    intro a b hab h
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h
    split_ifs at h <;>
      simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have hset : (Finset.univ.filter fun ab : Fin (n + 1) × Fin (n + 1) =>
      ab.1 < ab.2 ∧ Equiv.swap i.castSucc i.succ ab.2 < Equiv.swap i.castSucc i.succ ab.1 ∧
        p ab.1 = 1 ∧ p ab.2 = 1) =
      if p i.castSucc = 1 ∧ p i.succ = 1 then {(i.castSucc, i.succ)} else ∅ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hp
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, hs, -, -⟩
        exact key a b hab hs
      · rintro ⟨rfl, rfl⟩
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hp]
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hab, hs, ha, hb⟩
      obtain ⟨rfl, rfl⟩ := key a b hab hs
      exact hp ⟨ha, hb⟩
  rw [Equiv.Perm.superKoszulSign, hset]
  split_ifs with hp
  · simp [hp]
  · simp only [Finset.card_empty, pow_zero]
    exact iff_of_false (by decide) hp

/-- A pure tensor is the sum, over all parity patterns `q`, of the pure tensors of the
homogeneous components `(vₐ)_{q a}` of its factors.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem tprod_eq_sum_homogeneous {m : ℕ} (v : Fin m → L) :
    PiTensorProduct.tprod k v = ∑ q : Fin m → ZMod 2,
      PiTensorProduct.tprod k (fun a => (DirectSum.decompose 𝓛 (v a) (q a) : L)) := by
  classical
  have hv : ∀ x : L, ∑ i : ZMod 2, (DirectSum.decompose 𝓛 x i : L) = x := fun x => by
    conv_rhs => rw [← DirectSum.sum_support_decompose 𝓛 x]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    simpa using hi
  conv_lhs => rw [show v = fun a => ∑ i : ZMod 2, (DirectSum.decompose 𝓛 (v a) i : L) from
    funext fun a => (hv (v a)).symm]
  exact MultilinearMap.map_sum _ _

/-- The representation law: the super action of a product is the product of the actions,
`superPermAction (σ * τ) = superPermAction σ * superPermAction τ` (an action, not an
anti-action), from the Koszul cocycle.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superPermAction_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    TensorPower.superPermAction 𝓛 (σ * τ) =
      TensorPower.superPermAction 𝓛 σ * TensorPower.superPermAction 𝓛 τ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply]
  rw [tprod_eq_sum_homogeneous 𝓛 v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hw : ∀ a, (DirectSum.decompose 𝓛 (v a) (q a) : L) ∈ 𝓛 (q a) := fun a =>
    (DirectSum.decompose 𝓛 (v a) (q a)).2
  rw [Module.End.mul_apply, superPermAction_tprod 𝓛 _ q _ hw,
    superPermAction_tprod 𝓛 _ q _ hw, map_smul,
    superPermAction_tprod 𝓛 σ (q ∘ τ.symm) _ fun b => hw (τ.symm b),
    smul_smul, superKoszulSign_mul, Units.val_mul, Int.cast_mul, mul_comm]
  rfl

/-- The identity permutation acts as the identity: `superPermAction 1 = 1`.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superPermAction_one {m : ℕ} :
    TensorPower.superPermAction 𝓛 (1 : Equiv.Perm (Fin m)) = 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply]
  rw [tprod_eq_sum_homogeneous 𝓛 v, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hw : ∀ a, (DirectSum.decompose 𝓛 (v a) (q a) : L) ∈ 𝓛 (q a) := fun a =>
    (DirectSum.decompose 𝓛 (v a) (q a)).2
  have hs : (1 : Equiv.Perm (Fin m)).superKoszulSign q = 1 := by
    rw [Equiv.Perm.superKoszulSign, Finset.filter_false_of_mem]
    · simp
    · intro ab _ h
      exact lt_asymm h.1 h.2.1
  rw [superPermAction_tprod 𝓛 _ q _ hw, hs]
  simp only [Units.val_one, Int.cast_one, one_smul]
  rfl

/-- The super action as a representation of `S_m` on the `m`-th tensor power: the monoid
homomorphism `σ ↦ superPermAction 𝓛 σ`. -/
def superPermActionHom (m : ℕ) : Equiv.Perm (Fin m) →* Module.End k (⨂[k]^m L) where
  toFun := TensorPower.superPermAction 𝓛
  map_one' := superPermAction_one 𝓛
  map_mul' := superPermAction_mul 𝓛

/-- Every permutation acts invertibly, with inverse the action of the inverse permutation. -/
theorem superPermAction_symm_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : ⨂[k]^m L) :
    TensorPower.superPermAction 𝓛 σ⁻¹ (TensorPower.superPermAction 𝓛 σ x) = x := by
  rw [← Module.End.mul_apply, ← superPermAction_mul, inv_mul_cancel, superPermAction_one,
    Module.End.one_apply]

/-- On a pure tensor of homogeneous factors `vₐ ∈ 𝓛_{q a}`, the adjacent transposition of
positions `i, i + 1` exchanges the two factors there with the sign `(-1)^{|vᵢ||vᵢ₊₁|}` of the
super swap and leaves every other factor in its place.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superPermAction_swap_castSucc_succ_tprod {n : ℕ} (i : Fin n)
    (q : Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → L) (hv : ∀ a, v a ∈ 𝓛 (q a)) :
    TensorPower.superPermAction 𝓛 (Equiv.swap i.castSucc i.succ) (PiTensorProduct.tprod k v) =
      ((((-1 : ℤˣ) ^ (q i.castSucc * q i.succ).val : ℤˣ) : ℤ) : k) •
        PiTensorProduct.tprod k (v ∘ Equiv.swap i.castSucc i.succ) := by
  have two : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
  have hsign : (Equiv.swap i.castSucc i.succ).superKoszulSign q =
      (-1 : ℤˣ) ^ (q i.castSucc * q i.succ).val := by
    have hs := superKoszulSign_swap_castSucc_succ i q
    rcases Int.units_eq_one_or ((Equiv.swap i.castSucc i.succ).superKoszulSign q) with h | h <;>
      rw [h] at hs ⊢ <;>
      rcases two (q i.castSucc) with h1 | h1 <;> rcases two (q i.succ) with h2 | h2 <;>
      rw [h1, h2] at hs ⊢ <;>
      first | decide | exact absurd hs (by decide)
  rw [superPermAction_tprod 𝓛 _ q v hv, hsign, Equiv.symm_swap]
  rfl

/-- The adjacent transpositions determine the representation: a monoid homomorphism from
`S_{n+1}` to the endomorphisms of the tensor power that agrees with the super action on every
transposition of positions `i, i + 1` is the super action. -/
theorem monoidHom_eq_superPermAction {n : ℕ}
    (f : Equiv.Perm (Fin (n + 1)) →* Module.End k (⨂[k]^(n + 1) L))
    (hf : ∀ i : Fin n, f (Equiv.swap i.castSucc i.succ) =
      TensorPower.superPermAction 𝓛 (Equiv.swap i.castSucc i.succ))
    (σ : Equiv.Perm (Fin (n + 1))) : f σ = TensorPower.superPermAction 𝓛 σ :=
  DFunLike.congr_fun (MonoidHom.eq_of_eqOn_denseM (Equiv.Perm.mclosure_swap_castSucc_succ n)
    (f := f) (g := superPermActionHom 𝓛 (n + 1)) (by rintro _ ⟨i, rfl⟩; exact hf i)) σ

end LieSuperWeightSanity

namespace GlOneOneSanity

section General

variable (k : Type*) [Field k] (m n : ℕ)

/-- The odd component of a matrix for `superGrading` is its off-diagonal block part. -/
theorem decompose_superGrading_one (Z : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) :
    ((DirectSum.decompose (Matrix.superGrading k m n) Z 1 : Matrix.superGrading k m n 1) :
      Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) =
      Matrix.fromBlocks 0 Z.toBlocks₁₂ Z.toBlocks₂₁ 0 := by
  have h1 : Matrix.fromBlocks 0 Z.toBlocks₁₂ Z.toBlocks₂₁ 0 ∈ Matrix.superGrading k m n 1 := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b <;> simp_all
  have h0 : Z - Matrix.fromBlocks 0 Z.toBlocks₁₂ Z.toBlocks₂₁ 0 ∈ Matrix.superGrading k m n 0 := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b <;>
      simp_all [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, show (1 : ZMod 2) + 1 = 0 from rfl]
  conv_lhs => rw [← sub_add_cancel Z (Matrix.fromBlocks 0 Z.toBlocks₁₂ Z.toBlocks₂₁ 0)]
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decompose_of_mem_ne _ h0 (by decide), DirectSum.decompose_of_mem_same _ h1,
    zero_add]

/-- The bracket of `gl(m|n)` is `Matrix.superBracket` of LieObject,
`[X, Y] = XY - YX + 2 Y₁X₁`.
Catalogue: qt-def-gl-1-1. -/
theorem generalLinearSuperalgebra_bracket_eq_superBracket
    (X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) :
    (Matrix.generalLinearSuperalgebra k m n).bracket X Y = Matrix.superBracket X Y := by
  show Superalgebra.supercommutator _ X Y = _
  simp only [Superalgebra.supercommutator, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, Submodule.coe_subtype]
  erw [decompose_superGrading_one, decompose_superGrading_one]
  simp only [Matrix.superBracket, two_smul]

/-- The block grading of `k^{m|n} = (Fin m ⊕ Fin n → k)`: the first `m` coordinates even, the last
`n` odd. -/
def blockGrading (i : ZMod 2) : Submodule k (Fin m ⊕ Fin n → k) where
  carrier := {v | ∀ a, Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) a ≠ i → v a = 0}
  add_mem' hv hw a h := by simp only [Pi.add_apply, hv a h, hw a h, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c v hv a h := by simp only [Pi.smul_apply, hv a h, smul_zero]

/-- `k^{m|n}` is the internal direct sum of its even and odd coordinates. -/
theorem blockGrading_isInternal : DirectSum.IsInternal (blockGrading k m n) := by
  refine (DirectSum.isInternal_submodule_iff_isCompl _ (by decide : (0 : ZMod 2) ≠ 1)
    (Set.ext fun x => ?_)).mpr ⟨Submodule.disjoint_def.mpr fun v h0 h1 => ?_,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun v => Submodule.mem_sup.mpr ?_)⟩
  · simpa only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff] using
      (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x
  · funext a
    rcases a with a | a
    · exact h1 (.inl a) (by simp)
    · exact h0 (.inr a) (by simp)
  · refine ⟨Sum.elim (fun a => v (.inl a)) 0, ?_, Sum.elim (0 : Fin m → k) (fun a => v (.inr a)),
      ?_, ?_⟩
    · rintro (a | a) h
      · exact absurd rfl h
      · rfl
    · rintro (a | a) h
      · rfl
      · exact absurd rfl h
    · funext a; rcases a with a | a <;> simp

instance : DirectSum.Decomposition (blockGrading k m n) :=
  (blockGrading_isInternal k m n).chooseDecomposition _

/-- The parity involution of `k^{m|n}` is `κ = diag(1_m, -1_n)`. -/
theorem parityInvolution_blockGrading :
    LinearMap.parityInvolution (blockGrading k m n) =
      Matrix.toLin' (Matrix.diagonal (Sum.elim (fun _ => (1 : k)) fun _ => -1)) := by
  refine LinearMap.ext fun v => ?_
  have h0 : Sum.elim (fun a => v (.inl a)) 0 ∈ blockGrading k m n 0 := by
    rintro (a | a) h
    · exact absurd rfl h
    · rfl
  have h1 : Sum.elim (0 : Fin m → k) (fun a => v (.inr a)) ∈ blockGrading k m n 1 := by
    rintro (a | a) h
    · rfl
    · exact absurd rfl h
  have hv : v = Sum.elim (fun a => v (.inl a)) 0 +
      Sum.elim (0 : Fin m → k) (fun a => v (.inr a)) := by
    funext a; rcases a with a | a <;> simp
  have d0 : ((DirectSum.decompose (blockGrading k m n) v 0 : blockGrading k m n 0) :
      Fin m ⊕ Fin n → k) = Sum.elim (fun a => v (.inl a)) 0 := by
    conv_lhs => rw [hv]
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same _ h0,
      DirectSum.decompose_of_mem_ne _ h1 (by decide : (1 : ZMod 2) ≠ 0), add_zero]
  have d1 : ((DirectSum.decompose (blockGrading k m n) v 1 : blockGrading k m n 1) :
      Fin m ⊕ Fin n → k) = Sum.elim (0 : Fin m → k) (fun a => v (.inr a)) := by
    conv_lhs => rw [hv]
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_ne _ h0 (by decide : (0 : ZMod 2) ≠ 1),
      DirectSum.decompose_of_mem_same _ h1, zero_add]
  simp only [LinearMap.parityInvolution, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    Submodule.coe_subtype]
  erw [d0, d1]
  funext a; rcases a with a | a <;> simp [Matrix.mulVec_diagonal]

/-- The supertrace form is the supertrace of the product, `⟨X, Y⟩ = sTr(XY)`, for
`LinearMap.superTrace` (`Canon.RingTheory.Frobenius.Basic`) of the block grading of `k^{m|n}`.
Catalogue: qt-def-gl-1-1. -/
theorem superTraceForm_eq_superTrace (X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) :
    Matrix.superTraceForm k m n X Y =
      LinearMap.superTrace (blockGrading k m n) (Matrix.toLin' (X * Y)) := by
  rw [LinearMap.superTrace, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    parityInvolution_blockGrading, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
    Matrix.trace_toLin'_eq]
  rfl

end General

/-- `e₁₂`, odd. -/
abbrev E12 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ := Matrix.single (.inl 0) (.inr 0) 1
/-- `e₂₁`, odd. -/
abbrev E21 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ := Matrix.single (.inr 0) (.inl 0) 1
/-- `e₁₁`, even. -/
abbrev E11 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ := Matrix.single (.inl 0) (.inl 0) 1
/-- `e₂₂`, even. -/
abbrev E22 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ := Matrix.single (.inr 0) (.inr 0) 1

/-- The bracket of the two odd generators of `gl(1|1)` is their anticommutator
`[e₁₂, e₂₁] = e₁₁ + e₂₂ = 1` (the ordinary commutator would give `e₁₁ - e₂₂`).
Catalogue: qt-def-gl-1-1. -/
theorem bracket_e12_e21 : (Matrix.generalLinearSuperalgebra ℚ 1 1).bracket E12 E21 = 1 := by
  have h12 : E12 ∈ Matrix.superGrading ℚ 1 1 1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have h21 : E21 ∈ Matrix.superGrading ℚ 1 1 1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  show Superalgebra.supercommutator _ E12 E21 = 1
  rw [LieSuperWeightSanity.supercommutator_of_mem _ h12 h21]
  ext a b; fin_cases a <;> fin_cases b <;> simp [ZMod.val_one]

/-- The supertrace form on the even part: `⟨e₁₁, e₁₁⟩ = 1`, `⟨e₂₂, e₂₂⟩ = -1` (the trace form would
give `1` twice).
Catalogue: qt-def-gl-1-1. -/
theorem superTraceForm_even :
    Matrix.superTraceForm ℚ 1 1 E11 E11 = 1 ∧ Matrix.superTraceForm ℚ 1 1 E22 E22 = -1 := by
  constructor <;>
    simp [Matrix.superTraceForm, Matrix.trace, Fintype.sum_sum_type, Matrix.mul_apply,
      Matrix.single_apply]

/-- On an even `e₁₁` and an odd `e₁₂` the bracket is the ordinary commutator:
`[e₁₁, e₁₂] = e₁₁e₁₂ - e₁₂e₁₁ = e₁₂`.
Catalogue: qt-def-gl-1-1. -/
theorem bracket_e11_e12 : (Matrix.generalLinearSuperalgebra ℚ 1 1).bracket E11 E12 = E12 := by
  have h11 : E11 ∈ Matrix.superGrading ℚ 1 1 0 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have h12 : E12 ∈ Matrix.superGrading ℚ 1 1 1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  show Superalgebra.supercommutator _ E11 E12 = E12
  rw [LieSuperWeightSanity.supercommutator_of_mem _ h11 h12]
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- The supertrace form is super-symmetric, hence skew on the odd part:
`⟨e₁₂, e₂₁⟩ = 1 = -⟨e₂₁, e₁₂⟩`.
Catalogue: qt-def-gl-1-1. -/
theorem superTraceForm_odd :
    Matrix.superTraceForm ℚ 1 1 E12 E21 = 1 ∧ Matrix.superTraceForm ℚ 1 1 E21 E12 = -1 := by
  constructor <;>
    simp [Matrix.superTraceForm, Matrix.trace, Fintype.sum_sum_type, Matrix.mul_apply,
      Matrix.single_apply]

/-- The supertrace form on `gl(1|1)` is non-degenerate, so `gl(1|1)` is metrized.
Catalogue: qt-def-gl-1-1. -/
theorem superTraceForm_nondegenerate : (Matrix.superTraceForm ℚ 1 1).Nondegenerate := by
  refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
  · ext a b
    have := hX (Matrix.single b a 1)
    fin_cases a <;> fin_cases b <;>
      simpa [Matrix.superTraceForm, Matrix.trace, Fintype.sum_sum_type, Matrix.diagonal_mul,
        Matrix.mul_apply, Matrix.single_apply] using this
  · ext a b
    have := hY (Matrix.single b a 1)
    fin_cases a <;> fin_cases b <;>
      simpa [Matrix.superTraceForm, Matrix.trace, Fintype.sum_sum_type, Matrix.diagonal_mul,
        Matrix.mul_apply, Matrix.single_apply] using this

/-- The supertrace form on `gl(1|1)` is invariant: `⟨[x, z], y⟩ = ⟨x, [z, y]⟩`.
Catalogue: qt-def-gl-1-1. -/
theorem superTraceForm_invariant (X Y Z : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) :
    Matrix.superTraceForm ℚ 1 1 ((Matrix.generalLinearSuperalgebra ℚ 1 1).bracket X Z) Y =
      Matrix.superTraceForm ℚ 1 1 X ((Matrix.generalLinearSuperalgebra ℚ 1 1).bracket Z Y) := by
  rw [generalLinearSuperalgebra_bracket_eq_superBracket,
    generalLinearSuperalgebra_bracket_eq_superBracket]
  simp [Matrix.superBracket, Matrix.superTraceForm, Matrix.trace, Fintype.sum_sum_type,
    Matrix.mul_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]
  ring

/-- The two odd generators of `gl(1|1)` anticommute under the super swap:
`S(e₁₂ ⊗ e₂₁) = -(e₂₁ ⊗ e₁₂)`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_e12_e21 :
    TensorProduct.superSwap (Matrix.superGrading ℚ 1 1) (E12 ⊗ₜ[ℚ] E21) = -(E21 ⊗ₜ[ℚ] E12) := by
  have h12 : E12 ∈ Matrix.superGrading ℚ 1 1 1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have h21 : E21 ∈ Matrix.superGrading ℚ 1 1 1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  exact LieSuperWeightSanity.superSwap_tmul_of_odd _ h12 h21

/-- An even and an odd generator of `gl(1|1)` pass each other without sign:
`S(e₁₁ ⊗ e₁₂) = e₁₂ ⊗ e₁₁`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_e11_e12 :
    TensorProduct.superSwap (Matrix.superGrading ℚ 1 1) (E11 ⊗ₜ[ℚ] E12) = E12 ⊗ₜ[ℚ] E11 := by
  have h11 : E11 ∈ Matrix.superGrading ℚ 1 1 0 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have h12 : E12 ∈ Matrix.superGrading ℚ 1 1 1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  exact LieSuperWeightSanity.superSwap_tmul_of_even_left _ h11 h12

/-- For `gl(1|1)` the super swap is not the plain swap of the two tensor factors: they differ on
`e₁₂ ⊗ e₂₁`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_ne_comm :
    TensorProduct.superSwap (Matrix.superGrading ℚ 1 1) ≠
      TensorProduct.comm ℚ (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ)
        (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) := by
  intro h
  have h1 := superSwap_e12_e21
  rw [h, TensorProduct.comm_tmul] at h1
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    (Matrix.entryLinearMap ℚ ℚ (Sum.inr (0 : Fin 1)) (Sum.inl (0 : Fin 1)))
    (Matrix.entryLinearMap ℚ ℚ (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))))) h1
  simp at h2
  norm_num at h2

/-- A computed value in `gl(1|1)^{⊗3}`: the 3-cycle `a ↦ a + 1` carries `e₁₂ ⊗ e₁₁ ⊗ e₂₁` to
`-(e₂₁ ⊗ e₁₂ ⊗ e₁₁)`; the two odd factors cross, the even factor contributes no sign.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superPermAction_finRotate_tprod :
    TensorPower.superPermAction (Matrix.superGrading ℚ 1 1) (finRotate 3)
        (PiTensorProduct.tprod ℚ ![E12, E11, E21]) =
      -PiTensorProduct.tprod ℚ ![E21, E12, E11] := by
  have h11 : E11 ∈ Matrix.superGrading ℚ 1 1 0 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have h12 : E12 ∈ Matrix.superGrading ℚ 1 1 1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have h21 : E21 ∈ Matrix.superGrading ℚ 1 1 1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hs : (finRotate 3).superKoszulSign ![1, 0, 1] = -1 := by decide
  rw [LieSuperWeightSanity.superPermAction_tprod _ (finRotate 3) ![1, 0, 1] ![E12, E11, E21]
    (fun a => by fin_cases a <;> assumption), hs]
  have hv : (fun b => ![E12, E11, E21] ((finRotate 3).symm b)) = ![E21, E12, E11] := by
    funext b; fin_cases b <;> rfl
  rw [hv, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  exact neg_one_smul ℚ (PiTensorProduct.tprod ℚ ![E21, E12, E11])

/-- For `gl(1|1)` the super action is not the plain permutation of the tensor factors: the
transposition sends `e₁₂ ⊗ e₂₁` to `-(e₂₁ ⊗ e₁₂)`, the plain one to `e₂₁ ⊗ e₁₂`.
Catalogue: qt-con-the-representation-of-s-m-on-g-m-for-a-lie-superalgebra-via. -/
theorem superPermAction_swap_ne_reindex :
    TensorPower.superPermAction (Matrix.superGrading ℚ 1 1) (Equiv.swap (0 : Fin 2) 1) ≠
      ((PiTensorProduct.reindex ℚ (fun _ => Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ)
        (Equiv.swap (0 : Fin 2) 1)).toLinearMap :
          Module.End ℚ (⨂[ℚ]^2 (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ))) := by
  intro h
  have h12 : E12 ∈ Matrix.superGrading ℚ 1 1 1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have h21 : E21 ∈ Matrix.superGrading ℚ 1 1 1 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hs : (Equiv.swap (0 : Fin 2) 1).superKoszulSign ![1, 1] = -1 := by decide
  have h1 := LieSuperWeightSanity.superPermAction_tprod (Matrix.superGrading ℚ 1 1)
    (Equiv.swap (0 : Fin 2) 1) ![1, 1] ![E12, E21] (fun a => by fin_cases a <;> assumption)
  rw [h, hs, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod] at h1
  have h2 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    ![Matrix.entryLinearMap ℚ ℚ (Sum.inr (0 : Fin 1)) (Sum.inl (0 : Fin 1)),
      Matrix.entryLinearMap ℚ ℚ (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))])) h1
  simp [Fin.prod_univ_two] at h2
  norm_num at h2

end GlOneOneSanity
