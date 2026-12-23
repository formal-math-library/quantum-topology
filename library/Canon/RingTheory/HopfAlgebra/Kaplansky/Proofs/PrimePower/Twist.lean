/-
The translation of a Hopf algebra by a central group-like element of its dual.
-/
import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.Hopf.Maschke
import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
import Canon.RingTheory.HopfAlgebra.Kaplansky.Proofs.PrimePower.CyclicClifford
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Translation by a central character

A group-like element `g` of the dual of `H` gives the algebra endomorphism `h ↦ ∑ g(h₁) h₂`.
When `g` is central it also is `h ↦ ∑ h₁ g(h₂)`, its fixed points form a Hopf subalgebra, and its
eigenspaces generate `H` as left ideals when `g` has finite order.
-/

namespace ConjectureProofs.Kaplansky

open Coalgebra HopfAlgebra TensorProduct Module

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A group-like element of the dual preserves products. -/
theorem apply_mul_of_isGroupLikeElem {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g) (x y : H) :
    g (x * y) = g x * g y := by
  have h := (Hopf.Dual.comul_eq_iff k H g (g ⊗ₜ g)).1 hg.comul_eq_tmul_self x y
  rw [← h, Hopf.Dual.dualDistrib_tmul]

/-- A group-like element of the dual sends one to one. -/
theorem apply_one_of_isGroupLikeElem {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g) : g 1 = 1 := by
  have h := hg.counit_eq_one
  rwa [show Coalgebra.counit (R := k) g = g 1 from Hopf.Dual.counit_apply k H g] at h

/-- A group-like element of the dual, as an algebra map to the field. -/
noncomputable def characterOfGroupLike {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g) : H →ₐ[k] k :=
  AlgHom.ofLinearMap (Hopf.Dual.linearEquiv k H g) (apply_one_of_isGroupLikeElem hg)
    (apply_mul_of_isGroupLikeElem hg)

/-- The character of a group-like element takes its values. -/
@[simp]
theorem characterOfGroupLike_apply {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g) (x : H) :
    characterOfGroupLike hg x = g x := rfl

/-- The translation `h ↦ ∑ g(h₁) h₂` by a group-like element of the dual. -/
noncomputable def twist {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g) : H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    ((Algebra.TensorProduct.map (characterOfGroupLike hg) (AlgHom.id k H)).comp
      (Bialgebra.comulAlgHom k H))

/-- The translation is the evaluation on the left leg. -/
theorem twist_apply {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g) (x : H) :
    twist hg x = Hopf.evalLeft (Hopf.Dual.linearEquiv k H g) x := by
  rw [Hopf.evalLeft_eq_sum _ _ _ _ (ℛ k x).eq]
  simp only [twist, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  rw [← (ℛ k x).eq]
  simp

/-- The iterates of the translation are the translations by the powers. -/
theorem iterate_twist {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g) (j : ℕ) (x : H) :
    (twist hg)^[j] x = Hopf.evalLeft (Hopf.Dual.linearEquiv k H (g ^ j)) x := by
  induction j with
  | zero =>
    rw [pow_zero, show Hopf.Dual.linearEquiv k H (1 : Hopf.Dual k H) = counit from
      LinearMap.ext fun y => by simp, Hopf.evalLeft_counit]
    rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, twist_apply, Hopf.evalLeft_evalLeft, pow_succ]
    refine congrArg (fun φ => Hopf.evalLeft φ x) (LinearMap.ext fun y => ?_)
    rw [LinearMap.comp_apply, Hopf.evalLeft_eq_sum _ _ _ _ (ℛ k y).eq, map_sum,
      Hopf.Dual.linearEquiv_apply, Hopf.Dual.mul_apply _ _ _ _ _ (ℛ k y).eq.symm]
    simp

/-- The translation by `g` preserves the left leg: `(twist ⊗ id) ∘ Δ = Δ ∘ twist`. -/
theorem rTensor_twist_comul {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g) (x : H) :
    (twist hg).toLinearMap.rTensor H (comul x) = comul (twist hg x) := by
  let φ := Hopf.Dual.linearEquiv k H g
  have h1 : ∀ z : (H ⊗[k] H) ⊗[k] H,
      ((TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H).rTensor H z =
        TensorProduct.lid k (H ⊗[k] H) (φ.rTensor (H ⊗[k] H) (TensorProduct.assoc k H H H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul p c =>
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p r hp hr => simp only [TensorProduct.add_tmul, map_add, hp, hr]
      | tmul a b => simp [TensorProduct.smul_tmul']
  have h2 : (twist hg).toLinearMap =
      (TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H ∘ₗ comul :=
    LinearMap.ext fun y => by rw [AlgHom.toLinearMap_apply, twist_apply]; rfl
  rw [twist_apply, Hopf.evalLeft_apply, h2, ← LinearMap.comp_assoc, LinearMap.rTensor_comp,
    LinearMap.comp_apply, h1, Coalgebra.coassoc_apply]
  have h3 : ∀ z : H ⊗[k] H, TensorProduct.lid k (H ⊗[k] H)
      (φ.rTensor (H ⊗[k] H) (comul.lTensor H z)) =
        comul (TensorProduct.lid k H (φ.rTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a b => simp
  exact h3 _

/-- For a central `g` the translation also is the evaluation on the right leg. -/
theorem twist_apply_eq_sum_right {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g)
    (hc : ∀ f, g * f = f * g) {ι : Type*} (s : Finset ι) (l r : ι → H) {x : H}
    (hx : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul x) : twist hg x = ∑ i ∈ s, g (r i) • l i := by
  refine Hopf.eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  have h := congrArg (fun f : Hopf.Dual k H => f x) (hc ((Hopf.Dual.linearEquiv k H).symm φ))
  simp only [Hopf.Dual.mul_apply _ _ _ _ _ hx.symm, Hopf.Dual.linearEquiv_symm_apply] at h
  rw [twist_apply, Hopf.evalLeft_eq_sum _ _ _ _ hx, map_sum, map_sum]
  simpa [mul_comm] using h

/-- For a central `g` the translation preserves the right leg: `(id ⊗ twist) ∘ Δ = Δ ∘ twist`. -/
theorem lTensor_twist_comul {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g)
    (hc : ∀ f, g * f = f * g) (x : H) :
    (twist hg).toLinearMap.lTensor H (comul x) = comul (twist hg x) := by
  let φ := Hopf.Dual.linearEquiv k H g
  let R : H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ φ.lTensor H ∘ₗ comul
  have hR : (twist hg).toLinearMap = R := LinearMap.ext fun y => by
    rw [AlgHom.toLinearMap_apply, twist_apply_eq_sum_right hg hc _ _ _ (ℛ k y).eq]
    simp only [R, LinearMap.comp_apply]
    rw [← (ℛ k y).eq]
    simp [φ]
  have h1 : ∀ z : H ⊗[k] (H ⊗[k] H),
      ((TensorProduct.rid k H).toLinearMap ∘ₗ φ.lTensor H).lTensor H z =
        TensorProduct.rid k (H ⊗[k] H)
          (φ.lTensor (H ⊗[k] H) ((TensorProduct.assoc k H H H).symm z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a p =>
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p r hp hr => simp only [TensorProduct.tmul_add, map_add, hp, hr]
      | tmul b c => simp [TensorProduct.tmul_smul]
  have h3 : ∀ z : H ⊗[k] H, TensorProduct.rid k (H ⊗[k] H)
      (φ.lTensor (H ⊗[k] H) (comul.rTensor H z)) =
        comul (TensorProduct.rid k H (φ.lTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a b => simp
  rw [show twist hg x = R x from LinearMap.congr_fun hR x, hR]
  simp only [R]
  rw [← LinearMap.comp_assoc, LinearMap.lTensor_comp, LinearMap.comp_apply, h1,
    Coalgebra.coassoc_symm_apply, h3]
  rfl

/-- The counit after an iterate of the translation is the power of `g`. -/
theorem counit_iterate_twist {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g) (j : ℕ) (x : H) :
    counit (R := k) ((twist hg)^[j] x) = (g ^ j) x := by
  rw [iterate_twist, Hopf.evalLeft_eq_sum _ _ _ _ (ℛ k x).eq, map_sum]
  calc ∑ i ∈ (ℛ k x).index, counit (R := k)
        (Hopf.Dual.linearEquiv k H (g ^ j) ((ℛ k x).left i) • (ℛ k x).right i)
      = (g ^ j * 1) x := by
        rw [Hopf.Dual.mul_apply _ _ _ _ _ (ℛ k x).eq.symm]
        simp
    _ = (g ^ j) x := by rw [mul_one]

section Order

variable [CharZero k] {g : Hopf.Dual k H} (hg : IsGroupLikeElem k g) {q : ℕ}

/-- The eigenprojection of the translation for the eigenvalue `c`. -/
noncomputable def eigenProj (q : ℕ) (c : k) : H →ₗ[k] H :=
  (q : k)⁻¹ • ∑ j ∈ Finset.range q, (c⁻¹ • (twist hg).toLinearMap) ^ j

omit [CharZero k] in
/-- The eigenprojection, evaluated. -/
theorem eigenProj_apply (c : k) (x : H) :
    eigenProj hg q c x =
      (q : k)⁻¹ • ∑ j ∈ Finset.range q, (c⁻¹) ^ j • (twist hg)^[j] x := by
  simp [eigenProj, smul_pow, Module.End.coe_pow, AlgHom.coe_toLinearMap]

variable (hq : g ^ q = 1)
include hq

omit [CharZero k] in
/-- The translation by an element of order `q` has order dividing `q`. -/
theorem iterate_twist_order (x : H) : (twist hg)^[q] x = x := by
  rw [iterate_twist, hq, show Hopf.Dual.linearEquiv k H (1 : Hopf.Dual k H) = counit from
    LinearMap.ext fun y => by simp, Hopf.evalLeft_counit, LinearMap.id_apply]

omit [CharZero k] in
/-- The eigenprojection lands in the eigenspace. -/
theorem twist_eigenProj {c : k} (hc : c ^ q = 1) (hq0 : q ≠ 0) (x : H) :
    twist hg (eigenProj hg q c x) = c • eigenProj hg q c x := by
  have hc0 : c ≠ 0 := fun h => by simp [h, hq0] at hc
  have h1 := Finset.sum_range_succ' (fun j => (c⁻¹) ^ j • (twist hg)^[j] x) q
  have h2 := Finset.sum_range_succ (fun j => (c⁻¹) ^ j • (twist hg)^[j] x) q
  rw [h2, iterate_twist_order hg hq, inv_pow, hc, inv_one, pow_zero,
    Function.iterate_zero_apply] at h1
  rw [eigenProj_apply, map_smul, map_sum, smul_comm c]
  congr 1
  conv_rhs => rw [add_right_cancel h1]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← Function.iterate_succ_apply' (twist hg), smul_smul, pow_succ', ← mul_assoc,
    mul_inv_cancel₀ hc0, one_mul]

omit hq in
/-- The eigenprojection fixes the eigenspace. -/
theorem eigenProj_of_eigen {c : k} (hc0 : c ≠ 0) (hq0 : q ≠ 0) {x : H}
    (hx : twist hg x = c • x) : eigenProj hg q c x = x := by
  have h : ∀ j, (twist hg)^[j] x = c ^ j • x := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, map_smul, hx, smul_smul, pow_succ]
  simp only [eigenProj_apply, h, smul_smul, ← mul_pow, inv_mul_cancel₀ hc0, one_pow, one_smul]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hq0), one_smul]

omit hq in
/-- The eigenspaces of the translation by a central `g` of order `q` generate the Hopf algebra as
left ideals. -/
theorem one_mem_span_eigen (hcen : ∀ f, g * f = f * g) (hord : orderOf g = q) (hq0 : q ≠ 0)
    {c : k} (hc : c ^ q = 1) :
    (1 : H) ∈ Submodule.span H {a | twist hg a = c • a} := by
  classical
  have hgq : g ^ q = 1 := hord ▸ pow_orderOf_eq_one g
  have hc0 : c ≠ 0 := fun h => by simp [h, hq0] at hc
  obtain ⟨x, hx⟩ : ∃ x, counit (R := k) (eigenProj hg q c x) ≠ 0 := by
    by_contra! hall
    have hinj : Function.Injective fun j : Fin q => g ^ (j : ℕ) := fun i j hij =>
      Fin.ext (pow_injOn_Iio_orderOf (hord.symm ▸ i.2) (hord.symm ▸ j.2) hij)
    have hli : LinearIndependent k fun j : Fin q => g ^ (j : ℕ) :=
      (linearIndepOn_isGroupLikeElem (R := k) (A := Hopf.Dual k H)).comp
        (fun j : Fin q => (⟨g ^ (j : ℕ), hg.pow⟩ : {a : Hopf.Dual k H | IsGroupLikeElem k a}))
        fun i j hij => hinj (congrArg Subtype.val hij)
    have hsum : ∑ j : Fin q, (c⁻¹) ^ (j : ℕ) • g ^ (j : ℕ) = 0 := by
      refine Hopf.Dual.ext fun y => ?_
      have h := hall y
      rw [eigenProj_apply, map_smul, map_sum, smul_eq_mul, mul_eq_zero] at h
      have h' := h.resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 hq0))
      rw [← Fin.sum_univ_eq_sum_range
        (fun j => counit (R := k) ((c⁻¹) ^ j • (twist hg)^[j] y))] at h'
      simp only [map_smul, counit_iterate_twist, smul_eq_mul] at h'
      rw [← Hopf.Dual.linearEquiv_apply, map_sum, LinearMap.sum_apply, Hopf.Dual.zero_apply]
      simpa using h'
    have := Fintype.linearIndependent_iff.1 hli _ hsum ⟨0, Nat.pos_of_ne_zero hq0⟩
    simp at this
  let y := eigenProj hg q c x
  have hy : twist hg y = c • y := twist_eigenProj hg hgq hc hq0 x
  have hleg : (eigenProj hg q c).lTensor H (comul y) = comul y := by
    have h : ∀ j, ((twist hg).toLinearMap ^ j).lTensor H (comul y) = c ^ j • comul y := fun j => by
      induction j with
      | zero => simp [Module.End.one_eq_id]
      | succ j ih =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.lTensor_comp, LinearMap.comp_apply, ih,
          map_smul, lTensor_twist_comul hg hcen, hy, map_smul, smul_smul, pow_succ]
    simp only [eigenProj, LinearMap.lTensor_smul, smul_pow, LinearMap.smul_apply]
    rw [show (∑ j ∈ Finset.range q, (c⁻¹) ^ j • (twist hg).toLinearMap ^ j).lTensor H =
      ∑ j ∈ Finset.range q, ((c⁻¹) ^ j • (twist hg).toLinearMap ^ j).lTensor H from
        map_sum (LinearMap.lTensorHom (R := k) H) _ _, LinearMap.sum_apply]
    simp only [LinearMap.lTensor_smul, LinearMap.smul_apply, h, smul_smul, ← mul_pow,
      inv_mul_cancel₀ hc0, one_pow, one_smul]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hq0), one_smul]
  let N : Submodule k H := (Submodule.span H {a | twist hg a = c • a}).restrictScalars k
  have hmem : ∀ z : H ⊗[k] H, LinearMap.mul' k H
      ((antipode k).rTensor H ((eigenProj hg q c).lTensor H z)) ∈ N := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add]; exact N.add_mem hz hw
    | tmul a b =>
      exact Submodule.smul_mem _ (antipode k a)
        (Submodule.subset_span (twist_eigenProj hg hgq hc hq0 b))
  have h1 := hmem (comul y)
  rw [hleg, mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one] at h1
  have h2 := N.smul_mem (counit (R := k) y)⁻¹ h1
  rwa [inv_smul_smul₀ (show counit (R := k) y ≠ 0 from hx)] at h2

omit [CharZero k] in
/-- The fixed points of the translation by a central `g` of finite order are closed under the
antipode. -/
theorem antipode_mem_fixedAlgebra (hcen : ∀ f, g * f = f * g) (hq0 : q ≠ 0) {x : H}
    (hx : x ∈ fixedAlgebra (twist hg)) : antipode k x ∈ fixedAlgebra (twist hg) := by
  replace hx : twist hg x = x := hx
  change twist hg (antipode k x) = antipode k x
  have hinv : antipode k g = g ^ (q - 1) := by
    calc antipode k g = antipode k g * g ^ q := by rw [hq, mul_one]
      _ = antipode k g * g * g ^ (q - 1) := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)]
      _ = g ^ (q - 1) := by rw [hg.antipode_mul_cancel, one_mul]
  have hΔ := Hopf.comul_antipode_eq_sum (R := k) _ _ _ (ℛ k x).eq.symm
  have hfix : twist hg.antipode x = x := by
    rw [twist_apply, hinv, ← iterate_twist hg, Function.iterate_fixed hx]
  rw [twist_apply, Hopf.evalLeft_eq_sum _ _ _ _ hΔ.symm]
  conv_rhs => rw [← hfix, twist_apply_eq_sum_right hg.antipode (fun f => by
    rw [hinv]; exact (Commute.pow_left (hcen f) _)) _ _ _ (ℛ k x).eq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

/-- The fixed points of the translation by a central `g` of finite order form a Hopf subalgebra. -/
theorem isHopfSubalgebra_fixedAlgebra (hcen : ∀ f, g * f = f * g) (hq0 : q ≠ 0) :
    IsHopfSubalgebra (fixedAlgebra (twist hg)) := by
  refine ⟨fun x hx => ?_, fun x => antipode_mem_fixedAlgebra hg hq hcen hq0⟩
  let K := fixedAlgebra (twist hg)
  have hmem : ∀ y, eigenProj hg q 1 y ∈ K := fun y => by
    change twist hg (eigenProj hg q 1 y) = eigenProj hg q 1 y
    rw [twist_eigenProj hg hq (one_pow q) hq0, one_smul]
  let π : H →ₗ[k] K := (eigenProj hg q 1).codRestrict K.toSubmodule hmem
  refine ⟨TensorProduct.map π π (comul x), ?_⟩
  replace hx : twist hg x = x := hx
  have h : ∀ j, ((twist hg).toLinearMap ^ j).rTensor H (comul x) = comul x ∧
      ((twist hg).toLinearMap ^ j).lTensor H (comul x) = comul x := fun j => by
    induction j with
    | zero => simp [Module.End.one_eq_id]
    | succ j ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.rTensor_comp, LinearMap.lTensor_comp,
        LinearMap.comp_apply, LinearMap.comp_apply, ih.1, ih.2, rTensor_twist_comul hg,
        lTensor_twist_comul hg hcen, hx]
      exact ⟨rfl, rfl⟩
  have hqk : (q : k) ≠ 0 := Nat.cast_ne_zero.2 hq0
  have hr : (eigenProj hg q 1).rTensor H (comul x) = comul x := by
    simp only [eigenProj, inv_one, one_smul, LinearMap.rTensor_smul, LinearMap.smul_apply]
    rw [show (∑ j ∈ Finset.range q, (twist hg).toLinearMap ^ j).rTensor H =
      ∑ j ∈ Finset.range q, ((twist hg).toLinearMap ^ j).rTensor H from
        map_sum (LinearMap.rTensorHom (R := k) H) _ _, LinearMap.sum_apply,
      Finset.sum_congr rfl fun j _ => (h j).1, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hqk, one_smul]
  have hl : (eigenProj hg q 1).lTensor H (comul x) = comul x := by
    simp only [eigenProj, inv_one, one_smul, LinearMap.lTensor_smul, LinearMap.smul_apply]
    rw [show (∑ j ∈ Finset.range q, (twist hg).toLinearMap ^ j).lTensor H =
      ∑ j ∈ Finset.range q, ((twist hg).toLinearMap ^ j).lTensor H from
        map_sum (LinearMap.lTensorHom (R := k) H) _ _, LinearMap.sum_apply,
      Finset.sum_congr rfl fun j _ => (h j).2, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hqk, one_smul]
  calc Algebra.TensorProduct.map K.val K.val (TensorProduct.map π π (comul x))
      = TensorProduct.map (eigenProj hg q 1) (eigenProj hg q 1) (comul x) := by
        induction comul (R := k) x using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul a b => rfl
    _ = comul x := by
        rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hl, hr]

end Order

end ConjectureProofs.Kaplansky
