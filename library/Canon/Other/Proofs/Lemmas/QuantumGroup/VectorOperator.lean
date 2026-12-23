import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence
import Canon.Other.Proofs.Lemmas.QuantumGroup.VectorSquare
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PartialTrace
import Canon.Other.Proofs.QuantumInvariant.ModuleInvariant

/-!
# The operator of a vector representation

The braiding of a vector representation satisfies the braid relation and the Kauffman skein
relations, and its partial traces are the twist, so it makes an enhanced Yang–Baxter operator,
the only one of the module.

## Main definitions

* `Canon.LusztigSpecialisation.IsVectorBraiding`: what is used of the braiding of the module.
* `Canon.LusztigSpecialisation.capCup`: the rank one map through the invariant form and vector.
-/

noncomputable section

open TensorProduct Finsupp

namespace Canon.LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]
  {m : ℕ} {e : Module.Basis (Fin (m + 2)) k V} {μ : Fin (m + 2) → I → ℤ} {c : Fin (m + 2) → k}

/-- The rank one map of the invariant form and vector. -/
def capCup (e : Module.Basis (Fin (m + 2)) k V) (c : Fin (m + 2) → k) :
    Module.End k (V ⊗[k] V) :=
  (capForm e c).smulRight (cupVector e c)

variable (D V) in
/-- The action of `F i` on the threefold product. -/
def cubeF (i : I) : Module.End k ((V ⊗[k] V) ⊗[k] V) :=
  (squareF D hζ V i).rTensor V +
    TensorProduct.map (squareK D hζ V (-single i 1)) (genericAction D hζ V (QuantumGroup.F i))

variable (D V) in
/-- The action of `F i` on the threefold product, bracketed to the right. -/
def cubeF' (i : I) : Module.End k (V ⊗[k] (V ⊗[k] V)) :=
  (genericAction D hζ V (QuantumGroup.F i)).rTensor (V ⊗[k] V) +
    TensorProduct.map (genericAction D hζ V (QuantumGroup.K (-single i 1))) (squareF D hζ V i)

lemma assoc_cubeF (i : I) (w : (V ⊗[k] V) ⊗[k] V) :
    TensorProduct.assoc k V V V (cubeF D hζ V i w) =
      cubeF' D hζ V i (TensorProduct.assoc k V V V w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul u v =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul a b => simp [cubeF, cubeF', squareF, squareK, tmul_add, add_assoc]

lemma assoc_symm_cubeF' (i : I) (w : V ⊗[k] (V ⊗[k] V)) :
    (TensorProduct.assoc k V V V).symm (cubeF' D hζ V i w) =
      cubeF D hζ V i ((TensorProduct.assoc k V V V).symm w) := by
  rw [LinearEquiv.symm_apply_eq, assoc_cubeF, LinearEquiv.apply_symm_apply]

variable [Fintype I] {s q A ε : kˣ}
  (h : IsVectorBasis (D := D) (ζ := ζ) s q A ε e μ)

/-- The scalar of the braiding on `e 0 ⊗ e y`. -/
def topScalar (D : CartanDatum I) (s : kˣ) (μ : Fin (m + 2) → I → ℤ) (y : Fin (m + 2)) : k :=
  ((s ^ (D.symmetriserGcd * D.weightExponent (μ 0) (μ y)) : kˣ) : k)

omit [CharZero k] in
lemma topScalar_ne_zero (s : kˣ) (μ : Fin (m + 2) → I → ℤ) (y : Fin (m + 2)) :
    topScalar D s μ y ≠ 0 :=
  Units.ne_zero _

variable (D) in
/-- An operator with the properties of the braiding of a vector representation. -/
structure IsVectorBraiding (e : Module.Basis (Fin (m + 2)) k V) (μ : Fin (m + 2) → I → ℤ) (s : kˣ)
    (R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V) : Prop where
  commute_E : ∀ i, Commute R.toLinearMap (squareE D hζ V i)
  commute_F : ∀ i, Commute R.toLinearMap (squareF D hζ V i)
  commute_K : ∀ γ, Commute R.toLinearMap (squareK D hζ V γ)
  top : ∀ y, R (e 0 ⊗ₜ e y) = topScalar D s μ y • (e y ⊗ₜ e 0)

include h

/-- Linear maps out of `V ⊗ M` that commute with the `F i` are determined on `e 0 ⊗ M`. -/
lemma IsVectorBasis.ext_of_top {M P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup P]
    [Module k P] {T T' : V ⊗[k] M →ₗ[k] P} (G : I → M →ₗ[k] M) (f : I → P →ₗ[k] P)
    (hT : ∀ i, T ∘ₗ ((genericAction D hζ V (QuantumGroup.F i)).rTensor M +
      TensorProduct.map (genericAction D hζ V (QuantumGroup.K (-single i 1))) (G i)) = f i ∘ₗ T)
    (hT' : ∀ i, T' ∘ₗ ((genericAction D hζ V (QuantumGroup.F i)).rTensor M +
      TensorProduct.map (genericAction D hζ V (QuantumGroup.K (-single i 1))) (G i)) = f i ∘ₗ T')
    (h0 : ∀ w, T (e 0 ⊗ₜ w) = T' (e 0 ⊗ₜ w)) : T = T' := by
  refine TensorProduct.ext' fun v w => ?_
  suffices hx : ∀ x w, T (e x ⊗ₜ w) = T' (e x ⊗ₜ w) by
    rw [← e.sum_repr v]
    simp only [sum_tmul, ← smul_tmul', map_sum, map_smul, hx]
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro w
    rcases eq_or_ne x 0 with rfl | hx
    · exact h0 w
    · obtain ⟨i, b, hb, t, ht, hF⟩ := h.lowering x hx
      rw [← genericAction_F hζ] at hF
      have e1 := LinearMap.congr_fun (hT i) (e b ⊗ₜ w)
      have e2 := LinearMap.congr_fun (hT' i) (e b ⊗ₜ w)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
        TensorProduct.map_tmul, hF, h.K_basis hζ, ← smul_tmul', map_add, map_smul,
        ih b hb] at e1 e2
      refine smul_right_injective P ht ?_
      exact add_right_cancel (e1.trans e2.symm)

/-- An endomorphism that commutes with the `F i` is the scalar it is at the top. -/
lemma IsVectorBasis.eq_smul_of_top (f : Module.End k V) {γ : k} (h0 : f (e 0) = γ • e 0)
    (hf : ∀ i v, f (genericAction D hζ V (QuantumGroup.F i) v) =
      genericAction D hζ V (QuantumGroup.F i) (f v)) : f = γ • 1 := by
  refine e.ext fun x => ?_
  rw [LinearMap.smul_apply, Module.End.one_apply]
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · exact h0
    · obtain ⟨i, b, hb, t, ht, hF⟩ := h.lowering x hx
      rw [← genericAction_F hζ] at hF
      have e1 := hf i (e b)
      rw [ih b hb, map_smul, hF, map_smul, smul_comm] at e1
      exact smul_right_injective V ht e1

lemma IsVectorBasis.topScalar_zero : topScalar D s μ 0 = (q : k) := by
  rw [topScalar, h.top_exponent]

lemma IsVectorBasis.topScalar_last : topScalar D s μ (Fin.last (m + 1)) = ((q⁻¹ : kˣ) : k) := by
  have hz : D.weightExponent (μ 0) (-μ 0) = -D.weightExponent (μ 0) (μ 0) := by
    have h0 := D.weightExponent_add_right (μ 0) (μ 0) (-μ 0)
    rw [add_neg_cancel, show D.weightExponent (μ 0) 0 = 0 by
      simpa using D.weightExponent_add_right (μ 0) 0 0] at h0
    omega
  rw [topScalar, ← Fin.rev_zero, h.weight_rev, hz, mul_neg, zpow_neg, h.top_exponent]

variable (hD : D.IsFiniteType) (hs : s ^ D.weightDenominator = ζ)

omit h [CharZero k] [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] in
include hD hs in
lemma topScalar_lower {i : I} {x b : Fin (m + 2)}
    (hw : μ x = μ b - D.weightLattice.rootHom (single i 1)) :
    topScalar D s μ x = ((ζ ^ (-((D.d i : ℤ) * μ 0 i)) : kˣ) : k) * topScalar D s μ b := by
  have hb : μ b = μ x + D.weightLattice.rootHom (single i 1) := by rw [hw, sub_add_cancel]
  rw [topScalar, topScalar, ← Units.val_mul, hb, D.weightExponent_add_right, mul_add,
    hD.gcd_mul_weightExponent_root]
  congr 1
  rw [zpow_add, zpow_mul s (D.weightDenominator : ℤ), zpow_natCast, hs, zpow_neg,
    mul_comm (s ^ _), inv_mul_cancel_left]

variable {R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V} (hR : IsVectorBraiding D hζ e μ s R)

include hD hs hR in
/-- The component at the top of the braiding of two basis vectors. -/
lemma IsVectorBasis.slice_braiding (x y : Fin (m + 2)) :
    slice e 0 (R (e x ⊗ₜ e y)) = if y = 0 then topScalar D s μ x • e x else 0 := by
  induction x using WellFoundedLT.induction generalizing y with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hR.top, map_smul, slice_tmul, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with hy
      · rw [hy, one_smul]
      · rw [zero_smul, smul_zero]
    · obtain ⟨i, b, hb, t, ht, hF⟩ := h.lowering x hx
      have hw := h.weight_of_lowering hζ ht hF
      rw [← genericAction_F hζ] at hF
      have hF0 : ∀ z, e.repr (genericAction D hζ V (QuantumGroup.F i) (e z)) 0 = 0 := fun z =>
        not_not.1 fun hne => h.weight_ne_add_root hζ hD i z (by
          rw [h.F_weight hζ hne, sub_add_cancel])
      have hz : slice e 0 (R (e b ⊗ₜ genericAction D hζ V (QuantumGroup.F i) (e y))) = 0 := by
        rw [← e.sum_repr (genericAction D hζ V (QuantumGroup.F i) (e y)), tmul_sum, map_sum,
          map_sum]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [tmul_smul, map_smul, map_smul, ih b hb]
        split_ifs with hz
        · rw [hz, hF0, zero_smul]
        · rw [smul_zero]
      have e1 := congrArg (slice e 0) (LinearMap.congr_fun (hR.commute_F i).eq (e b ⊗ₜ e y))
      simp only [Module.End.mul_apply, LinearEquiv.coe_coe] at e1
      rw [h.slice_squareF hζ, ih b hb y, Finset.sum_eq_zero (fun z _ => by rw [hF0, zero_smul]),
        zero_add, squareF] at e1
      simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul, hF,
        h.K_basis hζ, ← smul_tmul', map_add, map_smul, hz, smul_zero, add_zero] at e1
      refine smul_right_injective V ht (e1.trans ?_)
      split_ifs with hy
      · rw [map_smul, hF, topScalar_lower hD hs hw]
        module
      · simp

include hR in
/-- A singular vector of known component at the top is an eigenvector. -/
lemma IsVectorBasis.braiding_eq_smul {u : V ⊗[k] V} {r : k}
    (hu : ∀ i, squareE D hζ V i u = 0) (h0 : slice e 0 (R u) = r • slice e 0 u) : R u = r • u := by
  have hsing : ∀ i, squareE D hζ V i (R u - r • u) = 0 := fun i => by
    have e1 := LinearMap.congr_fun (hR.commute_E i).eq u
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe] at e1
    rw [map_sub, map_smul, hu, smul_zero, sub_zero, ← e1, hu, map_zero]
  exact sub_eq_zero.1 (h.eq_zero_of_singular hζ hsing (by rw [map_sub, map_smul, h0, sub_self]))

variable {hζ} (hc : IsCup D hζ e ε c)

omit h [CharZero k] in
/-- The form of the invariant vector is its value `∑ c_b / c_rev b`. -/
lemma capForm_cupVector : capForm e c (cupVector e c) = ∑ b, c b / c b.rev := by
  simp [cupVector, capForm_tmul, div_eq_mul_inv]

omit [Fintype I] h in
include hc in
lemma IsCup.trace_pivot :
    LinearMap.trace k V (DistribSMul.toLinearMap k V (pivotalElement D ζ)) =
      (ε : k) * ∑ b, c b / c b.rev := by
  rw [LinearMap.trace_eq_matrix_trace k e, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, DistribSMul.toLinearMap_apply, hc.pivot]
  simp

omit hζ in
lemma IsVectorBasis.sign_mul_self : (ε : k) * ε = 1 := by
  rcases h.sign with rfl | rfl <;> simp

omit h [Fintype I] in
lemma capForm_squareK (hw : ∀ a, μ a.rev = -μ a)
    (hmem : ∀ a, e a ∈ weightSpace D ζ V (μ a)) (γ : I →₀ ℤ) :
    capForm e c ∘ₗ squareK D hζ V γ = capForm e c ∧
      squareK D hζ V γ (cupVector e c) = cupVector e c := by
  have hsum : ∀ a, D.weightPairing (μ a) γ + D.weightPairing (μ a.rev) γ = 0 := fun a => by
    rw [hw, show -μ a = (-1 : ℤ) • μ a by simp, D.weightPairing_smul]
    ring
  constructor
  · refine (e.tensorProduct e).ext fun ⟨a, b⟩ => ?_
    simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, squareK,
      TensorProduct.map_tmul, genericAction_K_apply hζ (hmem _), smul_tmul_smul, map_smul,
      capForm_tmul]
    split_ifs with hb
    · rw [hb, ← Units.val_mul, ← zpow_add, hsum]
      simp
    · simp
  · simp only [cupVector, map_sum, map_smul, squareK, TensorProduct.map_tmul,
      genericAction_K_apply hζ (hmem _), smul_tmul_smul, ← Units.val_mul, ← zpow_add, hsum]
    simp

include hD hc in
lemma IsVectorBasis.capCup_commute (i : I) :
    Commute (capCup e c) (squareE D hζ V i) ∧ Commute (capCup e c) (squareF D hζ V i) ∧
      ∀ γ, Commute (capCup e c) (squareK D hζ V γ) := by
  refine ⟨LinearMap.ext fun u => ?_, LinearMap.ext fun u => ?_, fun γ => LinearMap.ext fun u => ?_⟩
  · have hE : squareE D hζ V i (cupVector e c) = 0 := hc.E_eq_zero i
    simp [capCup, hE, ← LinearMap.comp_apply, hc.cap_squareE hζ h hD i]
  · have hF : squareF D hζ V i (cupVector e c) = 0 := hc.F_eq_zero i
    simp [capCup, hF, ← LinearMap.comp_apply, hc.cap_squareF hζ h hD i]
  · obtain ⟨h1, h2⟩ := capForm_squareK (hζ := hζ) (c := c) h.weight_rev h.mem γ
    have h1' := LinearMap.congr_fun h1 u
    rw [LinearMap.comp_apply] at h1'
    simp [capCup, h2, h1']

include hD hs hR in
/-- The braiding on the singular vector below the top. -/
lemma IsVectorBasis.braiding_middle {a : Fin (m + 2)} {i : I} {t : k} (ht : t ≠ 0)
    (hal : a ≠ Fin.last (m + 1))
    (hF : genericAction D hζ V (QuantumGroup.F i) (e 0) = t • e a) :
    R (e 0 ⊗ₜ e a - ((ζ ^ (-((D.d i : ℤ) * μ 0 i)) : kˣ) : k) • (e a ⊗ₜ e 0)) =
      (-((q⁻¹ : kˣ) : k)) •
        (e 0 ⊗ₜ e a - ((ζ ^ (-((D.d i : ℤ) * μ 0 i)) : kˣ) : k) • (e a ⊗ₜ e 0)) ∧
    capForm e c (e 0 ⊗ₜ e a - ((ζ ^ (-((D.d i : ℤ) * μ 0 i)) : kˣ) : k) • (e a ⊗ₜ e 0)) = 0 := by
  rw [genericAction_F] at hF
  obtain ⟨hexp, hq⟩ := h.middle a i t ht hal hF
  have hw := h.weight_of_lowering hζ ht hF
  have hne : a ≠ 0 := fun ha => by
    rw [ha, eq_sub_iff_add_eq, add_eq_left] at hw
    exact Finsupp.single_ne_zero.2 one_ne_zero (hD.eq_zero_of_rootHom_eq_zero hw)
  have hq' : ((ζ ^ (-((D.d i : ℤ) * μ 0 i)) : kˣ) : k) = ((q⁻¹ : kˣ) : k) := by
    rw [zpow_neg, zpow_mul, zpow_natCast, hq]
  have hp : topScalar D s μ a = 1 := by simp [topScalar, hexp]
  -- `E j` sends `e a` to a multiple of the top, which is zero for `j ≠ i`
  have hEa : ∀ j, ∃ r : k, genericAction D hζ V (QuantumGroup.E j) (e a) = r • e 0 ∧
      (j ≠ i → r = 0) := fun j => by
    have hcoef : ∀ x, e.repr (genericAction D hζ V (QuantumGroup.E j) (e a)) x ≠ 0 →
        x = 0 ∧ j = i := fun x hx => by
      have hwx := h.E_weight hζ hx
      obtain ⟨n, hn, hn'⟩ := h.exists_weight_eq hζ x
      have hroot : n + single j 1 = single i 1 := hD.rootHom_injective (by
        rw [map_add]
        rw [hn', hw] at hwx
        linear_combination (norm := module) -hwx)
      have hji : j = i := by
        by_contra hji
        have hj := DFunLike.congr_fun hroot j
        have hnj : 0 ≤ n j := hn j
        simp [Ne.symm hji] at hj
        omega
      subst hji
      rw [add_eq_right] at hroot
      exact ⟨h.injective (by rw [hn', hroot, map_zero, sub_zero]), rfl⟩
    refine ⟨e.repr (genericAction D hζ V (QuantumGroup.E j) (e a)) 0, ?_,
      fun hji => not_not.1 fun hne => hji (hcoef 0 hne).2⟩
    conv_lhs => rw [← e.sum_repr (genericAction D hζ V (QuantumGroup.E j) (e a))]
    exact Finset.sum_eq_single 0
      (fun x _ hx => by rw [not_not.1 fun hne => hx (hcoef x hne).1, zero_smul]) (by simp)
  refine ⟨h.braiding_eq_smul hζ hR (fun j => ?_) ?_, ?_⟩
  · obtain ⟨r, hr, hr0⟩ := hEa j
    simp only [squareE, LinearMap.add_apply, map_sub, map_smul, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, hr, h.K_basis hζ, ← smul_tmul', tmul_smul,
      show genericAction D hζ V (QuantumGroup.E j) (e (0 : Fin _)) = 0 by
        rw [genericAction_E]; exact h.highest j, zero_tmul, tmul_zero]
    rcases eq_or_ne j i with rfl | hji
    · simp only [D.weightPairing_single, one_mul]
      rw [smul_zero, zero_add, add_zero, smul_smul,
        ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul, sub_self]
    · simp [hr0 hji]
  · simp only [map_sub, map_smul, h.slice_braiding hζ hD hs hR, slice_tmul, if_true, if_neg hne,
      Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm,
      zero_smul, smul_zero, hp, hq']
    module
  · have h2 : ¬(0 : Fin (m + 2)) = a.rev := fun e' => hal (by
      rw [← Fin.rev_rev a, ← e', Fin.rev_zero])
    simp [capForm_tmul, hal, h2]

include hD hs hR hc in
/-- The invariant vector is an eigenvector of the braiding. -/
lemma IsVectorBasis.braiding_cup :
    R (cupVector e c) = (((ε * A)⁻¹ : kˣ) : k) • cupVector e c := by
  refine h.braiding_eq_smul hζ hR hc.E_eq_zero ?_
  rw [slice_cupVector, cupVector, map_sum, map_sum,
    Finset.sum_eq_single (Fin.last (m + 1)) (fun b _ hb => ?_) (by simp)]
  · rw [map_smul, map_smul, h.slice_braiding hζ hD hs hR, Fin.rev_last, if_pos rfl,
      h.topScalar_last, Fin.rev_zero, smul_smul, smul_smul]
    congr 1
    obtain ⟨p, hp, hpe⟩ := h.pivot_top
    have hP := hc.height_eq hζ h (0 : Fin (m + 2))
    have hpp : ((ζ ^ height D μ 0 : kˣ) : k) = p := by
      have := congrArg (fun v => e.repr v 0) ((h.pivot_basis hζ 0).symm.trans hpe)
      simpa using this
    rw [hpp, Fin.rev_zero] at hP
    rw [← hp]
    push_cast [mul_inv_rev]
    have := hc.ne_zero (Fin.last (m + 1))
    have := hc.ne_zero 0
    field_simp at hP ⊢
    linear_combination -(ε : k) * hP + c 0 * h.sign_mul_self
  · rw [map_smul, map_smul, h.slice_braiding hζ hD hs hR,
      if_neg (fun e' => hb (by rw [← Fin.rev_rev b, e', Fin.rev_zero])), smul_zero]

variable (hdim : LinearMap.trace k V (DistribSMul.toLinearMap k V (pivotalElement D ζ)) ≠ 0)

include hD hs hR hc hdim in
/-- The skein relation of the braiding. -/
lemma IsVectorBasis.skein :
    R.toLinearMap - R.symm.toLinearMap = ((q : k) - ↑q⁻¹) • (1 - capCup e c) := by
  rw [← sub_eq_zero]
  have hsym : ∀ {T : Module.End k (V ⊗[k] V)}, Commute R.toLinearMap T →
      Commute R.symm.toLinearMap T := fun {T} hT => by
    refine LinearMap.ext fun u => R.injective ?_
    have := LinearMap.congr_fun hT.eq (R.symm u)
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm
  have hcom : ∀ {T : Module.End k (V ⊗[k] V)}, Commute R.toLinearMap T → Commute (capCup e c) T →
      Commute (R.toLinearMap - R.symm.toLinearMap - ((q : k) - ↑q⁻¹) • (1 - capCup e c)) T :=
    fun hT hT' => (hT.sub_left (hsym hT)).sub_left
      (((Commute.one_left _).sub_left hT').smul_left _)
  have eig : ∀ {u : V ⊗[k] V} {r : k}, r ≠ 0 → R u = r • u → R.symm u = r⁻¹ • u :=
    fun {u r} hr hu => R.injective (by
      rw [LinearEquiv.apply_symm_apply, map_smul, hu, smul_smul, inv_mul_cancel₀ hr, one_smul])
  refine hc.eq_zero_of_commute hζ h hD _
    (fun i => hcom (hR.commute_E i) (h.capCup_commute hD hc i).1)
    (fun i => hcom (hR.commute_F i) (h.capCup_commute hD hc i).2.1)
    (fun γ => hcom (hR.commute_K γ) ?_) ?_ ?_ (fun a i t ht hal hF => ?_) ?_
  · refine LinearMap.ext fun u => ?_
    obtain ⟨h1, h2⟩ := capForm_squareK (hζ := hζ) (c := c) h.weight_rev h.mem γ
    have h1' := LinearMap.congr_fun h1 u
    rw [LinearMap.comp_apply] at h1'
    simp [capCup, h2, h1']
  · rw [hc.trace_pivot] at hdim
    exact right_ne_zero_of_mul hdim
  · have h00 : R (e 0 ⊗ₜ e 0) = (q : k) • (e 0 ⊗ₜ e 0) := by rw [hR.top, h.topScalar_zero]
    simp [capCup, capForm_tmul, h00, eig (Units.ne_zero q) h00, ← Units.val_inv_eq_inv_val,
      sub_smul]
  · obtain ⟨h1, h2⟩ := h.braiding_middle hD hs hR (c := c) ht hal hF
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
      Module.End.one_apply, capCup, LinearMap.smulRight_apply, h2, h1,
      eig (neg_ne_zero.2 (Units.ne_zero _)) h1, Units.val_inv_eq_inv_val, inv_neg, inv_inv]
    module
  · have h1 := h.braiding_cup hD hs hR hc
    have hz := h.qdim
    rw [hc.trace_pivot] at hz
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
      Module.End.one_apply, capCup, LinearMap.smulRight_apply, capForm_cupVector, h1,
      eig (Units.ne_zero _) h1]
    match_scalars
    push_cast [mul_inv_rev] at hz ⊢
    have hε := h.sign_mul_self
    have hε' : ((ε : k))⁻¹ = ε := inv_eq_of_mul_eq_one_right hε
    simp only [inv_inv, hε']
    linear_combination ((ε : k)) * hz +
      ((q : k) - (q : k)⁻¹) * (1 - ∑ b, c b / c b.rev) * hε

include hD hs hR hc in
lemma IsVectorBasis.braiding_capCup :
    R.toLinearMap * capCup e c = (((ε * A)⁻¹ : kˣ) : k) • capCup e c :=
  LinearMap.ext fun u => by
    simp [capCup, h.braiding_cup hD hs hR hc, smul_smul, mul_comm]

omit h [CharZero k] in
/-- The rank one map on the first two factors, in terms of the contraction with the form. -/
lemma capCup_rTensor (w : (V ⊗[k] V) ⊗[k] V) :
    (capCup e c).rTensor V w =
      cupVector e c ⊗ₜ TensorProduct.lid k V ((capForm e c).rTensor V w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [capCup, smul_tmul]
  | add a b ha hb => simp only [map_add, tmul_add, ha, hb]

/-- The contraction `(cap ⊗ 1) (1 ⊗ X) (cup ⊗ 1)`. -/
def middleContraction (e : Module.Basis (Fin (m + 2)) k V) (c : Fin (m + 2) → k)
    (X : Module.End k (V ⊗[k] V)) : Module.End k V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ (capForm e c).rTensor V ∘ₗ
    (TensorProduct.assoc k V V V).symm.toLinearMap ∘ₗ X.lTensor V ∘ₗ
      (TensorProduct.assoc k V V V).toLinearMap ∘ₗ TensorProduct.mk k _ V (cupVector e c)

/-- The contraction `(1 ⊗ cap) (X ⊗ 1) (1 ⊗ cup)`. -/
def rightContraction (e : Module.Basis (Fin (m + 2)) k V) (c : Fin (m + 2) → k)
    (X : Module.End k (V ⊗[k] V)) : Module.End k V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ (capForm e c).lTensor V ∘ₗ
    (TensorProduct.assoc k V V V).toLinearMap ∘ₗ X.rTensor V ∘ₗ
      (TensorProduct.assoc k V V V).symm.toLinearMap ∘ₗ
        (TensorProduct.mk k V _).flip (cupVector e c)

include hD hc in
lemma IsVectorBasis.middleContraction_F {X : Module.End k (V ⊗[k] V)}
    (hX : ∀ i, Commute X (squareF D hζ V i)) (i : I) (v : V) :
    middleContraction e c X (genericAction D hζ V (QuantumGroup.F i) v) =
      genericAction D hζ V (QuantumGroup.F i) (middleContraction e c X v) := by
  have hcup : cupVector e c ⊗ₜ genericAction D hζ V (QuantumGroup.F i) v =
      cubeF D hζ V i (cupVector e c ⊗ₜ v) := by
    simp [cubeF, show squareF D hζ V i (cupVector e c) = 0 from hc.F_eq_zero i,
      (capForm_squareK (hζ := hζ) (c := c) h.weight_rev h.mem _).2]
  have hmid : ∀ w, X.lTensor V (cubeF' D hζ V i w) = cubeF' D hζ V i (X.lTensor V w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a u =>
      have := LinearMap.congr_fun (hX i).eq u
      simp only [Module.End.mul_apply] at this
      simp [cubeF', this]
  have hcap : ∀ w, TensorProduct.lid k V ((capForm e c).rTensor V (cubeF D hζ V i w)) =
      genericAction D hζ V (QuantumGroup.F i)
        (TensorProduct.lid k V ((capForm e c).rTensor V w)) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul u a =>
      have h1 := LinearMap.congr_fun (hc.cap_squareF hζ h hD i) u
      have h2 := LinearMap.congr_fun (capForm_squareK (hζ := hζ) (c := c)
        h.weight_rev h.mem (-single i 1)).1 u
      simp only [LinearMap.comp_apply] at h1 h2
      simp [cubeF, h1, h2]
  simp only [middleContraction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.mk_apply, hcup, assoc_cubeF, hmid, assoc_symm_cubeF', hcap]

include hD hc in
lemma IsVectorBasis.rightContraction_F {X : Module.End k (V ⊗[k] V)}
    (hX : ∀ i, Commute X (squareF D hζ V i)) (hXK : ∀ γ, Commute X (squareK D hζ V γ)) (i : I)
    (v : V) :
    rightContraction e c X (genericAction D hζ V (QuantumGroup.F i) v) =
      genericAction D hζ V (QuantumGroup.F i) (rightContraction e c X v) := by
  have hcup : genericAction D hζ V (QuantumGroup.F i) v ⊗ₜ cupVector e c =
      cubeF' D hζ V i (v ⊗ₜ cupVector e c) := by
    simp [cubeF', show squareF D hζ V i (cupVector e c) = 0 from hc.F_eq_zero i]
  have hmid : ∀ w, X.rTensor V (cubeF D hζ V i w) = cubeF D hζ V i (X.rTensor V w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul u a =>
      have h1 := LinearMap.congr_fun (hX i).eq u
      have h2 := LinearMap.congr_fun (hXK (-single i 1)).eq u
      simp only [Module.End.mul_apply] at h1 h2
      simp [cubeF, h1, h2]
  have hcap : ∀ w, TensorProduct.rid k V ((capForm e c).lTensor V (cubeF' D hζ V i w)) =
      genericAction D hζ V (QuantumGroup.F i)
        (TensorProduct.rid k V ((capForm e c).lTensor V w)) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a u =>
      have h1 := LinearMap.congr_fun (hc.cap_squareF hζ h hD i) u
      simp only [LinearMap.comp_apply] at h1
      simp [cubeF', h1]
  simp only [rightContraction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.flip_apply, TensorProduct.mk_apply, hcup, assoc_symm_cubeF', hmid, assoc_cubeF, hcap]

omit h [CharZero k] in
lemma capForm_rTensor_assoc_symm (x : Fin (m + 2)) (u : V ⊗[k] V) :
    TensorProduct.lid k V
      ((capForm e c).rTensor V ((TensorProduct.assoc k V V V).symm (e x ⊗ₜ u))) =
        (c x.rev)⁻¹ • slice e x.rev u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [capForm_tmul_right, smul_smul, mul_comm]
  | add a b ha hb => simp only [tmul_add, map_add, smul_add, ha, hb]

include hc in
omit h [Fintype I] in
/-- The partial trace against the pivot is the contraction on the right. -/
lemma IsCup.partialTrace_eq [Module.Free k V] [Module.Finite k V]
    (X : Module.End k (V ⊗[k] V)) {M : Module.End k V}
    (hM : ∀ v, M v = pivotalElement D ζ • v) :
    partialTraceRight (X ∘ₗ M.lTensor V) = (ε : k) • rightContraction e c X := by
  have hP : ∀ (G : Module.End k (V ⊗[k] V)) (v : V),
      partialTraceRight G v = ∑ b, TensorProduct.rid k V ((e.coord b).lTensor V (G (v ⊗ₜ e b))) :=
    fun G v => by
    induction G using endTensor_induction with
    | map p q =>
      rw [partialTraceRight_map, LinearMap.smul_apply, LinearMap.trace_eq_matrix_trace k e,
        Matrix.trace, Finset.sum_smul]
      simp [LinearMap.toMatrix_apply]
    | add f g hf hg => simp [map_add, Finset.sum_add_distrib, hf, hg]
    | zero => simp
  refine LinearMap.ext fun v => ?_
  rw [hP, LinearMap.smul_apply, rightContraction]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
    cupVector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.mk_apply,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hM, hc.pivot,
    tmul_smul,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  generalize X (v ⊗ₜ e b) = u
  have hu : TensorProduct.rid k V ((capForm e c).lTensor V
      (TensorProduct.assoc k V V V (u ⊗ₜ e b.rev))) =
        (c b.rev)⁻¹ • TensorProduct.rid k V ((e.coord b).lTensor V u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' => simp [capForm_tmul_left, smul_smul, mul_comm]
    | add p r hp hr => simp only [add_tmul, map_add, smul_add, hp, hr]
  rw [hu, smul_smul, div_eq_mul_inv, mul_assoc]

include hD hs hR hc hdim in
/-- The braiding contracted in the middle is the twist times one. -/
lemma IsVectorBasis.middleContraction_braiding :
    middleContraction e c R.toLinearMap = (((ε * A : kˣ)) : k) • 1 := by
  refine h.eq_smul_of_top hζ _ ?_ (fun i => h.middleContraction_F hD hc hR.commute_F i)
  have hsk := h.skein hD hs hR hc hdim
  have hcomp : ∀ y, slice e y (R (e y ⊗ₜ e 0)) =
      ((if y = 0 then ((q⁻¹ : kˣ) : k) else 0) + ((q : k) - ↑q⁻¹) *
        (1 - if y = Fin.last (m + 1) then c y / c y.rev else 0)) • e 0 := by
    intro y
    have e1 := LinearMap.congr_fun hsk (e y ⊗ₜ e 0)
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, sub_eq_iff_eq_add, LinearMap.smul_apply,
      Module.End.one_apply, capCup, LinearMap.smulRight_apply, capForm_tmul] at e1
    have hinv : R.symm (e y ⊗ₜ e 0) = (topScalar D s μ y)⁻¹ • (e 0 ⊗ₜ e y) := R.injective (by
      rw [LinearEquiv.apply_symm_apply, map_smul, hR.top, smul_smul,
        inv_mul_cancel₀ (topScalar_ne_zero s μ y), one_smul])
    rw [e1, hinv, map_add, map_smul, map_smul, map_sub, map_smul, slice_cupVector, slice_tmul,
      slice_tmul, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_apply]
    rcases eq_or_ne y 0 with rfl | hy
    · rw [if_pos rfl, h.topScalar_zero, ← Units.val_inv_eq_inv_val]
      simp [Fin.rev_zero]
      module
    · rw [if_neg hy, if_neg hy.symm, zero_smul, smul_zero]
      rcases eq_or_ne y (Fin.last (m + 1)) with rfl | hl
      · simp [Fin.rev_last, smul_smul, div_eq_mul_inv, mul_comm, sub_smul, mul_sub]
        module
      · have : ¬(0 : Fin (m + 2)) = y.rev := fun e' => hl (by
          rw [← Fin.rev_rev y, ← e', Fin.rev_zero])
        simp [hl, this, smul_smul]
  have hsum : middleContraction e c R.toLinearMap (e 0) =
      ∑ b, (c b / c b.rev) • slice e b.rev (R (e b.rev ⊗ₜ e 0)) := by
    simp only [middleContraction, LinearMap.comp_apply, LinearEquiv.coe_coe,
      cupVector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      TensorProduct.mk_apply,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, capForm_rTensor_assoc_symm, smul_smul,
      div_eq_mul_inv]
  rw [hsum]
  simp only [hcomp, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_ite, mul_zero]
  have e0 : ∀ (z : Fin (m + 2)) (f : Fin (m + 2) → k),
      ∑ b, (if b.rev = z then f b else 0) = f z.rev := fun z f => by
    rw [Finset.sum_eq_single z.rev (fun b _ hb => if_neg fun e' => hb (by rw [← e', Fin.rev_rev]))
      (by simp), if_pos (Fin.rev_rev z)]
  rw [e0, e0, ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [Fin.rev_zero, Fin.rev_last]
  obtain ⟨p, hp, hpe⟩ := h.pivot_top
  have hP := hc.height_eq hζ h (0 : Fin (m + 2))
  have hpp : ((ζ ^ height D μ 0 : kˣ) : k) = p := by
    have := congrArg (fun v => e.repr v 0) ((h.pivot_basis hζ 0).symm.trans hpe)
    simpa using this
  rw [hpp, Fin.rev_zero] at hP
  have hz := h.qdim
  rw [hc.trace_pivot] at hz
  have hε := h.sign_mul_self
  rw [← hp] at hz ⊢
  push_cast [mul_inv_rev] at hz ⊢
  generalize ∑ b, c b / c b.rev = δ at hz ⊢
  have hlast : c (Fin.last (m + 1)) / c 0 = (ε : k) * (p : k)⁻¹ := by
    have := hc.ne_zero (Fin.last (m + 1))
    have := hc.ne_zero 0
    rw [← hP]
    field_simp
  have hone : c (Fin.last (m + 1)) / c 0 * (c 0 / c (Fin.last (m + 1))) = 1 := by
    have := hc.ne_zero (Fin.last (m + 1))
    have := hc.ne_zero 0
    field_simp
  have hone' : c 0 / c (Fin.last (m + 1)) * (c (Fin.last (m + 1)) / c 0) = 1 := by
    rwa [mul_comm]
  linear_combination ((ε : k)) * hz + (((q : k) - (q : k)⁻¹) * (1 - δ)) * hε +
    ((q : k)⁻¹) * hlast + (-((q : k) - (q : k)⁻¹)) * hone'

include hD hs hR hc hdim in
/-- The Kauffman relation of the braiding and the rank one map. -/
lemma IsVectorBasis.capCup_braiding_capCup :
    (capCup e c).rTensor V *
        (TensorProduct.assoc k V V V).symm.conj (R.toLinearMap.lTensor V) *
          (capCup e c).rTensor V = ((ε * A : kˣ) : k) • (capCup e c).rTensor V := by
  refine TensorProduct.ext' fun u v => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm, LinearMap.rTensor_tmul, capCup_rTensor]
  simp only [capCup, LinearMap.smulRight_apply, ← smul_tmul', map_smul, tmul_smul]
  have := LinearMap.congr_fun (h.middleContraction_braiding hD hs hR hc hdim) v
  simp only [middleContraction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.mk_apply, LinearMap.smul_apply, Module.End.one_apply] at this
  rw [this, tmul_smul, smul_comm]

include hD hs hR hc hdim in
/-- The partial traces of the braiding against the pivot are the twist and its inverse. -/
lemma IsVectorBasis.partialTrace_braiding [Module.Free k V] [Module.Finite k V]
    {M : Module.End k V} (hM : ∀ v, M v = pivotalElement D ζ • v) :
    partialTraceRight (R.toLinearMap ∘ₗ M.lTensor V) = (A : k) • (1 : Module.End k V) ∧
      partialTraceRight (R.symm.toLinearMap ∘ₗ M.lTensor V) =
        ((A⁻¹ : kˣ) : k) • (1 : Module.End k V) := by
  have hε := h.sign_mul_self
  have hf : ∀ {X : Module.End k (V ⊗[k] V)}, (∀ i, Commute X (squareF D hζ V i)) →
      (∀ γ, Commute X (squareK D hζ V γ)) → ∀ {γ : k},
        partialTraceRight (X ∘ₗ M.lTensor V) (e 0) = γ • e 0 →
          partialTraceRight (X ∘ₗ M.lTensor V) = γ • (1 : Module.End k V) := by
    intro X hX hXK γ h0
    rw [hc.partialTrace_eq X hM] at h0 ⊢
    exact h.eq_smul_of_top hζ _ h0 fun i v => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
        h.rightContraction_F hD hc hX hXK]
  have hsum : ∀ X : Module.End k (V ⊗[k] V), partialTraceRight (X ∘ₗ M.lTensor V) (e 0) =
      ∑ b, (c b / c b.rev * (ε : k)) •
        TensorProduct.rid k V ((e.coord b).lTensor V (X (e 0 ⊗ₜ e b))) := fun X => by
    rw [hc.partialTrace_eq X hM, LinearMap.smul_apply, rightContraction]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
      cupVector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      TensorProduct.mk_apply, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    generalize X (e 0 ⊗ₜ e b) = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' =>
      simp [capForm_tmul_left, smul_smul, div_eq_mul_inv]
      module
    | add p r hp hr => simp only [add_tmul, map_add, smul_add, hp, hr]
  obtain ⟨p, hp, hpe⟩ := h.pivot_top
  have hP := hc.height_eq hζ h (0 : Fin (m + 2))
  have hpp : ((ζ ^ height D μ 0 : kˣ) : k) = p := by
    have := congrArg (fun v => e.repr v 0) ((h.pivot_basis hζ 0).symm.trans hpe)
    simpa using this
  rw [hpp, Fin.rev_zero] at hP
  have hval : partialTraceRight (R.toLinearMap ∘ₗ M.lTensor V) (e 0) = (A : k) • e 0 := by
    rw [hsum, Finset.sum_eq_single 0 (fun b _ hb => ?_) (by simp)]
    · rw [LinearEquiv.coe_coe, hR.top, h.topScalar_zero, map_smul, map_smul,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Fin.rev_zero, ← hp, smul_smul, smul_smul]
      congr 1
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      push_cast
      rw [← hP]
      ring
    · simp [hR.top, Finsupp.single_eq_of_ne hb]
  have h1 := hf hR.commute_F hR.commute_K hval
  refine ⟨h1, ?_⟩
  have hsk := h.skein hD hs hR hc hdim
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_comm] at hsk
  have hsym : ∀ {T : Module.End k (V ⊗[k] V)}, Commute R.toLinearMap T → Commute (capCup e c) T →
      Commute R.symm.toLinearMap T := fun hT hT' => by
    rw [hsk]
    exact hT.sub_left (((Commute.one_left _).sub_left hT').smul_left _)
  have hK : ∀ γ, Commute (capCup e c) (squareK D hζ V γ) := fun γ => by
    refine LinearMap.ext fun u => ?_
    obtain ⟨h2, h3⟩ := capForm_squareK (hζ := hζ) (c := c) h.weight_rev h.mem γ
    have h2' := LinearMap.congr_fun h2 u
    rw [LinearMap.comp_apply] at h2'
    simp [capCup, h3, h2']
  refine hf (fun i => hsym (hR.commute_F i) (h.capCup_commute hD hc i).2.1)
    (fun γ => hsym (hR.commute_K γ) (hK γ)) ?_
  rw [hsk, LinearMap.sub_comp, map_sub, LinearMap.sub_apply, hval, LinearMap.smul_comp,
    map_smul, LinearMap.smul_apply, hsum]
  have hterm : ∀ b, TensorProduct.rid k V ((e.coord b).lTensor V
      ((1 - capCup e c : Module.End k (V ⊗[k] V)) (e 0 ⊗ₜ e b))) =
        (1 - if b = Fin.last (m + 1) then c 0 / c b else 0) • e 0 := fun b => by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, map_sub, capCup,
      LinearMap.smulRight_apply, capForm_tmul, Fin.rev_zero, map_smul, map_smul,
      cupVector, map_sum, map_sum, Finset.sum_eq_single b.rev (fun x _ hx => ?_) (by simp)]
    · rcases eq_or_ne b (Fin.last (m + 1)) with rfl | hb
      · simp [Fin.rev_last, smul_smul, sub_smul, div_eq_mul_inv, mul_comm]
      · simp [hb]
    · simp [Finsupp.single_eq_of_ne (fun e' : b = x.rev => hx (by rw [e', Fin.rev_rev]))]
  simp only [hterm, smul_smul, ← Finset.sum_smul, ← sub_smul]
  congr 1
  simp only [mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fin.rev_last, ← Finset.sum_mul]
  have hz := h.qdim
  rw [hc.trace_pivot] at hz
  have hone : c (Fin.last (m + 1)) / c 0 * (c 0 / c (Fin.last (m + 1))) = 1 := by
    have := hc.ne_zero (Fin.last (m + 1))
    have := hc.ne_zero 0
    field_simp
  push_cast at hz ⊢
  generalize ∑ b, c b / c b.rev = δ at hz ⊢
  linear_combination -hz + ((q : k) - (q : k)⁻¹) * (ε : k) * hone

include hR in
/-- The braid relation. -/
lemma IsVectorBasis.yangBaxter :
    R.toLinearMap.rTensor V *
        (TensorProduct.assoc k V V V).symm.conj (R.toLinearMap.lTensor V) *
          R.toLinearMap.rTensor V =
      (TensorProduct.assoc k V V V).symm.conj (R.toLinearMap.lTensor V) *
        R.toLinearMap.rTensor V *
          (TensorProduct.assoc k V V V).symm.conj (R.toLinearMap.lTensor V) := by
  set c₁ := R.toLinearMap.rTensor V with hc₁
  set c₂ := (TensorProduct.assoc k V V V).symm.conj (R.toLinearMap.lTensor V) with hc₂
  have h1 : ∀ i w, c₁ (cubeF D hζ V i w) = cubeF D hζ V i (c₁ w) := fun i w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul u a =>
      have e1 := LinearMap.congr_fun (hR.commute_F i).eq u
      have e2 := LinearMap.congr_fun (hR.commute_K (-single i 1)).eq u
      simp only [Module.End.mul_apply, LinearEquiv.coe_coe] at e1 e2
      simp [hc₁, cubeF, e1, e2]
  have h2 : ∀ i w, c₂ (cubeF D hζ V i w) = cubeF D hζ V i (c₂ w) := fun i w => by
    have hmid : ∀ w, R.toLinearMap.lTensor V (cubeF' D hζ V i w) =
        cubeF' D hζ V i (R.toLinearMap.lTensor V w) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a u =>
        have e1 := LinearMap.congr_fun (hR.commute_F i).eq u
        simp only [Module.End.mul_apply, LinearEquiv.coe_coe] at e1
        simp [cubeF', e1]
    simp only [hc₂, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, assoc_cubeF, hmid,
      assoc_symm_cubeF']
  have hkey : ∀ w : V ⊗[k] V,
      (c₁ * c₂ * c₁) ((TensorProduct.assoc k V V V).symm (e 0 ⊗ₜ w)) =
        (c₂ * c₁ * c₂) ((TensorProduct.assoc k V V V).symm (e 0 ⊗ₜ w)) := by
    suffices hb : ∀ y z, (c₁ * c₂ * c₁) ((e 0 ⊗ₜ e y) ⊗ₜ e z) =
        (c₂ * c₁ * c₂) ((e 0 ⊗ₜ e y) ⊗ₜ e z) by
      intro w
      rw [← (e.tensorProduct e).sum_repr w]
      simp only [tmul_sum, tmul_smul, map_sum, map_smul, Module.Basis.tensorProduct_apply',
        TensorProduct.assoc_symm_tmul, hb]
    intro y z
    have hstep : ∀ a b, c₂ (c₁ ((e 0 ⊗ₜ e a) ⊗ₜ e b)) =
        (topScalar D s μ a * topScalar D s μ b) • ((e a ⊗ₜ e b) ⊗ₜ e 0) := fun a b => by
      simp [hc₁, hc₂, LinearEquiv.conj_apply_apply, hR.top, smul_smul, ← smul_tmul']
    have hright : c₂ (c₁ (c₂ ((e 0 ⊗ₜ e y) ⊗ₜ e z))) =
        (topScalar D s μ y * topScalar D s μ z) • (R (e y ⊗ₜ e z) ⊗ₜ e 0) := by
      have e2 : c₂ ((e 0 ⊗ₜ e y) ⊗ₜ e z) = ∑ p : Fin (m + 2) × Fin (m + 2),
          (e.tensorProduct e).repr (R (e y ⊗ₜ e z)) p • ((e 0 ⊗ₜ e p.1) ⊗ₜ e p.2) := by
        rw [hc₂, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, TensorProduct.assoc_tmul,
          LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
        conv_lhs => rw [← (e.tensorProduct e).sum_repr (R (e y ⊗ₜ e z))]
        simp [tmul_sum, map_sum, Module.Basis.tensorProduct_apply']
      conv_rhs => rw [← (e.tensorProduct e).sum_repr (R (e y ⊗ₜ e z))]
      rw [e2]
      simp only [map_sum, map_smul, hstep, sum_tmul, Finset.smul_sum, ← smul_tmul', smul_smul,
        Module.Basis.tensorProduct_apply']
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases eq_or_ne ((e.tensorProduct e).repr (R (e y ⊗ₜ e z)) p) 0 with hp | hp
      · simp [hp]
      · -- the braiding preserves the sum of the weights
        have hsum : μ p.1 + μ p.2 = μ y + μ z := by
          funext i
          have hcoord : ((e.tensorProduct e).coord p).comp (squareK D hζ V (single i 1)) =
              ((ζ ^ ((D.d i : ℤ) * (μ p.1 i + μ p.2 i)) : kˣ) : k) •
                (e.tensorProduct e).coord p := by
            refine (e.tensorProduct e).ext fun ⟨a, b⟩ => ?_
            simp only [LinearMap.comp_apply, squareK, Module.Basis.tensorProduct_apply,
              TensorProduct.map_tmul, h.K_basis hζ, smul_tmul_smul, map_smul, ← Units.val_mul,
              ← zpow_add, LinearMap.smul_apply, D.weightPairing_single, one_mul, ← mul_add]
            rw [← Module.Basis.tensorProduct_apply, Module.Basis.coord_apply,
              Module.Basis.repr_self, Finsupp.single_apply]
            split_ifs with hab
            · rw [← hab]
            · simp
          have e3 := LinearMap.congr_fun hcoord (R (e y ⊗ₜ e z))
          have e4 := LinearMap.congr_fun (hR.commute_K (single i 1)).eq (e y ⊗ₜ e z)
          simp only [Module.End.mul_apply, LinearEquiv.coe_coe] at e4
          rw [LinearMap.comp_apply, ← e4, squareK, TensorProduct.map_tmul, h.K_basis hζ,
            h.K_basis hζ, smul_tmul_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
            smul_eq_mul, ← Units.val_mul, ← zpow_add, Module.Basis.coord_apply,
            D.weightPairing_single, D.weightPairing_single, one_mul, one_mul, ← mul_add] at e3
          have e5 := zpow_injective_of_evalLaurent hζ (Units.ext (mul_right_cancel₀ hp e3))
          exact (mul_left_cancel₀ (by exact_mod_cast (D.d_pos i).ne') e5).symm
        have hpq : topScalar D s μ p.1 * topScalar D s μ p.2 =
            topScalar D s μ y * topScalar D s μ z := by
          simp only [topScalar]
          rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, ← mul_add, ← mul_add,
            ← D.weightExponent_add_right, ← D.weightExponent_add_right, hsum]
        rw [hpq, mul_comm]
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
      hright, hstep, map_smul, hc₁, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
  refine LinearMap.ext fun w => ?_
  have := LinearMap.congr_fun (h.ext_of_top hζ (M := V ⊗[k] V)
    (T := (c₁ * c₂ * c₁) ∘ₗ (TensorProduct.assoc k V V V).symm.toLinearMap)
    (T' := (c₂ * c₁ * c₂) ∘ₗ (TensorProduct.assoc k V V V).symm.toLinearMap)
    (fun i => squareF D hζ V i) (fun i => cubeF D hζ V i)
    (fun i => LinearMap.ext fun u => by
      change (c₁ * c₂ * c₁) ((TensorProduct.assoc k V V V).symm (cubeF' D hζ V i u)) =
        cubeF D hζ V i ((c₁ * c₂ * c₁) ((TensorProduct.assoc k V V V).symm u))
      simp only [Module.End.mul_apply, assoc_symm_cubeF', h1, h2])
    (fun i => LinearMap.ext fun u => by
      change (c₂ * c₁ * c₂) ((TensorProduct.assoc k V V V).symm (cubeF' D hζ V i u)) =
        cubeF D hζ V i ((c₂ * c₁ * c₂) ((TensorProduct.assoc k V V V).symm u))
      simp only [Module.End.mul_apply, assoc_symm_cubeF', h1, h2])
    (fun w => hkey w)) (TensorProduct.assoc k V V V w)
  simpa using this

end Canon.LusztigSpecialisation

end
