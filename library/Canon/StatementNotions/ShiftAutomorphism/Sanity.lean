/-
Tests of the shift automorphisms and of the modules pulled back along them.
-/
import Canon.Lemmas.QuantumAffine.Transfer.Symmetry
import Canon.Lemmas.QuantumGroup.QuantumAffine.VectorSlThreeExample
import Canon.Lemmas.StatementNotions.MeromorphicTensor.RotatedWeights
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ShiftExamples
import Canon.Lemmas.StatementNotions.MeromorphicTensor.TwistedMaps
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Shift
import Canon.StatementNotions.ShiftAutomorphism
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Tests of the shift automorphisms

The values on the first generators and on the series, the group laws, and the effect on modules:
the evaluation module at `b` of the Yangian of `sl(2)`, shifted by `a`, is the one at `b + a` and no
other; the vector module of quantum affine `sl(3)` at `b`, rotated by `α`, is the one at `bα` and no
other.  Maps into `V(a)` and `W(α)` are those that shift or rotate the action of the generators.
The modules over the quantum loop algebra are the modules over the quantum affine algebra on which
`c^{1/2}` is `1`, and on them `W(α)` is the pullback along the rotation of the quantum loop algebra.
-/

noncomputable section

universe v

namespace StatementNotions.ShiftAutomorphism

open CategoryTheory QuantumGroup MeromorphicTensor
open scoped ModuleCat

section Yangian

open QuantumGroup.Yangian YangianEvalSlTwo

variable {I : Type} (C : CartanDatum I) (ħ : ℂ)

theorem yangianShift_x (a : ℂ) (s : Bool) (i : I) (r : ℕ) :
    yangianShift C ħ a (x C ħ s i r) = shiftedOp (x C ħ s i) a r :=
  shiftHom_x a s i r

theorem yangianShift_xi (a : ℂ) (i : I) (r : ℕ) :
    yangianShift C ħ a (xi C ħ i r) = shiftedOp (xi C ħ i) a r :=
  shiftHom_xi a i r

/-- The generators of degree `0` are fixed. -/
theorem yangianShift_xi_zero (a : ℂ) (i : I) :
    yangianShift C ħ a (xi C ħ i 0) = xi C ħ i 0 := by
  simp [yangianShift_xi, shiftedOp]

/-- `τ_a ξ_{i,1} = ξ_{i,1} + a ξ_{i,0}`. -/
theorem yangianShift_xi_one (a : ℂ) (i : I) :
    yangianShift C ħ a (xi C ħ i 1) = xi C ħ i 1 + a • xi C ħ i 0 := by
  simp [yangianShift_xi, shiftedOp, Finset.sum_range_succ, add_comm]

/-- `τ_a x^±_{i,2} = x^±_{i,2} + 2a x^±_{i,1} + a² x^±_{i,0}`. -/
theorem yangianShift_x_two (a : ℂ) (s : Bool) (i : I) : yangianShift C ħ a (x C ħ s i 2) =
    x C ħ s i 2 + (2 * a) • x C ħ s i 1 + a ^ 2 • x C ħ s i 0 := by
  simp [yangianShift_x, shiftedOp, Finset.sum_range_succ]
  abel

open PowerSeries in
/-- In `t = u⁻¹`, where `(u - a)⁻¹ = t / (1 - a t)`, the coefficient of `u^(-r-1)` in
`(u - a)^(-k-1)`. -/
theorem coeff_inv_sub_pow (a : ℂ) {r k : ℕ} (h : k ≤ r) :
    coeff (r + 1) ((X * (1 - PowerSeries.C a * X)⁻¹ : ℂ⟦X⟧) ^ (k + 1)) =
      r.choose k * a ^ (r - k) := by
  have h1 : (1 - PowerSeries.C a * X : ℂ⟦X⟧)⁻¹ = rescale a (PowerSeries.mk 1) := by
    rw [eq_comm, PowerSeries.eq_inv_iff_mul_eq_one (by simp),
      show (1 - PowerSeries.C a * X : ℂ⟦X⟧) = rescale a (1 - X) by simp [rescale_X], ← map_mul,
      mk_one_mul_one_sub_eq_one, map_one]
  rw [mul_pow, h1, ← map_pow, mk_one_pow_eq_mk_choose_add, show r + 1 = (r - k) + (k + 1) by omega,
    coeff_X_pow_mul, coeff_rescale, coeff_mk, mul_comm, Nat.add_sub_cancel' h]

open PowerSeries in
/-- **The series `x(u) = ∑ x_r u^(-r-1)` goes to `x(u - a)`**: the image of `x_r` is the coefficient
of `u^(-r-1)` in `∑ x_k (u - a)^(-k-1)`. -/
theorem yangianShift_x_series (a : ℂ) (s : Bool) (i : I) (r : ℕ) :
    yangianShift C ħ a (x C ħ s i r) = ∑ k ∈ Finset.range (r + 1),
      coeff (r + 1) ((X * (1 - PowerSeries.C a * X)⁻¹ : ℂ⟦X⟧) ^ (k + 1)) • x C ħ s i k := by
  rw [yangianShift_x, shiftedOp]
  exact Finset.sum_congr rfl fun k hk => by
    rw [coeff_inv_sub_pow a (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

open PowerSeries in
/-- **The series `ξ(u) = 1 + ħ ∑ ξ_r u^(-r-1)` goes to `ξ(u - a)`**: the image of `ξ_r` is the
coefficient of `u^(-r-1)` in `∑ ξ_k (u - a)^(-k-1)`. -/
theorem yangianShift_xi_series (a : ℂ) (i : I) (r : ℕ) :
    yangianShift C ħ a (xi C ħ i r) = ∑ k ∈ Finset.range (r + 1),
      coeff (r + 1) ((X * (1 - PowerSeries.C a * X)⁻¹ : ℂ⟦X⟧) ^ (k + 1)) • xi C ħ i k := by
  rw [yangianShift_xi, shiftedOp]
  exact Finset.sum_congr rfl fun k hk => by
    rw [coeff_inv_sub_pow a (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

/-- **The translations act**: `τ_{a+b} = τ_a τ_b`. -/
theorem yangianShift_add (a b : ℂ) (y : Yangian C ħ) :
    yangianShift C ħ (a + b) y = yangianShift C ħ a (yangianShift C ħ b y) :=
  (DFunLike.congr_fun (shiftHom_comp a b) y).symm

/-- With no shift the automorphism is the identity. -/
theorem yangianShift_zero (y : Yangian C ħ) : yangianShift C ħ 0 y = y :=
  DFunLike.congr_fun shiftHom_zero y

/-- **Maps into `V(a)`**: an element of the source acts as its image under `τ_a` does on `V`. -/
theorem exists_hom_shiftedModule_iff {M V : ModuleCat.{0} (Yangian C ħ)} (a : ℂ) (f : M →ₗ[ℂ] V) :
    (∃ g : M ⟶ (shiftedModule C ħ a).obj V, ∀ m : M, g m = f m) ↔
      ∀ (y : Yangian C ħ) (m : M), f (y • m) = yangianShift C ħ a y • f m := by
  refine ⟨fun ⟨g, hg⟩ y m => ?_, fun h => ⟨ModuleCat.ofHom (Y := (shiftedModule C ħ a).obj V)
    { toFun := fun m => f m, map_add' := fun m n => map_add f m n, map_smul' := h }, fun _ => rfl⟩⟩
  rw [← hg, ← hg]
  exact map_smul g.hom y m

/-- They are the maps that shift the action of the generators. -/
theorem exists_hom_shiftedModule_iff_generators {M V : ModuleCat.{0} (Yangian C ħ)} (a : ℂ)
    (f : M →ₗ[ℂ] V) : (∃ g : M ⟶ (shiftedModule C ħ a).obj V, ∀ m : M, g m = f m) ↔
      (∀ i r m, f (xi C ħ i r • m) = shiftedOp (fun k => xi C ħ i k • f m) a r) ∧
        ∀ s i r m, f (x C ħ s i r • m) = shiftedOp (fun k => x C ħ s i k • f m) a r := by
  have key : ∀ (y : ℕ → Yangian C ħ) r (v : V), yangianShift C ħ a (y r) = shiftedOp y a r →
      yangianShift C ħ a (y r) • v = shiftedOp (fun k => y k • v) a r := fun y r v h => by
    simp [h, shiftedOp, Finset.sum_smul]
  rw [exists_hom_shiftedModule_iff]
  exact ⟨fun h => ⟨fun i r m => (h _ m).trans (key _ r _ (yangianShift_xi C ħ a i r)),
      fun s i r m => (h _ m).trans (key _ r _ (yangianShift_x C ħ a s i r))⟩,
    fun h => map_smul_of_generators (yangianShift C ħ a : Yangian C ħ →ₐ[ℂ] Yangian C ħ)
      (fun i r m => (h.1 i r m).trans (key _ r _ (yangianShift_xi C ħ a i r)).symm)
      (fun s i r m => (h.2 s i r m).trans (key _ r _ (yangianShift_x C ħ a s i r)).symm)⟩

/-- These are the shift maps of `Canon.QuantumGroup.Yangian.MeromorphicTensor.Shift`. -/
theorem isShiftMap_iff {M V : ModuleCat.{0} (Yangian C ħ)} (a : ℂ) (f : M →ₗ[ℂ] V) :
    IsShiftMap C ħ a f ↔ ∃ g : M ⟶ (shiftedModule C ħ a).obj V, ∀ m : M, g m = f m :=
  ⟨fun h => (exists_hom_shiftedModule_iff_generators C ħ a f).2 ⟨h.xi_apply, h.x_apply⟩, fun h =>
    have h' := (exists_hom_shiftedModule_iff_generators C ħ a f).1 h
    ⟨h'.1, h'.2⟩⟩

/-- The evaluation module at `b` of the Yangian of `sl(2)`. -/
abbrev evalModule (b : ℂ) : ModuleCat.{0} (Yangian CartanDatum.slTwo ħ) :=
  ModuleCat.of _ (Eval ħ b)

/-- The identity of `ℂ²`, from the evaluation module at `b + a` to that at `b`, shifts the action
by `a`. -/
theorem evalId_smul (a b : ℂ) (y : Yangian CartanDatum.slTwo ħ) (v : Eval ħ (b + a)) :
    evalId ħ b (b + a) (y • v) =
      yangianShift CartanDatum.slTwo ħ a y • evalId ħ b (b + a) v := by
  refine map_smul_of_generators (shiftHom CartanDatum.slTwo ħ a) (fun i r v => ?_)
    (fun s i r v => ?_) y v
  · rw [evalId_xi, ← shiftedOp_xi_eval ħ b a i, shiftHom_xi]
    simp [shiftedOp, Finset.sum_smul]
  · rw [evalId_x, ← shiftedOp_x_eval ħ b a s i, shiftHom_x]
    simp [shiftedOp, Finset.sum_smul]

/-- **Example.** The evaluation module at `b`, shifted by `a`, is the one at `b + a`. -/
theorem nonempty_iso_evalModule (a b : ℂ) : Nonempty (evalModule ħ (b + a) ≅
    (shiftedModule CartanDatum.slTwo ħ a).obj (evalModule ħ b)) := by
  let g : evalModule ħ (b + a) ⟶ (shiftedModule CartanDatum.slTwo ħ a).obj (evalModule ħ b) :=
    ModuleCat.ofHom (Y := (shiftedModule CartanDatum.slTwo ħ a).obj (evalModule ħ b))
      { toFun := fun v => evalId ħ b (b + a) v
        map_add' := fun _ _ => rfl
        map_smul' := evalId_smul ħ a b }
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).2 Function.bijective_id
  exact ⟨asIso g⟩

/-- **Non-example.** It is no other evaluation module. -/
theorem isEmpty_iso_evalModule {a b c : ℂ} (h : c ≠ b + a) : IsEmpty (evalModule ħ c ≅
    (shiftedModule CartanDatum.slTwo ħ a).obj (evalModule ħ b)) := by
  let z (d : ℂ) : Yangian CartanDatum.slTwo ħ := xi _ ħ 0 1 - d • xi _ ħ 0 0
  have hz (d e : ℂ) (v : Eval ħ e) : z d • v = (e - d) • evalEnd ħ e !![1, 0; 0, -1] v := by
    have h1 := evalId_xi ħ e e 0 1 v
    have h0 := evalId_xi ħ e e 0 0 v
    rw [pow_one] at h1
    rw [pow_zero, one_smul] at h0
    rw [sub_smul, sub_smul, smul_assoc]
    exact congrArg₂ (· - d • ·) h1 h0
  refine ⟨fun f => ?_⟩
  let g (v : Eval ħ c) : Eval ħ b := f.hom v
  have h1 : g (z (b + a) • topVector ħ c) = yangianShift _ ħ a (z (b + a)) • g (topVector ħ c) :=
    map_smul f.hom.hom (z (b + a)) (topVector ħ c)
  have h2 : yangianShift CartanDatum.slTwo ħ a (z (b + a)) = z b := by
    simp only [z]
    rw [map_sub, map_smul, yangianShift_xi_zero, yangianShift_xi_one, add_smul]
    abel
  rw [h2, hz, hz, sub_self, zero_smul] at h1
  have h3 := (ConcreteCategory.bijective_of_isIso f.hom).1 (h1.trans (map_zero f.hom.hom).symm)
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact h (sub_eq_zero.1 h4)
  · have := congrFun (show Matrix.mulVec !![(1 : ℂ), 0; 0, -1] ![1, 0] = 0 from h4) 0
    simp at this

end Yangian

section Loop

open QuantumAffine

variable {I : Type} (C : CartanDatum I) (q α : ℂˣ)

/-- The image of a homogeneous element of the free algebra. -/
theorem affineRotation_mk {d : ℤ} {w : FreeAlgebra ℂ (Gen I)} (hw : w ∈ homogeneous C q α d) :
    (affineRotation C q α).1 (mk C q w) = (α : ℂ) ^ d • mk C q w :=
  (lift_mk _ _ w).trans (by rw [mem_homogeneous.1 hw, Units.val_zpow_eq_zpow_val])

/-- `τ_α x^±_{i,r} = α^r x^±_{i,r}`. -/
theorem affineRotation_x (s : ℤˣ) (i : I) (r : ℤ) :
    (affineRotation C q α).1 (x C q s i r) = (α : ℂ) ^ r • x C q s i r :=
  affineRotation_mk C q α (freeX_mem s i r)

/-- `τ_α h_{i,r} = α^r h_{i,r}`. -/
theorem affineRotation_h (i : I) (r : {r : ℤ // r ≠ 0}) :
    (affineRotation C q α).1 (h C q i r) = (α : ℂ) ^ (r : ℤ) • h C q i r :=
  affineRotation_mk C q α (freeH_mem i r)

/-- `τ_α k_i^{±1} = k_i^{±1}`. -/
theorem affineRotation_k (s : ℤˣ) (i : I) : (affineRotation C q α).1 (k C q s i) = k C q s i :=
  (affineRotation_mk C q α (freeK_mem s i)).trans (by rw [zpow_zero, one_smul]; rfl)

/-- `τ_α c^{±1/2} = c^{±1/2}`. -/
theorem affineRotation_cHalf (s : ℤˣ) : (affineRotation C q α).1 (cHalf C q s) = cHalf C q s :=
  (affineRotation_mk C q α (freeC_mem s)).trans (by rw [zpow_zero, one_smul]; rfl)

/-- `τ_α φ^±_{i,n} = α^n φ^±_{i,n}`. -/
theorem affineRotation_phi (s : ℤˣ) (i : I) (n : ℤ) :
    (affineRotation C q α).1 (phi C q s i n) = (α : ℂ) ^ n • phi C q s i n :=
  affineRotation_mk C q α (freePhi_mem s i n)

/-- **The automorphisms are a multiplicative one-parameter group**: `τ_{αβ} = τ_α τ_β`. -/
theorem affineRotation_mul (β : ℂˣ) (y : QuantumAffine C q) :
    (affineRotation C q (α * β)).1 y = (affineRotation C q α).1 ((affineRotation C q β).1 y) :=
  (DFunLike.congr_fun (rotationHom_comp α β) y).symm

/-- `τ_1` is the identity. -/
theorem affineRotation_one (y : QuantumAffine C q) : (affineRotation C q 1).1 y = y :=
  DFunLike.congr_fun rotationHom_one y

/-- The rotation of the quantum loop algebra on images of elements of the quantum affine algebra. -/
theorem loopRotation_toLoop (y : QuantumAffine C q) :
    loopRotation C q α (toLoop C q y) = toLoop C q ((affineRotation C q α).1 y) :=
  ((affineRotation C q α).2 y).symm

/-- The modes `X^±_{i,k}` are multiplied by `α ^ k`. -/
theorem loopRotation_x (s : ℤˣ) (i : I) (k : ℤ) :
    loopRotation C q α (toLoop C q (x C q s i k)) = (α : ℂ) ^ k • toLoop C q (x C q s i k) := by
  rw [loopRotation_toLoop, affineRotation_x, map_smul]

/-- The modes `Ψ^±_{i,k}` are multiplied by `α ^ k`. -/
theorem loopRotation_phi (s : ℤˣ) (i : I) (k : ℤ) :
    loopRotation C q α (toLoop C q (phi C q s i k)) =
      (α : ℂ) ^ k • toLoop C q (phi C q s i k) := by
  rw [loopRotation_toLoop, affineRotation_phi, map_smul]

/-- **The series `X(z) = ∑ X_k z^(-k)` goes to `X(z / α)`**, term by term. -/
theorem loopRotation_x_series (z : ℂˣ) (s : ℤˣ) (i : I) (k : ℤ) :
    loopRotation C q α ((z : ℂ) ^ (-k) • toLoop C q (x C q s i k)) =
      ((z / α : ℂˣ) : ℂ) ^ (-k) • toLoop C q (x C q s i k) := by
  rw [map_smul, loopRotation_x, smul_smul, Units.val_div_eq_div_val, div_zpow, zpow_neg (α : ℂ),
    div_inv_eq_mul]

/-- **The series `Ψ(z) = ∑ Ψ_k z^(-k)` goes to `Ψ(z / α)`**, term by term. -/
theorem loopRotation_phi_series (z : ℂˣ) (s : ℤˣ) (i : I) (k : ℤ) :
    loopRotation C q α ((z : ℂ) ^ (-k) • toLoop C q (phi C q s i k)) =
      ((z / α : ℂˣ) : ℂ) ^ (-k) • toLoop C q (phi C q s i k) := by
  rw [map_smul, loopRotation_phi, smul_smul, Units.val_div_eq_div_val, div_zpow, zpow_neg (α : ℂ),
    div_inv_eq_mul]

/-- **The values on the modes `X^±_{i,k}` and `Ψ^±_{i,±n}` determine the rotation**, when no `q_i`
is `±1`. -/
theorem eq_loopRotation (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    {f : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q}
    (hx : ∀ s i (k : ℤ), f (toLoop C q (x C q s i k)) = (α : ℂ) ^ k • toLoop C q (x C q s i k))
    (hphi : ∀ (s : ℤˣ) i (n : ℕ), f (toLoop C q (phi C q s i ((s : ℤ) * n))) =
      (α : ℂ) ^ ((s : ℤ) * n) • toLoop C q (phi C q s i ((s : ℤ) * n))) (y : QuantumLoop C q) :
    f y = loopRotation C q α y := by
  let g : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q := loopRotation C q α
  have h : f.comp (toLoop C q) = g.comp (toLoop C q) := GTL.algHom_eq_of_phi hq
    (fun s i k => (hx s i k).trans (loopRotation_x C q α s i k).symm)
    (by rw [AlgHom.comp_apply, AlgHom.comp_apply, Loop.toLoop_cHalf, map_one, map_one])
    fun s i n => (hphi s i n).trans (loopRotation_phi C q α s i _).symm
  exact DFunLike.congr_fun (loop_hom_ext (g := g) (DFunLike.congr_fun h)) y

/-- **The dilations act**: `τ_{αβ} = τ_α τ_β`. -/
theorem loopRotation_mul (β : ℂˣ) (y : QuantumLoop C q) :
    loopRotation C q (α * β) y = loopRotation C q α (loopRotation C q β y) :=
  (DFunLike.congr_fun (loopRotationHom_comp α β) y).symm

/-- The rotation by `1` is the identity. -/
theorem loopRotation_one (y : QuantumLoop C q) : loopRotation C q 1 y = y :=
  DFunLike.congr_fun loopRotationHom_one y

/-- This is the twist by the spectral parameter `α` of
`Canon.Lemmas.QuantumAffine.Transfer.Symmetry`. -/
theorem loopRotation_eq_scale (y : QuantumLoop C q) :
    loopRotation C q α y = Loop.scale C q α y := by
  let f : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q := loopRotation C q α
  refine DFunLike.congr_fun
    (Loop.algHom_ext (f := f) (fun s i r => ?_) (fun i r => ?_) fun i => ?_) y
  · rw [Loop.scale_xgen, Units.val_zpow_eq_zpow_val]
    exact loopRotation_x C q α s i r
  · by_cases hr : r = 0
    · simp [hr]
    · rw [Loop.scale_hgen, Loop.hgen_of_ne i hr, Units.val_zpow_eq_zpow_val]
      exact (loopRotation_toLoop C q α _).trans (by rw [affineRotation_h, map_smul])
  · rw [Loop.scale_kgen, ← zpow_one (Loop.kgen C q i), ← Units.val_one, ← Loop.toLoop_k]
    exact (loopRotation_toLoop C q α _).trans (by rw [affineRotation_k])

/-- Restriction of scalars along a composite. -/
theorem restrictScalars_comp {R S T : Type} [Ring R] [Ring S] [Ring T] {f : R →+* S} {g : S →+* T}
    {h : R →+* T} (e : ∀ r, g (f r) = h r) :
    ModuleCat.restrictScalars.{v} g ⋙ ModuleCat.restrictScalars f =
      ModuleCat.restrictScalars h := by
  obtain rfl : g.comp f = h := RingHom.ext e
  rfl

/-- **On modules over the quantum loop algebra** `W ↦ W(α)` is the pullback along `τ_α`. -/
theorem restrictScalars_toLoop_comp_rotatedModule :
    ModuleCat.restrictScalars.{v} (toLoop C q : QuantumAffine C q →+* QuantumLoop C q) ⋙
        rotatedModule C q α =
      ModuleCat.restrictScalars (loopRotation C q α : QuantumLoop C q →+* QuantumLoop C q) ⋙
        ModuleCat.restrictScalars (toLoop C q : QuantumAffine C q →+* QuantumLoop C q) :=
  (restrictScalars_comp (affineRotation C q α).2 :
    _ = ModuleCat.restrictScalars ((loopRotation C q α : QuantumLoop C q →+* QuantumLoop C q).comp
      (toLoop C q : QuantumAffine C q →+* QuantumLoop C q)))

/-- **The modules over the quantum loop algebra** are the modules over the quantum affine algebra on
which `c^{1/2}` is `1`. -/
theorem exists_restrictScalars_toLoop_iff (W : ModuleCat.{v} (QuantumAffine C q)) :
    (∃ M : ModuleCat.{v} (QuantumLoop C q), (ModuleCat.restrictScalars
      (toLoop C q : QuantumAffine C q →+* QuantumLoop C q)).obj M = W) ↔
      ∀ w : W, cHalf C q 1 • w = w := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨M, rfl⟩ w
    exact (congrArg (· • (show M from w)) Loop.toLoop_cHalf).trans (one_smul _ _)
  · have hc : (Algebra.lsmul ℂ ℂ W : QuantumAffine C q →ₐ[ℂ] Module.End ℂ W) (cHalf C q 1) = 1 :=
      LinearMap.ext h
    have key (y : QuantumAffine C q) (w : W) : Loop.descend C q _ hc (toLoop C q y) w = y • w :=
      LinearMap.congr_fun (Loop.descend_toLoop _ hc y) w
    exact ⟨@ModuleCat.of (QuantumLoop C q) _ W _
        (Module.compHom W (Loop.descend C q _ hc : QuantumLoop C q →+* Module.End ℂ W)),
      congrArg (fun i => @ModuleCat.of _ _ W _ i) (Module.ext' _ _ key)⟩

/-- `W(α)(β) = W(αβ)`. -/
theorem rotatedModule_comp (β : ℂˣ) :
    rotatedModule.{v} C q α ⋙ rotatedModule C q β = rotatedModule C q (α * β) :=
  restrictScalars_comp fun y => (affineRotation_mul C q α β y).symm

/-- `W(1) = W`. -/
theorem rotatedModule_one : rotatedModule.{v} C q 1 = 𝟭 _ := by
  have h : ((affineRotation C q 1).1 : QuantumAffine C q →+* QuantumAffine C q) = RingHom.id _ :=
    RingHom.ext fun y => affineRotation_one C q y
  exact congrArg (fun f => ModuleCat.restrictScalars.{v} f) h

/-- The functor `W ↦ W(α)` is an equivalence. -/
theorem isEquivalence_rotatedModule : (rotatedModule.{v} C q α).IsEquivalence :=
  ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
    ((affineRotation C q α).1 : QuantumAffine C q ≃+* QuantumAffine C q)

/-- If `c^{1/2}` acts on `W` as `1`, then it does so on `W(α)`. -/
theorem cHalf_smul_rotatedModule {W : ModuleCat.{0} (QuantumAffine C q)}
    (hW : ∀ w : W, cHalf C q 1 • w = w) (w : (rotatedModule C q α).obj W) :
    cHalf C q 1 • w = w :=
  (congrArg (· • (show W from w)) (affineRotation_cHalf C q α 1)).trans (hW w)

/-- **Maps into `W(α)`**: an element of the source acts as its image under `τ_α` does on `W`. -/
theorem exists_hom_rotatedModule_iff {M W : ModuleCat.{0} (QuantumAffine C q)} (f : M →ₗ[ℂ] W) :
    (∃ g : M ⟶ (rotatedModule C q α).obj W, ∀ m : M, g m = f m) ↔
      ∀ (y : QuantumAffine C q) (m : M), f (y • m) = (affineRotation C q α).1 y • f m := by
  refine ⟨fun ⟨g, hg⟩ y m => ?_, fun h => ⟨ModuleCat.ofHom (Y := (rotatedModule C q α).obj W)
    { toFun := fun m => f m, map_add' := fun m n => map_add f m n, map_smul' := h }, fun _ => rfl⟩⟩
  rw [← hg, ← hg]
  exact map_smul g.hom y m

/-- They are the maps that rotate the action of the currents, when no `q_i` is `±1`. -/
theorem exists_hom_rotatedModule_iff_currents
    (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    {M W : ModuleCat.{0} (QuantumAffine C q)} (f : M →ₗ[ℂ] W) :
    (∃ g : M ⟶ (rotatedModule C q α).obj W, ∀ m : M, g m = f m) ↔
      (∀ m, f (cHalf C q 1 • m) = cHalf C q 1 • f m) ∧
      (∀ (s : ℤˣ) i (n : ℕ) m, f (phi C q s i ((s : ℤ) * n) • m) =
        (α : ℂ) ^ ((s : ℤ) * n) • phi C q s i ((s : ℤ) * n) • f m) ∧
      ∀ s i (k : ℤ) m, f (x C q s i k • m) = (α : ℂ) ^ k • x C q s i k • f m := by
  rw [exists_hom_rotatedModule_iff]
  refine ⟨fun h => ⟨fun m => ?_, fun s i n m => ?_, fun s i k m => ?_⟩, fun h =>
    map_smul_of_currents hq (rotationHom C q α) (fun m => ?_) (fun s i n m => ?_)
      fun s i k m => ?_⟩
  · rw [h, affineRotation_cHalf]
  · rw [h, affineRotation_phi, smul_assoc]
  · rw [h, affineRotation_x, smul_assoc]
  · exact (h.1 m).trans (congrArg (· • f m) (affineRotation_cHalf C q α 1).symm)
  · refine (h.2.1 s i n m).trans ?_
    rw [← smul_assoc]
    exact congrArg (· • f m) (affineRotation_phi C q α s i _).symm
  · refine (h.2.2 s i k m).trans ?_
    rw [← smul_assoc]
    exact congrArg (· • f m) (affineRotation_x C q α s i k).symm

/-- These are the rotation maps of `Canon.QuantumGroup.Yangian.MeromorphicTensor.Shift`. -/
theorem isRotationMap_iff (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    {M W : ModuleCat.{0} (QuantumAffine C q)} (f : M →ₗ[ℂ] W) :
    IsRotationMap C q α f ↔ ∃ g : M ⟶ (rotatedModule C q α).obj W, ∀ m : M, g m = f m :=
  ⟨fun h => (exists_hom_rotatedModule_iff_currents C q α hq f).2
    ⟨h.cHalf_apply, h.phi_apply, h.x_apply⟩, fun h =>
    have h' := (exists_hom_rotatedModule_iff_currents C q α hq f).1 h
    ⟨h'.1, h'.2.1, h'.2.2⟩⟩

open Polynomial in
/-- **The Drinfeld polynomials of `W(α)`** are the `P_i(αu)`, if those of `W` are the `P_i(u)`. -/
theorem isHighestLWeightVector_rotatedModule {W : ModuleCat.{0} (QuantumAffine C q)}
    {P : I → ℂ[X]} {w : W} (h : IsHighestLWeightVector C q W P w) :
    IsHighestLWeightVector C q ((rotatedModule C q α).obj W)
      (fun i => (P i).comp (Polynomial.C (α : ℂ) * X)) w :=
  MeromorphicTensor.isHighestLWeightVector_rotatedModule α h

/-- The vector module at `b` of quantum affine `sl(3)`. -/
abbrev vectorModule {q : ℂˣ} (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0) (b : ℂˣ) :
    ModuleCat.{0} (QuantumAffine (CartanDatum.typeA 2) q) :=
  ModuleCat.of _ (RepModule (slThreeEnd b hv))

variable {q} (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)

/-- It is a module over the quantum loop algebra. -/
theorem cHalf_smul_vectorModule (b : ℂˣ) (w : vectorModule hv b) :
    cHalf (CartanDatum.typeA 2) q 1 • w = w :=
  slThree_cHalf_smul b hv w

/-- The matrices of the vector module at `bα` are those of the module at `b`, rotated by `α`. -/
theorem slThreeRep_affineRotation (b : ℂˣ) (y : QuantumAffine (CartanDatum.typeA 2) q) :
    slThreeRep b hv ((affineRotation _ q α).1 y) = slThreeRep (b * α) hv y := by
  refine DFunLike.congr_fun (f := (slThreeRep b hv).comp (rotationHom _ q α))
    (algHom_ext fun g => ?_) y
  rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s <;>
    simp [slThreeRep, rotationHom, rotatedGen, loopDegree, slThreeGen, smul_smul, mul_zpow,
      mul_comm, mul_assoc]

include hv in
/-- Only the rotation by `1` fixes the mode `X^+_{0,1}` of quantum affine `sl(3)`. -/
theorem loopRotation_x_one_eq_iff : loopRotation (CartanDatum.typeA 2) q α
    (toLoop _ q (x _ q 1 0 1)) = toLoop _ q (x _ q 1 0 1) ↔ α = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, loopRotation_one]⟩
  have hc : slThreeRep 1 hv (cHalf (CartanDatum.typeA 2) q 1) = 1 := by
    simp [slThreeRep, cHalf, freeC, slThreeGen]
  have h1 := congrArg (Loop.descend _ q (slThreeRep 1 hv) hc)
    ((loopRotation_x (CartanDatum.typeA 2) q α 1 0 1).symm.trans h)
  rw [zpow_one, map_smul, Loop.descend_toLoop] at h1
  have h2 := congrFun (congrFun h1 0) 1
  exact Units.ext (by simpa [slThreeRep, x, freeX, slThreeGen] using h2)

/-- The identity of `ℂ³`, from the vector module at `bα` to that at `b`, rotates the action by
`α`. -/
theorem vectorId_smul (b : ℂˣ) (y : QuantumAffine (CartanDatum.typeA 2) q)
    (v : RepModule (slThreeEnd (b * α) hv)) :
    vectorId b hv α (y • v) = (affineRotation _ q α).1 y • vectorId b hv α v := by
  obtain ⟨w, rfl⟩ := (RepModule.of (slThreeEnd (b * α) hv)).surjective v
  have h (u : Fin 3 → ℂ) : vectorId b hv α (RepModule.of (slThreeEnd (b * α) hv) u) =
      RepModule.of (slThreeEnd b hv) u := by simp [vectorId]
  rw [slThree_smul_of, h, h, slThree_smul_of, slThreeRep_affineRotation]

/-- **Example.** The vector module at `b`, rotated by `α`, is the one at `bα`. -/
theorem nonempty_iso_vectorModule (b : ℂˣ) : Nonempty (vectorModule hv (b * α) ≅
    (rotatedModule _ q α).obj (vectorModule hv b)) := by
  let g : vectorModule hv (b * α) ⟶ (rotatedModule _ q α).obj (vectorModule hv b) :=
    ModuleCat.ofHom (Y := (rotatedModule _ q α).obj (vectorModule hv b))
      { toFun := fun v => vectorId b hv α v
        map_add' := fun v w => map_add (vectorId b hv α) v w
        map_smul' := vectorId_smul α hv b }
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).2
    ((RepModule.of (slThreeEnd (b * α) hv)).symm.trans (RepModule.of (slThreeEnd b hv))).bijective
  exact ⟨asIso g⟩

open Polynomial in
/-- **Example: fundamental modules.** The vector module at `b`, rotated by `α`, has the Drinfeld
polynomials `1 - bα q⁻¹ u` and `1`. -/
theorem isHighestLWeightVector_vectorModule (b : ℂˣ) :
    IsHighestLWeightVector (CartanDatum.typeA 2) q ((rotatedModule _ q α).obj (vectorModule hv b))
      (fun i => if i = 0 then 1 - Polynomial.C (b * α * (q : ℂ)⁻¹) * X else 1)
      (RepModule.of (slThreeEnd b hv) (Pi.single 0 1)) := by
  obtain ⟨h0, h1, h2, h3⟩ := QuantumAffineExampleModules.vectorThree_isHighestLWeightVector b hv
  have h (c : ℂ) (v : RepModule (slThreeEnd b hv)) :
      c • v = algebraMap ℂ (QuantumAffine (CartanDatum.typeA 2) q) c • v :=
    (algebraMap_smul _ c v).symm
  refine (congrArg (fun P => IsHighestLWeightVector (CartanDatum.typeA 2) q
    ((rotatedModule _ q α).obj (vectorModule hv b)) P _) (funext fun i => ?_)).mp
    (isHighestLWeightVector_rotatedModule (W := vectorModule hv b) _ q α ⟨h0, h1, h2, fun i =>
      ⟨(h3 i).1, (h3 i).2.imp fun Ψ e => ⟨fun s n => (e.1 s n).trans (h _ _), e.2⟩⟩⟩)
  split_ifs <;> simp [mul_assoc, mul_left_comm]

/-- **Non-example.** The vector module at `b`, rotated by `α`, is no other vector module. -/
theorem isEmpty_iso_vectorModule {b c : ℂˣ} (h : c ≠ b * α) : IsEmpty (vectorModule hv c ≅
    (rotatedModule _ q α).obj (vectorModule hv b)) := by
  let z : QuantumAffine (CartanDatum.typeA 2) q := x _ q 1 0 1 - (b * α : ℂ) • x _ q 1 0 0
  have hz (e : ℂˣ) : slThreeRep e hv z = (e - b * α : ℂ) • Matrix.single 0 1 1 := by
    simp [z, slThreeRep, x, freeX, slThreeGen, sub_smul]
  refine ⟨fun f => ?_⟩
  let v := RepModule.of (slThreeEnd c hv) (Pi.single 1 1)
  let g (u : RepModule (slThreeEnd c hv)) : RepModule (slThreeEnd b hv) := f.hom u
  have h1 : g (z • v) = (affineRotation _ q α).1 z • g v := map_smul f.hom.hom z v
  have h2 : (affineRotation _ q α).1 z • g v = 0 := by
    obtain ⟨w, hw⟩ := (RepModule.of (slThreeEnd b hv)).surjective (g v)
    rw [← hw, slThree_smul_of, slThreeRep_affineRotation, hz]
    simp
  have h3 : z • v = 0 := (ConcreteCategory.bijective_of_isIso f.hom).1
    ((h1.trans h2).trans (map_zero f.hom.hom).symm)
  rw [slThree_smul_of, hz, map_eq_zero_iff _ (RepModule.of (slThreeEnd c hv)).injective] at h3
  refine h (Units.ext (sub_eq_zero.1 ?_))
  simpa using congrFun h3 0

end Loop

end StatementNotions.ShiftAutomorphism

end
