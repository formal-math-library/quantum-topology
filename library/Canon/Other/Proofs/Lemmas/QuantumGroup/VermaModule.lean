import Canon.Other.Proofs.QuantumGroup.Bar
import Canon.Other.Proofs.Lemmas.QuantumGroup.SerreCommutator
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Verma modules on `f`

For a weight given by its values `n` on the simple coroots, the quantum group of the root lattice
over `ℚ(q)` acts on Lusztig's algebra `f`: `F i` is left multiplication by `θ_i`, `K γ` rescales
the generators and `E i` is a combination of the two skew derivations. This is the Verma module of
highest weight `n` with highest weight vector one. For `n` natural, the left ideal
`f θ_i ^ (n i + 1)` is a submodule, so the highest weight vector of `V(λ)` is not zero.

## Main statements

* `Canon.VermaModule.action`: the representation.
* `Canon.VermaModule.action_mem_powerIdeal`: invariance of the left ideals.
-/

noncomputable section

namespace Canon

namespace NegativeHalf

variable {I : Type*} {D : CartanDatum I}

/-- Rescaling each generator by a scalar. -/
def rescale (c : I → RatFunc ℚ) : NegativeHalf D →ₐ[RatFunc ℚ] NegativeHalf D :=
  lift (fun l => c l • theta l) fun i j h => by
    have hs : D.quantumSerre qVar (fun l => c l • theta (D := D) l) i j =
        (c i ^ (1 - D.a i j).toNat * c j) • D.quantumSerre qVar (theta (D := D)) i j := by
      simp only [CartanDatum.quantumSerre, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hle : s ≤ (1 - D.a i j).toNat := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      rw [show c i ^ (1 - D.a i j).toNat = c i ^ ((1 - D.a i j).toNat - s) * c i ^ s by
        rw [← pow_add, Nat.sub_add_cancel hle]]
      ring
    rw [hs, quantumSerre_theta h, smul_zero]

@[simp] lemma rescale_theta (c : I → RatFunc ℚ) (l : I) :
    rescale (D := D) c (theta l) = c l • theta l := lift_theta _ _ l

/-- To prove a linear property of every element it is enough to prove it for one and to show
that it is kept by left multiplication with each generator. -/
lemma induction_left {motive : NegativeHalf D → Prop} (one : motive 1)
    (theta : ∀ l x, motive x → motive (theta l * x))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : RatFunc ℚ) x, motive x → motive (c • x)) (x : NegativeHalf D) : motive x := by
  suffices h : ∀ y, motive y → motive (x * y) by simpa using h 1 one
  induction x using induction with
  | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact smul r y hy
  | theta i => exact theta i
  | mul a b ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)
  | add a b ha hb => intro y hy; rw [add_mul]; exact add _ _ (ha y hy) (hb y hy)

end NegativeHalf

namespace VermaModule

open NegativeHalf

variable {I : Type*} (D : CartanDatum I) (n : I → ℤ)

/-- The scalar `1 / (q_i - q_i⁻¹)`. -/
def commutatorScalar (i : I) : RatFunc ℚ :=
  (((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹

/-- The exponent by which `K γ` rescales `θ_l`. -/
def rescaleExp (γ : I →₀ ℤ) (l : I) : ℤ :=
  -((D.d l : ℤ) * D.rootLattice.coroot l γ)

/-- The exponent of the scalar by which `K γ` acts on the highest weight vector. -/
def weightExp : (I →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun l => (D.d l : ℤ) * n l

/-- The action of `K γ`. -/
def opK (γ : I →₀ ℤ) : Module.End (RatFunc ℚ) (NegativeHalf D) :=
  ((qVar ^ weightExp D n γ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
    (rescale fun l => ((qVar ^ rescaleExp D γ l : (RatFunc ℚ)ˣ) : RatFunc ℚ)).toLinearMap

/-- The inverse of the twist `σ_i`. -/
def twistInv (i : I) : NegativeHalf D →ₐ[RatFunc ℚ] NegativeHalf D :=
  rescale fun l => ((qVar ^ D.dot i l : (RatFunc ℚ)ˣ) : RatFunc ℚ)

@[simp] lemma twistInv_theta (i l : I) : twistInv D i (theta l) =
    ((qVar ^ D.dot i l : (RatFunc ℚ)ˣ) : RatFunc ℚ) • theta l :=
  rescale_theta _ l

/-- The second skew derivation, the bar conjugate of the first. -/
def skewDerivationBar (i : I) : Module.End (RatFunc ℚ) (NegativeHalf D) where
  toFun x := NegativeHalf.bar (skewDerivation i (NegativeHalf.bar x))
  map_add' x y := by simp
  map_smul' c x := by simp [bar_smul]

/-- The action of `E i`. -/
def opE (i : I) : Module.End (RatFunc ℚ) (NegativeHalf D) :=
  commutatorScalar D i •
    ((((qVar ^ D.d i) ^ n i : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((twist i).toLinearMap ∘ₗ skewDerivationBar D i) -
      (((qVar ^ D.d i) ^ (-n i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((twistInv D i).toLinearMap ∘ₗ skewDerivation i))

/-- The action of `F i`. -/
def opF (i : I) : Module.End (RatFunc ℚ) (NegativeHalf D) :=
  LinearMap.mulLeft (RatFunc ℚ) (theta i)

variable {D n}

lemma opK_mul (γ : I →₀ ℤ) (l : I) (x : NegativeHalf D) :
    opK D n γ (theta l * x) =
      ((qVar ^ rescaleExp D γ l : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (theta l * opK D n γ x) := by
  simp only [opK, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_mul, rescale_theta,
    smul_mul_assoc, mul_smul_comm]
  rw [smul_comm]

lemma opK_one (γ : I →₀ ℤ) :
    opK D n γ 1 = ((qVar ^ weightExp D n γ : (RatFunc ℚ)ˣ) : RatFunc ℚ) • 1 := by
  simp [opK]

lemma rescaleExp_root (i l : I) :
    rescaleExp D (D.rootLattice.root i) l = -D.dot i l ∧
      rescaleExp D (-D.rootLattice.root i) l = D.dot i l := by
  have h : (D.d l : ℤ) * D.rootLattice.coroot l (D.rootLattice.root i) = D.dot i l := by
    rw [D.rootLattice.coroot_root, D.dot_comm i l]
    rfl
  exact ⟨by rw [rescaleExp, h], by rw [rescaleExp, map_neg, mul_neg, neg_neg, h]⟩

lemma weightExp_root (i : I) : weightExp D n (D.rootLattice.root i) = D.d i * n i := by
  simp [weightExp, CartanDatum.rootLattice, Finsupp.linearCombination_single]

lemma opK_root_eq (i : I) (x : NegativeHalf D) :
    opK D n (D.rootLattice.root i) x =
      (((qVar ^ D.d i) ^ n i : (RatFunc ℚ)ˣ) : RatFunc ℚ) • twist i x ∧
    opK D n (-D.rootLattice.root i) x =
      (((qVar ^ D.d i) ^ (-n i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • twistInv D i x := by
  constructor <;> induction x using induction_left with
  | one =>
    simp only [opK_one, map_neg, weightExp_root, map_one, ← mul_neg]
    rw [← zpow_natCast qVar (D.d i), ← zpow_mul]
  | theta l x ih =>
    rw [opK_mul, ih]
    simp only [rescaleExp_root, map_mul, twist_theta, twistInv_theta, mul_smul_comm,
      smul_mul_assoc]
    rw [smul_comm]
  | add x y hx hy => simp [map_add, hx, hy, smul_add]
  | smul c x hx => simp [map_smul, hx, smul_smul, mul_comm]

open scoped Classical in
lemma opE_theta_mul (i l : I) (x : NegativeHalf D) :
    opE D n i (theta l * x) = theta l * opE D n i x + if l = i then commutatorScalar D i •
      (opK D n (D.rootLattice.root i) x - opK D n (-D.rootLattice.root i) x) else 0 := by
  have h1 : twist i (skewDerivationBar D i (theta l * x)) =
      (if l = i then twist i x else 0) + theta l * twist i (skewDerivationBar D i x) := by
    simp [skewDerivationBar, skewDerivation_mul, apply_ite (NegativeHalf.bar (D := D)),
      bar_smul, apply_ite (twist i), smul_smul, -Units.val_zpow_eq_zpow_val]
  have h2 : twistInv D i (skewDerivation i (theta l * x)) =
      (if l = i then twistInv D i x else 0) + theta l * twistInv D i (skewDerivation i x) := by
    simp [skewDerivation_mul, smul_smul, twistInv, -Units.val_zpow_eq_zpow_val]
    split_ifs <;> simp
  simp only [opE, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, h1, h2]
  split_ifs with h
  · rw [(opK_root_eq i x).1, (opK_root_eq i x).2]
    simp only [mul_sub, mul_smul_comm, smul_add, smul_sub]
    abel
  · simp [mul_sub]

lemma opE_one (i : I) : opE D n i 1 = 0 := by
  simp [opE, skewDerivationBar]

lemma opK_zero : opK D n 0 = 1 := by
  refine LinearMap.ext fun x => ?_
  induction x using induction_left with
  | one => simp [opK_one]
  | theta l x ih => rw [opK_mul, ih]; simp [rescaleExp]
  | add x y hx hy => simp [map_add, hx, hy]
  | smul c x hx => simp [map_smul, hx]

lemma opK_opK (γ δ : I →₀ ℤ) : opK D n γ * opK D n δ = opK D n (γ + δ) := by
  refine LinearMap.ext fun x => ?_
  induction x using induction_left with
  | one =>
    simp only [Module.End.mul_apply, opK_one, map_smul, smul_smul, ← Units.val_mul, ← zpow_add,
      map_add, add_comm]
  | theta l x ih =>
    rw [Module.End.mul_apply] at ih ⊢
    rw [opK_mul, map_smul, opK_mul, opK_mul, ih, smul_smul, ← Units.val_mul, ← zpow_add,
      show rescaleExp D δ l + rescaleExp D γ l = rescaleExp D (γ + δ) l by
        simp only [rescaleExp, map_add]; ring]
  | add x y hx hy => simp [map_add, hx, hy]
  | smul c x hx => rw [map_smul, hx, map_smul]

lemma opK_opF (γ : I →₀ ℤ) (j : I) : opK D n γ * opF D j =
    ((qVar ^ (-((D.d j : ℤ) * D.rootLattice.coroot j γ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (opF D j * opK D n γ) :=
  LinearMap.ext fun x => opK_mul γ j x

lemma opE_opF_self (i : I) : opE D n i * opF D i - opF D i * opE D n i =
    commutatorScalar D i •
      (opK D n (D.rootLattice.root i) - opK D n (-D.rootLattice.root i)) := by
  classical
  refine LinearMap.ext fun x => ?_
  simp [opF, Module.End.mul_apply, opE_theta_mul]

lemma opE_opF_of_ne {i j : I} (h : i ≠ j) : opE D n i * opF D j = opF D j * opE D n i := by
  classical
  refine LinearMap.ext fun x => ?_
  simp [opF, Module.End.mul_apply, opE_theta_mul, h.symm]

lemma opK_opE (γ : I →₀ ℤ) (i : I) : opK D n γ * opE D n i =
    ((qVar ^ ((D.d i : ℤ) * D.rootLattice.coroot i γ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (opE D n i * opK D n γ) := by
  classical
  refine LinearMap.ext fun x => ?_
  induction x using induction_left with
  | one => simp [Module.End.mul_apply, opE_one, opK_one]
  | theta l x ih =>
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at ih ⊢
    rw [opK_mul, map_smul, opE_theta_mul, opE_theta_mul, map_add, opK_mul, ih]
    by_cases hl : l = i
    · subst hl
      simp only [if_true, map_smul, map_sub, ← Module.End.mul_apply, opK_opK]
      rw [add_comm γ, add_comm γ]
      simp only [mul_smul_comm, smul_add, smul_smul]
      congr 1
      · congr 1
        ring
      · congr 1
        rw [rescaleExp, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, one_mul]
    · simp [hl, smul_smul, mul_comm]
  | add x y hx hy =>
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at hx hy ⊢
    simp [map_add, hx, hy, smul_add]
  | smul c x hx =>
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at hx ⊢
    simp [map_smul, hx, smul_smul, mul_comm]

lemma quantumSerre_opE {i j : I} (h : i ≠ j) : D.quantumSerre qVar (opE D n) i j = 0 := by
  refine LinearMap.ext fun x => ?_
  have hcomm := fun l => D.rootLattice.quantumSerre_commute qVar (e := opF D) (f := opE D n)
    (κ := fun γ => opK D n (-γ)) (c := commutatorScalar D)
    (fun γ j => by rw [opK_opE, map_neg, mul_neg])
    (fun m => by
      rw [← neg_sub, opE_opF_self, neg_neg, smul_sub, smul_sub, neg_sub])
    (fun m m' hm => (opE_opF_of_ne (Ne.symm hm)).symm) h l
  induction x using induction_left with
  | one =>
    simp only [CartanDatum.quantumSerre, LinearMap.zero_apply, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    cases s with
    | zero => simp [opE_one]
    | succ s => simp [pow_succ, Module.End.mul_apply, opE_one]
  | theta l x ih =>
    have := LinearMap.congr_fun (hcomm l) x
    simp only [Module.End.mul_apply, ih, LinearMap.zero_apply, map_zero] at this
    exact this.symm
  | add x y hx hy => simp [map_add, hx, hy]
  | smul c x hx => simp [map_smul, hx]

variable (D n) in
/-- The Verma module of highest weight `n` on `f`. -/
def action : QuantumGroup D.rootLattice qVar →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (NegativeHalf D) :=
  QuantumGroup.lift (opE D n) (opF D) (opK D n) fun a b h => by
    cases h with
    | K_zero => exact opK_zero
    | K_add γ δ => exact opK_opK γ δ
    | K_mul_E γ i => exact opK_opE γ i
    | K_mul_F γ i => exact opK_opF γ i
    | E_mul_F_self i => exact opE_opF_self i
    | E_mul_F_ne i j h => exact opE_opF_of_ne h
    | serre_E i j h => exact quantumSerre_opE h
    | serre_F i j h =>
      have := congrArg (Algebra.lmul (RatFunc ℚ) (NegativeHalf D)) (quantumSerre_theta (D := D) h)
      rw [CartanDatum.map_quantumSerre, map_zero] at this
      exact this

@[simp] lemma action_E (i : I) : action D n (QuantumGroup.E i) = opE D n i :=
  QuantumGroup.lift_E _ _ _ _ i

@[simp] lemma action_F (i : I) : action D n (QuantumGroup.F i) = opF D i :=
  QuantumGroup.lift_F _ _ _ _ i

@[simp] lemma action_K (γ : I →₀ ℤ) : action D n (QuantumGroup.K γ) = opK D n γ :=
  QuantumGroup.lift_K _ _ _ _ γ

lemma action_Ki (i : I) (x : NegativeHalf D) : action D n (QuantumGroup.Ki i) x =
    (((qVar ^ D.d i) ^ n i : (RatFunc ℚ)ˣ) : RatFunc ℚ) • twist i x := by
  rw [QuantumGroup.Ki_eq, action_K, (opK_root_eq i x).1]

/-- The element `P` of `f` is the image of one under the action of its image in `U⁻`. -/
lemma action_toQuantumGroup (x y : NegativeHalf D) :
    action D n (NegativeHalf.toQuantumGroup D.rootLattice x) y = x * y := by
  induction x using NegativeHalf.induction generalizing y with
  | algebraMap r => simp [← Algebra.smul_def]
  | theta i => simp [opF]
  | mul a b ha hb => simp [Module.End.mul_apply, ha, hb, mul_assoc]
  | add a b ha hb => simp [ha, hb, add_mul]

lemma sum_sub_eq_zero_of_eq (t : (RatFunc ℚ)ˣ) (m : ℕ) :
    ∑ s ∈ Finset.range (m + 1), (((t ^ ((m : ℤ) - 2 * s) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((t ^ (-((m : ℤ) - 2 * s)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) = 0 := by
  set S := ∑ s ∈ Finset.range (m + 1), (((t ^ ((m : ℤ) - 2 * s) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((t ^ (-((m : ℤ) - 2 * s)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) with hS
  have hneg : S = -S := by
    conv_lhs => rw [hS, ← Finset.sum_range_reflect]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    rw [neg_sub, show ((m + 1 - 1 - s : ℕ) : ℤ) = (m : ℤ) - s by omega,
      show (m : ℤ) - 2 * ((m : ℤ) - s) = -((m : ℤ) - 2 * s) by ring,
      show 2 * ((m : ℤ) - s) - m = (m : ℤ) - 2 * s by ring]
    ring
  rwa [eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero, or_iff_right two_ne_zero] at hneg

lemma opK_pow (γ : I →₀ ℤ) (i : I) (m : ℕ) : opK D n γ (theta i ^ m) =
    ((qVar ^ (weightExp D n γ + m * rescaleExp D γ i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      theta i ^ m := by
  induction m with
  | zero => simp [opK_one]
  | succ m ih =>
    rw [pow_succ', opK_mul, ih, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast
    ring

lemma opE_pow_self (i : I) (m : ℕ) : opE D n i (theta i ^ m) =
    (commutatorScalar D i * ∑ s ∈ Finset.range m,
      ((((qVar ^ D.d i) ^ (n i - 2 * s) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((qVar ^ D.d i) ^ (-(n i - 2 * s)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))) •
      theta i ^ (m - 1) := by
  classical
  induction m with
  | zero => simp [opE_one]
  | succ m ih =>
    rw [pow_succ', opE_theta_mul, if_pos rfl, ih, mul_smul_comm, opK_pow, opK_pow, ← sub_smul,
      smul_smul, Nat.add_sub_cancel, Finset.sum_range_succ, mul_add, add_smul]
    congr 1
    · cases m with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, ← pow_succ']
    · rw [map_neg, weightExp_root, (rescaleExp_root i i).1, (rescaleExp_root i i).2, D.dot_self,
        ← zpow_natCast qVar (D.d i), ← zpow_mul, ← zpow_mul]
      ring_nf

lemma opE_pow_of_ne {i j : I} (h : i ≠ j) (m : ℕ) : opE D n i (theta j ^ m) = 0 := by
  classical
  induction m with
  | zero => simp [opE_one]
  | succ m ih => simp [pow_succ', opE_theta_mul, h.symm, ih]

variable (D) in
/-- The left ideal of `f` generated by `θ_i ^ m`, as a subspace. -/
def powerIdeal (i : I) (m : ℕ) : Submodule (RatFunc ℚ) (NegativeHalf D) :=
  LinearMap.range (LinearMap.mulRight (RatFunc ℚ) (theta i ^ m))

lemma theta_mul_mem_powerIdeal {i : I} {m : ℕ} (l : I) {y : NegativeHalf D}
    (hy : y ∈ powerIdeal D i m) : theta l * y ∈ powerIdeal D i m := by
  obtain ⟨z, rfl⟩ := hy
  exact ⟨theta l * z, by simp [mul_assoc]⟩

lemma pow_mem_powerIdeal (i : I) (m : ℕ) : theta i ^ m ∈ powerIdeal D i m := ⟨1, by simp⟩

/-- Induction for the left ideal generated by a power of a generator. -/
lemma powerIdeal_induction {i : I} {m : ℕ} {motive : NegativeHalf D → Prop}
    (pow : motive (theta i ^ m)) (theta : ∀ l x, motive x → motive (theta l * x))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : RatFunc ℚ) x, motive x → motive (c • x)) {y : NegativeHalf D}
    (hy : y ∈ powerIdeal D i m) : motive y := by
  obtain ⟨z, rfl⟩ := hy
  show motive (z * NegativeHalf.theta i ^ m)
  induction z using induction_left with
  | one => rw [one_mul]; exact pow
  | theta l x ih => rw [mul_assoc]; exact theta l _ ih
  | add x y hx hy => rw [add_mul]; exact add _ _ hx hy
  | smul c x hx => rw [smul_mul_assoc]; exact smul c _ hx

lemma opK_mem_powerIdeal (γ : I →₀ ℤ) {i : I} {m : ℕ} {y : NegativeHalf D}
    (hy : y ∈ powerIdeal D i m) : opK D n γ y ∈ powerIdeal D i m := by
  refine powerIdeal_induction (motive := fun y => opK D n γ y ∈ powerIdeal D i m)
    ?_ ?_ ?_ ?_ hy
  · rw [opK_pow]; exact Submodule.smul_mem _ _ (pow_mem_powerIdeal i m)
  · intro l x ih; rw [opK_mul]; exact Submodule.smul_mem _ _ (theta_mul_mem_powerIdeal l ih)
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- For a dominant weight the left ideal generated by `θ_i ^ (n i + 1)` is a submodule of the
Verma module. -/
lemma action_mem_powerIdeal (n : I → ℕ) (i : I) (u : QuantumGroup D.rootLattice qVar)
    {y : NegativeHalf D} (hy : y ∈ powerIdeal D i (n i + 1)) :
    action D (fun l => (n l : ℤ)) u y ∈ powerIdeal D i (n i + 1) := by
  classical
  induction u using QuantumGroup.induction_generators generalizing y with
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ _ hy
  | E l =>
    rw [action_E]
    refine (powerIdeal_induction (motive := fun y => y ∈ powerIdeal D i (n i + 1) ∧
      opE D (fun l => (n l : ℤ)) l y ∈ powerIdeal D i (n i + 1)) ?_ ?_ ?_ ?_ hy).2
    · refine ⟨pow_mem_powerIdeal i _, ?_⟩
      rcases eq_or_ne l i with rfl | h
      · rw [opE_pow_self, sum_sub_eq_zero_of_eq, mul_zero, zero_smul]
        exact zero_mem _
      · rw [opE_pow_of_ne h]
        exact zero_mem _
    · rintro m x ⟨hx, ih⟩
      refine ⟨theta_mul_mem_powerIdeal m hx, ?_⟩
      rw [opE_theta_mul]
      refine add_mem (theta_mul_mem_powerIdeal m ih) ?_
      split_ifs
      · exact Submodule.smul_mem _ _
          (sub_mem (opK_mem_powerIdeal _ hx) (opK_mem_powerIdeal _ hx))
      · exact zero_mem _
    · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨add_mem hx hy, by rw [map_add]; exact add_mem hx' hy'⟩
    · rintro c x ⟨hx, hx'⟩
      exact ⟨Submodule.smul_mem _ _ hx, by rw [map_smul]; exact Submodule.smul_mem _ _ hx'⟩
  | F l => rw [action_F]; exact theta_mul_mem_powerIdeal l hy
  | K γ => rw [action_K]; exact opK_mem_powerIdeal γ hy
  | mul a b ha hb => rw [map_mul]; exact ha (hb hy)
  | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem (ha hy) (hb hy)

end VermaModule

end Canon
