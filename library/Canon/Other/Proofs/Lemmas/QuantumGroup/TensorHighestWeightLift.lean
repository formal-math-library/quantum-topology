import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.QuantumGroup.HighestWeightTensor
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Linear maps out of a tensor product with one more highest weight module

On `X ⊗ f`, with `X = V_{λ₁} ⊗ ⋯ ⊗ V_{λ_ℓ}` and `f` the Verma module of weight `n`, the shear
`x ⊗ u ↦ u (x ⊗ 1)` is bijective, as it is the identity up to shorter words in the second factor.
So a linear map out of `X` into a module over `f` extends to `X ⊗ f`, and to `X ⊗ V(n)` as soon as
it satisfies the relations of the vectors `x ⊗ θ_i ^ (n i + 1)`.

## Main statements

* `Canon.QuantumGroup.HighestWeightTensor.shear_bijective`: the shear is bijective.
* `Canon.QuantumGroup.HighestWeightTensor.exists_lift_snoc`: the extension to one more factor.
-/

noncomputable section

open TensorProduct

namespace Canon.QuantumGroup.HighestWeightTensor

open NegativeHalf (theta toQuantumGroup)
open VermaModule (opK opK_opK opK_mul opK_pow powerIdeal)

universe u v

variable {I : Type u} (D : CartanDatum I) {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (n : I → ℤ)

/-- The action of the quantum group on the product with a Verma module, by the comultiplication
of `HighestWeightTensor`. -/
def vermaAction : QuantumGroup D.rootLattice qVar →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (HighestWeightTensor D lam ⊗[RatFunc ℚ] NegativeHalf D) :=
  Module.endTensorEndAlgHom.comp <|
    (Algebra.TensorProduct.map (action D lam) (VermaModule.action D n)).comp <|
      (Algebra.TensorProduct.comm (RatFunc ℚ) _ _).toAlgHom.comp (comulHom D.rootLattice qVar)

variable {D lam n}

/-- A lowering generator on a product with a Verma module. -/
lemma vermaAction_F (i : I) (x : HighestWeightTensor D lam) (y : NegativeHalf D) :
    vermaAction D lam n (F i) (x ⊗ₜ y) =
      ((F i : QuantumGroup D.rootLattice qVar) • x) ⊗ₜ opK D n (-D.rootLattice.root i) y +
        x ⊗ₜ (theta i * y) := by
  simp [vermaAction, comulHom_F, VermaModule.opF, smul_def, Module.endTensorEndAlgHom_apply,
    add_comm]

variable (D lam n) in
/-- The shear `x ⊗ u ↦ u (x ⊗ 1)`. -/
def shear : HighestWeightTensor D lam ⊗[RatFunc ℚ] NegativeHalf D →ₗ[RatFunc ℚ]
    HighestWeightTensor D lam ⊗[RatFunc ℚ] NegativeHalf D :=
  TensorProduct.lift (LinearMap.mk₂ (RatFunc ℚ)
    (fun x u => vermaAction D lam n (toQuantumGroup D.rootLattice u) (x ⊗ₜ 1))
    (fun x x' u => by simp [add_tmul])
    (fun c x u => by rw [← smul_tmul', map_smul])
    (fun x u u' => by simp)
    (fun c x u => by simp))

lemma shear_tmul (x : HighestWeightTensor D lam) (u : NegativeHalf D) :
    shear D lam n (x ⊗ₜ u) = vermaAction D lam n (toQuantumGroup D.rootLattice u) (x ⊗ₜ 1) := rfl

/-- The shear carries left multiplication in the second factor to the action. -/
lemma shear_lTensor_mulLeft (i : I)
    (z : HighestWeightTensor D lam ⊗[RatFunc ℚ] NegativeHalf D) :
    shear D lam n ((LinearMap.mulLeft (RatFunc ℚ) (theta i)).lTensor _ z) =
      vermaAction D lam n (F i) (shear D lam n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x u => simp [shear_tmul, Module.End.mul_apply]
  | add a b ha hb => simp [ha, hb]

section bijective

variable (D lam) in
/-- The span of the products `x ⊗ θ_{i₁} ⋯ θ_{iᵣ}` with `r < m`. -/
def shorterWords (m : ℕ) :
    Submodule (RatFunc ℚ) (HighestWeightTensor D lam ⊗[RatFunc ℚ] NegativeHalf D) :=
  Submodule.span _ {z | ∃ x : HighestWeightTensor D lam, ∃ w : List I,
    w.length < m ∧ x ⊗ₜ (w.map theta).prod = z}

lemma tmul_mem_shorterWords {m : ℕ} (x : HighestWeightTensor D lam) {w : List I}
    (hw : w.length < m) : x ⊗ₜ (w.map theta).prod ∈ shorterWords D lam m :=
  Submodule.subset_span ⟨x, w, hw, rfl⟩

/-- A group-like element rescales each word. -/
lemma exists_opK_word (γ : I →₀ ℤ) (w : List I) :
    ∃ c : RatFunc ℚ, opK D n γ (w.map theta).prod = c • (w.map theta).prod := by
  induction w with
  | nil => exact ⟨_, by simp only [List.map_nil, List.prod_nil]; exact VermaModule.opK_one γ⟩
  | cons i w ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨_, by rw [List.map_cons, List.prod_cons, opK_mul, hc, mul_smul_comm, smul_smul]⟩

/-- A lowering generator lengthens words by at most one. -/
lemma vermaAction_F_mem_shorterWords (i : I) {m : ℕ}
    {z : HighestWeightTensor D lam ⊗[RatFunc ℚ] NegativeHalf D}
    (hz : z ∈ shorterWords D lam m) :
    vermaAction D lam n (F i) z ∈ shorterWords D lam (m + 1) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, w, hw, rfl⟩ := hz
    obtain ⟨c, hc⟩ := exists_opK_word (D := D) (n := n) (-D.rootLattice.root i) w
    rw [vermaAction_F, hc, tmul_smul]
    refine add_mem (Submodule.smul_mem _ c (tmul_mem_shorterWords _ (by omega))) ?_
    simpa using tmul_mem_shorterWords (m := m + 1) x (w := i :: w) (by simpa using hw)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The shear fixes each word up to shorter ones. -/
lemma shear_sub_mem (x : HighestWeightTensor D lam) (w : List I) :
    shear D lam n (x ⊗ₜ (w.map theta).prod) - x ⊗ₜ (w.map theta).prod ∈
      shorterWords D lam w.length := by
  induction w with
  | nil => simp [shear_tmul]
  | cons i w ih =>
    obtain ⟨c, hc⟩ := exists_opK_word (D := D) (n := n) (-D.rootLattice.root i) w
    have e := vermaAction_F_mem_shorterWords (n := n) i ih
    rw [map_sub, vermaAction_F, hc, tmul_smul, shear_tmul, ← Module.End.mul_apply, ← map_mul,
      ← NegativeHalf.toQuantumGroup_theta (R := D.rootLattice) i, ← map_mul, sub_add_eq_sub_sub,
      sub_right_comm] at e
    rw [List.map_cons, List.prod_cons, List.length_cons, shear_tmul]
    have h2 := add_mem e (Submodule.smul_mem _ c
      (tmul_mem_shorterWords ((F i : QuantumGroup D.rootLattice qVar) • x)
        (Nat.lt_succ_self w.length)))
    rwa [NegativeHalf.toQuantumGroup_theta, sub_add_cancel] at h2

lemma shear_sub_mem_of_mem {m : ℕ}
    {z : HighestWeightTensor D lam ⊗[RatFunc ℚ] NegativeHalf D}
    (hz : z ∈ shorterWords D lam (m + 1)) : shear D lam n z - z ∈ shorterWords D lam m := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, w, hw, rfl⟩ := hz
    refine Submodule.span_mono ?_ (shear_sub_mem x w)
    rintro _ ⟨y, u, hu, rfl⟩
    exact ⟨y, u, by omega, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_sub_add_comm]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ c ha

lemma shorterWords_zero : shorterWords D lam 0 = ⊥ := by
  simp [shorterWords]

lemma exists_mem_shorterWords (z : HighestWeightTensor D lam ⊗[RatFunc ℚ] NegativeHalf D) :
    ∃ m, z ∈ shorterWords D lam m := by
  have hmono : Monotone (shorterWords D lam) := fun a b hab =>
    Submodule.span_mono fun _ ⟨x, w, hw, e⟩ => ⟨x, w, by omega, e⟩
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _⟩
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨m', hm'⟩ := hb
    exact ⟨m + m', add_mem (hmono (Nat.le_add_right m m') hm) (hmono (Nat.le_add_left m' m) hm')⟩
  | tmul x u =>
    induction u using NegativeHalf.induction_left generalizing x with
    | one => exact ⟨1, by simpa using tmul_mem_shorterWords (m := 1) x (w := []) (by simp)⟩
    | theta i u hu =>
      obtain ⟨m, hm⟩ := hu x
      refine ⟨m + 1, ?_⟩
      have h : (LinearMap.mulLeft (RatFunc ℚ) (theta i)).lTensor (HighestWeightTensor D lam)
          (x ⊗ₜ u) ∈ (shorterWords D lam m).map
            ((LinearMap.mulLeft (RatFunc ℚ) (theta i)).lTensor (HighestWeightTensor D lam)) :=
        ⟨_, hm, rfl⟩
      rw [shorterWords, Submodule.map_span] at h
      simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨y, w, hw, rfl⟩, rfl⟩
      exact ⟨y, i :: w, by simpa using hw, by simp⟩
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha x
      obtain ⟨m', hm'⟩ := hb x
      rw [tmul_add]
      exact ⟨m + m',
        add_mem (hmono (Nat.le_add_right m m') hm) (hmono (Nat.le_add_left m' m) hm')⟩
    | smul c a ha =>
      obtain ⟨m, hm⟩ := ha x
      exact ⟨m, by rw [tmul_smul]; exact Submodule.smul_mem _ c hm⟩

/-- The shear is bijective. -/
theorem shear_bijective : Function.Bijective (shear D lam n) := by
  refine ⟨(injective_iff_map_eq_zero (shear D lam n)).2 fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨m, hm⟩ := exists_mem_shorterWords z
    induction m with
    | zero => simpa [shorterWords_zero] using hm
    | succ m ih =>
      refine ih ?_
      have h := shear_sub_mem_of_mem (n := n) hm
      rwa [hz, zero_sub, Submodule.neg_mem_iff] at h
  · obtain ⟨m, hm⟩ := exists_mem_shorterWords z
    induction m generalizing z with
    | zero => exact ⟨0, by simpa [shorterWords_zero, eq_comm] using hm⟩
    | succ m ih =>
      obtain ⟨y, hy⟩ := ih _ (shear_sub_mem_of_mem (n := n) hm)
      exact ⟨z - y, by rw [map_sub, hy, sub_sub_cancel]⟩

end bijective

section expansion

variable (D n)

/-- The coefficient of `F_i ^ a x ⊗ θ_i ^ (m - a)` in the preimage of `x ⊗ θ_i ^ m` under the
shear. -/
def powerCoeff (i : I) (m a : ℕ) : RatFunc ℚ :=
  (-1) ^ a * (((qVar ^ D.d i) ^ ((a : ℤ) * ((m : ℤ) - 1 - n i)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
    qBinom (qVar ^ D.d i) m a

lemma powerCoeff_zero_right (i : I) (m : ℕ) : powerCoeff D n i m 0 = 1 := by
  simp [powerCoeff]

lemma powerCoeff_self_succ (i : I) (m : ℕ) : powerCoeff D n i m (m + 1) = 0 := by
  simp [powerCoeff, qBinom_eq_zero_of_lt _ (Nat.lt_succ_self m)]

lemma powerCoeff_succ_succ (i : I) (m a : ℕ) :
    powerCoeff D n i (m + 1) (a + 1) = powerCoeff D n i m (a + 1) -
      (((qVar ^ D.d i) ^ (2 * (m : ℤ) - n i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        powerCoeff D n i m a := by
  have e1 : (qVar ^ D.d i) ^ (((a : ℤ) + 1) * ((m : ℤ) - n i)) *
      (qVar ^ D.d i) ^ (-((a : ℤ) + 1)) =
      (qVar ^ D.d i) ^ (((a : ℤ) + 1) * ((m : ℤ) - 1 - n i)) := by
    rw [← zpow_add]; ring_nf
  have e2 : (qVar ^ D.d i) ^ (((a : ℤ) + 1) * ((m : ℤ) - n i)) *
      (qVar ^ D.d i) ^ ((m : ℤ) - a) =
      (qVar ^ D.d i) ^ (2 * (m : ℤ) - n i) * (qVar ^ D.d i) ^ ((a : ℤ) * ((m : ℤ) - 1 - n i)) := by
    rw [← zpow_add, ← zpow_add]; ring_nf
  simp only [powerCoeff, qBinom_succ_succ', Nat.cast_succ,
    show (m : ℤ) + 1 - 1 - n i = m - n i by ring, pow_succ]
  have h1 := congrArg (Units.val : (RatFunc ℚ)ˣ → RatFunc ℚ) e1
  have h2 := congrArg (Units.val : (RatFunc ℚ)ˣ → RatFunc ℚ) e2
  simp only [Units.val_mul] at h1 h2
  linear_combination (-(-1) ^ a * qBinom (qVar ^ D.d i) m (a + 1)) * h1 +
    (-(-1) ^ a * qBinom (qVar ^ D.d i) m a) * h2

variable {D n}

lemma opK_neg_root_pow (i : I) (m : ℕ) :
    opK D n (-D.rootLattice.root i) (theta i ^ m) =
      (((qVar ^ D.d i) ^ (2 * (m : ℤ) - n i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • theta i ^ m := by
  rw [opK_pow, map_neg, VermaModule.weightExp_root, (VermaModule.rescaleExp_root i i).2,
    D.dot_self, ← zpow_natCast qVar (D.d i), ← zpow_mul]
  ring_nf

/-- The preimage of `x ⊗ θ_i ^ m` under the shear. -/
lemma shear_sum_powerCoeff (i : I) (m : ℕ) (x : HighestWeightTensor D lam) :
    shear D lam n (∑ a ∈ Finset.range (m + 1), powerCoeff D n i m a •
      (((F i : QuantumGroup D.rootLattice qVar) ^ a • x) ⊗ₜ (theta i ^ (m - a)))) =
      x ⊗ₜ (theta i ^ m) := by
  induction m generalizing x with
  | zero => simp [powerCoeff_zero_right, shear_tmul]
  | succ m ih =>
    have h := congrArg (vermaAction D lam n (F i)) (ih x)
    rw [← shear_lTensor_mulLeft, vermaAction_F, opK_neg_root_pow, tmul_smul,
      ← pow_succ', ← sub_eq_iff_eq_add', ← ih, ← map_smul, ← map_sub] at h
    rw [← h]
    congr 1
    simp only [map_sum, map_smul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, Finset.smul_sum,
      smul_smul, ← pow_succ, ← pow_succ']
    have e : ∀ a ∈ Finset.range (m + 1), powerCoeff D n i (m + 1) (a + 1) •
        (((F i : QuantumGroup D.rootLattice qVar) ^ (a + 1) • x) ⊗ₜ[RatFunc ℚ]
          (theta (D := D) i ^ (m + 1 - (a + 1)))) =
        powerCoeff D n i m (a + 1) • (((F i : QuantumGroup D.rootLattice qVar) ^ (a + 1) • x)
          ⊗ₜ[RatFunc ℚ] (theta (D := D) i ^ (m - a))) -
        ((((qVar ^ D.d i) ^ (2 * (m : ℤ) - n i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          powerCoeff D n i m a) • (((F i : QuantumGroup D.rootLattice qVar) ^ (a + 1) • x)
          ⊗ₜ[RatFunc ℚ] (theta (D := D) i ^ (m - a))) := fun a _ => by
      rw [powerCoeff_succ_succ, sub_smul, Nat.succ_sub_succ]
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_congr rfl e, Finset.sum_sub_distrib,
      sub_add_eq_add_sub]
    congr 1
    rw [Finset.sum_range_succ' (fun a => powerCoeff D n i m a • _) m, Finset.sum_range_succ,
      powerCoeff_self_succ, zero_smul, add_zero, powerCoeff_zero_right, powerCoeff_zero_right]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [show m - (a + 1) + 1 = m - a by have := Finset.mem_range.1 ha; omega]

end expansion

/-- A linear map out of `V_{λ₁} ⊗ ⋯ ⊗ V_{λ_ℓ}` into an `f`-module `W` extends to one more factor
`V(λ)`, with `θ_i` standing for `F_i`, if for all `i` and `x` the vector that
`∑ (-1) ^ a [N, a] F_i ^ (N - a) (F_i ^ a x ⊗ v_λ) = 0` prescribes vanishes, `N = λ(h_i) + 1`. -/
theorem exists_lift_snoc {m : ℕ} (μ : Fin (m + 1) → I → ℕ) {W : Type v} [AddCommGroup W]
    [Module (RatFunc ℚ) W] (ρ : NegativeHalf D →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) W)
    (r : HighestWeightTensor D (Fin.init μ) →ₗ[RatFunc ℚ] W)
    (h : ∀ i x, ∑ a ∈ Finset.range (μ (Fin.last m) i + 1 + 1),
      ((-1) ^ a * qBinom (qVar ^ D.d i) (μ (Fin.last m) i + 1) a : RatFunc ℚ) •
        ρ (theta i ^ (μ (Fin.last m) i + 1 - a))
          (r ((F i : QuantumGroup D.rootLattice qVar) ^ a • x)) = 0) :
    ∃ ζ : HighestWeightTensor D μ →ₗ[RatFunc ℚ] W,
      (∀ x, ζ (snoc D μ (x ⊗ₜ highestWeightVector D (μ (Fin.last m)))) = r x) ∧
        ∀ i z, ζ ((F i : QuantumGroup D.rootLattice qVar) • z) = ρ (theta i) (ζ z) := by
  set N : I → ℕ := μ (Fin.last m)
  let nz : I → ℤ := fun i => N i
  let S := LinearEquiv.ofBijective (shear D (Fin.init μ) nz) shear_bijective
  let A : (HighestWeightTensor D (Fin.init μ)) ⊗[RatFunc ℚ] NegativeHalf D →ₗ[RatFunc ℚ] W :=
    TensorProduct.lift ρ.toLinearMap.flip ∘ₗ r.rTensor (NegativeHalf D)
  have hA : ∀ x u, A (x ⊗ₜ u) = ρ u (r x) := fun x u => rfl
  let Γ : (HighestWeightTensor D (Fin.init μ)) ⊗[RatFunc ℚ] NegativeHalf D →ₗ[RatFunc ℚ] W :=
    A ∘ₗ S.symm.toLinearMap
  have hΓ : ∀ z, Γ (shear D (Fin.init μ) nz z) = A z := fun z => by
    show A (S.symm (S z)) = _
    rw [S.symm_apply_apply]
  have hΓF : ∀ i z, Γ (vermaAction D (Fin.init μ) nz (F i) z) = ρ (theta i) (Γ z) := by
    intro i z
    obtain ⟨z, rfl⟩ := shear_bijective (n := nz) |>.2 z
    rw [← shear_lTensor_mulLeft, hΓ, hΓ]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x u => simp [hA, Module.End.mul_apply]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hpow : ∀ i x, Γ (x ⊗ₜ (theta i ^ (N i + 1))) = 0 := by
    intro i x
    rw [← shear_sum_powerCoeff (n := nz) i (N i + 1) x, hΓ]
    simp only [map_sum, map_smul, hA]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (h i x)
    simp [powerCoeff, nz, N]
  have hker : ∀ w ∈ dominantKernel D N, ∀ γ x, Γ (x ⊗ₜ opK D nz γ w) = 0 := by
    intro w hw
    refine Submodule.iSup_induction (motive := fun w => ∀ γ x, Γ (x ⊗ₜ opK D nz γ w) = 0) _ hw
      (fun i w hw => ?_) (by simp) fun a b ha hb γ x => by
        rw [map_add, tmul_add, map_add, ha, hb, add_zero]
    refine VermaModule.powerIdeal_induction
      (motive := fun w => ∀ γ x, Γ (x ⊗ₜ opK D nz γ w) = 0) ?_ ?_ ?_ ?_ hw
    · intro γ x
      rw [opK_pow, tmul_smul, map_smul, hpow, smul_zero]
    · intro l w ih γ x
      rw [opK_mul, tmul_smul, map_smul]
      refine smul_eq_zero_of_right _ ?_
      have e := hΓF l (x ⊗ₜ opK D nz γ w)
      rw [ih, map_zero, vermaAction_F, map_add, ← Module.End.mul_apply, opK_opK, ih, zero_add] at e
      exact e
    · intro a b ha hb γ x
      rw [map_add, tmul_add, map_add, ha, hb, add_zero]
    · intro c a ha γ x
      rw [map_smul, tmul_smul, map_smul, ha, smul_zero]
  let p : (HighestWeightTensor D (Fin.init μ)) ⊗[RatFunc ℚ] NegativeHalf D →ₗ[RatFunc ℚ]
      HighestWeightTensor D μ :=
    (snoc D μ).toLinearMap ∘ₗ (projHighestWeight D N).lTensor (HighestWeightTensor D (Fin.init μ))
  have hp : Function.Surjective p :=
    (snoc D μ).surjective.comp (LinearMap.lTensor_surjective _ projHighestWeight_surjective)
  have hpΓ : LinearMap.ker p ≤ LinearMap.ker Γ := by
    intro z hz
    have hz' : (projHighestWeight D N).lTensor (HighestWeightTensor D (Fin.init μ)) z = 0 := by
      simpa [p] using hz
    obtain ⟨y, rfl⟩ := (lTensor_exact (HighestWeightTensor D (Fin.init μ))
      (LinearMap.exact_subtype_ker_map (projHighestWeight D N)) projHighestWeight_surjective
        z).1 hz'
    rw [LinearMap.mem_ker]
    clear hz hz'
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul x w =>
      have := hker w ((projHighestWeight_eq_zero_iff _).1 w.2) 0 x
      rw [VermaModule.opK_zero] at this
      exact this
    | add a b ha hb => simp [ha, hb]
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.2 hp)
  have hsp : ∀ z, Γ (s (p z)) = Γ z := fun z => by
    rw [← sub_eq_zero, ← map_sub]
    refine hpΓ ?_
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply p s, hs]
    simp
  refine ⟨Γ ∘ₗ s, fun x => ?_, fun i z => ?_⟩
  · have e : p (x ⊗ₜ 1) = snoc D μ (x ⊗ₜ highestWeightVector D N) := by simp [p]
    rw [← e, LinearMap.comp_apply, hsp]
    have h1 := hΓ (x ⊗ₜ 1)
    rw [shear_tmul, map_one, map_one] at h1
    simpa [hA] using h1
  · obtain ⟨z, rfl⟩ := hp z
    have e : (F i : QuantumGroup D.rootLattice qVar) • p z =
        p (vermaAction D (Fin.init μ) nz (F i) z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        show (F i : QuantumGroup D.rootLattice qVar) • snoc D μ (x ⊗ₜ projHighestWeight D N y) =
          snoc D μ ((projHighestWeight D N).lTensor (HighestWeightTensor D (Fin.init μ))
            (vermaAction D (Fin.init μ) nz (F i) (x ⊗ₜ y)))
        rw [F_smul_snoc, vermaAction_F, map_add, map_add, LinearMap.lTensor_tmul,
          LinearMap.lTensor_tmul, projHighestWeight_opK, projHighestWeight_theta_mul]
      | add a b ha hb => simp only [map_add, smul_add, ha, hb]
    simp only [LinearMap.comp_apply, e, hsp, hΓF]

end Canon.QuantumGroup.HighestWeightTensor

end
