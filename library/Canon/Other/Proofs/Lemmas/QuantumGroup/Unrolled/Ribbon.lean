import Canon.Other.Proofs.Lemmas.Category.BraidingEvaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Twist
import Canon.Other.Proofs.QuantumGroup.Unrolled.Typical

/-!
# The balancing of the category of weight modules

The inverse of Ohtsuki's operator is the balancing of the pivotal element `K^(1-r)`. It is
compatible with duals: this is checked on modules without integral weights, and passes to every
module because tensoring with a module of generic highest weight reaches those.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

attribute [local instance] rMatrixBraidedCategory

variable {r : ℕ} [r.AtLeastTwo]

/-- The underlying linear map of a morphism of weight modules. -/
abbrev linearMap {X Y : UnrolledWeightModule r} (f : X ⟶ Y) : X.obj →ₗ[ℂ] Y.obj :=
  f.hom.hom.hom.hom

lemma linearMap_comm {X Y : UnrolledWeightModule r} (f : X ⟶ Y) (u : UnrolledQuantumGroup.Carrier r)
    (x : X.obj) : linearMap f (X.obj.action u x) = Y.obj.action u (linearMap f x) :=
  FinDimModule.comm_apply f.hom u x

/-- The isomorphism with the double dual given by `K^(1-r)`. -/
def pivotIso (X : UnrolledWeightModule r) : X ≅ (Xᘁ)ᘁ :=
  ObjectProperty.isoMk _ (FinDimModule.pivotalMap (isPivotalElement_Kinv_pow (r := r)) X.obj)

/-- The pivotal structure given by `K^(1-r)`. -/
@[implicit_reducible]
def pivotal : PivotalCategory (UnrolledWeightModule r) where
  pivotalIso := pivotIso
  pivotalIso_naturality f := ObjectProperty.hom_ext _ <|
    (FinDimModule.pivotalCategory (isPivotalElement_Kinv_pow (r := r))).pivotalIso_naturality f.hom
  pivotalIso_tensor X Y := ObjectProperty.hom_ext _ <|
    (FinDimModule.pivotalCategory (isPivotalElement_Kinv_pow
        (r := r))).pivotalIso_tensor X.obj Y.obj

lemma drinfeldMorphism_apply (X : UnrolledWeightModule r) (x : X.obj) (φ : Module.Dual ℂ X.obj) :
    DFunLike.coe (F := Module.Dual ℂ (Module.Dual ℂ X.obj))
        (linearMap (drinfeldMorphism X) x) φ =
      φ (X.obj.action (Kinv ^ (r - 1)) (twistOperator X.obj x)) := by
  rw [← contractLeft_rMatrixBraiding X.property]
  exact congrArg (fun g : X ⊗ Xᘁ ⟶ 𝟙_ (UnrolledWeightModule r) => linearMap g (x ⊗ₜ[ℂ] φ))
    (drinfeldMorphism_whiskerRight_comp_evaluation X)

/-- The balancing of the pivotal element `K^(1-r)`. -/
def balancing (X : UnrolledWeightModule r) : X ≅ X :=
  letI := pivotal (r := r)
  pivotalBalancing X

lemma twistOperator_balancing (X : UnrolledWeightModule r) (x : X.obj) :
    twistOperator X.obj (linearMap (balancing X).hom x) = x := by
  let := pivotal (r := r)
  have e : ∀ φ : Module.Dual ℂ X.obj,
      φ (X.obj.action (Kinv ^ (r - 1)) (twistOperator X.obj (linearMap (balancing X).hom x))) =
        φ (X.obj.action (Kinv ^ (r - 1)) x) := fun φ => by
    rw [← drinfeldMorphism_apply]
    exact congrArg (fun g : X ⟶ (Xᘁ)ᘁ =>
      DFunLike.coe (F := Module.Dual ℂ (Module.Dual ℂ X.obj)) (linearMap g x) φ)
      (pivotalBalancing_comp_drinfeldMorphism X)
  have h := congrArg (X.obj.action (K ^ (r - 1))) (Module.eval_apply_injective ℂ (LinearMap.ext e))
  have hK : ∀ y, X.obj.action (K ^ (r - 1)) (X.obj.action (Kinv ^ (r - 1)) y) = y := fun y => by
    rw [← Module.End.mul_apply, ← map_mul, K_pow_mul_Kinv_pow, map_one, Module.End.one_apply]
  rwa [hK, hK] at h

lemma balancing_twistOperator (X : UnrolledWeightModule r) (x : X.obj) :
    linearMap (balancing X).hom (twistOperator X.obj x) = x := by
  have h : ∀ y : X.obj, twistOperator X.obj y = linearMap (balancing X).inv y := fun y => by
    have e := twistOperator_balancing X (linearMap (balancing X).inv y)
    rwa [show linearMap (balancing X).hom (linearMap (balancing X).inv y) = y from
      congrArg (fun g : X ⟶ X => linearMap g y) (balancing X).inv_hom_id] at e
  rw [h]
  exact congrArg (fun g : X ⟶ X => linearMap g x) (balancing X).inv_hom_id

lemma twistOperator_eq_inv (X : UnrolledWeightModule r) :
    twistOperator X.obj = linearMap (balancing X).inv := LinearMap.ext fun y => by
  have e := twistOperator_balancing X (linearMap (balancing X).inv y)
  rwa [show linearMap (balancing X).hom (linearMap (balancing X).inv y) = y from
    congrArg (fun g : X ⟶ X => linearMap g y) (balancing X).inv_hom_id] at e

lemma twistOperator_action (X : UnrolledWeightModule r) (u : UnrolledQuantumGroup.Carrier r)
    (x : X.obj) :
    twistOperator X.obj (X.obj.action u x) = X.obj.action u (twistOperator X.obj x) := by
  rw [twistOperator_eq_inv]; exact linearMap_comm (balancing X).inv u x

lemma twistOperator_natural {X Y : UnrolledWeightModule r} (f : X ⟶ Y) (x : X.obj) :
    twistOperator Y.obj (linearMap f x) = linearMap f (twistOperator X.obj x) := by
  let := pivotal (r := r)
  obtain ⟨y, rfl⟩ : ∃ y, linearMap (balancing X).hom y = x :=
    ⟨_, balancing_twistOperator X x⟩
  rw [twistOperator_balancing]
  conv_rhs => rw [← twistOperator_balancing Y (linearMap f y)]
  exact congrArg (fun g : X ⟶ Y => twistOperator Y.obj (linearMap g y))
    (pivotalBalancing_naturality f).symm

/-- The transpose of Ohtsuki's operator of `X` is that of the dual of `X`. -/
def IsDualCompatible (X : UnrolledWeightModule r) : Prop :=
  ∀ (φ : Module.Dual ℂ X.obj) (x : X.obj),
    DFunLike.coe (F := Module.Dual ℂ X.obj) (twistOperator (FinDimModule.dualModule X.obj) φ) x =
      φ (twistOperator X.obj x)

lemma isDualCompatible_of_noIntegralWeight {X : UnrolledWeightModule r}
    (hX : NoIntegralWeight X.obj) : IsDualCompatible X := by
  set D := FinDimModule.dualModule X.obj
  have hDw : isWeightModule r D := isWeightModule_dual X.property
  have hD : NoIntegralWeight D := by
    intro n
    refine (Submodule.eq_bot_iff _).2 fun φ hφ => ?_
    obtain ⟨ψ, rfl⟩ : ∃ ψ : Module.Dual ℂ X.obj, (ψ : D) = φ := ⟨φ, rfl⟩
    refine linearMap_ext_of_iSup X.property.1 fun μ v hv => ?_
    rcases dual_apply_eq_zero_or hφ hv with h | h
    · exact h
    · have h0 : v = 0 := by
        by_contra h0; exact hX.ne_intCast hv h0 (-n) (by rw [h]; push_cast; rfl)
      rw [h0]; exact map_zero _
  suffices key : twistOperator D = (Module.Dual.transpose (twistOperator X.obj) :
      Module.End ℂ (Module.Dual ℂ X.obj)) from fun φ x => by
    rw [show twistOperator D φ = _ from LinearMap.congr_fun key φ]; rfl
  refine ext_highest hDw hD fun ν φ₀ hφ hE j _ => ?_
  obtain ⟨φ, rfl⟩ : ∃ φ : Module.Dual ℂ X.obj, (φ : D) = φ₀ := ⟨φ₀, rfl⟩
  suffices base : twistOperator D φ =
      (Module.Dual.transpose (twistOperator X.obj) : Module.End ℂ (Module.Dual ℂ X.obj)) φ by
    rw [show twistOperator D (D.action (F ^ j) φ) = D.action (F ^ j) (twistOperator D φ) from
      twistOperator_action (UnrolledWeightModule.dual X) _ φ, base]
    refine LinearMap.ext fun x => ?_
    show φ (twistOperator X.obj
        (X.obj.action (HopfAlgebra.antipode ℂ (F ^ j : UnrolledQuantumGroup.Carrier r)) x)) =
      φ (X.obj.action (HopfAlgebra.antipode ℂ
        (F ^ j : UnrolledQuantumGroup.Carrier r)) (twistOperator X.obj x))
    rw [twistOperator_action]
  rw [twistOperator_highest hDw hφ hE]
  refine ext_highest X.property hX fun l h hh hE' i hi => ?_
  show qPow r (((r - 1 : ℕ) : ℂ) * ν - ν ^ 2 / 2) *
      φ (X.obj.action (F ^ i) h) =
    φ (twistOperator X.obj (X.obj.action (F ^ i) h))
  rw [twistOperator_action, twistOperator_highest X.property hh hE', map_smul, map_smul,
    smul_eq_mul]
  have him : ∀ y, φ (X.obj.action E y) = 0 := by
    intro y
    have e : φ (X.obj.action
        (HopfAlgebra.antipode ℂ (E : UnrolledQuantumGroup.Carrier r)) (X.obj.action K y)) = 0 :=
      congrArg (fun g : Module.Dual ℂ X.obj => g (X.obj.action K y)) hE
    rwa [antipode_E, map_neg, LinearMap.neg_apply, map_mul, Module.End.mul_apply,
      ← Module.End.mul_apply (X.obj.action Kinv), ← map_mul, Kinv_mul_K, map_one,
      Module.End.one_apply, map_neg, neg_eq_zero] at e
  by_cases h0 : h = 0
  · simp [h0]
  have hl := hX.ne_intCast hh h0
  rcases Nat.lt_or_ge (i + 1) r with hi' | hi'
  · have hz : φ (X.obj.action (F ^ i) h) = 0 := by
      have e := him (X.obj.action (F ^ (i + 1)) h)
      rw [E_F_pow_highest X.property hh hE', map_smul, smul_eq_mul] at e
      exact (mul_eq_zero.1 e).resolve_left (loweringCoeff_ne_zero hl hi')
    rw [hz, mul_zero, mul_zero]
  · rcases dual_apply_eq_zero_or hφ (F_pow_mem_weightSpace hh i) with hz | hν
    · rw [hz, mul_zero, mul_zero]
    · have hi2 : (i : ℂ) = ((r - 1 : ℕ) : ℂ) := by
        norm_cast; omega
      congr 2
      rw [← hi2, show ν = -(l - 2 * i) by rw [hν]; ring]
      ring

/-- Compatibility with duals in the form of the balancing and its mate. -/
lemma isDualCompatible_iff (X : UnrolledWeightModule r) :
    IsDualCompatible X ↔ (balancing Xᘁ).hom = (balancing X).homᘁ := by
  have happ : ∀ (f : X ⟶ X) (φ : Module.Dual ℂ X.obj) (x : X.obj),
      DFunLike.coe (F := Module.Dual ℂ X.obj) (linearMap (fᘁ) φ) x = φ (linearMap f x) :=
    fun f φ x => congrArg (fun g : Xᘁ ⊗ X ⟶ 𝟙_ (UnrolledWeightModule r) =>
      linearMap g (φ ⊗ₜ[ℂ] x)) (rightAdjointMate_comp_evaluation f)
  constructor
  · intro h
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
      (LinearMap.ext fun φ => ?_)))
    show linearMap (balancing Xᘁ).hom φ = linearMap ((balancing X).homᘁ) φ
    have e : twistOperator (FinDimModule.dualModule X.obj) (linearMap ((balancing X).homᘁ) φ) = φ :=
      LinearMap.ext fun x => by
        refine (h _ x).trans ((happ _ _ _).trans ?_)
        rw [balancing_twistOperator]
    conv_lhs => rw [← e]
    exact balancing_twistOperator Xᘁ _
  · intro h φ x
    obtain ⟨ψ, rfl⟩ : ∃ ψ, linearMap (balancing Xᘁ).hom ψ = φ :=
      ⟨_, balancing_twistOperator Xᘁ φ⟩
    refine (congrArg (fun g : Module.Dual ℂ X.obj => g x) (twistOperator_balancing Xᘁ ψ)).trans ?_
    rw [h]
    refine Eq.trans ?_ (happ _ ψ _).symm
    rw [balancing_twistOperator]

lemma isDualCompatible_of_surjective {Z W : UnrolledWeightModule r} (f : Z ⟶ W)
    (hf : Function.Surjective (linearMap f)) (h : IsDualCompatible Z) : IsDualCompatible W := by
  intro φ x
  obtain ⟨z, rfl⟩ := hf x
  have happ : ∀ (φ : Module.Dual ℂ W.obj) (z : Z.obj),
      DFunLike.coe (F := Module.Dual ℂ Z.obj) (linearMap (fᘁ) φ) z = φ (linearMap f z) :=
    fun φ z => congrArg (fun g : Wᘁ ⊗ Z ⟶ 𝟙_ (UnrolledWeightModule r) =>
      linearMap g (φ ⊗ₜ[ℂ] z)) (rightAdjointMate_comp_evaluation f)
  rw [twistOperator_natural f, ← happ φ]
  refine ((happ _ z).symm.trans ?_).trans (h _ z)
  exact congrArg (fun g : Module.Dual ℂ Z.obj => g z) (twistOperator_natural (fᘁ) φ).symm

/-- A module spanned by vectors of weights outside the integers has no integral weight. -/
lemma noIntegralWeight_of_span {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)} (S : Set ℂ)
    (hS : ∀ μ ∈ S, ∀ n : ℤ, μ ≠ n) (h : ⨆ μ ∈ S, weightSpace X μ = ⊤) : NoIntegralWeight X := by
  classical
  intro n
  have e := eigenspace_eq_of_iSup_eq_top (f := X.action H)
    (W := fun μ => ⨆ _ : μ ∈ S, weightSpace X μ) (fun μ => iSup_le fun _ => le_rfl) h (n : ℂ)
  rw [weightSpace, e]
  exact le_bot_iff.1 (iSup_le fun hn => absurd rfl (hS _ hn n))

theorem isDualCompatible (W : UnrolledWeightModule r) : IsDualCompatible W := by
  classical
  let := pivotal (r := r)
  set T := (Module.End.finite_hasEigenvalue (W.obj.action H)).toFinset
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ μ ∈ T, |μ.im| < t :=
    ⟨1 + ∑ μ ∈ T, |μ.im|, fun μ hμ => by
      have := Finset.single_le_sum (f := fun μ : ℂ => |μ.im|) (fun ν _ => abs_nonneg _) hμ
      linarith⟩
  set s : ℝ := max t 1 with hs
  have hs0 : 0 < s := lt_of_lt_of_le one_pos (le_max_right _ _)
  set V := highestWeightModule r (Complex.I * s)
  have hwim : ∀ i : ℕ, (hwWeight r (Complex.I * s) i).im = s := by intro i; simp [hwWeight]
  have hVspan : ⨆ μ ∈ {μ : ℂ | μ.im = s}, weightSpace V.obj μ = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨w, rfl⟩ : ∃ w : Fin r → ℂ, (w : V.obj) = v := ⟨v, rfl⟩
    rw [show w = ∑ i, w i • (Pi.single i 1 : Fin r → ℂ) by ext j; simp [Pi.single_apply]]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem (hwWeight r (Complex.I * s) i)
      (Submodule.mem_iSup_of_mem (hwim i) (Module.End.mem_eigenspace_iff.2 ?_))
    show UnrolledQuantumGroup.lift _ _ _ _ _ (hw_rel r _) H (Pi.single i 1) = _
    rw [lift_H, hwDiag_single]
    rfl
  have hV : NoIntegralWeight V.obj := noIntegralWeight_of_span _ (fun μ hμ n e => by
    rw [Set.mem_ofPred_eq, e, Complex.intCast_im] at hμ; linarith) hVspan
  have hVW : NoIntegralWeight (V ⊗ W).obj := by
    suffices h : ∀ u : V.obj ⊗[ℂ] W.obj,
        (u : (V ⊗ W).obj) ∈ ⨆ μ ∈ {μ : ℂ | μ.im ≠ 0}, weightSpace (V ⊗ W).obj μ from
      noIntegralWeight_of_span {μ : ℂ | μ.im ≠ 0} (fun μ hμ n e => hμ (by simp [e]))
        (eq_top_iff.2 fun v _ => h v)
    intro u
    induction u using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | tmul a b =>
      induction (hVspan ▸ Submodule.mem_top : a ∈ ⨆ μ ∈ {μ : ℂ | μ.im = s}, weightSpace V.obj μ)
          using Submodule.iSup_induction' with
      | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
      | add a a' _ _ ha ha' => rw [TensorProduct.add_tmul]; exact add_mem ha ha'
      | mem μ x hx =>
      by_cases hμ : μ ∈ {μ : ℂ | μ.im = s}
      swap
      · rw [show x = 0 by simpa [hμ] using hx, TensorProduct.zero_tmul]; exact zero_mem _
      rw [iSup_pos hμ] at hx
      induction (W.property.1 ▸ Submodule.mem_top : b ∈ ⨆ ν, weightSpace W.obj ν) using
          Submodule.iSup_induction' with
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add a a' _ _ ha ha' => rw [TensorProduct.tmul_add]; exact add_mem ha ha'
      | mem ν y hy =>
      by_cases hy0 : y = 0
      · rw [hy0, TensorProduct.tmul_zero]; exact zero_mem _
      refine Submodule.mem_iSup_of_mem (μ + ν) (Submodule.mem_iSup_of_mem ?_
        (tmul_mem_weightSpace hx hy))
      have hν : ν ∈ T := by
        simpa [T] using Module.End.hasEigenvalue_of_hasEigenvector ⟨hy, hy0⟩
      show (μ + ν).im ≠ 0
      rw [Complex.add_im, show μ.im = s from hμ]
      have := ht ν hν
      have := le_max_left t 1
      have := neg_abs_le ν.im
      linarith
  have hVd : NoIntegralWeight (Vᘁ).obj := by
    intro n
    refine (Submodule.eq_bot_iff _).2 fun φ hφ => ?_
    obtain ⟨ψ, rfl⟩ : ∃ ψ : Module.Dual ℂ V.obj, (ψ : (Vᘁ).obj) = φ := ⟨φ, rfl⟩
    refine linearMap_ext_of_iSup V.property.1 fun μ v hv => ?_
    rcases dual_apply_eq_zero_or hφ hv with h | h
    · exact h
    · have h0 : v = 0 := by
        by_contra h0; exact hV.ne_intCast hv h0 (-n) (by rw [h]; push_cast; rfl)
      rw [h0]; exact map_zero _
  have h₁ := (isDualCompatible_iff _).1 (isDualCompatible_of_noIntegralWeight (X := Vᘁ) hVd)
  have h₂ := (isDualCompatible_iff _).1 (isDualCompatible_of_noIntegralWeight (X := V ⊗ W) hVW)
  refine isDualCompatible_of_surjective
    ((α_ Vᘁ V W).inv ≫ ε_ V Vᘁ ▷ W ≫ (λ_ W).hom) ?_ ((isDualCompatible_iff _).2
      (rightDual_tensor_of_balanced (fun X => (balancing X).hom)
        (fun f => pivotalBalancing_naturality f) (fun X Y => pivotalBalancing_tensor X Y) h₁ h₂))
  intro w
  refine ⟨((LinearMap.proj (⟨0, NeZero.pos r⟩ : Fin r) : Module.Dual ℂ (Fin r → ℂ))) ⊗ₜ[ℂ]
    ((Pi.single (⟨0, NeZero.pos r⟩ : Fin r) 1 : Fin r → ℂ) ⊗ₜ[ℂ] w), ?_⟩
  show (Pi.single (⟨0, NeZero.pos r⟩ : Fin r) (1 : ℂ) : Fin r → ℂ) ⟨0, NeZero.pos r⟩ • w = w
  simp

lemma bijective_twistOperator (X : UnrolledWeightModule r) :
    Function.Bijective (twistOperator X.obj) :=
  ⟨fun a b e => by rw [← balancing_twistOperator X a, e, balancing_twistOperator],
    fun x => ⟨_, twistOperator_balancing X x⟩⟩

lemma balancing_action (X : UnrolledWeightModule r) (u : UnrolledQuantumGroup.Carrier r)
    (x : X.obj) :
    linearMap (balancing X).hom (X.obj.action u x) =
      X.obj.action u (linearMap (balancing X).hom x) :=
  linearMap_comm _ u x

lemma symm_twistOperator_apply (X : UnrolledWeightModule r) (x : X.obj) :
    (LinearEquiv.ofBijective (twistOperator X.obj) (bijective_twistOperator X)).symm x =
      linearMap (balancing X).hom x := by
  rw [LinearEquiv.symm_apply_eq]
  exact (twistOperator_balancing X x).symm

end Canon.UnrolledWeightModule
