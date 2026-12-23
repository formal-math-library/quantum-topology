import Canon.RepresentationTheory.GeometricLanglands.Satake.Normalization
import Canon.RepresentationTheory.GeometricLanglands.Satake.Normalization.Sanity
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots

noncomputable section

open CategoryTheory MonoidalCategory Matrix
open scoped TensorProduct

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Normalization

/-- `SL₂(ℚ)`. -/
abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℚ

/-- The diagonal torus `s ↦ diag(s, s⁻¹)`. -/
def diagHom : ℚˣ →* SL2 where
  toFun s := ⟨!![(s : ℚ), 0; 0, ((s⁻¹ : ℚˣ) : ℚ)], by simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    refine Subtype.ext ?_
    change _ = (_ : Matrix (Fin 2) (Fin 2) ℚ) * _
    rw [Matrix.mul_fin_two]; simp [mul_comm]

/-- The lower root subgroup `s ↦ [[1, 0], [s, 1]]` (weight `-α`). -/
def lowerHom : Multiplicative ℚ →* SL2 where
  toFun s := ⟨!![1, 0; s.toAdd, 1], by simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    refine Subtype.ext ?_
    change _ = (_ : Matrix (Fin 2) (Fin 2) ℚ) * _
    rw [Matrix.mul_fin_two]; simp [add_comm]

/-- The upper root subgroup `s ↦ [[1, s], [0, 1]]` (weight `α`). -/
def upperHom : Multiplicative ℚ →* SL2 where
  toFun s := ⟨!![1, s.toAdd; 0, 1], by simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    refine Subtype.ext ?_
    change _ = (_ : Matrix (Fin 2) (Fin 2) ℚ) * _
    rw [Matrix.mul_fin_two]; simp [add_comm]

@[simp] lemma diagHom_coe (s : ℚˣ) :
    ((diagHom s : SL2) : Matrix (Fin 2) (Fin 2) ℚ) = !![(s : ℚ), 0; 0, ((s⁻¹ : ℚˣ) : ℚ)] := rfl

@[simp] lemma lowerHom_coe (s : Multiplicative ℚ) :
    ((lowerHom s : SL2) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; s.toAdd, 1] := rfl

@[simp] lemma upperHom_coe (s : Multiplicative ℚ) :
    ((upperHom s : SL2) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, s.toAdd; 0, 1] := rfl

/-- Representations of the abstract group `SL₂(ℚ)` on `ℚ`-modules. -/
abbrev Act := Action (ModuleCat.{0} ℚ) SL2

/-- The weight space `{x | diag(s, s⁻¹) x = s^{-a} x}`: the piece `h_a` of the grading. -/
def weightSpace (M : Act) (a : ℤ) : Submodule ℚ M.V where
  carrier := {x | ∀ s : ℚˣ, (M.ρ (diagHom s)).hom x = (s : ℚ) ^ (-a) • x}
  add_mem' hx hy s := by simp [hx s, hy s]
  zero_mem' s := by simp
  smul_mem' c x hx s := by simp [hx s, smul_comm c]

/-- A root subgroup `u` acts on `M` by `exp(s N)` for a nilpotent `N`. -/
def IsExpUnipotent (u : Multiplicative ℚ →* SL2) (M : Act) : Prop :=
  ∃ N : Module.End ℚ M.V, IsNilpotent N ∧
    ∀ s : ℚ, (M.ρ (u (.ofAdd s))).hom = IsNilpotent.exp (s • N)

/-- Algebraic representations of `SL₂`: finite-dimensional, torus semisimple with integral
weights, both root subgroups unipotent-exponential. -/
def algebraic : ObjectProperty Act := fun M =>
  Module.Finite ℚ M.V ∧ DirectSum.IsInternal (weightSpace M) ∧ IsExpUnipotent lowerHom M ∧
    IsExpUnipotent upperHom M

lemma weightSpace_iSupIndep (M : Act) : iSupIndep (weightSpace M) := by
  let f : Module.End ℚ M.V := (M.ρ (diagHom (Units.mk0 2 two_ne_zero))).hom
  have hinj : Function.Injective (fun a : ℤ => (2 : ℚ) ^ (-a)) := by
    intro a b hab
    have := zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num) hab
    simpa using this
  refine (f.eigenspaces_iSupIndep.comp hinj).mono fun a x hx => ?_
  rw [Function.comp_apply, Module.End.mem_eigenspace_iff]
  exact hx _

lemma isInternal_iff (M : Act) :
    DirectSum.IsInternal (weightSpace M) ↔ ⨆ a, weightSpace M a = ⊤ := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨fun h => h.2, fun h => ⟨weightSpace_iSupIndep M, h⟩⟩

lemma tmul_mem_weightSpace {M M' : Act} {a b : ℤ} {x : M.V} {y : M'.V}
    (hx : x ∈ weightSpace M a) (hy : y ∈ weightSpace M' b) :
    (x ⊗ₜ[ℚ] y : (M ⊗ M').V) ∈ weightSpace (M ⊗ M') (a + b) := by
  intro s
  change TensorProduct.map (M.ρ (diagHom s)).hom (M'.ρ (diagHom s)).hom (x ⊗ₜ y) = _
  rw [TensorProduct.map_tmul, hx s, hy s, TensorProduct.smul_tmul_smul, neg_add,
    zpow_add₀ (by simp)]

lemma iSup_weightSpace_tensor {M M' : Act} (hM : ⨆ a, weightSpace M a = ⊤)
    (hM' : ⨆ a, weightSpace M' a = ⊤) : ⨆ a, weightSpace (M ⊗ M') a = ⊤ := by
  rw [eq_top_iff]
  intro z _
  clear ‹z ∈ ⊤›
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add z w hz hw => exact add_mem hz hw
  | tmul x y =>
    have hx : x ∈ ⨆ a, weightSpace M a := hM ▸ Submodule.mem_top
    have hy : y ∈ ⨆ a, weightSpace M' a := hM' ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add x x' _ _ h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'
    | mem a x hx =>
      induction hy using Submodule.iSup_induction' with
      | zero => simp
      | add y y' _ _ h h' => rw [TensorProduct.tmul_add]; exact add_mem h h'
      | mem b y hy =>
        exact Submodule.mem_iSup_of_mem (a + b) (tmul_mem_weightSpace (M' := M') hx hy)

lemma isExpUnipotent_tensor {u : Multiplicative ℚ →* SL2} {M M' : Act}
    (hM : IsExpUnipotent u M) (hM' : IsExpUnipotent u M') : IsExpUnipotent u (M ⊗ M') := by
  obtain ⟨N, hN, hNs⟩ := hM
  obtain ⟨N', hN', hN's⟩ := hM'
  let A : Module.End ℚ (M.V ⊗[ℚ] M'.V) := Module.End.rTensorAlgHom ℚ M.V M'.V N
  let B : Module.End ℚ (M.V ⊗[ℚ] M'.V) := Module.End.lTensorAlgHom ℚ M'.V M.V N'
  have hAB : Commute A B := by
    change N.rTensor M'.V ∘ₗ N'.lTensor M.V = N'.lTensor M.V ∘ₗ N.rTensor M'.V
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have hA : IsNilpotent A := hN.map _
  have hB : IsNilpotent B := hN'.map _
  refine ⟨A + B, hAB.isNilpotent_add hA hB, fun s => ?_⟩
  have hsA : IsNilpotent (s • A) := hA.smul s
  rw [smul_add, IsNilpotent.exp_add_of_commute ((hAB.smul_left s).smul_right s) hsA (hB.smul s)]
  change TensorProduct.map (M.ρ (u (.ofAdd s))).hom (M'.ρ (u (.ofAdd s))).hom = _
  rw [hNs, hN's, ← LinearMap.rTensor_comp_lTensor]
  have e1 : s • A = Module.End.rTensorAlgHom ℚ M.V M'.V (s • N) := by simp [A]
  have e2 : s • B = Module.End.lTensorAlgHom ℚ M'.V M.V (s • N') := by simp [B]
  rw [e1, e2, ← IsNilpotent.map_exp (hN.smul s), ← IsNilpotent.map_exp (hN'.smul s)]
  rfl

lemma isExpUnipotent_unit (u : Multiplicative ℚ →* SL2) : IsExpUnipotent u (𝟙_ Act) := by
  refine ⟨0, IsNilpotent.zero, fun s => ?_⟩
  rw [smul_zero, IsNilpotent.exp_zero]
  rfl

instance algebraic_isMonoidal : algebraic.IsMonoidal where
  prop_unit := by
    refine ⟨inferInstanceAs (Module.Finite ℚ ℚ), (isInternal_iff _).2 ?_,
      isExpUnipotent_unit _, isExpUnipotent_unit _⟩
    refine eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0 fun s => ?_
    simp only [neg_zero, zpow_zero, one_smul]
    rfl
  prop_tensor M M' hM hM' := by
    obtain ⟨h1, h2, h3, h4⟩ := hM
    obtain ⟨h1', h2', h3', h4'⟩ := hM'
    refine ⟨?_, (isInternal_iff _).2 (iSup_weightSpace_tensor ((isInternal_iff _).1 h2)
      ((isInternal_iff _).1 h2')), isExpUnipotent_tensor h3 h3', isExpUnipotent_tensor h4 h4'⟩
    change Module.Finite ℚ (M.V ⊗[ℚ] M'.V)
    infer_instance

/-- The category `𝒞` of algebraic representations of `SL₂` (it stands for `P^♮ ≃ Rep(^LG)`). -/
abbrev AlgRep := algebraic.FullSubcategory

/-- The fibre functor `h : 𝒞 ⥤ ModuleCat ℚ`: the underlying vector space. -/
def fibre : AlgRep ⥤ ModuleCat.{0} ℚ := algebraic.ι ⋙ Action.forget _ _

instance : fibre.Monoidal := inferInstanceAs (algebraic.ι ⋙ Action.forget _ _).Monoidal

/-- `^LG := Aut^⊗ h`, the tensor automorphisms of the fibre functor. -/
def tensorAut : Subgroup (Aut fibre) where
  carrier := {e | NatTrans.IsMonoidal e.hom}
  one_mem' := NatTrans.IsMonoidal.id
  mul_mem' {e f} (he : NatTrans.IsMonoidal e.hom) (hf : NatTrans.IsMonoidal f.hom) :=
    NatTrans.IsMonoidal.comp f.hom e.hom
  inv_mem' {e} (he : NatTrans.IsMonoidal e.hom) := by
    change NatTrans.IsMonoidal e.inv
    exact @Iso.instIsMonoidalInvFunctor _ _ _ _ _ _ _ _ _ _ e he

/-- The action of `g ∈ SL₂(ℚ)` as an automorphism of `h`. -/
def actAut : SL2 →* Aut fibre where
  toFun g := NatIso.ofComponents (fun M => M.obj.ρAut g) fun f => (f.hom.comm g).symm
  map_one' := by
    apply Iso.ext; ext M : 2
    exact M.obj.ρ.map_one
  map_mul' g g' := by
    apply Iso.ext; ext M : 2
    exact M.obj.ρ.map_mul g g'

@[simp] lemma actAut_app (g : SL2) (M : AlgRep) (x : fibre.obj M) :
    ((actAut g).hom.app M).hom x = (M.obj.ρ g).hom x := rfl

lemma actAut_isMonoidal (g : SL2) : NatTrans.IsMonoidal (actAut g).hom where
  unit := by ext; rfl
  tensor M M' := by ext; rfl

/-- `SL₂(ℚ) → ^LG`. -/
def actLG : SL2 →* tensorAut := (actAut).codRestrict tensorAut actAut_isMonoidal

@[simp] lemma actLG_app (g : SL2) (M : AlgRep) (x : fibre.obj M) :
    (((actLG g : Aut fibre)).hom.app M).hom x = (M.obj.ρ g).hom x := rfl

/-- The standard representation `V = ℚ²` of `SL₂(ℚ)` as an object of `Act`. -/
def stdAct : Act where
  V := ModuleCat.of ℚ (Fin 2 → ℚ)
  ρ :=
    { toFun g := ModuleCat.ofHom (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℚ))
      map_one' := by
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun x => by simp
      map_mul' g g' := by
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec] }

lemma stdAct_ρ (g : SL2) :
    (stdAct.ρ g).hom = (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℚ) :
      Module.End ℚ (Fin 2 → ℚ)) := rfl

lemma exp_of_sq_eq_zero {A : Type*} [Ring A] [Module ℚ A] {N : A} (hN : N * N = 0) (s : ℚ) :
    IsNilpotent.exp (s • N) = 1 + s • N := by
  have h2 : (s • N) ^ 2 = 0 := by rw [smul_pow, show N ^ 2 = N * N from sq N, hN, smul_zero]
  rw [IsNilpotent.exp_eq_sum h2]
  simp [Finset.sum_range_succ]

lemma std_weight (s : ℚˣ) (a : ℤ) (j : Fin 2) (ha : a = ![-1, 1] j) :
    (Matrix.toLin' ((diagHom s : SL2) : Matrix (Fin 2) (Fin 2) ℚ)) (Pi.single j 1) =
      (s : ℚ) ^ (-a) • (Pi.single j 1 : Fin 2 → ℚ) := by
  subst ha
  funext i; fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct]

lemma std_unipotent (E : Matrix (Fin 2) (Fin 2) ℚ) (hE : E * E = 0) (u : Multiplicative ℚ →* SL2)
    (hu : ∀ s : ℚ, ((u (.ofAdd s) : SL2) : Matrix (Fin 2) (Fin 2) ℚ) = 1 + s • E) :
    IsExpUnipotent u stdAct := by
  have hN : (Matrix.toLin' E : Module.End ℚ (Fin 2 → ℚ)) * Matrix.toLin' E = 0 := by
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hE, map_zero]
  refine ⟨(Matrix.toLin' E : Module.End ℚ (Fin 2 → ℚ)), ⟨2, ?_⟩, fun s => ?_⟩
  · have h : (Matrix.toLin' E : Module.End ℚ (Fin 2 → ℚ)) ^ 2 = 0 := by rw [sq, hN]
    exact h
  · have h : (Matrix.toLin' ((u (.ofAdd s) : SL2) : Matrix (Fin 2) (Fin 2) ℚ) :
        Module.End ℚ (Fin 2 → ℚ)) =
        IsNilpotent.exp (s • (Matrix.toLin' E : Module.End ℚ (Fin 2 → ℚ))) := by
      rw [hu s, exp_of_sq_eq_zero hN, map_add, map_smul, Matrix.toLin'_one]
      rfl
    exact h

lemma std_algebraic : algebraic stdAct := by
  refine ⟨inferInstanceAs (Module.Finite ℚ (Fin 2 → ℚ)), (isInternal_iff _).2 ?_,
    std_unipotent !![0, 0; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp) lowerHom
      fun s => ?_,
    std_unipotent !![0, 1; 0, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp) upperHom
      fun s => ?_⟩
  · refine eq_top_iff.2 fun x _ => ?_
    have hx : (x : Fin 2 → ℚ) =
        x 0 • (Pi.single 0 1 : Fin 2 → ℚ) + x 1 • (Pi.single 1 1 : Fin 2 → ℚ) := by
      funext i; fin_cases i <;> simp
    rw [hx]
    refine add_mem (Submodule.mem_iSup_of_mem (-1) ?_) (Submodule.mem_iSup_of_mem 1 ?_)
    · exact Submodule.smul_mem _ _ fun s => std_weight s (-1) 0 rfl
    · exact Submodule.smul_mem _ _ fun s => std_weight s 1 1 rfl
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `V` as an object of `𝒞`. -/
def std : AlgRep := ⟨stdAct, std_algebraic⟩

/-- A polynomial identity `Σ_{n<d} sⁿ A_n = 0` for all `s ∈ ℚ` forces every `A_n = 0`. -/
lemma coeff_eq_zero {W : Type*} [AddCommGroup W] [Module ℚ W] (A : ℕ → W) (d : ℕ)
    (h : ∀ s : ℚ, ∑ n ∈ Finset.range d, s ^ n • A n = 0) (n : ℕ) (hn : n < d) : A n = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℚ (A n)).1 fun φ => ?_
  let p : Polynomial ℚ := ∑ m ∈ Finset.range d, Polynomial.C (φ (A m)) * Polynomial.X ^ m
  have hp : p = 0 := Polynomial.funext fun s => by
    have := congrArg φ (h s)
    rw [map_sum, map_zero] at this
    rw [Polynomial.eval_zero, ← this, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_comm]
  have := congrArg (fun q : Polynomial ℚ => q.coeff n) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  rwa [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hn)] at this

lemma exp_smul_eq_sum {V : Type*} [AddCommGroup V] [Module ℚ V] {N : Module.End ℚ V} {d : ℕ}
    (hd : N ^ d = 0) (s : ℚ) :
    IsNilpotent.exp (s • N) = ∑ n ∈ Finset.range d, s ^ n • ((n.factorial : ℚ)⁻¹ • N ^ n) := by
  rw [IsNilpotent.exp_eq_sum (k := d) (by rw [smul_pow, hd, smul_zero])]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_pow, smul_comm]

lemma comp_sum' {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
    (F : V →ₗ[ℚ] V') (g : ℕ → Module.End ℚ V) (t : Finset ℕ) :
    F ∘ₗ (∑ n ∈ t, g n) = ∑ n ∈ t, F ∘ₗ g n :=
  map_sum (LinearMap.llcomp ℚ V V V' F) g t

lemma sum_comp' {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
    (F : V →ₗ[ℚ] V') (g : ℕ → Module.End ℚ V') (t : Finset ℕ) :
    (∑ n ∈ t, g n) ∘ₗ F = ∑ n ∈ t, g n ∘ₗ F :=
  map_sum (LinearMap.lcomp ℚ V' F) g t

/-- The nilpotent `N` with `u(s) = exp(s N)` is unique and commutes with equivariant maps. -/
lemma nilpotent_natural {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V']
    [Module ℚ V'] (F : V →ₗ[ℚ] V') {N : Module.End ℚ V} {N' : Module.End ℚ V'}
    (hN : IsNilpotent N) (hN' : IsNilpotent N')
    (hF : ∀ s : ℚ, F ∘ₗ IsNilpotent.exp (s • N) = IsNilpotent.exp (s • N') ∘ₗ F) :
    F ∘ₗ N = N' ∘ₗ F := by
  obtain ⟨d, hd⟩ := hN
  obtain ⟨d', hd'⟩ := hN'
  have e : N ^ (d + d' + 2) = 0 := pow_eq_zero_of_le (by omega) hd
  have e' : N' ^ (d + d' + 2) = 0 := pow_eq_zero_of_le (by omega) hd'
  have key := coeff_eq_zero
    (fun n => (n.factorial : ℚ)⁻¹ • (F ∘ₗ (N ^ n) - (N' ^ n) ∘ₗ F)) (d + d' + 2) (fun s => by
      have := hF s
      rw [exp_smul_eq_sum e, exp_smul_eq_sum e', comp_sum', sum_comp',
        ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
      rw [← this]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]) 1 (by omega)
  simpa [sub_eq_zero] using key

section Nilp

variable (u : Multiplicative ℚ →* SL2) (hu : ∀ M : AlgRep, IsExpUnipotent u M.obj)

/-- `N_M` with `u(s) = exp(s N_M)` on `h(M)`. -/
def nilp (M : AlgRep) : Module.End ℚ M.obj.V := Classical.choose (hu M)

lemma nilp_spec (M : AlgRep) : IsNilpotent (nilp u hu M) ∧
    ∀ s : ℚ, (M.obj.ρ (u (.ofAdd s))).hom = IsNilpotent.exp (s • nilp u hu M) :=
  Classical.choose_spec (hu M)

/-- `N` as an endomorphism of the fibre functor. -/
def nilpNat : fibre ⟶ fibre where
  app M := ModuleCat.ofHom (nilp u hu M)
  naturality M M' f := by
    apply ModuleCat.hom_ext
    have := nilpotent_natural (f.hom.hom.hom) (nilp_spec u hu M).1 (nilp_spec u hu M').1
      fun s => by
        rw [← (nilp_spec u hu M).2, ← (nilp_spec u hu M').2]
        exact congrArg ModuleCat.Hom.hom (f.hom.comm (u (.ofAdd s)))
    exact this.symm

variable {u hu} in
lemma nilp_exp (M : AlgRep) : ∃ d : ℕ, nilp u hu M ^ d = 0 ∧ ∀ s : ℚ,
    (M.obj.ρ (u (.ofAdd s))).hom =
      ∑ n ∈ Finset.range d, (s ^ n / n.factorial : ℚ) • nilp u hu M ^ n := by
  obtain ⟨⟨d, hd⟩, h⟩ := nilp_spec u hu M
  refine ⟨d, hd, fun s => ?_⟩
  rw [h, exp_smul_eq_sum hd]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_smul, div_eq_mul_inv]

end Nilp

lemma lower_spec : ∀ M : AlgRep, IsExpUnipotent lowerHom M.obj := fun M => M.property.2.2.1
lemma upper_spec : ∀ M : AlgRep, IsExpUnipotent upperHom M.obj := fun M => M.property.2.2.2

open SatakeNormalizationSanity

lemma std_apply (e : SL2) (x : Fin 2 → ℚ) :
    (((actLG e : Aut fibre)).hom.app std).hom x = (e : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ x := rfl

/-- The grading `h_a(M)`: the weight-`(-a)` space of the torus. -/
def grading (M : AlgRep) (a : ℤ) : Submodule ℚ (fibre.obj M) := weightSpace M.obj a

/-- The tensor powers `V^{⊗n}`. -/
def stdPow : ℕ → AlgRep
  | 0 => 𝟙_ AlgRep
  | n + 1 => std ⊗ stdPow n

/-- `I_χ := V^{⊗χ}` (for `χ ≥ 0`; its extreme piece is the highest-weight line `e₀^{⊗χ}`). -/
def icObj (χ : ℤ) : AlgRep := stdPow χ.toNat

/-- `c ↦ ½ c(α, α)` for the simple root `α = 2`. -/
def halfDiag : sl2.reflectionInvariantForms ℚ →ₗ[ℚ] ℚ where
  toFun c := (c : ℤ →+ ℤ →+ ℚ) 2 2 / 2
  map_add' c d := by simp [add_div]
  map_smul' a c := by simp [mul_div_assoc]

/-- `ν(c) := ½ c(α, α) N_α`. -/
def nu : sl2.reflectionInvariantForms ℚ →ₗ[ℚ] (fibre ⟶ fibre) :=
  halfDiag.smulRight (nilpNat lowerHom lower_spec)

/-- `^LH(ℚ) = Hom(ℤ, ℚˣ) → ^LG`, `t ↦ diag(t(1), t(1)⁻¹)`. -/
def torus : (Multiplicative ℤ →* ℚˣ) →* tensorAut :=
  actLG.comp (diagHom.comp (MonoidHom.eval (Multiplicative.ofAdd (1 : ℤ))))

/-- The root subgroups `u_{-α_i}` of the roots `α_0 = 2`, `α_1 = -2`. -/
def rootHom : Fin 2 → Multiplicative ℚ →* SL2 := ![lowerHom, upperHom]

/-- `u_{-α_i} : 𝔾_a(ℚ) → ^LG`. -/
def negRoot (i : Fin 2) : Multiplicative ℚ →* tensorAut := actLG.comp (rootHom i)

lemma rootHom_spec (i : Fin 2) : ∀ M : AlgRep, IsExpUnipotent (rootHom i) M.obj := by
  fin_cases i
  · exact lower_spec
  · exact upper_spec

lemma ofAdd_int (m : ℤ) : (Multiplicative.ofAdd m : Multiplicative ℤ) = .ofAdd 1 ^ m := by
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one]

lemma conj_rootHom (a : ℚˣ) (i : Fin 2) (s : ℚ) :
    diagHom a * rootHom i (.ofAdd s) * (diagHom a)⁻¹ =
      rootHom i (.ofAdd (((a ^ (-sl2.root i) : ℚˣ) : ℚ) * s)) := by
  rw [← map_inv]
  refine Subtype.ext ?_
  change (_ : Matrix (Fin 2) (Fin 2) ℚ) * _ * _ = _
  fin_cases i
  · ext j l; fin_cases j <;> fin_cases l <;>
      simp [rootHom, Matrix.mul_apply, Fin.sum_univ_two, sl2]; field_simp
  · ext j l; fin_cases j <;> fin_cases l <;>
      simp [rootHom, Matrix.mul_apply, Fin.sum_univ_two, sl2]; field_simp

/-- Catalogue: rt-con-normalization-satake-isomorphism-lg-aut-h. See more: beilinson-drinfeld-hitchin, §5.3.23.
The normalised Satake isomorphism for `^LG = SL₂` (`G = PGL₂`) over `ℚ`, on the Tannakian side:
`𝒞` = algebraic representations of `SL₂`, `h` = the forgetful fibre functor,
`^LG = Aut^⊗ h` with `κ` the inclusion, `^LH` the diagonal torus, `u_{∓α}` the lower and
upper unipotent subgroups, `h_a` the weight `-a` spaces (so (i) holds), `I_χ = V^{⊗χ}`,
`N_α` the nilpotent with `u_{-α}(s) = exp(s N_α)`, and `ν(c) = ½ c(α, α) N_α`. -/
def sl2SatakeNormalization :
    SatakeNormalization fibre grading sl2Base icObj nu tensorAut torus negRoot where
  κ := tensorAut.subtype
  isMonoidal g := g.2
  injective := Subtype.val_injective
  surjective e he := ⟨⟨e, he⟩, rfl⟩
  isInternal M := M.property.2.1
  torus_injective t t' h := by
    have h1 := congrArg
      (fun e : tensorAut => ((e : Aut fibre).hom.app std).hom (Pi.single 0 1) 0) h
    simp [torus, std_apply, Matrix.mulVec, dotProduct] at h1
    exact MonoidHom.ext_mint (Units.ext h1)
  negRoot_injective i s s' h := by
    have h1 := congrArg
      (fun e : tensorAut => ((e : Aut fibre).hom.app std).hom (Pi.single i 1) (1 - i)) h
    fin_cases i <;>
      simpa [negRoot, rootHom, std_apply, Matrix.mulVec, dotProduct] using h1
  negRoot_torus i t s := by
    change actLG (diagHom (t (.ofAdd 1))) * actLG (rootHom i s) *
      (actLG (diagHom (t (.ofAdd 1))))⁻¹ = actLG (rootHom i _)
    rw [← map_inv, ← map_mul, ← map_mul, ← ofAdd_toAdd s, conj_rootHom,
      ofAdd_int (-sl2.root i), map_zpow, toAdd_ofAdd]
  twoRho_smul s M a x hx := by
    change (M.obj.ρ (diagHom (sl2.cocharacterValue sl2Base.flip.twoRho s (.ofAdd 1)))).hom x = _
    rw [sl2_twoRhoCheck, cochar_apply, toAdd_ofAdd, zpow_one, hx s, Units.val_zpow_eq_zpow_val]
    rfl
  highestWeight χ hχ t x hx := by
    change ((icObj χ).obj.ρ (diagHom (t (.ofAdd 1)))).hom x = _
    have h2 : x ∈ weightSpace (icObj χ).obj (-χ) := by
      have e : sl2.toLinearMap χ 1 = χ := by simp [sl2]
      have := hx
      rwa [sl2_twoRhoCheck, e] at this
    rw [h2 (t (.ofAdd 1)), neg_neg, ofAdd_int χ, map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  dRoot i M := nilp (rootHom i) (rootHom_spec i) M
  negRoot_exp i M := nilp_exp M
  principalNilpotent c M := by
    have hs : sl2Base.support = {0} := rfl
    rw [hs, Finset.sum_singleton]
    change _ = ((halfDiag c • nilpNat lowerHom lower_spec).app M).hom
    rw [NatTrans.app_smul, ModuleCat.hom_smul]
    rfl

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Normalization
