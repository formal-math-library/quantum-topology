/-
Tests of Drinfeld–Yetter modules.
-/
import Canon.Lemmas.Algebra.Lie.Bialgebra.Affine
import Canon.Lemmas.Algebra.Lie.Bialgebra.OfAbelian
import Canon.Algebra.Lie.Bialgebra.Deformation
import Canon.Published.LieBialgebra.DrinfeldYetter

/-!
# Tests of Drinfeld–Yetter modules

The dual Lie algebra acts through the coaction, and with the action of the Lie algebra it makes a
module of the Drinfeld double. The one-dimensional Drinfeld–Yetter modules over a bialgebra
structure on the affine Lie algebra are found, and the operator `Ω` is shown to commute with the
actions and with morphisms.
-/

noncomputable section

open TensorProduct

namespace Published.LieBialgebra.Sanity

variable {R L V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {B : LieBialgebra R L} [LieRingModule L V] [LieModule R L V]
  [LieRingModule L W] [LieModule R L W]

/-! ### The action of the Drinfeld double -/

/-- The contraction `φ ⊗ 1 : L ⊗ V → V` with a linear form. -/
def contract (V : Type*) [AddCommGroup V] [Module R V] (φ : Module.Dual R L) : L ⊗[R] V →ₗ[R] V :=
  (TensorProduct.lid R V).toLinearMap ∘ₗ φ.rTensor V

omit [LieRingModule L V] [LieModule R L V] in
theorem contract_tmul (φ : Module.Dual R L) (x : L) (v : V) :
    contract V φ (x ⊗ₜ v) = φ x • v := by
  simp [contract]

/-- The operator by which a linear form `φ` on `L` acts through the coaction:
`φ · v = (φ ⊗ 1) ρ v`. -/
def dualAct (M : DrinfeldYetterModule B V) (φ : Module.Dual R L) : V →ₗ[R] V :=
  contract V φ ∘ₗ M.coaction

/-- The dual Lie algebra acts through the coaction. -/
theorem dualAct_dualBracket (M : DrinfeldYetterModule B V) (φ ψ : Module.Dual R L) (v : V) :
    dualAct M (B.dualBracket φ ψ) v =
      dualAct M φ (dualAct M ψ v) - dualAct M ψ (dualAct M φ v) := by
  let E : L ⊗[R] (L ⊗[R] V) →ₗ[R] V := contract V φ ∘ₗ (contract V ψ).lTensor L
  have h₁ : ∀ t : L ⊗[R] V, E (TensorProduct.assoc R L L V (B.cobracket.rTensor V t)) =
      contract V (B.dualBracket φ ψ) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x w =>
      have h : ∀ s : L ⊗[R] L, E (TensorProduct.assoc R L L V (s ⊗ₜ w)) =
          TensorProduct.dualDistrib R L L (φ ⊗ₜ ψ) s • w := fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [E, TensorProduct.assoc_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
            contract_tmul, TensorProduct.dualDistrib_apply, mul_smul]
        | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb, map_add, add_smul]
      rw [LinearMap.rTensor_tmul, h, contract_tmul]
      rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
  have h₂ : ∀ t : L ⊗[R] V, E (M.coaction.lTensor L t) = dualAct M ψ (contract V φ t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x w => simp [E, contract_tmul, dualAct]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have h₃ : ∀ t : L ⊗[R] V, E (TensorProduct.leftComm R L L V (M.coaction.lTensor L t)) =
      dualAct M φ (contract V ψ t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x w =>
      have h : ∀ s : L ⊗[R] V, E (TensorProduct.leftComm R L L V (x ⊗ₜ s)) =
          ψ x • contract V φ s := fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [E, contract_tmul]
        | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, map_add, smul_add]
      rw [LinearMap.lTensor_tmul, h, contract_tmul, map_smul]
      rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add, map_add]
  have h := congrArg E (LinearMap.congr_fun M.comodule v)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub, h₁, h₂, h₃]
    at h
  exact h

/-- The relation of the Drinfeld double between a linear form and an element of `L`:
`φ · (x · v) = x · (φ · v) + (φ ∘ ad x) · v - (φ ⊗ 1)(δ x) · v`. -/
theorem dualAct_lie (M : DrinfeldYetterModule B V) (φ : Module.Dual R L) (x : L) (v : V) :
    dualAct M φ ⁅x, v⁆ = ⁅x, dualAct M φ v⁆ + dualAct M (φ ∘ₗ LieAlgebra.ad R L x) v -
      ⁅contract L φ (B.cobracket x), v⁆ := by
  have h₁ : ∀ t : L ⊗[R] V, contract V φ ⁅x, t⁆ =
      ⁅x, contract V φ t⁆ + contract V (φ ∘ₗ LieAlgebra.ad R L x) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y w => simp [contract_tmul, TensorProduct.LieModule.lie_tmul_right, add_comm]
    | add a b ha hb =>
      rw [lie_add, map_add, ha, hb, map_add, lie_add, map_add]
      abel
  have h₂ : ∀ s : L ⊗[R] L, contract V φ ((actionMap R L V).lTensor L
      (TensorProduct.assoc R L L V (s ⊗ₜ v))) = ⁅contract L φ s, v⁆ := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [contract_tmul, actionMap]
    | add a b ha hb =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, ha, hb, map_add, add_lie]
  rw [dualAct, LinearMap.comp_apply, M.coaction_lie, map_sub, h₁, h₂]
  rfl

/-- Over the zero cobracket every module is a Drinfeld–Yetter module with zero coaction. -/
theorem exists_coaction_eq_zero :
    ∃ M : DrinfeldYetterModule (LieBialgebra.zero R L) V, M.coaction = 0 :=
  ⟨{ coaction := 0
     comodule := by simp
     coaction_lie := fun x v => by simp [LieBialgebra.zero] }, rfl⟩

/-! ### Lines over the affine Lie algebra -/

open AffineDerivationExample AffineDerivationExample.AffineLie

/-- The line on which `x` acts as multiplication by `c` and `y` as zero. -/
def Line (_c : ℚ) : Type :=
  ℚ

namespace Line

variable (c : ℚ)

instance : AddCommGroup (Line c) :=
  inferInstanceAs (AddCommGroup ℚ)

instance : Module ℚ (Line c) :=
  inferInstanceAs (Module ℚ ℚ)

instance : LieRingModule AffineLie (Line c) where
  bracket a v := (a.fst * c) • v
  add_lie a b v := by
    change ((a + b).fst * c) • v = (a.fst * c) • v + (b.fst * c) • v
    rw [fst_add, add_mul, add_smul]
  lie_add a v w := smul_add _ v w
  leibniz_lie a b v := by
    change (a.fst * c) • (b.fst * c) • v =
      ((⁅a, b⁆ : AffineLie).fst * c) • v + (b.fst * c) • (a.fst * c) • v
    rw [fst_lie, zero_mul, zero_smul, zero_add, smul_comm]

theorem lie_def (a : AffineLie) (v : Line c) : ⁅a, v⁆ = (a.fst * c) • v :=
  rfl

instance : LieModule ℚ AffineLie (Line c) where
  smul_lie t a v := by rw [lie_def, lie_def, fst_smul, mul_assoc, mul_smul]
  lie_smul t a v := smul_comm (a.fst * c) t v

theorem actionMap_assoc_wedge (t : ℚ) (v : Line c) :
    (actionMap ℚ AffineLie (Line c)).lTensor AffineLie
      (TensorProduct.assoc ℚ AffineLie AffineLie (Line c) ((t • wedge) ⊗ₜ v)) =
        -((t * c) • y) ⊗ₜ v := by
  simp [wedge, actionMap, TensorProduct.sub_tmul, lie_def, ← TensorProduct.smul_tmul', mul_smul]

theorem lie_smul_x (a : AffineLie) : ⁅a, c • x⁆ = -((a.snd * c) • y) :=
  AffineLie.ext (by simp) (by simp [mul_comm])

/-- The line is a Drinfeld–Yetter module with the coaction `v ↦ c x ⊗ v`. -/
def dy : DrinfeldYetterModule standard (Line c) where
  coaction := TensorProduct.mk ℚ AffineLie (Line c) (c • x)
  comodule := LinearMap.ext fun v => by
    simp [standard_cobracket_apply]
  coaction_lie a v := by
    rw [standard_cobracket_apply, actionMap_assoc_wedge, TensorProduct.mk_apply,
      TensorProduct.mk_apply, TensorProduct.LieModule.lie_tmul_right, lie_smul_x,
      TensorProduct.neg_tmul]
    abel

/-- It is the only one on this line: the signs of the axioms determine the coaction. -/
theorem coaction_eq (M : DrinfeldYetterModule standard (Line c)) (v : Line c) :
    M.coaction v = (c • x) ⊗ₜ v := by
  let e : AffineLie ⊗[ℚ] Line c ≃ₗ[ℚ] AffineLie := TensorProduct.rid ℚ AffineLie
  let one : Line c := (1 : ℚ)
  have he : ∀ z : AffineLie, e (z ⊗ₜ[ℚ] one) = z := fun z => one_smul ℚ z
  set z : AffineLie := e (M.coaction one)
  have hz : M.coaction one = z ⊗ₜ one := e.injective (he z).symm
  have h₁ : z.fst = c := by
    have h := M.coaction_lie y one
    rw [standard_cobracket_apply, actionMap_assoc_wedge, lie_def, fst_y, zero_mul,
      zero_smul, map_zero, hz, TensorProduct.LieModule.lie_tmul_right, lie_def, fst_y, zero_mul,
      zero_smul, TensorProduct.tmul_zero, add_zero, sub_neg_eq_add, ← TensorProduct.add_tmul] at h
    have h' := congrArg (fun t => (e t).snd) h
    simp only [he, map_zero, snd_add, snd_smul, snd_lie, snd_zero, fst_y, snd_y] at h'
    linarith
  have h₂ : z.snd = 0 := by
    have h := congrArg (contract (Line c) fstL ∘ₗ (contract (Line c) sndL).lTensor AffineLie)
      (LinearMap.congr_fun M.comodule one)
    simp [hz, standard_cobracket_apply, wedge, contract_tmul, TensorProduct.sub_tmul,
      ← TensorProduct.smul_tmul'] at h
    exact h.resolve_right (one_ne_zero (α := ℚ))
  have hx : z = c • x := AffineLie.ext (by simp [h₁]) (by simp [h₂])
  have h : v = (show ℚ from v) • one := (mul_one (show ℚ from v)).symm
  rw [h, map_smul, hz, hx, TensorProduct.tmul_smul]

end Line

/-! ### Morphisms -/

/-- Over one Lie bialgebra, the morphisms are the linear maps that commute with the actions and
with the coactions. -/
theorem isHom_id_iff (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) (f : V →ₗ[R] W) :
    DrinfeldYetterModule.IsHom LieHom.id M N f ↔
      (∀ (x : L) (v : V), f ⁅x, v⁆ = ⁅x, f v⁆) ∧
        ∀ v : V, f.lTensor L (M.coaction v) = N.coaction (f v) :=
  ⟨fun h => ⟨h.map_lie, fun v => LinearMap.congr_fun h.map_coaction v⟩,
    fun h => ⟨h.1, LinearMap.ext h.2⟩⟩

/-- The identity is a morphism. -/
theorem isHom_id (M : DrinfeldYetterModule B V) :
    DrinfeldYetterModule.IsHom LieHom.id M M LinearMap.id :=
  (isHom_id_iff M M _).2 ⟨fun _ _ => rfl, fun v => by simp⟩

/-- Morphisms compose, over the composite homomorphism of Lie algebras. -/
theorem isHom_comp {L' L'' V' V'' : Type*} [LieRing L'] [LieAlgebra R L'] [LieRing L'']
    [LieAlgebra R L''] [AddCommGroup V'] [Module R V'] [LieRingModule L' V'] [LieModule R L' V']
    [AddCommGroup V''] [Module R V''] [LieRingModule L'' V''] [LieModule R L'' V'']
    {B' : LieBialgebra R L'} {B'' : LieBialgebra R L''} {M : DrinfeldYetterModule B V}
    {M' : DrinfeldYetterModule B' V'} {M'' : DrinfeldYetterModule B'' V''} {φ : L →ₗ⁅R⁆ L'}
    {ψ : L' →ₗ⁅R⁆ L''} {f : V →ₗ[R] V'} {g : V' →ₗ[R] V''}
    (hf : DrinfeldYetterModule.IsHom φ M M' f) (hg : DrinfeldYetterModule.IsHom ψ M' M'' g) :
    DrinfeldYetterModule.IsHom (ψ.comp φ) M M'' (g ∘ₗ f) := by
  refine ⟨fun x v => ?_, ?_⟩
  · rw [LinearMap.comp_apply, hf.map_lie, hg.map_lie, LinearMap.comp_apply, LieHom.comp_apply]
  · rw [← LinearMap.comp_assoc, ← hg.map_coaction, LinearMap.comp_assoc, ← hf.map_coaction,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp]
    rfl

/-- A morphism between lines on which `x` acts by different numbers is zero. -/
theorem Line.eq_zero_of_isHom {c d : ℚ} (h : c ≠ d) {f : Line c →ₗ[ℚ] Line d}
    (hf : DrinfeldYetterModule.IsHom LieHom.id (Line.dy c) (Line.dy d) f) : f = 0 :=
  LinearMap.ext fun v => by
    have h₁ := hf.map_lie x v
    rw [Line.lie_def, map_smul, LieHom.id_apply, Line.lie_def, ← sub_eq_zero, ← sub_smul, fst_x,
      one_mul, one_mul] at h₁
    exact (smul_eq_zero.1 h₁).resolve_left (sub_ne_zero.2 h)

/-- A linear map that commutes with zero coactions but not with the actions is no morphism. -/
theorem exists_not_isHom :
    ∃ M : DrinfeldYetterModule (LieBialgebra.zero ℚ AffineLie) AffineLie,
      M.coaction = 0 ∧ ¬ DrinfeldYetterModule.IsHom LieHom.id M M (fstL.smulRight x) := by
  obtain ⟨M, hM⟩ := exists_coaction_eq_zero (R := ℚ) (L := AffineLie) (V := AffineLie)
  refine ⟨M, hM, fun h => y_ne_zero ?_⟩
  have h₁ := h.map_lie y x
  simp only [LinearMap.smulRight_apply, fstL_apply, fst_x, one_smul, LieHom.id_apply, lie_y_x,
    fst_neg, fst_y, neg_zero, zero_smul] at h₁
  exact neg_eq_zero.1 h₁.symm

/-! ### The operator `Ω` -/

/-- The map `L ⊗ W → V ⊗ W` that sends `x ⊗ w` to `x · v ⊗ w`. -/
def actFirst (v : V) (W : Type*) [AddCommGroup W] [Module R W] : L ⊗[R] W →ₗ[R] V ⊗[R] W :=
  ((LieModule.toEnd R L V : L →ₗ[R] Module.End R V).flip v).rTensor W

omit [LieRingModule L W] [LieModule R L W] in
theorem actFirst_tmul (v : V) (x : L) (w : W) : actFirst v W (x ⊗ₜ[R] w) = ⁅x, v⁆ ⊗ₜ w := by
  simp [actFirst]

theorem lie_actFirst (v : V) (x : L) (t : L ⊗[R] W) :
    ⁅x, actFirst v W t⁆ = actFirst v W ⁅x, t⁆ + actFirst ⁅x, v⁆ W t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y w =>
    simp only [actFirst_tmul, TensorProduct.LieModule.lie_tmul_right, map_add, leibniz_lie x y v,
      TensorProduct.add_tmul]
    abel
  | add a b ha hb =>
    simp only [map_add, lie_add, ha, hb]
    abel

/-- The operator in terms of the two coactions. -/
theorem casimir_tmul (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) (v : V) (w : W) :
    M.casimir N (v ⊗ₜ w) =
      TensorProduct.comm R W V (actFirst w V (M.coaction v)) + actFirst v W (N.coaction w) := by
  have h₁ : ∀ t : L ⊗[R] V, (actionMap R L W).lTensor V (TensorProduct.leftComm R L V W
      (TensorProduct.assoc R L V W (t ⊗ₜ w))) = TensorProduct.comm R W V (actFirst w V t) :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul y v => simp [actFirst_tmul, actionMap]
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  have h₂ : ∀ t : L ⊗[R] W, (actionMap R L V).rTensor W ((TensorProduct.assoc R L V W).symm
      (TensorProduct.leftComm R V L W (v ⊗ₜ t))) = actFirst v W t :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul y v => simp [actFirst_tmul, actionMap]
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  rw [← h₁, ← h₂]
  rfl

/-- The operator does not depend on the order of the two modules. -/
theorem comm_casimir (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) (t : V ⊗[R] W) :
    TensorProduct.comm R V W (M.casimir N t) = N.casimir M (TensorProduct.comm R V W t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    rw [casimir_tmul, TensorProduct.comm_tmul, casimir_tmul, map_add, add_comm]
    congr 1
    exact LinearEquiv.symm_apply_apply (TensorProduct.comm R W V) _
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The operator commutes with the action of the Lie algebra. -/
theorem casimir_lie (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) (x : L)
    (t : V ⊗[R] W) : M.casimir N ⁅x, t⁆ = ⁅x, M.casimir N t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    have hc : ∀ t : W ⊗[R] V, ⁅x, TensorProduct.comm R W V t⁆ = TensorProduct.comm R W V ⁅x, t⁆ :=
      fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [TensorProduct.LieModule.lie_tmul_right, add_comm]
        | add a b ha hb => simp only [map_add, lie_add, ha, hb]
    have hs : ∀ s ∈ Submodule.span R {t : L ⊗[R] L | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a},
        TensorProduct.comm R W V (actFirst w V ((actionMap R L V).lTensor L
          (TensorProduct.assoc R L L V (s ⊗ₜ v)))) +
        actFirst v W ((actionMap R L W).lTensor L (TensorProduct.assoc R L L W (s ⊗ₜ w))) = 0 :=
      fun s hs => by
        induction hs using Submodule.span_induction with
        | mem s hs =>
          obtain ⟨a, b, rfl⟩ := hs
          simp [TensorProduct.sub_tmul, actFirst_tmul, actionMap]
        | zero => simp
        | add a b _ _ ha hb =>
          simp only [TensorProduct.add_tmul, map_add]
          rw [add_add_add_comm, ha, hb, add_zero]
        | smul r a _ ha =>
          simp only [← TensorProduct.smul_tmul', map_smul, ← smul_add, ha, smul_zero]
    have hx := hs _ (B.cobracket_mem_span x)
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, casimir_tmul, casimir_tmul, casimir_tmul,
      M.coaction_lie, N.coaction_lie, lie_add, hc, lie_actFirst, lie_actFirst]
    simp only [map_sub, map_add]
    rw [← sub_eq_zero, ← neg_eq_zero, ← hx]
    abel
  | add a b ha hb => simp only [map_add, lie_add, ha, hb]

/-- The operator commutes with pairs of morphisms. -/
theorem casimir_map {V' W' : Type*} [AddCommGroup V'] [Module R V'] [LieRingModule L V']
    [LieModule R L V'] [AddCommGroup W'] [Module R W'] [LieRingModule L W'] [LieModule R L W']
    {M : DrinfeldYetterModule B V} {N : DrinfeldYetterModule B W} {M' : DrinfeldYetterModule B V'}
    {N' : DrinfeldYetterModule B W'} {f : V →ₗ[R] V'} {g : W →ₗ[R] W'}
    (hf : DrinfeldYetterModule.IsHom LieHom.id M M' f)
    (hg : DrinfeldYetterModule.IsHom LieHom.id N N' g) (t : V ⊗[R] W) :
    TensorProduct.map f g (M.casimir N t) = M'.casimir N' (TensorProduct.map f g t) := by
  rw [isHom_id_iff] at hf hg
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    have h₁ : ∀ t : L ⊗[R] V, TensorProduct.map f g (TensorProduct.comm R W V (actFirst w V t)) =
        TensorProduct.comm R W' V' (actFirst (g w) V' (f.lTensor L t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [actFirst_tmul, hg.1]
      | add a b ha hb => simp only [map_add, ha, hb]
    have h₂ : ∀ t : L ⊗[R] W, TensorProduct.map f g (actFirst v W t) =
        actFirst (f v) W' (g.lTensor L t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [actFirst_tmul, hf.1]
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [casimir_tmul, map_add, h₁, h₂, hf.2, hg.2, TensorProduct.map_tmul, casimir_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- With a trivial module the operator is zero. -/
theorem casimir_trivial [LieModule.IsTrivial L W] (M : DrinfeldYetterModule B V) :
    M.casimir (DrinfeldYetterModule.trivial B W) = 0 :=
  TensorProduct.ext' fun v w => by
    have h : actFirst (R := R) (L := L) w V = 0 := TensorProduct.ext' fun x v => by
      rw [actFirst_tmul, trivial_lie_zero, TensorProduct.zero_tmul, LinearMap.zero_apply]
    rw [casimir_tmul, h]
    simp [DrinfeldYetterModule.trivial]

/-- On a tensor product of lines the operator is a number. -/
theorem Line.casimir_dy (c d : ℚ) (v : Line c) (w : Line d) :
    (Line.dy c).casimir (Line.dy d) (v ⊗ₜ w) = (2 * c * d) • (v ⊗ₜ w) := by
  have h₁ : (Line.dy c).coaction v = (c • x) ⊗ₜ v := rfl
  have h₂ : (Line.dy d).coaction w = (d • x) ⊗ₜ w := rfl
  rw [casimir_tmul, h₁, h₂, actFirst_tmul, actFirst_tmul, Line.lie_def, Line.lie_def]
  simp only [fst_smul, fst_x, mul_one, ← TensorProduct.smul_tmul', map_smul,
    TensorProduct.comm_tmul]
  rw [← add_smul]
  congr 1
  ring

end Published.LieBialgebra.Sanity

end
