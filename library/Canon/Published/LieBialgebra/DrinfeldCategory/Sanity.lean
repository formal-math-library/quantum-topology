/-
Tests of the Drinfeld category of a Lie bialgebra.
-/
import Canon.Lemmas.FormalHom.Sequence
import Canon.Published.LieBialgebra.DrinfeldCategory
import Canon.Published.LieBialgebra.DrinfeldYetter.Sanity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Tests of the Drinfeld category of a Lie bialgebra

* The morphisms from `X` to `Y` are the formal series of morphisms of Drinfeld–Yetter modules. They
  give maps of formal series of vectors that are linear over the power series of scalars and commute
  with the actions and the coactions, and the composite gives the composite map.
* For a finite free Lie bialgebra the Drinfeld–Yetter modules are the modules of the Drinfeld
  double, and their morphisms are the linear maps that commute with its action.
* Two objects are isomorphic if and only if their Drinfeld–Yetter modules are.
* For the lines over the affine Lie algebra, the endomorphisms are the power series of numbers, and
  there are no other morphisms than zero between different lines.
-/

noncomputable section

namespace Published.LieBialgebra.CategorySanity

open CategoryTheory DrinfeldYetterModule Sanity TensorProduct

universe v

section General

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {B : LieBialgebra R L}
  {X Y Z : DrinfeldCategory.{v} B}

/-- Property. Every Drinfeld–Yetter module, also one of infinite rank, is the module of an
object. -/
theorem exists_obj {V : Type v} [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
    (M : DrinfeldYetterModule B V) : ∃ (X : DrinfeldCategory.{v} B) (e : V ≃ₗ[R] X.carrier),
      IsHom LieHom.id M X.str e.toLinearMap :=
  ⟨⟨V, M⟩, .refl R V, .id M⟩

/-- Property. The morphisms from `X` to `Y` are the sequences of morphisms of Drinfeld–Yetter
modules. -/
def homEquiv (X Y : DrinfeldCategory.{v} B) :
    (X ⟶ Y) ≃ (ℕ → {f : X.carrier →ₗ[R] Y.carrier // IsHom LieHom.id X.str Y.str f}) where
  toFun f n := ⟨f.coeff n, f.isHom n⟩
  invFun f := ⟨fun n => (f n).1, fun n => (f n).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Property. The map of formal series of vectors given by a morphism commutes with the action of
the Lie algebra. -/
theorem applySeries_lie (f : X ⟶ Y) (x : L) (v : ℕ → X.carrier) :
    FormalHom.applySeries f.coeff (fun n => ⁅x, v n⁆) =
      fun n => ⁅x, FormalHom.applySeries f.coeff v n⁆ :=
  funext fun n => by
    simp only [FormalHom.applySeries_apply, lie_sum]
    exact Finset.sum_congr rfl fun p _ => (f.isHom p.1).map_lie x (v p.2)

/-- Property. The map given by a morphism commutes with the coactions. -/
theorem applySeries_coaction (f : X ⟶ Y) (v : ℕ → X.carrier) :
    FormalHom.applySeries (FormalHom.lTensor L f.coeff) (fun n => X.str.coaction (v n)) =
      fun n => Y.str.coaction (FormalHom.applySeries f.coeff v n) :=
  funext fun n => by
    simp only [FormalHom.applySeries_apply, map_sum]
    exact Finset.sum_congr rfl fun p _ => LinearMap.congr_fun (f.isHom p.1).map_coaction (v p.2)

/-- Property. The map given by a morphism is linear over the power series of scalars. -/
theorem applySeries_scalar (f : X ⟶ Y) (c : PowerSeries R) (v : ℕ → X.carrier) :
    FormalHom.applySeries f.coeff (FormalHom.applySeries (FormalHom.scalar X.carrier c) v) =
      FormalHom.applySeries (FormalHom.scalar Y.carrier c) (FormalHom.applySeries f.coeff v) :=
  FormalHom.applySeries_scalar f.coeff c v

/-- Property. The composite of two morphisms gives the composite map. -/
theorem applySeries_comp (f : X ⟶ Y) (g : Y ⟶ Z) (v : ℕ → X.carrier) :
    FormalHom.applySeries (f ≫ g).coeff v =
      FormalHom.applySeries g.coeff (FormalHom.applySeries f.coeff v) :=
  FormalHom.applySeries_comp g.coeff f.coeff v

/-- Property. The identity gives the identity map. -/
theorem applySeries_id (v : ℕ → X.carrier) : FormalHom.applySeries (𝟙 X : X ⟶ X).coeff v = v :=
  FormalHom.applySeries_const_id v

/-- The constant series of a morphism of Drinfeld–Yetter modules. -/
def const {f : X.carrier →ₗ[R] Y.carrier} (hf : IsHom LieHom.id X.str Y.str f) : X ⟶ Y :=
  ⟨FormalHom.const f, hf.const⟩

/-- Property. Two objects are isomorphic if and only if their Drinfeld–Yetter modules are. -/
theorem nonempty_iso_iff : Nonempty (X ≅ Y) ↔
    ∃ e : X.carrier ≃ₗ[R] Y.carrier, IsHom LieHom.id X.str Y.str e.toLinearMap := by
  refine ⟨fun ⟨i⟩ => ?_, fun ⟨e, he⟩ => ?_⟩
  · have h : Function.Bijective (i.hom.coeff 0) :=
      FormalHom.bijective_of_inverse (congrArg DrinfeldCategory.Hom.coeff i.hom_inv_id)
        (congrArg DrinfeldCategory.Hom.coeff i.inv_hom_id)
    exact ⟨LinearEquiv.ofBijective _ h, i.hom.isHom 0⟩
  · have he' : IsHom LieHom.id Y.str X.str e.symm.toLinearMap := by
      rw [isHom_id_iff] at he ⊢
      refine ⟨fun x w => e.injective ?_, fun w => ?_⟩
      · have h := he.1 x (e.symm w)
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
        exact h.symm
      · have h := he.2 (e.symm w)
        rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
        rw [← h, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        simp
    refine ⟨⟨const he, const he', ?_, ?_⟩⟩
    · refine DrinfeldCategory.Hom.ext ((FormalHom.const_comp_const _ _).trans ?_)
      rw [LinearEquiv.symm_comp]
      rfl
    · refine DrinfeldCategory.Hom.ext ((FormalHom.const_comp_const _ _).trans ?_)
      rw [LinearEquiv.comp_symm]
      rfl

end General

section Double

variable {R L V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {B : LieBialgebra R L}

/-- A tensor in `L ⊗ V` in terms of its contractions with the linear forms on `L`. -/
theorem sum_tmul_contract {ι : Type*} [Fintype ι] (b : Module.Basis ι R L) (s : L ⊗[R] V) :
    ∑ i, b i ⊗ₜ contract V (b.coord i) s = s := by
  induction s with
  | zero => simp
  | add s t hs ht => simp only [map_add, tmul_add, Finset.sum_add_distrib, hs, ht]
  | tmul x v =>
    simp only [contract_tmul, ← smul_tmul, ← sum_tmul, Module.Basis.coord_apply, b.sum_repr]

theorem ext_contract [Module.Free R L] [Module.Finite R L] {s t : L ⊗[R] V}
    (h : ∀ φ : Module.Dual R L, contract V φ s = contract V φ t) : s = t := by
  rw [← sum_tmul_contract (Module.Free.chooseBasis R L) s,
    ← sum_tmul_contract (Module.Free.chooseBasis R L) t]
  simp only [h]

theorem contract_lTensor (φ : Module.Dual R L) (f : V →ₗ[R] W) (s : L ⊗[R] V) :
    contract W φ (f.lTensor L s) = f (contract V φ s) := by
  induction s with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x v => simp [contract_tmul]

variable [LieRingModule L V] [LieModule R L V] [LieRingModule L W] [LieModule R L W]

/-- Property. For a finite free Lie bialgebra the morphisms of Drinfeld–Yetter modules are the
linear maps that commute with the actions of the Lie algebra and of its dual, that is of the
Drinfeld double. -/
theorem isHom_iff_dualAct [Module.Free R L] [Module.Finite R L] (M : DrinfeldYetterModule B V)
    (N : DrinfeldYetterModule B W) (f : V →ₗ[R] W) : IsHom LieHom.id M N f ↔
      (∀ (x : L) (v : V), f ⁅x, v⁆ = ⁅x, f v⁆) ∧
        ∀ (φ : Module.Dual R L) (v : V), f (dualAct M φ v) = dualAct N φ (f v) := by
  rw [isHom_id_iff]
  refine and_congr_right fun _ => ⟨fun h φ v => ?_, fun h v => ext_contract fun φ => ?_⟩
  · exact (contract_lTensor φ f (M.coaction v)).symm.trans (congrArg (contract W φ) (h v))
  · exact (contract_lTensor φ f (M.coaction v)).trans (h φ v)

omit [LieRingModule L V] [LieModule R L V] in
theorem contract_cobracket (φ ψ : Module.Dual R L) (t : L ⊗[R] V) :
    contract V ψ (contract (L ⊗[R] V) φ (TensorProduct.assoc R L L V (B.cobracket.rTensor V t))) =
      contract V (B.dualBracket φ ψ) t := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x v =>
    have h (s : L ⊗[R] L) :
        contract V ψ (contract (L ⊗[R] V) φ (TensorProduct.assoc R L L V (s ⊗ₜ v))) =
          TensorProduct.dualDistrib R L L (φ ⊗ₜ ψ) s • v := by
      induction s with
      | zero => simp
      | add a b ha hb => rw [add_tmul, map_add, map_add, map_add, ha, hb, map_add, add_smul]
      | tmul a b => simp [contract_tmul, mul_smul]
    rw [LinearMap.rTensor_tmul, h, contract_tmul]
    rfl

omit [LieRingModule L V] [LieModule R L V] in
theorem contract_leftComm (φ ψ : Module.Dual R L) (ρ : V →ₗ[R] L ⊗[R] V) (t : L ⊗[R] V) :
    contract V ψ (contract (L ⊗[R] V) φ (TensorProduct.leftComm R L L V (ρ.lTensor L t))) =
      contract V φ (ρ (contract V ψ t)) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x v =>
    rw [LinearMap.lTensor_tmul, contract_tmul, map_smul, map_smul]
    induction ρ v with
    | zero => simp
    | add a b ha hb => rw [tmul_add, map_add, map_add, map_add, ha, hb, map_add, smul_add]
    | tmul a b =>
      rw [leftComm_tmul, contract_tmul, map_smul, contract_tmul, contract_tmul, smul_comm]

theorem contract_lie (φ : Module.Dual R L) (x : L) (t : L ⊗[R] V) : contract V φ ⁅x, t⁆ =
    ⁅x, contract V φ t⁆ + contract V (φ ∘ₗ LieAlgebra.ad R L x) t := by
  induction t with
  | zero => simp
  | add a b ha hb =>
    rw [lie_add, map_add, ha, hb, map_add, lie_add, map_add]
    abel
  | tmul y w => simp [contract_tmul, TensorProduct.LieModule.lie_tmul_right, add_comm]

theorem contract_actionMap (φ : Module.Dual R L) (s : L ⊗[R] L) (v : V) :
    contract V φ ((actionMap R L V).lTensor L (TensorProduct.assoc R L L V (s ⊗ₜ v))) =
      ⁅contract L φ s, v⁆ := by
  induction s with
  | zero => simp
  | add a b ha hb => rw [add_tmul, map_add, map_add, map_add, ha, hb, map_add, add_lie]
  | tmul a b => simp [contract_tmul, actionMap]

/-- Property. For a finite free Lie bialgebra the Drinfeld–Yetter modules are the modules of the
Drinfeld double: a linear action of the linear forms on `L` on an `L`-module that satisfies the
relations of the double is the action through exactly one coaction. -/
theorem existsUnique_of_double [Module.Free R L] [Module.Finite R L]
    (A : Module.Dual R L →ₗ[R] Module.End R V)
    (h₁ : ∀ φ ψ v, A (B.dualBracket φ ψ) v = A φ (A ψ v) - A ψ (A φ v))
    (h₂ : ∀ φ (x : L) (v : V), A φ ⁅x, v⁆ = ⁅x, A φ v⁆ + A (φ ∘ₗ LieAlgebra.ad R L x) v -
      ⁅contract L φ (B.cobracket x), v⁆) :
    ∃! M : DrinfeldYetterModule B V, ∀ φ, dualAct M φ = A φ := by
  let b := Module.Free.chooseBasis R L
  let ρ : V →ₗ[R] L ⊗[R] V := ∑ i, TensorProduct.mk R L V (b i) ∘ₗ A (b.coord i)
  have hρ (φ : Module.Dual R L) (v : V) : contract V φ (ρ v) = A φ v := by
    conv_rhs => rw [← b.sum_dual_apply_smul_coord φ, map_sum, LinearMap.sum_apply]
    simp [ρ, contract_tmul]
  refine ⟨⟨ρ, LinearMap.ext fun v => ext_contract fun φ => ext_contract fun ψ => ?_, fun x v =>
    ext_contract fun φ => ?_⟩, fun φ => LinearMap.ext (hρ φ), fun M hM => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub,
      contract_cobracket, contract_leftComm, contract_lTensor, hρ, h₁]
  · rw [hρ, h₂, map_sub, contract_lie, contract_actionMap, hρ, hρ]
  · have h : M.coaction = ρ := LinearMap.ext fun v => ext_contract fun φ =>
      (LinearMap.congr_fun (hM φ) v).trans (hρ φ v).symm
    cases M
    congr

end Double

section Lines

open AffineDerivationExample AffineLie

/-- The line over the affine Lie algebra on which `x` acts as multiplication by `c`. -/
def line (c : ℚ) : DrinfeldCategory standard where
  carrier := Line c
  str := Line.dy c

/-- Value. Between lines on which `x` acts by different numbers there is only the zero morphism. -/
theorem coeff_eq_zero {c d : ℚ} (h : c ≠ d) (f : line c ⟶ line d) (n : ℕ) : f.coeff n = 0 :=
  Line.eq_zero_of_isHom h (f.isHom n)

/-- Example. The constant term of a series can be a morphism of Drinfeld–Yetter modules when the
series is no morphism. -/
theorem exists_not_hom : ∃ f : ℕ → (Line 0 →ₗ[ℚ] Line 1),
    IsHom LieHom.id (Line.dy 0) (Line.dy 1) (f 0) ∧ ∀ g : line 0 ⟶ line 1, g.coeff ≠ f := by
  let e : Line 0 →ₗ[ℚ] Line 1 := (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  refine ⟨Pi.single 1 e, (isHom_id_iff _ _ _).2 ⟨by simp, by simp⟩, fun g hg => ?_⟩
  have h : g.coeff 1 = e := by rw [hg, Pi.single_eq_same]
  rw [coeff_eq_zero zero_ne_one g 1] at h
  exact one_ne_zero (α := ℚ) (LinearMap.congr_fun h (1 : ℚ)).symm

theorem isHom_smul_id (c s : ℚ) : IsHom LieHom.id (Line.dy c) (Line.dy c) (s • LinearMap.id) :=
  (isHom_id_iff _ _ _).2 ⟨fun x v => (lie_smul s x v).symm, fun v => by
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul]
    rfl⟩

/-- The number one, as a vector of a line. -/
def one (c : ℚ) : (line c).carrier :=
  (1 : ℚ)

/-- Value. The endomorphisms of a line are the power series of numbers. -/
def lineEnd (c : ℚ) : PowerSeries ℚ ≃* End (line c) where
  toFun s := ⟨FormalHom.scalar (Line c) s, fun _ => isHom_smul_id c _⟩
  invFun f := PowerSeries.mk fun n => f.coeff n (one c)
  left_inv s := PowerSeries.ext fun n => (PowerSeries.coeff_mk n _).trans (mul_one _)
  right_inv f := DrinfeldCategory.Hom.ext <| funext fun n => LinearMap.ext fun (v : ℚ) => by
    have h₁ : f.coeff n v = v • f.coeff n (one c) :=
      (congrArg (f.coeff n) (mul_one v).symm).trans ((f.coeff n).map_smul v (one c))
    have h₂ := PowerSeries.coeff_mk (R := ℚ) n fun n => f.coeff n (one c)
    exact (congrArg (fun t : ℚ => t * v) h₂).trans ((mul_comm _ _).trans h₁.symm)
  map_mul' s t := DrinfeldCategory.Hom.ext (FormalHom.scalar_mul s t)

end Lines

end Published.LieBialgebra.CategorySanity

end
