import Canon.Published2.GroupFunctor.Orbit
import Canon.Published2.GroupFunctor.Regular.Sanity

/-!
# Tests of Frobenius reciprocity for an affine group scheme

* The value of the function of `w` at a point `x` is `φ (x w)`, and at the identity it is `φ w`.
* Frobenius reciprocity: the orbit map is a bijection, for linear maps and for the maps that respect
  a subgroup.
* The functions `F` that a map which respects a subgroup gives lie in the induced representation:
  they satisfy `F (h x) = h F x`.
* For the functions on the group and their value at the identity, the function of `f` is `f`.
-/

namespace Published2.GroupFunctor.OrbitTest

universe u

open CategoryTheory TensorProduct AffineGroup

noncomputable section

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]
  {H : CommAlgCat.{u} k ⥤ GrpCat.{u}}

section Value

variable {R : CommAlgCat.{u} k} {P : Type u} [AddCommGroup P] [Module k P]

/-- The value at a point `x` of a function with values in `P`, over `R`. -/
def valueAt (x : (points k O).obj R) : R ⊗[k] (O ⊗[k] P) →ₗ[R] R ⊗[k] P :=
  LinearMap.liftBaseChange R ((Points.hom x).toLinearMap.rTensor P)

theorem valueAt_one_tmul (x : (points k O).obj R) (F : O ⊗[k] P) :
    valueAt x (1 ⊗ₜ F) = (Points.hom x).toLinearMap.rTensor P F :=
  (LinearMap.liftBaseChange_tmul ..).trans (one_smul _ _)

theorem valueAt_tmul (x : Points k O R) (r : R) (f : O) :
    RegularTest.valueAt x (r ⊗ₜ f) = r * x.hom f := by
  simp [RegularTest.valueAt]

theorem valueAt_baseMul (x : (points k O).obj R) (f : R ⊗[k] O) (y : R ⊗[k] P) :
    valueAt x (baseMul f y) = RegularTest.valueAt (O := O) x f • y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add y y' hy hy' => simp only [map_add, smul_add, hy, hy']
  | tmul r p =>
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, add_smul, hf, hf']
    | tmul s f =>
      rw [baseMul_tmul, valueAt, LinearMap.liftBaseChange_tmul, LinearMap.rTensor_tmul, smul_tmul',
        smul_tmul', smul_eq_mul, smul_eq_mul, mul_right_comm]
      exact congrArg (· ⊗ₜ p) (congrArg (· * r) (valueAt_tmul x s f).symm)

/-- The value at `x` of a translated function. -/
theorem valueAt_endMul (a b x : (points k O).obj R) (c : Module.End R (R ⊗[k] P))
    (F : R ⊗[k] (O ⊗[k] P)) : valueAt x (endMul (translate (O := O) a b).toLinearMap c F) =
      c (valueAt (a⁻¹ * x * b) F) := by
  refine LinearMap.congr_fun (f := valueAt x ∘ₗ endMul (translate (O := O) a b).toLinearMap c)
    (g := c ∘ₗ valueAt (a⁻¹ * x * b)) (hom_ext_baseMul fun f y => ?_) F
  rw [LinearMap.comp_apply, LinearMap.comp_apply, endMul_baseMul, valueAt_baseMul, valueAt_baseMul,
    map_smul]
  refine congrArg (· • c y) (LinearMap.congr_fun
    (f := RegularTest.valueAt (O := O) x ∘ₗ (translate (O := O) a b).toLinearMap)
    (g := RegularTest.valueAt (O := O) (a⁻¹ * x * b)) (hom_ext_one_tmul fun f => ?_) f)
  refine (lift_translate (O := O) a b x f).trans ?_
  exact ((valueAt_tmul (O := O) (a⁻¹ * x * b) 1 f).trans (one_mul _)).symm

/-- The value at the identity. -/
theorem valueAt_one (F : R ⊗[k] (O ⊗[k] P)) : valueAt 1 F = (Rep.evalOne O P).baseChange R F := by
  refine LinearMap.congr_fun (hom_ext_one_tmul fun t => ?_) F
  rw [valueAt_one_tmul, LinearMap.baseChange_tmul]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, tmul_zero]
  | add t t' ht ht' => simp only [map_add, tmul_add, ht, ht']
  | tmul f p =>
    refine Eq.trans (b := algebraMap k R (Coalgebra.counit f) ⊗ₜ[k] p) rfl ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul]
    rfl

end Value

section Orbit

variable {α β : H ⟶ points k O} {W : Rep (points k O)} {P : Rep H}

/-- The linear map from `W` to `P`. -/
def lin (φ : (Rep.restrict α).obj W ⟶ P) : W →ₗ[k] P := φ.1

/-- The linear map from `W` to the functions with values in `P`. -/
def toFunctions (f : (Rep.restrict β).obj W ⟶ Rep.tensorObj (Rep.regular α β) P) :
    W →ₗ[k] O ⊗[k] P := f.1

/-- The value at the point `x` of the function of `w` is `φ (x w)`. -/
theorem valueAt_orbitMap (φ : (Rep.restrict α).obj W ⟶ P) {R : CommAlgCat.{u} k}
    (x : (points k O).obj R) (y : R ⊗[k] W) :
    valueAt x ((toFunctions (Rep.orbitMap α β φ)).baseChange R y) =
      (lin φ).baseChange R (W.act R x y) :=
  LinearMap.congr_fun (f := valueAt x ∘ₗ (toFunctions (Rep.orbitMap α β φ)).baseChange R)
    (g := (lin φ).baseChange R ∘ₗ W.act R x) (hom_ext_one_tmul fun w =>
      (valueAt_one_tmul x _).trans (rTensor_orbitFunction W (lin φ) x w)) y

variable (β) in
/-- The value at the identity of the function of `w` is `φ w`. -/
theorem evalOne_orbitMap (φ : (Rep.restrict α).obj W ⟶ P) :
    Rep.evalOne O P ∘ₗ toFunctions (Rep.orbitMap α β φ) = lin φ := LinearMap.ext fun w => by
  have h := rTensor_orbitFunction W (lin φ) (S := CommAlgCat.of k k) 1 w
  rw [map_one] at h
  exact (congrArg (TensorProduct.lid k P) h).trans (one_smul k _)

/-- A map from `W` to the functions is equivariant. -/
theorem valueAt_toFunctions (f : (Rep.restrict β).obj W ⟶ Rep.tensorObj (Rep.regular α β) P)
    {R : CommAlgCat.{u} k} (h : H.obj R) (x : (points k O).obj R) (y : R ⊗[k] W) :
    P.act R h (valueAt ((α.app R h)⁻¹ * x * β.app R h) ((toFunctions f).baseChange R y)) =
      valueAt x ((toFunctions f).baseChange R (W.act R (β.app R h) y)) :=
  (valueAt_endMul (α.app R h) (β.app R h) x (P.act R h) _).symm.trans
    (congrArg (valueAt x) (LinearMap.congr_fun (f.2 R h) y))

/-- **Frobenius reciprocity.** The orbit map is a bijection if every point of the group comes
through `β` from an element of `H` that acts trivially on `P` and, through `α`, on `W`. -/
theorem bijective_orbitMap (h : ∀ (R : CommAlgCat.{u} k) (x : (points k O).obj R), ∃ g : H.obj R,
      α.app R g = 1 ∧ β.app R g = x ∧ P.act R g = 1) :
    Function.Bijective (Rep.orbitMap α β : ((Rep.restrict α).obj W ⟶ P) → _) := by
  constructor
  · intro φ φ' e
    exact Rep.hom_ext ((evalOne_orbitMap β φ).symm.trans
      ((congrArg (fun f => Rep.evalOne O P ∘ₗ toFunctions f) e).trans (evalOne_orbitMap β φ')))
  · intro f
    have h₁ (R : CommAlgCat.{u} k) (x : (points k O).obj R) (y : R ⊗[k] W) :
        valueAt x ((toFunctions f).baseChange R y) =
          (Rep.evalOne O P ∘ₗ toFunctions f).baseChange R (W.act R x y) := by
      obtain ⟨g, hα, hβ, hP⟩ := h R x
      have := valueAt_toFunctions f g 1 y
      rw [hα, hβ, hP, valueAt_one, inv_one, one_mul, one_mul] at this
      rw [LinearMap.baseChange_comp]
      exact this
    have h₂ (R : CommAlgCat.{u} k) (g : H.obj R) (y : R ⊗[k] W) :
        P.act R g ((Rep.evalOne O P ∘ₗ toFunctions f).baseChange R y) =
          (Rep.evalOne O P ∘ₗ toFunctions f).baseChange R (W.act R (α.app R g) y) := by
      have := valueAt_toFunctions f g (α.app R g * (β.app R g)⁻¹) y
      rw [inv_mul_cancel_left, inv_mul_cancel, valueAt_one, h₁, ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel_right] at this
      rw [← this, LinearMap.baseChange_comp]
      rfl
    let φ : (Rep.restrict α).obj W ⟶ P :=
      ⟨Rep.evalOne O P ∘ₗ toFunctions f, fun R g => LinearMap.ext fun y => h₂ R g y⟩
    let u : (points k O).obj (CommAlgCat.of k O) := Points.of (AlgHom.id k O)
    have hu (F : W →ₗ[k] O ⊗[k] P) (w : W) :
        valueAt u (F.baseChange (CommAlgCat.of k O) (1 ⊗ₜ w)) = F w := by
      rw [LinearMap.baseChange_tmul]
      exact (valueAt_one_tmul u _).trans (LinearMap.congr_fun (LinearMap.rTensor_id P O) _)
    exact ⟨φ, Rep.hom_ext (LinearMap.ext fun w => (hu _ w).symm.trans
      ((valueAt_orbitMap φ u (1 ⊗ₜ w)).trans ((h₁ _ u (1 ⊗ₜ w)).symm.trans (hu _ w))))⟩

/-- The value at the identity respects the action of the elements `h` with `α h = β h`. -/
theorem evalOne_act {R : CommAlgCat.{u} k} {h : H.obj R} (e : α.app R h = β.app R h)
    (F : R ⊗[k] (O ⊗[k] P)) :
    (Rep.evalOne O P).baseChange R ((Rep.tensorObj (Rep.regular α β) P).act R h F) =
      P.act R h ((Rep.evalOne O P).baseChange R F) := by
  refine (valueAt_one (P := P) _).symm.trans
    ((valueAt_endMul (α.app R h) (β.app R h) 1 (P.act R h) F).trans ?_)
  rw [e, mul_one, inv_mul_cancel, valueAt_one]

end Orbit

section Linear

variable (W : Rep (points k O)) (P : Type u) [AddCommGroup P] [Module k P]

/-- A linear map, as a map that respects the trivial actions. -/
def ofLinear (φ : W →ₗ[k] P) :
    (Rep.restrict (trivialHom (points k O) _)).obj W ⟶ Rep.trivial (points k O) P :=
  ⟨φ, fun R _ => LinearMap.ext fun y =>
    congrArg (φ.baseChange R) (LinearMap.congr_fun (map_one (W.act R)) y).symm⟩

/-- **Frobenius reciprocity for linear maps**: the linear maps from `W` to `P` are the maps of
representations from `W` to the functions with values in `P`, which the group translates from the
right. -/
theorem bijective_orbitMap_ofLinear :
    Function.Bijective fun φ : W →ₗ[k] P => Rep.orbitMap (trivialHom _ _) (𝟙 _) (ofLinear W P φ) :=
  (bijective_orbitMap fun _ x => ⟨x, rfl, rfl, rfl⟩).comp
    ⟨fun _ _ h => congrArg Rep.Hom.toLinearMap h, fun φ => ⟨φ.1, rfl⟩⟩

theorem lTensor_counit_comm_comul (f : O) : (Coalgebra.counit (R := k) (A := O)).lTensor O
    (TensorProduct.comm k O O (Coalgebra.comul f)) = f ⊗ₜ[k] (1 : k) := by
  have h (t : O ⊗[k] O) : (Coalgebra.counit (R := k) (A := O)).lTensor O
      (TensorProduct.comm k O O t) = TensorProduct.comm k k O (Coalgebra.counit.rTensor O t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  rw [h, Coalgebra.rTensor_counit_comul, comm_tmul]

/-- The function of a function `f` on the group, for the value at the identity, is `f`. -/
theorem orbitMap_counit (f : O) : toFunctions (Rep.orbitMap (trivialHom _ _) (𝟙 _)
    (ofLinear (Rep.regular (trivialHom _ _) (𝟙 (points k O))) k
      (Coalgebra.counit (R := k) (A := O)))) f = f ⊗ₜ[k] (1 : k) :=
  (congrArg ((Coalgebra.counit (R := k) (A := O)).lTensor O) (RegularTest.coaction_right f)).trans
    (lTensor_counit_comm_comul f)

end Linear

section Subgroup

/-- The functions `F` that an equivariant map gives satisfy `F (h x) = h F x`. -/
theorem valueAt_mul {γ : H ⟶ points k O} {W : Rep (points k O)} {P : Rep H}
    (φ : (Rep.restrict γ).obj W ⟶ P) (β : H ⟶ points k O) {R : CommAlgCat.{u} k} (h : H.obj R)
    (x : (points k O).obj R) (y : R ⊗[k] W) :
    valueAt (γ.app R h * x) ((toFunctions (Rep.orbitMap γ β φ)).baseChange R y) =
      P.act R h (valueAt x ((toFunctions (Rep.orbitMap γ β φ)).baseChange R y)) := by
  rw [valueAt_orbitMap, valueAt_orbitMap, map_mul]
  exact (LinearMap.congr_fun (φ.2 R h) (W.act R x y)).symm

/-- The product of two group functors. -/
def prod (H G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (H.obj R × G.obj R)
  map φ := GrpCat.ofHom ((H.map φ).hom.prodMap (G.map φ).hom)
  map_id R := by ext ⟨h, g⟩ <;> simp
  map_comp φ ψ := by ext ⟨h, g⟩ <;> simp

/-- The first projection. -/
def fst (H G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : prod H G ⟶ H where
  app _ := GrpCat.ofHom (MonoidHom.fst _ _)

/-- The second projection. -/
def snd (H G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : prod H G ⟶ G where
  app _ := GrpCat.ofHom (MonoidHom.snd _ _)

/-- **Frobenius reciprocity for a subgroup** `H` of the group, or for any homomorphism `γ` to it. -/
theorem bijective_orbitMap_prod (γ : H ⟶ points k O) (W : Rep (points k O)) (P : Rep H) :
    Function.Bijective (Rep.orbitMap (fst H _ ≫ γ) (snd H _) :
      ((Rep.restrict (fst H _ ≫ γ)).obj W ⟶ (Rep.restrict (fst H _)).obj P) → _) :=
  bijective_orbitMap fun R x => ⟨(1, x), map_one (γ.app R).hom, rfl, map_one (P.act R)⟩

end Subgroup

end

end Published2.GroupFunctor.OrbitTest
