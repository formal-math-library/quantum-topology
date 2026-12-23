/-
The monoidal structure of the functor from the Drinfeld centre of twisted graded vector spaces to
modules over the twisted quantum double.
-/
import Canon.Lemmas.Links.TwistedDouble.FunTensor
import Canon.Published.TwistedDouble.CenterModule
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Tensor products of modules over the twisted quantum double and of central objects

The contravariant functor `centerModuleFunctor` from the Drinfeld centre of `Vec_G^ω` to the modules
over the twisted quantum double `D^ω(G)` respects tensor products: the tensor product of functions
on `X` and on `Y` is a function on `X ⊗ Y`.

* `Published.TwistedDouble.centerModuleTensorIso`: the isomorphism for two objects.
* `Published.TwistedDouble.centerModuleMonoidal`: the monoidal structure of the functor.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology TensorProduct Opposite

noncomputable section

namespace Published.TwistedDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- The line on which `D^ω(G)` acts by the counit is the space of the unit object. -/
theorem centerModule_op_unit (g x : G) (c : k) :
    (LinearEquiv.funUnique PUnit k k).symm
        ((TwistedQuantumDouble.RepObj.trivial (onTriples ω) hω).op g x c) =
      (centerModule hω (𝟙_ (DrinfeldCenter (VecG k ω)))).op g x
        ((LinearEquiv.funUnique PUnit k k).symm c) := by
  refine funext fun i : PUnit => ?_
  refine Eq.trans ?_ (centerModule_op hω (𝟙_ _) g x _ i).symm
  have h : exchange (𝟙_ (DrinfeldCenter (VecG k ω))) x = 1 := by
    have h₁ : ∀ g h, ω.1 g 1 h = 1 := TwistedQuantumDouble.omega_one_mid (ω := onTriples ω) hω
    rw [exchange_unit, unitScalar, h₁, h₁, mul_one, inv_one, Units.val_one, one_smul]
  rw [TwistedQuantumDouble.RepObj.op_trivial, h]
  change (if g = 1 then c else 0) = if (1 : G) = g then
    Matrix.mulVec (1 : Matrix PUnit PUnit k) ((LinearEquiv.funUnique PUnit k k).symm c) i else 0
  rw [Matrix.one_mulVec]
  exact if_congr eq_comm rfl rfl

/-- The module of the unit object of the centre is the trivial module. -/
def centerModuleUnitIso : 𝟙_ (TwistedQuantumDouble.Rep (onTriples ω) hω) ≅
    (centerModuleFunctor hω).obj (𝟙_ _) :=
  TwistedQuantumDouble.RepObj.isoMk (X := TwistedQuantumDouble.RepObj.trivial (onTriples ω) hω)
    (Y := centerModule hω (𝟙_ _)) (LinearEquiv.funUnique PUnit k k).symm
      (centerModule_op_unit hω)

/-- The twisted quantum double acts on a tensor product of functions as on the function of two
variables that it gives. -/
theorem centerModule_op_tensor (X Y : DrinfeldCenter (VecG k ω)) (g x : G)
    (v : (space X).ι → k) (w : (space Y).ι → k) :
    funTensor k (space X).ι (space Y).ι
        (((centerModule hω X).tensor (centerModule hω Y)).op g x (v ⊗ₜ w)) =
      (centerModule hω (X ⊗ Y)).op g x (funTensor k (space X).ι (space Y).ι (v ⊗ₜ w)) := by
  refine funext fun p : (space X).ι × (space Y).ι => ?_
  obtain ⟨i, j⟩ := p
  refine Eq.trans ?_ (centerModule_op hω (X ⊗ Y) g x _ (i, j)).symm
  refine (congrArg (fun t => funTensor k (space X).ι (space Y).ι t (i, j))
    (TwistedQuantumDouble.RepObj.tensorρ_e_tmul (X := centerModule hω X)
      (Y := centerModule hω Y) g x v w)).trans ?_
  refine (funTensor_sum_smul _ _ (fun h => (centerModule hω X).op h x v)
    (fun h => (centerModule hω Y).op (h⁻¹ * g) x w) (i, j)).trans ?_
  have e := mulVec_funTensor_apply v w (C := exchange (X ⊗ Y) x) (i := i) (j := j)
    (exchange_tensor_gamma X Y x i · j ·)
  have e₁ : ∀ h, (TwistedQuantumDouble.gamma (onTriples ω) x h (h⁻¹ * g) : k) *
      ((centerModule hω X).op h x v i * (centerModule hω Y).op (h⁻¹ * g) x w j) =
        if h = (space X).deg i then (if (space X).deg i * (space Y).deg j = g then
          Matrix.mulVec (exchange (X ⊗ Y) x) (funTensor k (space X).ι (space Y).ι (v ⊗ₜ w))
            (i, j) else 0) else 0 := fun h => by
    rw [centerModule_op, centerModule_op]
    by_cases hi : h = (space X).deg i
    · rw [if_pos hi, if_pos hi.symm, hi]
      by_cases hj : (space X).deg i * (space Y).deg j = g
      · have hj' : (space Y).deg j = ((space X).deg i)⁻¹ * g := by
          rw [← hj, inv_mul_cancel_left]
        rw [if_pos hj, if_pos hj', ← hj']
        exact e.symm
      · rw [if_neg hj, if_neg fun hj' => hj (by rw [hj', mul_inv_cancel_left]), mul_zero, mul_zero]
    · rw [if_neg hi, if_neg (Ne.symm hi), zero_mul, mul_zero]
  refine (Finset.sum_congr rfl fun h _ => e₁ h).trans ?_
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  rfl

/-- The *tensor product of the modules* over the twisted quantum double `D^ω(G)` of two objects of
the Drinfeld centre of `Vec_G^ω` is the module of their tensor product: functions `v` on `X` and `w`
on `Y` give the function `x ⊗ y ↦ v x * w y` on `X ⊗ Y`.

See more: naidu-nikshych-lagrangian-subcategories-braided p.2 -/
def centerModuleTensorIso (X Y : (DrinfeldCenter (VecG k ω))ᵒᵖ) :
    (centerModuleFunctor hω).obj X ⊗ (centerModuleFunctor hω).obj Y ≅
      (centerModuleFunctor hω).obj (X ⊗ Y) :=
  TwistedQuantumDouble.RepObj.isoMk
    (X := (centerModule hω X.unop).tensor (centerModule hω Y.unop))
    (Y := centerModule hω (X.unop ⊗ Y.unop))
    (funTensor k (space X.unop).ι (space Y.unop).ι) fun g x t => by
      refine LinearMap.congr_fun (TensorProduct.ext' fun v w => ?_ :
        (funTensor k (space X.unop).ι (space Y.unop).ι).toLinearMap ∘ₗ
          ((centerModule hω X.unop).tensor (centerModule hω Y.unop)).op g x =
        (centerModule hω (X.unop ⊗ Y.unop)).op g x ∘ₗ
          (funTensor k (space X.unop).ι (space Y.unop).ι).toLinearMap) t
      exact centerModule_op_tensor hω X.unop Y.unop g x v w

omit [Fintype G] [DecidableEq G] in
/-- The matrix of a monomial morphism times a column vector. -/
theorem mulVec_mono {X Y : VecG k ω} (e : X.ι ≃ Y.ι) (he : VecG.Obj.DegPreserving X Y e)
    (s : X.ι → k) (v : Y.ι → k) (i : X.ι) :
    Matrix.mulVec (VecG.mat (VecG.mono e he s)) v i = s i * v (e i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (e i)]
  · rw [VecG.mat_mono_apply, if_pos rfl]
  · intro j _ hj
    rw [VecG.mat_mono_apply, if_neg (Ne.symm hj), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A vector of degree `a` vanishes at the basis vectors of other degrees. -/
theorem deg_eq_or_of_proj {X : DrinfeldCenter (VecG k ω)} {a : G} {v : (space X).ι → k}
    (hv : (centerModule hω X).proj a v = v) (i : (space X).ι) : (space X).deg i = a ∨ v i = 0 := by
  by_cases hi : (space X).deg i = a
  · exact Or.inl hi
  · refine Or.inr ((congrFun hv i).symm.trans ?_)
    exact (centerModule_op hω X a 1 v i).trans (if_neg hi)

omit [Fintype G] [DecidableEq G] in
/-- The inverse of an isomorphism of the centre in `Vec_G^ω`, when its underlying morphism belongs
to a monomial isomorphism, times a column vector. -/
theorem mulVec_forget_inv {X Y : DrinfeldCenter (VecG k ω)} (f : X ≅ Y)
    {e : (space X).ι ≃ (space Y).ι} (he : VecG.Obj.DegPreserving (space X) (space Y) e)
    {s : (space X).ι → kˣ}
    (h : (DrinfeldCenter.forget _).map f.hom = (VecG.monoIso e he s).hom) (v : (space X).ι → k)
    (i : (space Y).ι) :
    Matrix.mulVec (VecG.mat ((DrinfeldCenter.forget _).map f.inv)) v i =
      (((s (e.symm i))⁻¹ : kˣ) : k) * v (e.symm i) := by
  have h' : (DrinfeldCenter.forget _).map f.inv = (VecG.monoIso e he s).inv :=
    congrArg Iso.inv (Iso.ext h : (DrinfeldCenter.forget _).mapIso f = VecG.monoIso e he s)
  rw [h']
  exact mulVec_mono e.symm he.symm _ v i

/-- The *monoidal structure* of the functor from the Drinfeld centre of `Vec_G^ω` to the modules
over the twisted quantum double `D^ω(G)`. It identifies tensor products of functions with functions
on tensor products, and constants with the functions on the unit object.

See more: naidu-nikshych-lagrangian-subcategories-braided p.2 -/
def centerModuleMonoidal : (centerModuleFunctor hω).CoreMonoidal where
  εIso := centerModuleUnitIso hω
  μIso := centerModuleTensorIso hω
  μIso_hom_natural_left {X Y} f Z := by
    refine Subtype.ext (TensorProduct.ext' fun (v : (space X.unop).ι → k)
      (w : (space Z.unop).ι → k) => ?_)
    refine (congrArg (fun w' => funTensor k (space Y.unop).ι (space Z.unop).ι
      (Matrix.mulVec _ v ⊗ₜ w')) (Matrix.one_mulVec w).symm).trans (mulVec_funTensor v w
        (C := VecG.mat ((DrinfeldCenter.forget _).map (f.unop ▷ Z.unop)))
          fun i j i' j' => ?_).symm
    rfl
  μIso_hom_natural_right {X Y} Z f := by
    refine Subtype.ext (TensorProduct.ext' fun (v : (space Z.unop).ι → k)
      (w : (space X.unop).ι → k) => ?_)
    refine (congrArg (fun v' => funTensor k (space Z.unop).ι (space Y.unop).ι
      (v' ⊗ₜ Matrix.mulVec _ w)) (Matrix.one_mulVec v).symm).trans (mulVec_funTensor v w
        (C := VecG.mat ((DrinfeldCenter.forget _).map (Z.unop ◁ f.unop)))
          fun i j i' j' => ?_).symm
    rfl
  associativity X Y Z := by
    refine Subtype.ext (TwistedQuantumDouble.RepObj.tensor_ext₃ (X := centerModule hω X.unop)
      (Y := centerModule hω Y.unop) (Z := centerModule hω Z.unop)
        fun a b c (v : (space X.unop).ι → k) (w : (space Y.unop).ι → k)
          (z : (space Z.unop).ι → k) hv hw hz => ?_)
    refine funext fun p : (space X.unop).ι × ((space Y.unop).ι × (space Z.unop).ι) => ?_
    refine Eq.trans ?_ (congrArg (fun t => funTensor k (space X.unop).ι
      ((space Y.unop).ι × (space Z.unop).ι) (TensorProduct.map LinearMap.id
        (funTensor k (space Y.unop).ι (space Z.unop).ι).toLinearMap t) p)
          (TwistedQuantumDouble.RepObj.associatorEquiv_tmul hv hw hz)).symm
    refine Eq.trans ?_ (funTensor_map_smul (((ω.1 a b c)⁻¹ : kˣ) : k) v w z p).symm
    refine (mulVec_forget_inv (α_ X.unop Y.unop Z.unop) (VecG.degPreserving_prodAssoc
      (space X.unop) (space Y.unop) (space Z.unop)) rfl _ p).trans ?_
    obtain ⟨i, j, l⟩ := p
    change (((ω.1 ((space X.unop).deg i) ((space Y.unop).deg j) ((space Z.unop).deg l))⁻¹ : kˣ) :
        k) * funTensor k ((space X.unop).ι × (space Y.unop).ι) (space Z.unop).ι
          (funTensor k (space X.unop).ι (space Y.unop).ι (v ⊗ₜ w) ⊗ₜ z) ((i, j), l) =
      (((ω.1 a b c)⁻¹ : kˣ) : k) * (v i * (w j * z l))
    rw [funTensor_tmul, funTensor_tmul]
    rcases deg_eq_or_of_proj hω hv i with hi | hi
    · rcases deg_eq_or_of_proj hω hw j with hj | hj
      · rcases deg_eq_or_of_proj hω hz l with hl | hl
        · rw [hi, hj, hl, mul_assoc]
        · rw [hl]
          ring
      · rw [hj]
        ring
    · rw [hi]
      ring
  left_unitality X := by
    refine Subtype.ext (TensorProduct.ext' fun (c : k) (v : (space X.unop).ι → k) => ?_)
    refine funext fun i => ?_
    refine Eq.trans ?_ (mulVec_forget_inv (λ_ X.unop)
      (VecG.degPreserving_punitProd (space X.unop)) rfl _ i).symm
    change c * v i = ((((ω.1 1 1 ((space X.unop).deg i))⁻¹)⁻¹ : kˣ) : k) * funTensor k PUnit
      (space X.unop).ι ((LinearEquiv.funUnique PUnit k k).symm c ⊗ₜ v) (PUnit.unit, i)
    have h₁ : ∀ g h, ω.1 g 1 h = 1 := TwistedQuantumDouble.omega_one_mid (ω := onTriples ω) hω
    rw [h₁, inv_one, inv_one, Units.val_one, one_mul, funTensor_tmul]
    rfl
  right_unitality X := by
    refine Subtype.ext (TensorProduct.ext' fun (v : (space X.unop).ι → k) (c : k) => ?_)
    refine funext fun i => ?_
    refine Eq.trans ?_ (mulVec_forget_inv (ρ_ X.unop)
      (VecG.degPreserving_prodPUnit (space X.unop)) rfl _ i).symm
    change c * v i = (((ω.1 ((space X.unop).deg i) 1 1)⁻¹ : kˣ) : k) * funTensor k
      (space X.unop).ι PUnit (v ⊗ₜ (LinearEquiv.funUnique PUnit k k).symm c) (i, PUnit.unit)
    have h₁ : ∀ g h, ω.1 g 1 h = 1 := TwistedQuantumDouble.omega_one_mid (ω := onTriples ω) hω
    rw [h₁, inv_one, Units.val_one, one_mul, funTensor_tmul, mul_comm]
    rfl

instance : (centerModuleFunctor hω).Monoidal :=
  (centerModuleMonoidal hω).toMonoidal

end Published.TwistedDouble
