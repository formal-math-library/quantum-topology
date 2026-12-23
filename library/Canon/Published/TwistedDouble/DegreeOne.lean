/-
The objects of degree one of the Drinfeld centre of twisted graded vector spaces.
-/
import Canon.Lemmas.Links.TwistedDouble.Exchange
import Canon.Lemmas.Links.TwistedDouble.FunTensor
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RepresentationTheory.FDRep

/-!
# The objects of degree one of the centre of twisted graded vector spaces

The objects of the Drinfeld centre of `Vec_G^ω` that lie in degree `1` form a copy of the category
of representations of `G`: the half-braiding of such an object with the lines of all degrees is an
action of `G` on its underlying space.

* `Published.TwistedDouble.degreeOne ω`: this class of objects.
* `Published.TwistedDouble.degreeOneRep ω`: the functor to the representations of `G`.
* `Published.TwistedDouble.degreeOneMonoidal ω`: its monoidal structure.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology TensorProduct

noncomputable section

namespace Published.TwistedDouble

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

variable (ω) in
/-- The *objects of degree one* of the Drinfeld centre of `Vec_G^ω`: those that the forgetful
functor sends to a direct sum of copies of the unit object, that is, to a space in degree `1`.

See more: dgno-braided-fusion-i p.56 -/
def degreeOne : ObjectProperty (DrinfeldCenter (VecG k ω)) :=
  fun X => ∀ i, (space X).deg i = 1

instance : (degreeOne ω).IsMonoidal where
  prop_unit _ := rfl
  prop_tensor X Y hX hY := fun (i, j) => by
    change (space X).deg i * (space Y).deg j = 1
    rw [hX i, hY j, one_mul]

/-- The basis vectors of an object of degree one have degree one. -/
theorem deg_obj_eq_one (X : (degreeOne ω).FullSubcategory) (i : (space X.obj).ι) :
    (space X.obj).deg i = 1 :=
  X.property i

/-- The matrix of the operator of `g` on an object of the centre, with one row for each basis
vector: the inverse half-braiding `δ_g ⊗ X ⟶ X ⊗ δ_g`, divided by the scalar of the unit constraints
`δ_g ⊗ 1 ≅ δ_g ≅ 1 ⊗ δ_g`. -/
def degreeOneMat (X : DrinfeldCenter (VecG k ω)) (g : G) : Matrix (space X).ι (space X).ι k :=
  (unitScalar ω g : k) • exchangeInv X g

theorem exchange_mul_degreeOneMat (X : DrinfeldCenter (VecG k ω)) (g : G) :
    ((((unitScalar ω g)⁻¹ : kˣ) : k) • exchange X g) * degreeOneMat X g = 1 := by
  rw [degreeOneMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul,
    exchange_mul_exchangeInv]

theorem degreeOneMat_mul {X : DrinfeldCenter (VecG k ω)} (hX : degreeOne ω X) (g h : G) :
    degreeOneMat X (g * h) = degreeOneMat X h * degreeOneMat X g := by
  have e := exchange_mul_degreeOneMat X (g * h)
  rw [exchange_mul_of_degree_one hX] at e
  refine left_inv_eq_right_inv (mul_eq_one_comm.1 e) ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (degreeOneMat X h), exchange_mul_degreeOneMat,
    Matrix.one_mul, exchange_mul_degreeOneMat]

theorem degreeOneMat_one {X : DrinfeldCenter (VecG k ω)} (hX : degreeOne ω X) :
    degreeOneMat X 1 = 1 := by
  have e := degreeOneMat_mul hX 1 1
  have e₁ := exchange_mul_degreeOneMat X 1
  rw [mul_one] at e
  calc degreeOneMat X 1 = (((((unitScalar ω 1)⁻¹ : kˣ) : k) • exchange X 1) * degreeOneMat X 1) *
        degreeOneMat X 1 := by rw [e₁, one_mul]
    _ = 1 := by rw [mul_assoc, ← e, e₁]

theorem degreeOneMat_mul_mat {X Y : DrinfeldCenter (VecG k ω)} (f : X ⟶ Y) (g : G) :
    degreeOneMat X g * VecG.mat ((DrinfeldCenter.forget _).map f) =
      VecG.mat ((DrinfeldCenter.forget _).map f) * degreeOneMat Y g := by
  rw [degreeOneMat, degreeOneMat, Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg _ (exchangeInv_mul_mat f g)

theorem degreeOneMat_tensor {X Y : DrinfeldCenter (VecG k ω)} (hX : degreeOne ω X)
    (hY : degreeOne ω Y) (g : G) (i i' : (space X).ι) (j j' : (space Y).ι) :
    degreeOneMat (X ⊗ Y) g (i, j) (i', j') = degreeOneMat X g i i' * degreeOneMat Y g j j' := by
  obtain ⟨c, hc⟩ : ∃ c, c = (((unitScalar ω g)⁻¹ : kˣ) : k) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Matrix (space (X ⊗ Y)).ι (space (X ⊗ Y)).ι k,
      K = Matrix.kroneckerMap (· * ·) (degreeOneMat X g) (degreeOneMat Y g) := ⟨_, rfl⟩
  have h : c • exchange (X ⊗ Y) g =
      Matrix.kroneckerMap (· * ·) (c • exchange X g) (c • exchange Y g) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    rw [hc]
    exact exchange_tensor_of_degree_one hX hY g i i' j j'
  have h₁ : (c • exchange (X ⊗ Y) g) * K = 1 := by
    rw [h, hK]
    refine (Matrix.mul_kronecker_mul _ _ _ _).symm.trans ?_
    subst hc
    exact (congrArg₂ (Matrix.kroneckerMap (· * ·)) (exchange_mul_degreeOneMat X g)
      (exchange_mul_degreeOneMat Y g)).trans Matrix.one_kronecker_one
  have h₂ : degreeOneMat (X ⊗ Y) g = K := by
    have e := exchange_mul_degreeOneMat (X ⊗ Y) g
    rw [← hc] at e
    exact left_inv_eq_right_inv (mul_eq_one_comm.1 e) h₁
  rw [h₂, hK]
  rfl

theorem degreeOneMat_unit (g : G) : degreeOneMat (𝟙_ (DrinfeldCenter (VecG k ω))) g = 1 := by
  have e := exchange_mul_degreeOneMat (𝟙_ (DrinfeldCenter (VecG k ω))) g
  rw [exchange_unit, smul_smul, Units.inv_mul, one_smul, one_mul] at e
  exact e

/-- The action of `G` on the space of an object of degree one. -/
def degreeOneAction (X : (degreeOne ω).FullSubcategory) :
    Representation k G ((space X.obj).ι → k) where
  toFun g := Matrix.vecMulLinear (degreeOneMat X.obj g)
  map_one' := by
    ext v i
    simp [degreeOneMat_one X.property]
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    simp [degreeOneMat_mul X.property, Matrix.vecMul_vecMul]

variable (ω) in
/-- The *functor from the objects of degree one* of the Drinfeld centre of `Vec_G^ω` to the
representations of `G`. It sends an object `X` to its underlying space `V`, on which `g` acts by the
half-braiding with the line `δ_g` of degree `g`: the map `δ_g ⊗ X ⟶ X ⊗ δ_g` sends `δ_g ⊗ v` to
`g v ⊗ δ_g`. Vectors are the rows of their coordinates.

See more: dgno-braided-fusion-i p.56 -/
def degreeOneRep : (degreeOne ω).FullSubcategory ⥤ FDRep k G where
  obj X := FDRep.of (degreeOneAction X)
  map {X Y} f :=
    { hom := FGModuleCat.ofHom
        (Matrix.vecMulLinear (VecG.mat ((DrinfeldCenter.forget _).map f.hom)))
      comm := fun g => by
        refine InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
        change Matrix.vecMul (Matrix.vecMul v (degreeOneMat X.obj g))
            (VecG.mat ((DrinfeldCenter.forget _).map f.hom)) =
          Matrix.vecMul (Matrix.vecMul v (VecG.mat ((DrinfeldCenter.forget _).map f.hom)))
            (degreeOneMat Y.obj g)
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, degreeOneMat_mul_mat] }
  map_id X := by
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v => ?_)))
    exact Matrix.vecMul_one v
  map_comp f g := by
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v => ?_)))
    exact (Matrix.vecMul_vecMul v _ _).symm

variable (ω) in
/-- The unit object of the centre gives the trivial representation on the line. -/
def degreeOneUnitIso : 𝟙_ (FDRep k G) ≅ (degreeOneRep ω).obj (𝟙_ _) :=
  Action.mkIso (LinearEquiv.toFGModuleCatIso (LinearEquiv.funUnique PUnit k k).symm) fun g => by
    refine InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
    change (LinearEquiv.funUnique PUnit k k).symm v =
      Matrix.vecMul ((LinearEquiv.funUnique PUnit k k).symm v)
        (degreeOneMat (𝟙_ (DrinfeldCenter (VecG k ω))) g)
    rw [degreeOneMat_unit]
    exact (Matrix.vecMul_one _).symm

/-- The tensor product of the representations of two objects of degree one is the representation of
their tensor product. -/
def degreeOneTensorIso (X Y : (degreeOne ω).FullSubcategory) :
    (degreeOneRep ω).obj X ⊗ (degreeOneRep ω).obj Y ≅ (degreeOneRep ω).obj (X ⊗ Y) :=
  Action.mkIso (LinearEquiv.toFGModuleCatIso (funTensor k (space X.obj).ι (space Y.obj).ι))
    fun g => by
      refine InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun v w => ?_))
      exact (vecMul_funTensor v w (C := degreeOneMat (X.obj ⊗ Y.obj) g)
        fun i j i' j' => degreeOneMat_tensor X.property Y.property g i i' j j').symm

/-- A row vector times the matrix of a monomial morphism. -/
theorem vecMul_mono {X Y : VecG k ω} (e : X.ι ≃ Y.ι) (he : VecG.Obj.DegPreserving X Y e)
    (s : X.ι → k) (v : X.ι → k) (j : Y.ι) :
    Matrix.vecMul v (VecG.mat (VecG.mono e he s)) j = v (e.symm j) * s (e.symm j) := by
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (e.symm j)]
  · rw [VecG.mat_mono_apply, if_pos (e.apply_symm_apply j)]
  · intro i _ hi
    rw [VecG.mat_mono_apply, if_neg fun h => hi (by rw [← h, e.symm_apply_apply]), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

variable (ω) in
/-- The *monoidal structure* of the functor from the objects of degree one to the representations of
`G`: the tensor product of the spaces of two objects is the space of their tensor product, and the
unit object has the line as its space.

See more: dgno-braided-fusion-i p.56 -/
def degreeOneMonoidal : (degreeOneRep ω).CoreMonoidal where
  εIso := degreeOneUnitIso ω
  μIso := degreeOneTensorIso
  μIso_hom_natural_left {X Y} f Z := by
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext
      (TensorProduct.ext' fun v w => ?_)))
    refine (congrArg (fun w' => funTensor k (space Y.obj).ι (space Z.obj).ι
      (Matrix.vecMul v _ ⊗ₜ w')) (Matrix.vecMul_one w).symm).trans (vecMul_funTensor v w
        (C := VecG.mat ((DrinfeldCenter.forget _).map (f.hom ▷ Z.obj))) fun i j i' j' => ?_).symm
    rfl
  μIso_hom_natural_right {X Y} Z f := by
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext
      (TensorProduct.ext' fun v w => ?_)))
    refine (congrArg (fun v' => funTensor k (space Z.obj).ι (space Y.obj).ι
      (v' ⊗ₜ Matrix.vecMul w _)) (Matrix.vecMul_one v).symm).trans (vecMul_funTensor v w
        (C := VecG.mat ((DrinfeldCenter.forget _).map (Z.obj ◁ f.hom))) fun i j i' j' => ?_).symm
    rfl
  associativity X Y Z := by
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext_threefold
      fun (u : (space X.obj).ι → k) (v : (space Y.obj).ι → k) (w : (space Z.obj).ι → k) => ?_)))
    refine funext fun p => ?_
    refine (vecMul_mono _ (VecG.degPreserving_prodAssoc (space X.obj) (space Y.obj) (space Z.obj))
      _ _ p).trans ?_
    obtain ⟨i, j, l⟩ := p
    change funTensor k ((space X.obj).ι × (space Y.obj).ι) (space Z.obj).ι
        (funTensor k (space X.obj).ι (space Y.obj).ι (u ⊗ₜ v) ⊗ₜ w) ((i, j), l) *
          (ω.1 ((space X.obj).deg i) ((space Y.obj).deg j) ((space Z.obj).deg l) : k) =
      funTensor k (space X.obj).ι ((space Y.obj).ι × (space Z.obj).ι)
        (u ⊗ₜ funTensor k (space Y.obj).ι (space Z.obj).ι (v ⊗ₜ w)) (i, (j, l))
    rw [deg_obj_eq_one X i, deg_obj_eq_one Y j, deg_obj_eq_one Z l, cocycle_one_mid_one,
      Units.val_one, mul_one, funTensor_tmul, funTensor_tmul, funTensor_tmul, funTensor_tmul,
      mul_assoc]
  left_unitality X := by
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext
      (TensorProduct.ext' fun (c : k) (v : (space X.obj).ι → k) => ?_)))
    refine funext fun i => ?_
    refine Eq.trans ?_ (vecMul_mono _ (VecG.degPreserving_punitProd (space X.obj)) _ _ i).symm
    change c * v i = funTensor k PUnit (space X.obj).ι
      ((LinearEquiv.funUnique PUnit k k).symm c ⊗ₜ v) (PUnit.unit, i) *
        (((ω.1 1 1 ((space X.obj).deg i))⁻¹ : kˣ) : k)
    rw [deg_obj_eq_one X i, cocycle_one_mid_one, inv_one, Units.val_one, mul_one, funTensor_tmul]
    rfl
  right_unitality X := by
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext
      (TensorProduct.ext' fun (v : (space X.obj).ι → k) (c : k) => ?_)))
    refine funext fun i => ?_
    refine Eq.trans ?_ (vecMul_mono _ (VecG.degPreserving_prodPUnit (space X.obj)) _ _ i).symm
    change c * v i = funTensor k (space X.obj).ι PUnit
      (v ⊗ₜ (LinearEquiv.funUnique PUnit k k).symm c) (i, PUnit.unit) *
        (ω.1 ((space X.obj).deg i) 1 1 : k)
    rw [deg_obj_eq_one X i, cocycle_one_mid_one, Units.val_one, mul_one, funTensor_tmul, mul_comm]
    rfl

instance : (degreeOneRep ω).Monoidal :=
  (degreeOneMonoidal ω).toMonoidal

end Published.TwistedDouble
