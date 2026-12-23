import Canon.Bordism.Higher.ClosedManifold.Sanity
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ClosedCellsSource
import Canon.Lemmas.HigherCat.ClosedCellsUnitSource
import Canon.Lemmas.HigherCat.ClosedCellsValue
import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.ClosedValueBar
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.TensorCat.TC.Presentation.Sanity
import Canon.Lemmas.TensorCat.ScalarValue
import Canon.TensorCat.TC.ScalarValue
import Canon.TensorCat.TC.StrictUnit

/-!
# Tests for the scalar that a field theory assigns to a closed 3-manifold

The tests of the relation hold for every presentation; those of its clauses on cells are in
bar constructions of commutative monoids, where the values are computed.

* The scalar transformations of the identity functor of a bimodule category multiply like
  the scalars and the scalar `1` is the identity. On finite-dimensional vector spaces the
  scalar `z` multiplies every vector by `z`, distinct scalars give distinct transformations,
  and every bimodule transformation of the identity functor is a scalar, for exactly one
  scalar.
* Reading a 3-morphism as a loop at the unit
  (`TensorCat.TCPresentation.IsScalarValue.IsUnitLoop`) makes no choice that matters: over cells
  in the components of the unit and of its identities, in a symmetric monoidal object, every
  3-morphism is read as some loop and as one only up to paths, and every loop is the reading of
  some 3-morphism and of one only; loops at two points of the unit part that are carried to each
  other have the same readings and the same closed cells. Over the unit cells themselves a
  3-morphism is read as itself, and in the bar construction of the natural numbers some loop is
  the reading and some is not.
* In a presentation each scalar is read as a loop at each point of the unit part, each loop is
  the reading of exactly one scalar, and `1` is read as the iterated identity.
* The clause that relates the map, the 3-morphism and the loop
  (`TensorCat.TCPresentation.IsScalarValue.IsCellValue`) is tested without a presentation:
  it is the loop value, it holds of closed 3-morphisms only, its values are one
  path component, and in the 3-fold bar construction of a commutative monoid the value of
  the map of a homomorphism `φ` at a 3-morphism of scalar `a` is exactly the loops of scalar
  `φ a`; under the doubling of the natural numbers some loop is the value and some is not.
* The value may be read at any point and along any paths: the value of `Z` at `p` is `z` exactly
  when every loop that is a reading of `z` is the value. A value is unique, and exists when `p`
  is closed. Only closed 3-morphisms have a value.
* The value is an invariant: closed 3-morphisms whose closed cells lie in one path component have
  the same value, and so have two maps in one path component.
* For a presentation whose cells of `Vect` and its identities are equal to the unit at a point
  and to its identities the value is the one read along these equalities.
* The value of every `Z` at a 3-morphism that comes from `F⟨0⟩`, as the empty bordism does,
  is `1`, and is not `0`.
* For the map of a natural transformation `a` the value is the image: the value at `p` is
  `z` exactly when `p` is closed and the closed cell on the image of `p` under `a` lies in
  the path component of the loop of `z`.
* In the bordism category with an `(X, E)`-structure, a 3-morphism that is a closed oriented
  3-manifold is closed, so every field theory with values in a presentation has exactly one
  scalar value at it.
-/

namespace TensorCat

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra

universe w

/-! ### The scalar transformations -/

section ScalarTransformation

variable {k : Type w} [Field k]

namespace TCPresentation.IsScalarValue

open FinBimodCat

variable {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D)

/-- The scalar `1` is the identity transformation of the identity functor. -/
theorem scalar_one : scalar M 1 = 𝟙 (𝟙 M) := by
  apply BimoduleFunctor.hom_ext
  ext m
  exact one_smul k (𝟙 m)

/-- Scalar transformations compose as the scalars multiply. -/
theorem scalar_mul (z z' : k) : scalar M (z * z') = scalar M z ≫ scalar M z' := by
  apply BimoduleFunctor.hom_ext
  ext m
  change (z * z') • 𝟙 m = (z • 𝟙 m) ≫ (z' • 𝟙 m)
  rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]

/-- On a finite-dimensional vector space the scalar `z` multiplies every vector by `z`. -/
theorem scalar_val_app_hom_apply (z : k) (V : FGModuleCat.{w} k) (v : V) :
    ((scalar (regular (FinTensorCat.vect k)) z).1.app V).hom.hom v = z • v :=
  rfl

/-- On finite-dimensional vector spaces distinct scalars give distinct transformations of
the identity functor. -/
theorem scalar_injective_vect :
    Function.Injective (scalar (regular (FinTensorCat.vect k))) := by
  intro z z' h
  have h1 : z • 𝟙 (𝟙_ (FGModuleCat.{w} k)) = z' • 𝟙 (𝟙_ (FGModuleCat.{w} k)) :=
    congrArg (fun η => η.1.app (𝟙_ (FGModuleCat.{w} k))) h
  have h2 : (z - z') • 𝟙 (𝟙_ (FGModuleCat.{w} k)) = 0 := by
    rw [sub_smul, h1, sub_self]
  exact sub_eq_zero.mp (fgModuleCat_smul_id_unit_eq_zero (z - z') h2)

/-- On finite-dimensional vector spaces every bimodule transformation of the identity
functor of the identity bimodule category is a scalar, for exactly one scalar: the
3-endomorphisms of the identity 2-morphism of the identity 1-morphism of the unit object
are the scalars. -/
theorem existsUnique_scalar_eq
    (η : (𝟙 (regular (FinTensorCat.vect k)) : regular (FinTensorCat.vect k) ⟶ _) ⟶
      𝟙 (regular (FinTensorCat.vect k))) :
    ∃! z : k, η = scalar (regular (FinTensorCat.vect k)) z := by
  obtain ⟨z, hz⟩ := fgModuleCat_unit_hom_eq_smul (η.1.app (𝟙_ (FGModuleCat.{w} k)))
  have h : η = scalar (regular (FinTensorCat.vect k)) z := by
    refine BimoduleFunctor.hom_ext ?_
    ext V
    exact FiniteModules.eq_of_natural_of_unit (Φ := 𝟭 (FGModuleCat.{w} k))
      (Ψ := 𝟭 (FGModuleCat.{w} k)) ⟨inferInstance, inferInstance, inferInstance⟩
      (fun V => η.1.app V) (fun V => z • 𝟙 V) (fun f => η.1.naturality f)
      (fun f => by
        change f ≫ (z • 𝟙 _) = (z • 𝟙 _) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]) hz V
  exact ⟨z, h, fun z' hz' => scalar_injective_vect (hz'.symm.trans h)⟩

end TCPresentation.IsScalarValue

end ScalarTransformation

namespace TCPresentation

open IsScalarValue (scalar)

/-! ### Readings as loops at the unit -/

section Reading


open IsScalarValue (IsUnitLoop)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} {e : (A.obj (0 : ℕ)).Obj}
  {x : (A.obj (1 : ℕ)).Obj} {f : (oneHom (A.obj (1 : ℕ)) x x).Obj}
  {g : (twoHom (A.obj (1 : ℕ)) f f).Obj}

/-- Of two loops in distinct path components not both are readings of one 3-morphism, and the
first is the reading of some. -/
theorem IsScalarValue.exists_isUnitLoop_and_not_of_ne
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (hA : IsSymmetricMonoidal A)
    (hx : SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk x)
    (hf : SSet.π₀.mk ((A.obj (1 : ℕ)).idHom x) = SSet.π₀.mk f)
    (hg : SSet.π₀.mk ((oneHom (A.obj (1 : ℕ)) x x).idHom f) = SSet.π₀.mk g)
    {ℓ ℓ' : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (hne : SSet.π₀.mk ℓ ≠ SSet.π₀.mk ℓ') :
    ∃ y : ((twoHom (A.obj (1 : ℕ)) f f).homSpace g g).Obj,
      IsUnitLoop A e y ℓ ∧ ¬ IsUnitLoop A e y ℓ' := by
  obtain ⟨y, h⟩ := IsScalarValue.exists_of_loop kA hx hf hg ℓ
  exact ⟨y, h, fun h' =>
    hne ((IsScalarValue.IsUnitLoop.π₀_mk_eq_iff kA hx hf hA h h').2 rfl)⟩

/-- Over cells in the components of the unit and its identities every loop is a reading. -/
theorem IsScalarValue.exists_reading_of_loop {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    {e : (A.obj (0 : ℕ)).Obj} {x : (A.obj (1 : ℕ)).Obj}
    {f : (oneHom (A.obj (1 : ℕ)) x x).Obj} {g : (twoHom (A.obj (1 : ℕ)) f f).Obj}
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (hx : SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk x)
    (hf : SSet.π₀.mk ((A.obj (1 : ℕ)).idHom x) = SSet.π₀.mk f)
    (hg : SSet.π₀.mk ((oneHom (A.obj (1 : ℕ)) x x).idHom f) = SSet.π₀.mk g)
    (ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    ∃ y : ((twoHom (A.obj (1 : ℕ)) f f).homSpace g g).Obj, IsUnitLoop A e y ℓ :=
  IsScalarValue.exists_of_loop kA hx hf hg ℓ

set_option maxHeartbeats 800000 in
-- the spaces of arrows of the bar construction are compared through their indices
/-- Readings are no trivial relation: there are a functor out of `Γ` (the 3-fold bar construction
of the natural numbers), cells over it, a 3-morphism and two loops at the unit such that one loop
is the reading of the 3-morphism and the other is not. -/
theorem IsScalarValue.exists_isUnitLoop_and_not :
    ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (e : (A.obj (0 : ℕ)).Obj)
      (x : (A.obj (1 : ℕ)).Obj) (f : (oneHom (A.obj (1 : ℕ)) x x).Obj)
      (g : (twoHom (A.obj (1 : ℕ)) f f).Obj)
      (y : ((twoHom (A.obj (1 : ℕ)) f f).homSpace g g).Obj)
      (ℓ ℓ' : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj),
      IsUnitLoop A e y ℓ ∧ ¬ IsUnitLoop A e y ℓ' := by
  let e : (((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj := fun j => j.elim0
  obtain ⟨ℓ, hℓ⟩ := barGamma.exists_closedScalar_ofLoop_eq 3 ℕ e 0
  obtain ⟨ℓ', hℓ'⟩ := barGamma.exists_closedScalar_ofLoop_eq 3 ℕ e 1
  obtain ⟨y, h⟩ := IsScalarValue.exists_isUnitLoop_and_not_of_ne
    (A := (barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)) (barGamma.kanComplex_obj_obj (0 + 3) ℕ)
    (isSymmetricMonoidal_barGamma (k := 0 + 3) ℕ) rfl rfl rfl (ℓ := ℓ) (ℓ' := ℓ') fun hh =>
      zero_ne_one ((hℓ.symm.trans ((barGamma.π₀_mk_loop_eq_iff 3 ℕ e ℓ ℓ').1 hh)).trans hℓ')
  exact ⟨_, _, _, _, _, y, _, _, h⟩

end Reading

/-! ### The readings of the scalars -/

section Loop

open IsScalarValue (IsUnitLoop)

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A)

/-- In a presentation distinct scalars are read as loops in distinct path components. -/
theorem π₀_mk_ne_of_isUnitLoop_three_scalar {e : (A.obj (0 : ℕ)).Obj} {z z' : k} (hz : z ≠ z')
    {ℓ ℓ' : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ)
    (h' : IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z')) ℓ') :
    SSet.π₀.mk ℓ ≠ SSet.π₀.mk ℓ' := fun hℓ =>
  hz (IsScalarValue.scalar_injective_vect (P.three_injective _ _
    ((IsScalarValue.IsUnitLoop.π₀_mk_eq_iff P.kanComplex_obj_obj (P.π₀_mk_gammaBase_eq_obj_vect e)
      P.π₀_mk_idHom_eq_one_regular P.monoidal.1 h h').1 hℓ)))

/-- In a presentation every 3-fold loop at the unit is the reading of exactly one scalar. -/
theorem existsUnique_isUnitLoop_three_scalar (e : (A.obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    ∃! z : k, IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ := by
  obtain ⟨y, hy⟩ := IsScalarValue.exists_of_loop P.kanComplex_obj_obj
    (P.π₀_mk_gammaBase_eq_obj_vect e) P.π₀_mk_idHom_eq_one_regular P.π₀_mk_idHom_eq_two_id ℓ
  obtain ⟨η, hη⟩ := P.three_surjective y
  obtain ⟨z, rfl, -⟩ := IsScalarValue.existsUnique_scalar_eq η
  have h : IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ :=
    IsScalarValue.IsUnitLoop.congr_right hy (Eq.symm hη)
  refine ⟨z, h, fun z' h' => ?_⟩
  by_contra hne
  exact P.π₀_mk_ne_of_isUnitLoop_three_scalar hne h' h rfl

/-- In a presentation, the 3-morphism of the scalar `z * z'` is a composite of those of the
scalars `z` and `z'`. -/
theorem isCompositeArrow_three_scalar {C D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C D) (z z' : k) :
    IsCompositeArrow
      (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one M))
      (P.three (scalar M z)) (P.three (scalar M z')) (P.three (scalar M (z * z'))) := by
  rw [IsScalarValue.scalar_mul]
  exact P.three_comp _ _

/-- In a presentation the scalar `1` is read as the iterated identity of the unit. -/
theorem isUnitLoop_three_scalar_one (e : (A.obj (0 : ℕ)).Obj) :
    IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) 1))
      (iteratedLooping.base 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) := by
  have h := IsScalarValue.isUnitLoop_idHom_base P.kanComplex_obj_obj
    (P.π₀_mk_gammaBase_eq_obj_vect e) P.π₀_mk_idHom_eq_one_regular P.π₀_mk_idHom_eq_two_id
  have h₁ := P.three_id (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
  rw [← IsScalarValue.scalar_one] at h₁
  exact IsScalarValue.IsUnitLoop.congr_right h (Eq.symm h₁)

end Loop

/-! ### The value as a cell -/

section CellValue

variable {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (Z : (symmMonoidalFun F A).Obj)
  (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
  (e : (A.obj (0 : ℕ)).Obj)

variable {Z p e}

/-- A 3-morphism with a value is closed: it has the faces of the unit cell under it. -/
theorem IsScalarValue.IsCellValue.hasUnitFaces
    {x : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsScalarValue.IsCellValue Z p e x) :
    closedCells.HasUnitFaces 3 F (zeroIndex 0) (IsScalarValue.cellOf F p) :=
  ((IsScalarValue.isCellValue_iff_isLoopValue Z p e x).1 h).hasUnitFaces

/-- The value is determined up to paths: when the levels of `A` are Kan complexes and those
of `A⟨0⟩` are weakly contractible, two points of the 3-fold looping that are values of `Z`
at `p` lie in one path component. -/
theorem IsScalarValue.IsCellValue.π₀_mk_eq
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    {ℓ ℓ' : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : IsScalarValue.IsCellValue Z p e ℓ) (h' : IsScalarValue.IsCellValue Z p e ℓ') :
    SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' :=
  symmMonoidalFun.IsLoopValue.π₀_mk_eq (k := 3) kA cA
    ((IsScalarValue.isCellValue_iff_isLoopValue Z p e ℓ).1 h)
    ((IsScalarValue.isCellValue_iff_isLoopValue Z p e ℓ').1 h')

variable (Z p e)

/-- A closed 3-morphism has a value: when the levels of `A` are Kan complexes and those of
`A⟨0⟩` are weakly contractible, some 3-fold loop at the image of `e` is the value of `Z` at a
3-morphism with the faces of the unit cell under it. -/
theorem IsScalarValue.exists_isCellValue
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (hp : closedCells.HasUnitFaces 3 F (zeroIndex 0) (IsScalarValue.cellOf F p)) :
    ∃ ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      IsScalarValue.IsCellValue Z p e ℓ := by
  obtain ⟨ℓ, hℓ⟩ := symmMonoidalFun.exists_isLoopValue (k := 3) Z _ kA cA e hp
  exact ⟨ℓ, (IsScalarValue.isCellValue_iff_isLoopValue Z p e ℓ).2 hℓ⟩

/-- In the 3-fold bar construction of a commutative monoid, the 3-category with one object,
one 1-morphism, one 2-morphism and the elements of the monoid as 3-morphisms, the map induced
by a homomorphism `φ` of commutative monoids has a 3-fold loop at the unit as its value at a
3-morphism `p` exactly when the scalar of the loop is the image under `φ` of the scalar of
`p`. -/
theorem IsScalarValue.isCellValue_barGamma_iff {M N : Type w} [AddCommMonoid M]
    [AddCommMonoid N] (φ : M →+ N)
    (p : ((((barGamma (0 + 3)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj
      (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (e : (((barGamma (0 + 3)).obj (AddCommMonCat.of N)).obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping 3 (((barGamma (0 + 3)).obj (AddCommMonCat.of N)).obj (1 : ℕ))
      (gammaBase ((barGamma (0 + 3)).obj (AddCommMonCat.of N)) e (1 : ℕ))).Obj) :
    IsScalarValue.IsCellValue
        (symmMonoidalFun.ofNatTrans ((barGamma (0 + 3)).map (AddCommMonCat.ofHom φ))) p e ℓ ↔
      barGamma.closedScalar 3 N (objMap (closedCells.ofLoop 3
          ((barGamma (0 + 3)).obj (AddCommMonCat.of N)) e) ℓ) =
        φ (barGamma.closedScalar 3 M (closedCells.ofCell 3
          ((barGamma (0 + 3)).obj (AddCommMonCat.of M)) (zeroIndex 0)
          (IsScalarValue.cellOf ((barGamma (0 + 3)).obj (AddCommMonCat.of M)) p)
          (barGamma.hasUnitFaces 3 M _))) :=
  (IsScalarValue.isCellValue_iff_isLoopValue _ p e ℓ).trans
    (barGamma.isLoopValue_iff 3 φ _ e ℓ)

/-- The map that the doubling of the natural numbers induces on their 3-fold bar
construction: at every 3-morphism some 3-fold loop at the unit is its value and some loop is
not. -/
theorem IsScalarValue.exists_isCellValue_barGamma_double_and_not
    (p : ((((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).obj
      (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (e : (((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj) :
    ∃ ℓ ℓ' : (iteratedLooping 3
        (((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ))
        (gammaBase ((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)) e (1 : ℕ))).Obj,
      IsScalarValue.IsCellValue (symmMonoidalFun.ofNatTrans ((barGamma (0 + 3)).map
          (AddCommMonCat.ofHom (nsmulAddMonoidHom (α := ℕ) 2)))) p e ℓ ∧
        ¬ IsScalarValue.IsCellValue (symmMonoidalFun.ofNatTrans ((barGamma (0 + 3)).map
          (AddCommMonCat.ofHom (nsmulAddMonoidHom (α := ℕ) 2)))) p e ℓ' := by
  obtain ⟨ℓ, hℓ⟩ := barGamma.exists_closedScalar_ofLoop_eq 3 ℕ e
    ((nsmulAddMonoidHom (α := ℕ) 2) (barGamma.closedScalar 3 ℕ (closedCells.ofCell 3
      ((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)) (zeroIndex 0)
      (IsScalarValue.cellOf ((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)) p)
      (barGamma.hasUnitFaces 3 ℕ _))))
  obtain ⟨ℓ', hℓ'⟩ := barGamma.exists_closedScalar_ofLoop_eq 3 ℕ e
    ((nsmulAddMonoidHom (α := ℕ) 2) (barGamma.closedScalar 3 ℕ (closedCells.ofCell 3
      ((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)) (zeroIndex 0)
      (IsScalarValue.cellOf ((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)) p)
      (barGamma.hasUnitFaces 3 ℕ _))) + 1)
  refine ⟨ℓ, ℓ', (IsScalarValue.isCellValue_barGamma_iff _ p e ℓ).2 hℓ, fun H => ?_⟩
  exact Nat.succ_ne_self _ (hℓ'.symm.trans
    ((IsScalarValue.isCellValue_barGamma_iff _ p e ℓ').1 H))

end CellValue

/-! ### Values -/

section Value

open IsScalarValue (IsUnitLoop)

variable {k : Type w} [Field k] [PerfectField k] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) (Z : (symmMonoidalFun F A).Obj)
  (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)

/-- Neither the point nor the paths are a choice: the value of `Z` at `p` is `z` exactly when,
at every point of the unit part, every loop that is a reading of `z` is the value of `Z` at
`p`. -/
theorem isScalarValue_iff_forall (z : k) :
    P.IsScalarValue Z p z ↔
      ∀ (e : (A.obj (0 : ℕ)).Obj)
        (ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj),
        IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ →
          symmMonoidalFun.IsLoopValue 3 Z (IsScalarValue.cellOf F p) e ℓ :=
  P.isScalarValue_iff_forall_isUnitLoop Z p z

/-- The strict reading is given back: when the object of `Vect` and its identities are the unit at
`e` and its identities on the nose, the value of `Z` at `p` is `z` exactly when the loop that is
the 3-morphism of `z`, read along these equalities, is the value of `Z` at `p`. -/
theorem isScalarValue_iff_isLoopValue_of_isUnitCells {e : (A.obj (0 : ℕ)).Obj}
    (hP : IsStrictAtUnit.IsUnitCells A e (P.obj (FinTensorCat.vect k))
      (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
      (P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))))) {z : k}
    {ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (hℓ : HEq ℓ (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z))) :
    P.IsScalarValue Z p z ↔ symmMonoidalFun.IsLoopValue 3 Z (IsScalarValue.cellOf F p) e ℓ :=
  P.isScalarValue_iff_isLoopValue_of_heq Z p hP hℓ

variable {P Z p}

/-- A 3-morphism with a scalar value is closed: it has the faces of the unit cell under
it. -/
theorem IsScalarValue.hasUnitFaces {z : k} (h : P.IsScalarValue Z p z) :
    closedCells.HasUnitFaces 3 F (zeroIndex 0) (IsScalarValue.cellOf F p) :=
  let ⟨_, _, _, hv⟩ := h
  IsScalarValue.IsCellValue.hasUnitFaces hv

/-- A 3-morphism with a scalar value is the cell under some closed cell. -/
theorem IsScalarValue.exists_toCell_app_eq {z : k} (h : P.IsScalarValue Z p z) :
    ∃ c : (closedCells 3 F).Obj,
      (closedCells.toCell 3 F (zeroIndex 0)).app (op ⦋0⦌) c = IsScalarValue.cellOf F p :=
  ⟨closedCells.ofCell 3 F (zeroIndex 0) _ h.hasUnitFaces,
    closedCells.toCell_ofCell 3 F (zeroIndex 0) _ h.hasUnitFaces⟩

/-- A 3-morphism that does not have the faces of the unit cell under it has no scalar
value. -/
theorem not_isScalarValue_of_not_hasUnitFaces
    (hp : ¬ closedCells.HasUnitFaces 3 F (zeroIndex 0) (IsScalarValue.cellOf F p))
    (z : k) : ¬ P.IsScalarValue Z p z :=
  fun h => hp h.hasUnitFaces

/-- A 3-morphism that is under no closed cell has no scalar value. -/
theorem not_isScalarValue_of_forall_toCell_app_ne
    (hp : ∀ c : (closedCells 3 F).Obj,
      (closedCells.toCell 3 F (zeroIndex 0)).app (op ⦋0⦌) c ≠ IsScalarValue.cellOf F p)
    (z : k) : ¬ P.IsScalarValue Z p z := fun h => by
  obtain ⟨c, hc⟩ := h.exists_toCell_app_eq
  exact hp c hc

/-- The value is unique: a 3-morphism has at most one scalar value. -/
theorem IsScalarValue.eq {z z' : k} (h : P.IsScalarValue Z p z)
    (h' : P.IsScalarValue Z p z') : z = z' := by
  obtain ⟨e, ℓ, hℓ, hv⟩ := h
  obtain ⟨ℓ', hℓ', hv'⟩ := (P.isScalarValue_iff_exists Z p e z').1 h'
  by_contra hne
  exact P.π₀_mk_ne_of_isUnitLoop_three_scalar hne hℓ hℓ'
    (symmMonoidalFun.IsLoopValue.π₀_mk_eq (k := 3) P.kanComplex_obj_obj
      P.isWeakEquivalence_toUnit_obj_zero_obj
      ((IsScalarValue.isCellValue_iff_isLoopValue Z p e ℓ).1 hv) hv')

variable (P Z p)

/-- The value exists: when `p` is closed, with the faces of the unit cell under it, the value
of `Z` at `p` is a scalar, for exactly one scalar. -/
theorem existsUnique_isScalarValue
    (hp : closedCells.HasUnitFaces 3 F (zeroIndex 0) (IsScalarValue.cellOf F p)) :
    ∃! z : k, P.IsScalarValue Z p z := by
  obtain ⟨-, e, -⟩ := P.obj_vect
  obtain ⟨ℓ, hℓ⟩ := symmMonoidalFun.exists_isLoopValue (k := 3) Z (IsScalarValue.cellOf F p)
    P.kanComplex_obj_obj P.isWeakEquivalence_toUnit_obj_zero_obj e hp
  obtain ⟨z, hz, -⟩ := P.existsUnique_isUnitLoop_three_scalar e ℓ
  have h : P.IsScalarValue Z p z := (P.isScalarValue_iff_exists Z p e z).2 ⟨ℓ, hz, hℓ⟩
  exact ⟨z, h, fun z' h' => h'.eq h⟩

/-- The value is an invariant of closed 3-morphisms: two of them whose closed cells lie in one
path component have the same value. -/
theorem isScalarValue_iff_of_π₀_mk_ofCell_eq
    {q : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 3 F (zeroIndex 0) (IsScalarValue.cellOf F p))
    (hq : closedCells.HasUnitFaces 3 F (zeroIndex 0) (IsScalarValue.cellOf F q))
    (h : SSet.π₀.mk (closedCells.ofCell 3 F (zeroIndex 0) (IsScalarValue.cellOf F p) hp) =
      SSet.π₀.mk (closedCells.ofCell 3 F (zeroIndex 0) (IsScalarValue.cellOf F q) hq)) (z : k) :
    P.IsScalarValue Z p z ↔ P.IsScalarValue Z q z := by
  obtain ⟨-, e, -⟩ := P.obj_vect
  have h' := congrArg (SSet.mapπ₀
    ((closedCellsMap 3 (symmMonoidalFun.strictify Z)).app (op (zeroIndex 0)))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  rw [P.isScalarValue_iff_exists Z p e z, P.isScalarValue_iff_exists Z q e z]
  refine exists_congr fun ℓ => and_congr_right fun _ => ⟨fun ⟨_, H⟩ => ⟨hq, ?_⟩,
    fun ⟨_, H⟩ => ⟨hp, ?_⟩⟩
  · rw [symmMonoidalFun.isClosedValue_iff (k := 3)] at H ⊢
    exact h'.symm.trans H
  · rw [symmMonoidalFun.isClosedValue_iff (k := 3)] at H ⊢
    exact h'.trans H

/-- Equivalent maps, two in one path component, have the same value at every 3-morphism. -/
theorem isScalarValue_iff_of_π₀_mk_eq {Z' : (symmMonoidalFun F A).Obj}
    (h : SSet.π₀.mk Z = SSet.π₀.mk Z') (z : k) :
    P.IsScalarValue Z p z ↔ P.IsScalarValue Z' p z := by
  rw [isScalarValue_iff_forall, isScalarValue_iff_forall]
  exact forall₂_congr fun _ ℓ => imp_congr_right fun _ =>
    FusionFieldTheory.isLoopValue_iff_of_π₀_mk_eq h _ ℓ

/-- Every `Z` takes the value `1` at a 3-morphism that comes from the unit part: if `p` is
the cell under the closed cell of a cell `e₀` of `F⟨0⟩`, as the empty bordism is, then the
value of `Z` at `p` is `1`. -/
theorem isScalarValue_one_of_ofZero (e₀ : (onesCells 3 (F.obj (0 : ℕ))).Obj)
    (he : (closedCells.toCell 3 F (zeroIndex 0)).app (op ⦋0⦌)
      (objMap (closedCells.ofZero 3 F) e₀) = IsScalarValue.cellOf F p) :
    P.IsScalarValue Z p 1 := by
  obtain ⟨-, e, -⟩ := P.obj_vect
  have h₀ : objMap (closedCells.ofZero 3 F) e₀ =
      closedCells.ofCell 3 F (zeroIndex 0) _ (closedCells.hasUnitFaces_unit 3 F (zeroIndex 0) _) :=
    closedCells.ofZero_app_app 3 F (zeroIndex 0) e₀
  have he' := he.symm.trans
    ((congrArg _ h₀).trans (closedCells.toCell_ofCell 3 F (zeroIndex 0) _ _))
  have hp : closedCells.HasUnitFaces 3 F (zeroIndex 0) (IsScalarValue.cellOf F p) := by
    rw [he']
    exact closedCells.hasUnitFaces_unit 3 F (zeroIndex 0) _
  have h₂ : closedCells.ofCell 3 F (zeroIndex 0) (IsScalarValue.cellOf F p) hp =
      objMap (closedCells.ofZero 3 F) e₀ :=
    (closedCells.ofCell_congr 3 F (zeroIndex 0) hp _ he').trans h₀.symm
  refine (P.isScalarValue_iff_exists Z p e 1).2
    ⟨_, P.isUnitLoop_three_scalar_one e, hp, ?_⟩
  rw [h₂]
  exact (symmMonoidalFun.isClosedValue_iff (k := 3) Z _ _).2
    (symmMonoidalFun.π₀_mk_closedCellsMap_strictify_ofZero_eq_ofLoop_base 3 Z
      P.isWeakEquivalence_toUnit_obj_zero_obj e₀ e)

/-- At a 3-morphism that comes from the unit part no `Z` has the value `0`. -/
theorem not_isScalarValue_zero_of_ofZero (e₀ : (onesCells 3 (F.obj (0 : ℕ))).Obj)
    (he : (closedCells.toCell 3 F (zeroIndex 0)).app (op ⦋0⦌)
      (objMap (closedCells.ofZero 3 F) e₀) = IsScalarValue.cellOf F p) :
    ¬ P.IsScalarValue Z p 0 :=
  fun h => zero_ne_one (h.eq (P.isScalarValue_one_of_ofZero Z p e₀ he))

/-- For the map of a natural transformation `a` the value is the image: the value at `p` is
the scalar `z` exactly when `p` is closed and the closed cell on the image of `p` under `a`
lies in the path component of the closed cell of the loop of `z`. -/
theorem isScalarValue_ofNatTrans_iff (a : F ⟶ A) (e : (A.obj (0 : ℕ)).Obj) (z : k) :
    P.IsScalarValue (symmMonoidalFun.ofNatTrans a) p z ↔
      ∃ hp : closedCells.HasUnitFaces 3 F (zeroIndex 0) (IsScalarValue.cellOf F p),
        ∀ ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
          IsUnitLoop A e (P.three (scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ →
            SSet.π₀.mk (closedCells.ofCell 3 A (zeroIndex 0)
                (((a.app (1 : ℕ)).app (op (loopIndex 3 (zeroIndex 0)))).app (op ⦋0⦌)
                  (IsScalarValue.cellOf F p)) (hp.app a)) =
              SSet.π₀.mk (objMap (closedCells.ofLoop 3 A e) ℓ) := by
  have key : ∀ (hp : closedCells.HasUnitFaces 3 F (zeroIndex 0) (IsScalarValue.cellOf F p))
      (ω : (closedCells 3 A).Obj),
      symmMonoidalFun.IsClosedValue 3 (symmMonoidalFun.ofNatTrans a)
          (closedCells.ofCell 3 F (zeroIndex 0) (IsScalarValue.cellOf F p) hp) ω ↔
        SSet.π₀.mk (closedCells.ofCell 3 A (zeroIndex 0)
          (((a.app (1 : ℕ)).app (op (loopIndex 3 (zeroIndex 0)))).app (op ⦋0⦌)
            (IsScalarValue.cellOf F p)) (hp.app a)) = SSet.π₀.mk ω := by
    intro hp ω
    rw [symmMonoidalFun.isClosedValue_iff (k := 3),
      symmMonoidalFun.closedCellsMap_strictify_ofNatTrans,
      ← closedCellsMap_app_ofCell 3 a (zeroIndex 0) _ hp]
    constructor
    · exact closedCells.π₀_mk_eq_of_π₀_mk_closedCellsMap_resolutionUnit_eq 3 A
        P.kanComplex_obj_obj
    · intro h
      have h' := congrArg (SSet.mapπ₀
        ((closedCellsMap 3 (symmMonoidalFun.resolutionUnit A)).app (op (zeroIndex 0)))) h
      rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  obtain ⟨ℓ₀, hℓ₀⟩ := P.exists_isUnitLoop_three_scalar e z
  constructor
  · intro h
    have H := (P.isScalarValue_iff_forall _ p z).1 h e
    exact ⟨(H ℓ₀ hℓ₀).hasUnitFaces, fun ℓ hℓ =>
      (key (H ℓ₀ hℓ₀).hasUnitFaces _).1 ((H ℓ hℓ).isClosedValue _)⟩
  · rintro ⟨hp, h₂⟩
    exact (P.isScalarValue_iff_exists _ p e z).2 ⟨ℓ₀, hℓ₀, hp, (key hp _).2 (h₂ ℓ₀ hℓ₀)⟩

end Value

/-! ### Closed manifolds in the bordism category -/

section Bordism

open Bundle
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {T : Type} [TopologicalSpace T] [MulAction (Matrix.rotationGroup 3) T]
  {pr : T → X} {φ : T → (orthonormalFrameBundle 3 E).TotalSpace}

/-- In the bordism category with an `(X, E)`-structure a 3-morphism that is a closed
oriented 3-manifold is closed in the sense asked of a 3-morphism with a scalar value: it has
the faces of the unit cell under it, the empty bordism over its intervals. -/
theorem hasUnitFaces_of_isClosedOrientedManifold
    (h : HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    closedCells.HasUnitFaces 3 (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      (zeroIndex 0)
      (IsScalarValue.cellOf (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) p) := by
  have hs := HigherBord.PBordStrGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 3)) E 3 3
    (zeroIndex 0)
    (IsScalarValue.cellOf (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) p)
    fun L ψ i _ hψ => by
      have h1 := HigherBord.ClosedManifoldSanity.reindex_eq_empty h
        (k' := fun i => (L i).len)
        (fun i => ((ψ ≫ eqToHom (loopIndex_zeroIndex 3)) i).toOrderHom) i
        (((ψ ≫ eqToHom (loopIndex_zeroIndex 3)) i).toOrderHom 0)
        (fun a => congrArg (eqToHom (loopIndex_zeroIndex 3) i).toOrderHom (hψ a 0))
      have h2 : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          ψ.op).app (op ⦋0⦌)
            (IsScalarValue.cellOf (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) p) =
          (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
            (ψ ≫ eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) p := by
        rw [op_comp, Functor.map_comp]
        rfl
      rw [h2]
      exact h1
  exact closedCells.hasUnitFaces_of_haveSameFaces 3 _ (zeroIndex 0) _ _ hs

/-- A field theory on the bordisms with an `(X, E)`-structure, with values in a presentation
of the 3-category of finite tensor categories, has exactly one scalar value at a closed
oriented 3-manifold. -/
theorem existsUnique_isScalarValue_of_isClosedOrientedManifold {k : Type} [Field k]
    [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    (Z : (symmMonoidalFun (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj)
    (h : HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    ∃! z : k, P.IsScalarValue Z p z :=
  existsUnique_isScalarValue P Z p (hasUnitFaces_of_isClosedOrientedManifold h)

end Bordism

end TCPresentation

end TensorCat
