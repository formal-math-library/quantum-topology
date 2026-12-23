import Canon.Bordism.CircleCategory
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory.Sanity
import Canon.Lemmas.DelignePseudomonoid.Calculus
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Cells
import Canon.Lemmas.FurtherNotions.TuraevViro.RelativeTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.NonExampleToric
import Canon.Lemmas.ShortProofs.TuraevViro.Roots.ColourNaturality
import Canon.Lemmas.ShortProofs.TuraevViro.Roots.SignChange
import Canon.Lemmas.ShortProofs.TuraevViro.ThreeSphere
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.TuraevViro.Extended.Projector.Sanity
import Canon.TuraevViro.Extended.RelativeComplex.Sanity
import Canon.TuraevViro.Extended.TriangulatedBordism.Sanity
import Canon.TuraevViro.ExtendedTheory
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure

/-!
# Tests for the extended Turaev–Viro theory

The existence of the theory is the theorem, so the tests are consequences of the relation for an
arbitrary Deligne structure and homomorphism.

* Each circle has its own marked point, the point `1`.
* Products on `n` circles: the object of one circle is recovered, naturally, by the unit
  equivalence, the exchange of circles exchanges the objects, the spaces of morphisms are the
  tensor products of those on the circles, morphisms act multilinearly and vanish exactly when
  one of them does, and the first colour is in the first factor.
* One functor from the centre to the category of the circle matches the colours on all surfaces.
* The constant homomorphism at the unit category, whose surfaces and cobordisms all have non-zero
  values, is not the theory of the vector spaces graded by the group with two elements.
* The twist of the circle is a twist for the braiding of the centre and not for the reversed
  one, and it is `-1` on the fermion of the toric code.
* Surfaces are triangulated with their own orientation: on the standard sphere the triangles
  seen counter-clockwise from outside are the positive ones.
* The space of the theory is smaller than the state space: a disc coloured over two unit objects
  by two characters has a line in a plane.
* The empty surface has a line of vectors, and `S³` acts on it as `(dim C)⁻¹`, for either root `D`.
* Square roots with the laws exist and their choice, and that of `D`, does not matter.
* The spaces of two triangulations of one surface are isomorphic, two triangulated cobordisms of
  one class have the same map on them, the cylinder is the identity, vertical composition is
  composition of the maps, and the maps commute with morphisms of colours.
* Two theories of one category have the same vectors and the same values of triangulated
  cobordisms.
-/

namespace TuraevViro.ExtendedTheorySanity

open FurtherNotions CategoryTheory Bicategory MonoidalCategory BordismB TensorCat
open Supplements (circleProduct)
open FinSemisimpleLinCat.PseudomonoidCategorySanity
  (exists_braided_equivalence_of_isBalancedCategoryOfImage)
open scoped TensorProduct CategoryTheory.Prod

universe w v u v' u'

variable {k : Type w} [Field k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v', u'} k}

/-- The functor under an equivalence of the bicategory is an equivalence of categories. -/
theorem isEquivalence_functor {A B : FinSemisimpleLinCat.{w, v', u'} k} (e : Bicategory.Equivalence A B) :
    e.hom.functor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk e.hom.functor e.inv.functor
    (NatIso.ofComponents (fun x => FinSemisimpleLinCat.appIso e.unit x)
      fun f => NatTrans.naturality e.unit.hom f)
    (NatIso.ofComponents (fun x => FinSemisimpleLinCat.appIso e.counit x)
      fun f => NatTrans.naturality e.counit.hom f)).isEquivalence_functor

variable {A : FinSemisimpleLinCat.{w, v', u'} k} {X : ℕ → FinSemisimpleLinCat.{w, v', u'} k}
  (u : V.monoidal.tensorUnit.unit ⟶ X 0) (t : ∀ n, V.monoidal.tensorObj A (X n) ⟶ X (n + 1))

/-- The morphism of a family of colours vanishes exactly when the morphism of one colour
vanishes, for faithful functors: every entry enters, each in its own place. -/
theorem colourHom_eq_zero_iff (hu : u.functor.Faithful) (ht : ∀ n, (t n).functor.Faithful) :
    ∀ n {x y : Fin n → A} (g : ∀ j, x j ⟶ y j), colourHom u t n g = 0 ↔ ∃ j, g j = 0
  | 0, x, y, g => by
    refine iff_of_false (fun h => ?_) (fun ⟨j, _⟩ => j.elim0)
    have h1 : u.functor.map (𝟙 V.unitObj) = u.functor.map 0 :=
      ((CategoryTheory.Functor.map_id _ _).trans h).trans (u.functor.map_zero _ _).symm
    exact one_ne_zero (α := k) (V.unitObj_scalar.1 (by
      show (1 : k) • 𝟙 V.unitObj = (0 : k) • 𝟙 V.unitObj
      rw [one_smul, zero_smul]
      exact hu.map_injective h1))
  | n + 1, x, y, g => by
    show (t n).functor.map (V.box.pureHom (g 0) (colourHom u t n fun j => g j.succ)) = 0 ↔ _
    obtain ⟨e, he⟩ := (V.box.isDeligneProduct A (X n)).exists_homEquiv (x 0) (y 0)
      (colourObject u t n fun j => x j.succ) (colourObject u t n fun j => y j.succ)
    have := ht n
    rw [Functor.map_eq_zero_iff, Fin.exists_fin_succ, ← colourHom_eq_zero_iff hu ht n]
    show (V.box.box A (X n)).map (g 0 ×ₘ colourHom u t n fun j => g j.succ) = 0 ↔ _
    rw [← he, LinearEquiv.map_eq_zero_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      obtain ⟨h0, h1⟩ := not_or.1 hne
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k h0
      obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k h1
      refine mul_ne_zero hφ hψ ?_
      have := congrArg (fun z => TensorProduct.lid k k (TensorProduct.map φ ψ z)) h
      simpa using this
    · rcases h with h | h <;> simp [h]

/-- The morphism of colours is linear in every entry. -/
theorem colourHom_smul : ∀ n {x y : Fin n → A} (g : ∀ j, x j ⟶ y j) (c : Fin n → k),
    colourHom u t n (fun j => c j • g j) = (∏ j, c j) • colourHom u t n g
  | 0, x, y, g, c => by simp [colourHom]; exact (one_smul k _).symm
  | n + 1, x, y, g, c => by
    show (t n).functor.map (V.box.pureHom (c 0 • g 0) (colourHom u t n fun j => c j.succ • g j.succ)) =
      (∏ j, c j) • (t n).functor.map (V.box.pureHom (g 0) (colourHom u t n fun j => g j.succ))
    obtain ⟨e, he⟩ := (V.box.isDeligneProduct A (X n)).exists_homEquiv (x 0) (y 0)
      (colourObject u t n fun j => x j.succ) (colourObject u t n fun j => y j.succ)
    rw [colourHom_smul n (fun j => g j.succ) fun j => c j.succ, ← Functor.map_smul,
      Fin.prod_univ_succ]
    congr 1
    show (V.box.box A (X n)).map (_ ×ₘ _) = _ • (V.box.box A (X n)).map (_ ×ₘ _)
    rw [← he, ← he, ← map_smul, TensorProduct.smul_tmul_smul]

/-- For fully faithful functors the morphisms between two products are the tensor product of
the morphisms of the entries: the dimensions multiply. -/
theorem finrank_colourHom (hu : u.functor.Full ∧ u.functor.Faithful) (ht : ∀ n, (t n).functor.Full ∧ (t n).functor.Faithful) :
    ∀ n (x y : Fin n → A), Module.finrank k (colourObject u t n x ⟶ colourObject u t n y) =
      ∏ j, Module.finrank k (x j ⟶ y j)
  | 0, x, y => by
    have := hu.1
    have := hu.2
    rw [Fin.prod_univ_zero]
    show Module.finrank k (u.functor.obj V.unitObj ⟶ u.functor.obj V.unitObj) = 1
    let m : k →ₗ[k] (u.functor.obj V.unitObj ⟶ u.functor.obj V.unitObj) :=
      { toFun := fun a => u.functor.map (a • 𝟙 V.unitObj)
        map_add' := fun a b => by rw [add_smul, Functor.map_add]
        map_smul' := fun a b => by rw [← Functor.map_smul, smul_smul]; rfl }
    have hm : Function.Bijective m :=
      Function.Bijective.comp (g := fun f : V.unitObj ⟶ V.unitObj => u.functor.map f)
        ⟨u.functor.map_injective, u.functor.map_surjective⟩ V.unitObj_scalar
    rw [← (LinearEquiv.ofBijective m hm).finrank_eq, Module.finrank_self]
  | n + 1, x, y => by
    obtain ⟨e, he⟩ := (V.box.isDeligneProduct A (X n)).exists_homEquiv (x 0) (y 0)
      (colourObject u t n fun j => x j.succ) (colourObject u t n fun j => y j.succ)
    have := (ht n).1
    have := (ht n).2
    let m : (V.box.pure (x 0) (colourObject u t n fun j => x j.succ) ⟶
        V.box.pure (y 0) (colourObject u t n fun j => y j.succ)) →ₗ[k] _ :=
      (t n).functor.mapLinearMap k
    rw [Fin.prod_univ_succ, ← finrank_colourHom hu ht n]
    show Module.finrank k ((t n).functor.obj _ ⟶ (t n).functor.obj _) = _
    rw [← (e.trans (LinearEquiv.ofBijective m
      ⟨(t n).functor.map_injective, (t n).functor.map_surjective⟩)).finrank_eq,
      Module.finrank_tensorProduct]

/-- The iterated products `A ⊠ (⋯ ⊠ (A ⊠ 1))`, the colours of separate circles before any
comparison. -/
def power (A : FinSemisimpleLinCat.{w, v', u'} k) : ℕ → FinSemisimpleLinCat.{w, v', u'} k
  | 0 => V.monoidal.tensorUnit.unit
  | n + 1 => V.monoidal.tensorObj A (power A n)

/-- In the product of two copies of a category the first colour is in the first factor. -/
theorem colourObject_two_power (a b : A) :
    Nonempty (colourObject (X := power (V := V) A) (𝟙 V.monoidal.tensorUnit.unit)
        (fun m => 𝟙 (V.monoidal.tensorObj A (power (V := V) A m))) 2 ![a, b] ≅
      V.box.pure a (V.box.pure b V.unitObj)) :=
  ⟨Iso.refl _⟩

variable (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)

/-- The comparison of a disjoint union is an equivalence of categories. -/
theorem tensorMap_isEquivalence (a b : (BordismBicat 1).carrier) :
    (tensorMap Z a b).functor.IsEquivalence :=
  isEquivalence_functor (Z.χ.appEquivalence (a, b))

/-- The comparison of the empty manifold is an equivalence of categories. -/
theorem unitMap_isEquivalence : (unitMap Z).functor.IsEquivalence :=
  isEquivalence_functor Z.ι

/-- A morphism of colours of `n` circles acts by zero exactly when it is zero on one circle. -/
theorem circleProduct_map_eq_zero_iff {n : ℕ} {x y : Fin n → (V.imageObj Z circleObj).carrier}
    (g : x ⟶ y) : (circleProduct Z n).map g = 0 ↔ ∃ j, g j = 0 :=
  colourHom_eq_zero_iff (V := V) (A := V.imageObj Z circleObj) (X := fun m => V.imageObj Z (circles m))
    (unitMap Z) (fun m => tensorMap Z circleObj (circles m))
    (@Functor.IsEquivalence.faithful _ _ _ _ _ (unitMap_isEquivalence Z))
    (fun m => @Functor.IsEquivalence.faithful _ _ _ _ _ (tensorMap_isEquivalence Z circleObj (circles m))) n g

/-- The functor of a 1-cell of bordisms, between the categories of its ends. -/
abbrev cellMap {a b : (BordismBicat 1).carrier} (f : a ⟶ b) :
    V.imageObj Z a ⟶ V.imageObj Z b :=
  Z.map f

/-- Morphisms of colours act multilinearly: scalars on the circles act by their product. -/
theorem circleProduct_map_smul {n : ℕ} {x y : Fin n → (V.imageObj Z circleObj).carrier}
    (g : x ⟶ y) (c : Fin n → k) :
    (circleProduct Z n).map (X := x) (Y := y) (fun j => c j • g j) =
      (∏ j, c j) • (circleProduct Z n).map g :=
  colourHom_smul (V := V) (A := V.imageObj Z circleObj) (X := fun m => V.imageObj Z (circles m))
    (unitMap Z) (fun m => tensorMap Z circleObj (circles m)) n g c

/-- The morphisms between two products on `n` circles are the tensor product of the morphisms
on the circles: the category of the union is the Deligne power of `Z(S¹)`. -/
theorem finrank_circleProduct_hom {n : ℕ} (x y : Fin n → (V.imageObj Z circleObj).carrier) :
    Module.finrank k ((circleProduct Z n).obj x ⟶ (circleProduct Z n).obj y) =
      ∏ j, Module.finrank k (x j ⟶ y j) :=
  finrank_colourHom (V := V) (A := V.imageObj Z circleObj) (X := fun m => V.imageObj Z (circles m))
    (unitMap Z) (fun m => tensorMap Z circleObj (circles m))
    ⟨@Functor.IsEquivalence.full _ _ _ _ _ (unitMap_isEquivalence Z),
      @Functor.IsEquivalence.faithful _ _ _ _ _ (unitMap_isEquivalence Z)⟩
    (fun m => ⟨@Functor.IsEquivalence.full _ _ _ _ _ (tensorMap_isEquivalence Z circleObj (circles m)),
      @Functor.IsEquivalence.faithful _ _ _ _ _ (tensorMap_isEquivalence Z circleObj (circles m))⟩)
    n x y

/-- The colour of one circle, carried to the circle by the unit equivalence of the bordisms, is
the colour. -/
noncomputable def circleProductOne (x : Fin 1 → (V.imageObj Z circleObj).carrier) :
    (cellMap Z ((BordismBicat 1).monoidal.tensorUnit.rApp circleObj)).functor.obj
      ((circleProduct Z 1).obj x) ≅ x 0 :=
  (cellMap Z _).functor.mapIso ((tensorMap Z circleObj (circles 0)).functor.mapIso
      (V.box.mapPure (𝟙 _) (unitMap Z) (x 0) V.unitObj).symm) ≪≫
    FinSemisimpleLinCat.appIso (C := V.monoidal.tensorObj (V.imageObj Z circleObj) V.monoidal.tensorUnit.unit)
      (D := V.imageObj Z circleObj) (Z.δ circleObj) (V.box.pure (x 0) V.unitObj) ≪≫ V.rightPure (x 0)

/-- The identification of the colour of one circle is natural. -/
theorem circleProductOne_natural {x y : Fin 1 → (V.imageObj Z circleObj).carrier} (g : x ⟶ y) :
    (cellMap Z ((BordismBicat 1).monoidal.tensorUnit.rApp circleObj)).functor.map
        ((circleProduct Z 1).map g) ≫ (circleProductOne Z y).hom =
      (circleProductOne Z x).hom ≫ g 0 := by
  let F : V.imageObj Z ((BordismBicat 1).monoidal.tensorObj circleObj (circles 0)) ⟶
      V.imageObj Z circleObj :=
    cellMap Z ((BordismBicat 1).monoidal.tensorUnit.rApp circleObj)
  let δ : V.monoidal.tensorHom (𝟙 (V.imageObj Z circleObj)) (unitMap Z) ≫
      tensorMap Z circleObj (circles 0) ≫ F ≅
        V.monoidal.tensorUnit.rApp (V.imageObj Z circleObj) := Z.δ circleObj
  let M := V.box.boxMap (𝟙 (V.imageObj Z circleObj)) (unitMap Z)
  let T := (tensorMap Z circleObj (circles 0)).functor
  show F.functor.map (T.map (V.box.pureHom (g 0) (𝟙 ((unitMap Z).functor.obj V.unitObj)))) ≫
      F.functor.map (T.map (M.inv.app (y 0, V.unitObj))) ≫
        NatTrans.app δ.hom (V.box.pure (y 0) V.unitObj) ≫ (V.rightPure (y 0)).hom =
    (F.functor.map (T.map (M.inv.app (x 0, V.unitObj))) ≫
        NatTrans.app δ.hom (V.box.pure (x 0) V.unitObj) ≫ (V.rightPure (x 0)).hom) ≫ g 0
  have h1 := M.inv.naturality (X := (x 0, V.unitObj)) (Y := (y 0, V.unitObj))
    (g 0 ×ₘ 𝟙 V.unitObj)
  have h1' : V.box.pureHom (g 0) (𝟙 ((unitMap Z).functor.obj V.unitObj)) ≫
      M.inv.app (y 0, V.unitObj) = M.inv.app (x 0, V.unitObj) ≫
        (V.monoidal.tensorHom (𝟙 (V.imageObj Z circleObj)) (unitMap Z)).functor.map
          (V.box.pureHom (g 0) (𝟙 V.unitObj)) := by
    refine Eq.trans ?_ h1
    exact congrArg (fun z => (V.box.box _ _).map ((g 0 ×ₘ z)) ≫ M.inv.app (y 0, V.unitObj))
      ((unitMap Z).functor.map_id V.unitObj).symm
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (((F.functor.map_comp _ _).symm.trans
    (congrArg F.functor.map (((T.map_comp _ _).symm.trans (congrArg T.map h1')).trans
      (T.map_comp _ _)))).trans (F.functor.map_comp _ _))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (F.functor.map (T.map (M.inv.app (x 0, V.unitObj))) ≫ ·) ?_
  have h2 := NatTrans.naturality δ.hom (V.box.pureHom (g 0) (𝟙 V.unitObj))
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _).symm
  refine (congrArg (· ≫ (V.rightPure (y 0)).hom) h2).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (NatTrans.app δ.hom (V.box.pure (x 0) V.unitObj) ≫ ·) (V.rightPure_natural (g 0))

/-- The exchange of the first circle with the others carries their colours along: the first colour
becomes the last one. -/
noncomputable def circleProductSwap {n : ℕ} (a : (V.imageObj Z circleObj).carrier) (x : Fin n → (V.imageObj Z circleObj).carrier) :
    (cellMap Z ((BordismBicat 1).sylleptic.braiding.bApp circleObj (circles n))).functor.obj
        ((circleProduct Z (n + 1)).obj (Fin.cons a x)) ≅
      (tensorMap Z (circles n) circleObj).functor.obj (V.box.pure ((circleProduct Z n).obj x) a) :=
  (FinSemisimpleLinCat.appIso (C := V.monoidal.tensorObj (V.imageObj Z circleObj) (V.imageObj Z (circles n)))
      (D := V.imageObj Z ((BordismBicat 1).monoidal.tensorObj (circles n) circleObj))
      (Z.u circleObj (circles n)) (V.box.pure a ((circleProduct Z n).obj x))).symm ≪≫
    (tensorMap Z (circles n) circleObj).functor.mapIso (V.braidPure a ((circleProduct Z n).obj x))

/-- Isomorphic colours give isomorphic objects. -/
theorem circleProduct_iso {n : ℕ} {x y : Fin n → (V.imageObj Z circleObj).carrier}
    (g : ∀ j, x j ≅ y j) : Nonempty ((circleProduct Z n).obj x ≅ (circleProduct Z n).obj y) :=
  ⟨(circleProduct Z n).mapIso (CategoryTheory.Pi.isoMk g)⟩

/-- The union of two circles has the circles as its first and second part, with different
marked points. -/
theorem markedPoint_injective_two : Function.Injective (markedPoint 2) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h Sum.inl_ne_inr
    | exact absurd h Sum.inr_ne_inl

/-- The marked point of a single circle is its point `1`. -/
theorem markedPoint_one : markedPoint 1 0 = Sum.inl (1 : Circle) :=
  rfl

/-- The value of the identity cobordism is the identity. -/
theorem cobordismValue_id {n : ℕ}
    (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n) :
    cobordismValue Z (𝟙 f) = 𝟙 (surfaceObject Z f) := by
  exact congrArg (fun t : (surfaceMap Z f).functor ⟶ (surfaceMap Z f).functor =>
    t.app ((unitMap Z).functor.obj V.unitObj)) (Z.map₂_id f)

/-- The value of a composite cobordism is the composite of the values. -/
theorem cobordismValue_comp {n : ℕ}
    {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n} (η : f ⟶ f')
    (η' : f' ⟶ f'') :
    cobordismValue Z (η ≫ η') = cobordismValue Z η ≫ cobordismValue Z η' := by
  exact congrArg (fun t : (surfaceMap Z f).functor ⟶ (surfaceMap Z f'').functor =>
    t.app ((unitMap Z).functor.obj V.unitObj)) (Z.map₂_comp η η')

/-- The square roots of the dimensions of the simple objects that a theory uses. -/
abbrev Roots (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] :=
  {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}

/-- A triangulated surface from the empty manifold to `n` circles. -/
structure Surface (n : ℕ) where
  surface : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n
  triangulation : SurfaceTriangulation false surface (markedPoint n)

/-- A triangulated cobordism with corners between triangulated surfaces. -/
structure Cobordism {n : ℕ} (S S' : Surface n) where
  cobordism : TwoBordism S.surface S'.surface
  vertices : ℕ
  complex : AbstractSimplicialComplex (Fin vertices)
  tetrahedra : Set (Fin 4 → Fin vertices)
  triangulation :
    RelativeTriangulation cobordism S.triangulation S'.triangulation complex tetrahedra

/-- The 2-morphism of a triangulated cobordism. -/
noncomputable abbrev Cobordism.morphism {n : ℕ} {S S' : Surface n}
    (K : Cobordism S S') : S.surface ⟶ S'.surface :=
  TwoBordism.Class.mk K.cobordism

variable [IsAlgClosed k] {V V' : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {Z' : SymmetricMonoidalHomomorphism (BordismBicat 1) V'.toSymMonBicat}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : Roots k C} {D : {D : k // TensorCat.IsGlobalDimension k C D}}

/-- Every balanced category that the homomorphism of the theory gives the circle receives a braided
linear functor from the centre that respects the twists. -/
theorem exists_functor_center {A : Type (max u v)} [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] {θ : 𝟭 A ≅ 𝟭 A}
    {P : BalancedPseudomonoid (BordismBicat 1)} (hP : FurtherNotions.IsCirclePseudomonoid P)
    (hA : V.IsBalancedCategoryOfImage Z P A θ) (h : IsExtendedTheory Z C r D) :
    ∃ (G : DrinfeldCenter C ⥤ A) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k),
      PreservesTwist G (centreTwist C) θ := by
  obtain ⟨B, _, _, _, _, _, θ', G, _, _, _, hB, hG⟩ := h.1.2 P hP
  obtain ⟨E, _, _, ⟨_⟩, hE⟩ := FinSemisimpleLinCat.PseudomonoidCategorySanity.exists_braided_equivalence_of_isBalancedCategoryOfImage
    V hA hB
  exact ⟨G ⋙ E.functor, inferInstance, inferInstance, inferInstance, fun X =>
    (congrArg E.functor.map (hG X)).trans (hE (G.obj X))⟩

/-- A homomorphism that gives the circle a balanced category without such a functor from the
centre is not the theory. -/
theorem not_isExtendedTheory_of_not_exists_functor {A : Type (max u v)} [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A] {θ : 𝟭 A ≅ 𝟭 A}
    {P : BalancedPseudomonoid (BordismBicat 1)} (hP : FurtherNotions.IsCirclePseudomonoid P)
    (hA : V.IsBalancedCategoryOfImage Z P A θ)
    (hne : ¬ ∃ (G : DrinfeldCenter C ⥤ A) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k),
      PreservesTwist G (centreTwist C) θ) :
    ¬ IsExtendedTheory Z C r D :=
  fun h => hne (exists_functor_center hP hA h)

/-- The space of the theory on a triangulated surface. -/
noncomputable abbrev Surface.space {n : ℕ} (S : Surface n) (r : Roots k C)
    (Y : Fin n → DrinfeldCenter C) :=
  theorySpace k S.triangulation.closure.toMap S.triangulation.closure.orientation
    S.triangulation.closure.base (S.triangulation.closure.colours fun j => (Y j : Center C))
    ⟨r.1, r.2.1⟩

/-- The map of the theory of a triangulated cobordism. -/
noncomputable abbrev Cobordism.map {n : ℕ} {S S' : Surface n}
    (K : Cobordism S S') (r : Roots k C)
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (Y : Fin n → DrinfeldCenter C) :=
  K.triangulation.value k (fun j => (Y j : Center C)) r D

variable (Z) in
/-- The vectors of a surface with coloured circles. -/
noncomputable abbrev vectors (e : DrinfeldCenter C ⥤ (V.imageObj Z circleObj).carrier) {n : ℕ}
    (S : Surface n) (Y : Fin n → DrinfeldCenter C) :=
  (circleProduct Z n).obj (fun j => e.obj ((Y j)ᘁ)) ⟶ surfaceObject Z S.surface

/-- One identification of the circle with the centre matches all colours with the state spaces. -/
theorem exists_colour_identification (h : IsExtendedTheory Z C r D) :
    ∃ e : DrinfeldCenter C ⥤ (V.imageObj Z circleObj).carrier,
      ∀ (n : ℕ) (S : Surface n) (Y : Fin n → DrinfeldCenter C),
        Nonempty (vectors Z e S Y ≃ₗ[k] S.space r Y) := by
  obtain ⟨-, e, _, _, Φ, -⟩ := h
  exact ⟨e, fun n S Y => ⟨Φ n S.surface S.triangulation Y⟩⟩

/-- One linear functor from the centre to the category of the circle matches all colours with the
state spaces.  On a sphere with discs the vectors are the morphisms of the centre from the unit to
the product of the colours. -/
theorem exists_colour_functor (h : IsExtendedTheory Z C r D) (hD : D.1 ≠ 0) :
    ∃ (e : DrinfeldCenter C ⥤ (V.imageObj Z circleObj).carrier) (_ : e.Additive) (_ : e.Linear k),
      ∀ (n : ℕ) (S : Surface n) (Y : Fin n → DrinfeldCenter C),
        Nonempty (vectors Z e S Y ≃ₗ[k] S.space r Y) ∧
        (S.triangulation.closure.toMap.HasGenus 0 →
          Nonempty (vectors Z e S Y ≃ₗ[k]
            (𝟙_ (DrinfeldCenter C) ⟶ Autonomous.listObj Y (List.finRange n)))) := by
  obtain ⟨-, e, ha, hl, Φ, -⟩ := h
  refine ⟨e, ha, hl, fun n S Y => ⟨⟨Φ n S.surface S.triangulation Y⟩, fun hS => ?_⟩⟩
  obtain ⟨f⟩ := TriangulatedBordismSanity.nonempty_space_sphere
    (fun h => hD ((pow_eq_zero_iff two_ne_zero).1 (D.2.trans h))) ⟨r.1, r.2.1⟩ S.triangulation hS Y
    (List.nodup_finRange n) List.mem_finRange
  exact ⟨Φ n S.surface S.triangulation Y ≪≫ₗ f⟩

/-- The disc in the plane, triangulated by one triangle, as a surface with one circle. -/
noncomputable def disc : Surface 1 :=
  let T := TriangulatedBordismSanity.discSurface
    (Classical.choose_spec (Classical.choose_spec exists_isStandardDisc))
  { surface := BordismB.disc.relabelOut (ClosedOrientedManifold.sumEmpty BordismB.circle).symm
      (preserves_symm _ (ClosedOrientedManifold.preserves_sumEmpty BordismB.circle))
    triangulation :=
      { triangulation := T.triangulation
        smooth := T.smooth
        marked := T.marked
        simplex_marked := fun j => by
          obtain rfl : j = 0 := Subsingleton.elim _ _
          exact T.simplex_marked 0
        closure := T.closure } }

/-- The disc is closed to a sphere. -/
theorem hasGenus_disc : disc.triangulation.closure.toMap.HasGenus 0 :=
  TriangulatedBordismSanity.hasGenus_closure_disc (TriangulatedBordismSanity.discSurface
    (Classical.choose_spec (Classical.choose_spec exists_isStandardDisc)))

/-- A homomorphism that sends the circle to the zero category is not the theory: the disc has a
vector for the unit object. -/
theorem not_isExtendedTheory_of_isZero (hD : D.1 ≠ 0)
    (h0 : ∀ x : (V.imageObj Z circleObj).carrier, Limits.IsZero x) :
    ¬ IsExtendedTheory Z C r D := by
  intro h
  obtain ⟨e, _, _, he⟩ := exists_colour_functor h hD
  let Y : Fin 1 → DrinfeldCenter C := fun _ => 𝟙_ _
  obtain ⟨f⟩ := (he 1 disc Y).2 hasGenus_disc
  have hx (x : Fin 1 → (V.imageObj Z circleObj).carrier) : 𝟙 ((circleProduct Z 1).obj x) = 0 :=
    ((circleProduct Z 1).map_id x).symm.trans
      ((circleProduct_map_eq_zero_iff Z (𝟙 x)).2 ⟨0, (h0 _).eq_of_src _ _⟩)
  have hf (y : vectors Z e disc Y) : y = 0 :=
    (Category.id_comp y).symm.trans ((congrArg (· ≫ y) (hx _)).trans Limits.zero_comp)
  have h1 : (λ_ (𝟙_ (DrinfeldCenter C))).inv = 0 := by
    obtain ⟨y, hy⟩ := f.surjective (λ_ (𝟙_ (DrinfeldCenter C))).inv
    exact hy.symm.trans ((congrArg f (hf y)).trans (map_zero f))
  have h2 : 𝟙 (𝟙_ (DrinfeldCenter C)) = 0 := by
    rw [← (λ_ (𝟙_ (DrinfeldCenter C))).inv_hom_id, h1, Limits.zero_comp]
  have h3 : 𝟙 (𝟙_ C) = 0 := congrArg (fun f => f.f) h2
  refine one_ne_zero (α := k) ((IsFusion.unit_end (k := k) (C := C)).1 ?_)
  rw [map_one, map_zero]
  exact h3

/-- The spaces of two triangulations of one surface are isomorphic. -/
theorem nonempty_space_equiv (h : IsExtendedTheory Z C r D) {n : ℕ} {S S' : Surface n}
    (hS : S.surface = S'.surface) (Y : Fin n → DrinfeldCenter C) :
    Nonempty (S.space r Y ≃ₗ[k] S'.space r Y) := by
  obtain ⟨-, e, ha, hl, Φ, -, -⟩ := h
  obtain ⟨f, T⟩ := S
  obtain ⟨f', T'⟩ := S'
  obtain rfl : f = f' := hS
  exact ⟨(Φ n f T Y).symm ≪≫ₗ Φ n f T' Y⟩

/-- Two triangulated cobordisms of one class have the same map on the space of the source. -/
theorem map_eq_of_class_eq (h : IsExtendedTheory Z C r D) {n : ℕ} {S S' : Surface n}
    (K K' : Cobordism S S') (hK : K.morphism = K'.morphism) (Y : Fin n → DrinfeldCenter C)
    (x : S.space r Y) : K.map r D Y x = K'.map r D Y x := by
  obtain ⟨-, e, _, _, Φ, -, hΦ⟩ := h
  obtain ⟨y, rfl⟩ := (Φ n S.surface S.triangulation Y).surjective x
  exact (hΦ n _ _ K'.morphism _ hK _ _ _ _ _ K.triangulation Y y).trans
    (hΦ n _ _ K'.morphism _ rfl _ _ _ _ _ K'.triangulation Y y).symm

/-- A cobordism of the class of the cylinder acts as the identity on the space of the surface. -/
theorem map_id (h : IsExtendedTheory Z C r D) {n : ℕ} {S : Surface n}
    (K : Cobordism S S) (hK : K.morphism = 𝟙 S.surface) (Y : Fin n → DrinfeldCenter C)
    (x : S.space r Y) : K.map r D Y x = x := by
  obtain ⟨-, e, _, _, Φ, -, hΦ⟩ := h
  obtain ⟨y, rfl⟩ := (Φ n S.surface S.triangulation Y).surjective x
  refine (hΦ n _ _ _ _ hK _ _ _ _ _ K.triangulation Y y).trans
    (congrArg (fun z => (Φ n _ S.triangulation Y z).1) ?_)
  exact (congrArg (y ≫ ·) (cobordismValue_id Z S.surface)).trans (Category.comp_id y)

/-- The map of a vertical composite is the composite of the maps. -/
theorem map_comp (h : IsExtendedTheory Z C r D) {n : ℕ} {S S' S'' : Surface n}
    (K : Cobordism S S') (K' : Cobordism S' S'')
    (K'' : Cobordism S S'') (hK : K''.morphism = K.morphism ≫ K'.morphism)
    (Y : Fin n → DrinfeldCenter C) (x : S.space r Y) :
    K''.map r D Y x = K'.map r D Y (K.map r D Y x) := by
  obtain ⟨-, e, _, _, Φ, -, hΦ⟩ := h
  obtain ⟨y, rfl⟩ := (Φ n S.surface S.triangulation Y).surjective x
  refine (hΦ n _ _ _ _ hK _ _ _ _ _ K''.triangulation Y y).trans (Eq.trans ?_ (Eq.symm
    ((congrArg (K'.map r D Y) (hΦ n _ _ _ _ rfl _ _ _ _ _ K.triangulation Y y)).trans
      (hΦ n _ _ _ _ rfl _ _ _ _ _ K'.triangulation Y (y ≫ cobordismValue Z K.morphism)))))
  refine congrArg (fun z => (Φ n _ S''.triangulation Y z).1) ?_
  exact (congrArg (y ≫ ·) (cobordismValue_comp Z K.morphism K'.morphism)).trans
    (Category.assoc _ _ _).symm

/-- The maps of the theory commute with morphisms of the colours. -/
theorem map_colourMap (h : IsExtendedTheory Z C r D) {n : ℕ} {S S' : Surface n}
    (K : Cobordism S S') {Y Y' : Fin n → DrinfeldCenter C} (g : ∀ j, Y j ⟶ Y' j)
    (x : S.space r Y) :
    K.map r D Y' (S.triangulation.closure.colourMap k (fun j => g j) x) =
      S'.triangulation.closure.colourMap k (fun j => g j) (K.map r D Y x) :=
  ShortProofs.TuraevViroRoots.value_colourMap h _ rfl K.triangulation g x.2

variable (Z Z') in
/-- The vectors of all triangulated surfaces, with colours of their circles, can be identified so
that the values of all triangulated cobordisms agree. -/
def HaveSameValues (e : DrinfeldCenter C ⥤ (V.imageObj Z circleObj).carrier)
    (e' : DrinfeldCenter C ⥤ (V'.imageObj Z' circleObj).carrier) : Prop :=
  ∃ Ψ : ∀ {n : ℕ} (S : Surface n) (Y : Fin n → DrinfeldCenter C),
      vectors Z e S Y ≃ₗ[k] vectors Z' e' S Y,
    ∀ {n : ℕ} {S S' : Surface n} (K : Cobordism S S') (Y : Fin n → DrinfeldCenter C)
      (x : vectors Z e S Y),
      Ψ S' Y (x ≫ cobordismValue Z K.morphism) = Ψ S Y x ≫ cobordismValue Z' K.morphism

/-- Two theories of one category have the same values, those of closed manifolds among them. -/
theorem exists_haveSameValues (h : IsExtendedTheory Z C r D) (h' : IsExtendedTheory Z' C r D) :
    ∃ (e : DrinfeldCenter C ⥤ (V.imageObj Z circleObj).carrier)
      (e' : DrinfeldCenter C ⥤ (V'.imageObj Z' circleObj).carrier), HaveSameValues Z Z' e e' := by
  obtain ⟨-, e, _, _, Φ, -, hΦ⟩ := h
  obtain ⟨-, e', _, _, Φ', -, hΦ'⟩ := h'
  refine ⟨e, e', fun S Y => Φ _ _ S.triangulation Y ≪≫ₗ (Φ' _ _ S.triangulation Y).symm,
    fun {n} {S S'} K Y x => (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)⟩
  refine (hΦ n _ _ _ _ rfl _ _ _ _ _ K.triangulation Y x).symm.trans (Eq.trans ?_
    (hΦ' n _ _ _ _ rfl _ _ _ _ _ K.triangulation Y
      ((Φ' _ _ S.triangulation Y).symm (Φ _ _ S.triangulation Y x))))
  exact congrArg (fun z => K.map r D Y z.1)
    ((Φ' _ _ S.triangulation Y).apply_symm_apply _).symm

/-- The empty surface, triangulated. -/
noncomputable def emptySurface : Surface 0 :=
  ⟨_, ShortProofs.TuraevViroSphere.emptySurface⟩

/-- The 3-sphere, triangulated by the boundary of a 4-simplex. -/
noncomputable def threeSphere : Cobordism emptySurface emptySurface where
  cobordism := SphereTriangulation.threeSphere
  vertices := _
  complex := _
  tetrahedra := _
  triangulation := ShortProofs.TuraevViroSphere.threeSphereCobordism.toRelativeTriangulation

/-- The empty surface has a line of vectors, on which the 3-sphere is `(dim C)⁻¹`. -/
theorem value_threeSphere (h : IsExtendedTheory Z C r D) (hD : D.1 ≠ 0) :
    Module.finrank k
      ((circleProduct Z 0).obj Fin.elim0 ⟶ surfaceObject Z emptySurface.surface) = 1 ∧
    ∀ x : (circleProduct Z 0).obj Fin.elim0 ⟶ surfaceObject Z emptySurface.surface,
      x ≫ cobordismValue Z threeSphere.morphism =
        (PivotalCategoryB.categoryDim k fun i : TensorCat.SimpleClass C => i.out)⁻¹ • x := by
  obtain ⟨-, e, _, _, Φ, -, hΦ⟩ := h
  have hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0 :=
    fun h => hD ((pow_eq_zero_iff two_ne_zero).1 (D.2.trans h))
  let Y : Fin 0 → DrinfeldCenter C := Fin.elim0
  have hK := ShortProofs.TuraevViroSphere.threeSphereCobordism.value_toRelativeTriangulation k
    (fun j => (Y j : Center C)) r D
  have hv : ∀ x, threeSphere.map r D Y x =
      (PivotalCategoryB.categoryDim k fun i : TensorCat.SimpleClass C => i.out)⁻¹ • x := fun x =>
    LinearMap.congr_fun (hK.trans (TriangulatedBordismSanity.value_threeSphere k _ r D hdim)) x
  refine ⟨?_, fun x => (Φ 0 _ emptySurface.triangulation Y).injective (Subtype.ext ?_)⟩
  · have key : ∀ {n : ℕ} (_ : n = 0) {K : PreAbstractSimplicialComplex (Fin n)}
        {P : Set (Fin 3 → Fin n)} {v : Fin 0 → Fin n} (S : DiscClosure K P v)
        (Y : Fin 0 → Center C),
        Module.finrank k (LinearMap.range (S.projector k Y ⟨r.1, r.2.1⟩)) = 1 := by
      rintro n rfl K P v S Y
      obtain ⟨rfl, rfl, rfl, hS⟩ := TriangulatedBordismSanity.eq_emptySurface S
      obtain rfl := eq_of_heq hS
      rw [TriangulatedBordismSanity.projector_empty, LinearMap.range_id, finrank_top,
        RelativeComplexSanity.finrank_space_empty]
    exact (Φ 0 _ emptySurface.triangulation Y).finrank_eq.trans (key rfl _ _)
  · refine (hΦ 0 _ _ _ _ rfl _ _ _ _ _ threeSphere.triangulation Y x).symm.trans ((hv _).trans ?_)
    exact congrArg Subtype.val ((Φ 0 _ emptySurface.triangulation Y).map_smul _ x).symm

/-- Square roots with the laws of the theory exist. -/
theorem exists_roots : Nonempty (Roots k C) :=
  RelativeComplexSanity.exists_roots k

/-- The choice of the square roots of the dimensions and of the dimension of `C` does not
matter. -/
theorem isExtendedTheory_iff_roots (r' : Roots k C)
    (D' : {D : k // TensorCat.IsGlobalDimension k C D}) :
    IsExtendedTheory Z C r D ↔ IsExtendedTheory Z C r' D' :=
  ShortProofs.TuraevViroRoots.isExtendedTheory_iff_roots r r' D D'



/-- A homomorphism that fails: the constant one at the unit category, against the vector spaces
graded by the group with two elements, whose centre has four simple objects. -/
theorem not_isExtendedTheory_constant :
    ∀ (r : {r : TensorCat.SimpleClass (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) → ℂ //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) =
          PivotalCategoryB.dim i.out) ∧
        (∀ i, r (TensorCat.SimpleClass.dual ℂ i) = r i) ∧
          r (TensorCat.SimpleClass.unit ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) = 1})
      (D : {D : ℂ // TensorCat.IsGlobalDimension ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) D}),
      ¬ IsExtendedTheory (ShortProofs.TuraevViroConstant.constHom ℂ (BordismBicat 1))
        (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) r D :=
  ShortProofs.TuraevViroConstant.not_isExtendedTheory_constHom_toric

/-- The twist of the circle is not trivial: for the vector spaces graded by the group with two
elements it is `-1` on a simple object of the centre, the fermion of the toric code. -/
theorem exists_centreTwist_eq_neg :
    ∃ (X : DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) (_ : Simple X),
      (centreTwist (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))).hom.app X = (-1 : ℂ) • 𝟙 X := by
  refine (VecG.exists_toric_modular_data ℂ two_ne_zero).elim fun X hX => ?_
  refine ⟨X (1, 1), hX.1 _, (hX.2.2.2.2.1 (1, 1)).trans ?_⟩
  rw [show ((1 : ZMod 2).val * (1 : ZMod 2).val) = 1 from rfl, pow_one]

/-- An invertible object of the centre with a scalar as its twist gives such an object of every
balanced category that the homomorphism of the theory gives the circle. -/
theorem exists_invertible_twist {A : Type (max u v)} [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] {θ : 𝟭 A ≅ 𝟭 A}
    {P : BalancedPseudomonoid (BordismBicat 1)} (hP : FurtherNotions.IsCirclePseudomonoid P)
    (hA : V.IsBalancedCategoryOfImage Z P A θ) (h : IsExtendedTheory Z C r D)
    {X Y : DrinfeldCenter C} (i : X ⊗ Y ≅ 𝟙_ (DrinfeldCenter C)) {c : k}
    (hX : (centreTwist C).hom.app X = c • 𝟙 X) :
    ∃ X Y : A, Nonempty (X ⊗ Y ≅ 𝟙_ A) ∧ θ.hom.app X = c • 𝟙 X := by
  obtain ⟨G, _, _, _, hG⟩ := exists_functor_center hP hA h
  refine ⟨G.obj X, G.obj Y, ⟨Functor.Monoidal.μIso G X Y ≪≫ G.mapIso i ≪≫
    (Functor.Monoidal.εIso G).symm⟩, (hG X).symm.trans ?_⟩
  exact (congrArg G.map hX).trans ((G.map_smul _ _).trans (congrArg _ (G.map_id X)))



/-- On the boundary of the tetrahedron in its own orientation the ordering `1, 2, 3`, of positive
determinant, is a positive one. -/
theorem isPositiveOrdering_sphere :
    (BordismB.sphere.triangulation 1).IsPositiveOrdering
      (orientBy ownOrientation (BordismB.sphere 1).orientation) (![1, 2, 3] : Fin 3 → Fin 4) :=
  (Set.ext_iff.1 TuraevViro.TriangulatedBordismSanity.positive_orientBy_false _).2
    ⟨by decide, by decide +kernel⟩

/-- The space of the theory on the sphere with one disc coloured over two unit objects by the
trivial and another character is a line, smaller than the state space. -/
theorem exists_theorySpace_line :
    ∀ (χ : Multiplicative (ZMod 2) →* ℂˣ), χ ≠ 1 →
      ∀ r : {r : TensorCat.SimpleClass (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) → ℂ //
        ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) = PivotalCategoryB.dim i.out},
      ∃ y : Center (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)),
        theorySpace ℂ CombinatorialMapB.loopSphere StringNet.loopSphereOrientation
            StringNet.loopSphereBase ![some y, none] r ≠ ⊤ ∧
          Module.finrank ℂ (theorySpace ℂ CombinatorialMapB.loopSphere
            StringNet.loopSphereOrientation StringNet.loopSphereBase ![some y, none] r) = 1 := by
  intro χ hχ r
  refine (StringNet.exists_cylinderOperator_loopSphere_vecG_disc_comp_self 1 χ hχ r).elim
    fun _ h => h.elim fun y h => ⟨y, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The twist of the circle is balanced for the braiding of the centre, not for the reversed one:
the twist of a product is the double braiding followed by the twists of the factors. -/
theorem isTwist_centreTwist :
    ∀ {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C],
      TensorCat.IsTwist (centreTwist C) :=
  fun {C} _ _ _ _ => TensorCat.isTwist_pivotalTwist (DrinfeldCenter C)

end TuraevViro.ExtendedTheorySanity
