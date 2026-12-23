import Canon.CategoryTheory.Monoidal.Cogrp
import Canon.RingTheory.Coalgebra.CartierDuality
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.CommGrp_
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.LocallyConstant.Algebra

noncomputable section

open CategoryTheory Limits Opposite TensorProduct

universe w u v

variable (A : Type u) [CommRing A]

/-- The category `GClg_A` of group objects in `Clg_A`: Hopf algebras over `A` whose underlying
coalgebra lies in `Clg_A` (cocommutative, free with a directed covering family of finite
subcoalgebra bases), with bialgebra maps.
See more: Hazewinkel, *Formal groups and applications*, (37.2.8), Definitions and notations, p. 491.
Catalogue: ht-def-categories-of-co-group-objects-in-clg-a-and-ait-a. -/
abbrev FiniteSubcoalgebraHopfAlgCat : Type _ :=
  ObjectProperty.FullSubcategory fun U : HopfAlgCat.{v} A ↦ Coalgebra.HasFiniteSubcoalgebraBasis A U

/-- The category `GcClg_A` of commutative group objects in `Clg_A`: the objects of `GClg_A` whose
multiplication is commutative.
See more: Hazewinkel, *Formal groups and applications*, (37.2.8), Definitions and notations, p. 491.
Catalogue: ht-def-categories-of-co-group-objects-in-clg-a-and-ait-a. -/
abbrev FiniteSubcoalgebraCommHopfAlgCat : Type _ :=
  ObjectProperty.FullSubcategory fun U : FiniteSubcoalgebraHopfAlgCat.{u, v} A ↦
    ∀ x y : U.obj, x * y = y * x

/-- The category `CAIT_A` of cogroup objects in `AIT_A`, for a chosen finite-coproduct structure
on `AIT_A` (a Cartesian monoidal structure on `AIT_Aᵒᵖ`).
See more: Hazewinkel, *Formal groups and applications*, (37.2.8), Definitions and notations, p. 491.
Catalogue: ht-def-categories-of-co-group-objects-in-clg-a-and-ait-a. -/
abbrev CogrpPseudobasisAlgCat [CartesianMonoidalCategory (PseudobasisAlgCat.{u, v} A)ᵒᵖ] :
    Type _ :=
  Cogrp (PseudobasisAlgCat.{u, v} A)

/-- The category `CcAIT_A` of cocommutative cogroup objects in `AIT_A`: the full subcategory of
`CAIT_A` whose comultiplication is invariant under the switch of the two summands. As for
`IsCocommCogrpObj` the braiding is an instance argument (necessarily the switch).
See more: Hazewinkel, *Formal groups and applications*, (37.2.8), Definitions and notations, p. 491.
Catalogue: ht-def-categories-of-co-group-objects-in-clg-a-and-ait-a. -/
abbrev CocommCogrpPseudobasisAlgCat [CartesianMonoidalCategory (PseudobasisAlgCat.{u, v} A)ᵒᵖ]
    [BraidedCategory (PseudobasisAlgCat.{u, v} A)ᵒᵖ] : Type _ :=
  ObjectProperty.FullSubcategory fun X : CogrpPseudobasisAlgCat.{u, v} A ↦ IsCommMonObj X.unop.X

namespace FiniteSubcoalgebraHopfAlgCat

variable {A}

/-- The base change `U_B = B ⊗_A U` of `U ∈ GClg_A` along an `A`-algebra `B`, a Hopf algebra over
`B` with `μ_B(b ⊗ u) = Σ (b ⊗ u₁) ⊗ (1 ⊗ u₂)`, `ε_B(b ⊗ u) = b ε(u)`, `m_B = 1 ⊗ m`,
`e_B = 1 ⊗ e` and `ι_B = 1 ⊗ ι`.
See more: Hazewinkel, *Formal groups and applications*, (37.3.5), Base change, p. 494.
Catalogue: ht-con-base-change-of-a-group-object-in-clg-a-along-an-algebra-b. -/
def baseChange (B : Type v) [CommRing B] [Algebra A B] (U : FiniteSubcoalgebraHopfAlgCat.{u, v} A) :
    HopfAlgCat.{v} B :=
  HopfAlgCat.of B (B ⊗[A] U.obj)

end FiniteSubcoalgebraHopfAlgCat

section FormalGroupScheme

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

/-- A formal group scheme over `S : CommRing ⥤ Type`: a commutative group object of the category of
functors over `S` (products are fibre products over `S`) whose underlying functor is a formal
scheme, i.e. the valuewise colimit of a filtered diagram `j ↦ Hom(R_j, -)` of affine schemes.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.2, prose, p. 5.
Catalogue: ht-def-formal-group-scheme. -/
abbrev FormalGroupScheme (S : CommRingCat.{u} ⥤ Type u) : Type _ :=
  ObjectProperty.FullSubcategory fun G : CommGrp (Over S) ↦
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ CommRingCat.{u}ᵒᵖ)
      (c : Cocone (D ⋙ coyoneda)), Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ G.X.left)

/-- For `F : C ⥤ CommGrp`, the natural transformations `T ⟶ F ⋙ forget` form a commutative
group under pointwise multiplication (the subgroup of natural families in `∏ X, T(X) → F(X)`).
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.2, prose, p. 5.
Catalogue: ht-def-formal-group-scheme. -/
@[instance_reducible]
def natTransCommGroup {C : Type*} [Category C] (T : C ⥤ Type w) (F : C ⥤ CommGrpCat.{w}) :
    CommGroup (T ⟶ F ⋙ forget CommGrpCat) :=
  let N : Subgroup (∀ X, T.obj X → F.obj X) :=
    { carrier := {a | ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : T.obj X), a Y (T.map f x) = F.map f (a X x)}
      mul_mem' := fun ha hb X Y f x ↦ by simp only [Pi.mul_apply, ha f x, hb f x, map_mul]
      one_mem' := fun X Y f x ↦ by simp only [Pi.one_apply, map_one]
      inv_mem' := fun ha X Y f x ↦ by simp only [Pi.inv_apply, ha f x, map_inv] }
  Equiv.commGroup (β := N)
    { toFun α := ⟨fun X x ↦ α.app X x, fun _ _ f x ↦ by
        simp only [Functor.comp_obj, NatTrans.naturality_apply, Functor.comp_map,
          TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]⟩
      invFun a := { app X := TypeCat.ofHom (a.1 X), naturality X Y f := by ext x; exact a.2 f x }
      left_inv _ := rfl
      right_inv _ := rfl }

attribute [local instance] natTransCommGroup

/-- The constant group functor `R ↦ G(Spec R)` of a commutative group `G`: the locally constant
maps `Spec R → G` with pointwise multiplication, functorial by precomposition with
`Spec R' → Spec R`. For finite `G` it is the functor of points of `Spec(ℤ^G)`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.2, prose, p. 5.
Catalogue: ht-def-formal-group-scheme. -/
def constantGroupFunctor (G : Type u) [CommGroup G] : CommRingCat.{u} ⥤ CommGrpCat.{u} where
  obj R := CommGrpCat.of (LocallyConstant (PrimeSpectrum R) G)
  map f := CommGrpCat.ofHom (LocallyConstant.comapMonoidHom
    ⟨PrimeSpectrum.comap f.hom, PrimeSpectrum.continuous_comap _⟩)
  map_id R := by
    ext g p
    simp only [CommRingCat.hom_id, PrimeSpectrum.comap_id, ConcreteCategory.hom_ofHom,
      LocallyConstant.comapMonoidHom_apply, LocallyConstant.coe_comap, ContinuousMap.coe_mk,
      Function.comp_apply, CommGrpCat.hom_id, MonoidHom.id_apply]
  map_comp f g := by
    ext h p
    simp only [CommRingCat.hom_comp, PrimeSpectrum.comap_comp, ConcreteCategory.hom_ofHom,
      LocallyConstant.comapMonoidHom_apply, LocallyConstant.coe_comap, ContinuousMap.coe_mk,
      Function.comp_apply, CommGrpCat.hom_comp, MonoidHom.coe_comp]

variable (S : CommRingCat.{u} ⥤ Type u) (G : Type u) [CommGroup G]

/-- The presheaf of commutative groups `T ↦ Hom(T, G(Spec -))` on functors over `S`, with
pointwise multiplication; it is represented by `S × G(Spec -)`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.2, prose, p. 5.
Catalogue: ht-def-formal-group-scheme. -/
def constantFormalGroupSchemePresheaf : (Over S)ᵒᵖ ⥤ CommGrpCat where
  obj T := CommGrpCat.of (T.unop.left ⟶ constantGroupFunctor G ⋙ forget CommGrpCat)
  map φ := CommGrpCat.ofHom
    { toFun α := φ.unop.left ≫ α
      map_one' := rfl
      map_mul' _ _ := rfl }

/-- `R ↦ S(R) × G(Spec R)`, as an object over `S`, represents
`constantFormalGroupSchemePresheaf S G`: a map `T ⟶ S × G(Spec -)` over `S` is its second factor.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.2, prose, p. 5.
Catalogue: ht-def-formal-group-scheme. -/
def constantFormalGroupSchemeRepresentableBy :
    (constantFormalGroupSchemePresheaf S G ⋙ forget CommGrpCat).RepresentableBy
      (Over.mk (CartesianMonoidalCategory.fst S (constantGroupFunctor G ⋙ forget CommGrpCat))) where
  homEquiv {T} :=
    { toFun φ := φ.left ≫ CartesianMonoidalCategory.snd _ _
      invFun g := Over.homMk (CartesianMonoidalCategory.lift T.hom g)
        (CartesianMonoidalCategory.lift_fst _ _)
      left_inv φ := by
        ext1
        dsimp
        ext1
        · exact (CartesianMonoidalCategory.lift_fst _ _).trans (Over.w φ).symm
        · exact CartesianMonoidalCategory.lift_snd _ _
      right_inv g := CartesianMonoidalCategory.lift_snd _ _ }
  homEquiv_comp f g := rfl

/-- The constant formal group scheme `G_S` over `S` of a finite commutative group `G` (AHS's
`A_S`): the functor `R ↦ S(R) × G(Spec R)` over `S`, `G(Spec R)` the locally constant maps
`Spec R → G` (sheafified; represented by `S × Spec(ℤ^G)`), a commutative group object of
`Over S` with the multiplication of `G` on each fibre.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.2, prose, p. 5.
Catalogue: ht-def-formal-group-scheme. -/
def constantFormalGroupScheme [Finite G] : CommGrp (Over S) :=
  letI := CommGrpObj.ofRepresentableBy _ _ (constantFormalGroupSchemeRepresentableBy S G)
  ⟨Over.mk (CartesianMonoidalCategory.fst S (constantGroupFunctor G ⋙ forget CommGrpCat))⟩

end FormalGroupScheme

/-- The group functor `B ↦ Alg_A(H, B)` of a commutative Hopf algebra `H`: the points of the
cogroup object `H` of `Alg_A`, with the convolution product `(f g)(h) = Σ f(h₁) g(h₂)`.
See more: Hazewinkel, *Formal groups and applications*, (37.3.3), The category of (commutative)
affine group schemes over A, p. 493.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 2.1, p. 7.
Catalogue: ht-def-affine-group-scheme-2. -/
def HopfAlgebra.pointsFunctor (H : Type u) [CommRing H] [HopfAlgebra A H] :
    CommAlgCat.{u} A ⥤ GrpCat.{u} :=
  opOp (CommAlgCat.{u} A) ⋙ yonedaGrpObj (op (CommAlgCat.of A H))

/-- The category of affine group schemes over `A`: functors `G : Alg_A ⥤ Grp` whose underlying
functor to sets is corepresentable, `G(B) = Alg_A(C, B)`, with natural transformations.
See more: Hazewinkel, *Formal groups and applications*, (37.3.3), The category of (commutative)
affine group schemes over A, p. 493.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 2.1, p. 7.
Catalogue: ht-def-affine-group-scheme-2. -/
abbrev AffineGroupScheme : Type _ :=
  ObjectProperty.FullSubcategory fun G : CommAlgCat.{u} A ⥤ GrpCat.{u} ↦
    (G ⋙ forget GrpCat).IsCorepresentable

/-- Hazewinkel's `GA_A`: the affine group schemes isomorphic, as group functors, to the points
functor of a commutative Hopf algebra `H` that is in `Clg_A` as a coalgebra in the sense of the
finiteness condition (37.2.5): `H` is free on a basis `(uᵢ)_{i ∈ I}` with a directed family of
finite subsets of `I` covering `I`, each spanning a subcoalgebra. Cocommutativity is not required
(otherwise every object would lie in `GA_A^c`).
See more: Hazewinkel, *Formal groups and applications*, (37.3.3), The category of (commutative)
affine group schemes over A, p. 493.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 2.1, p. 7.
Catalogue: ht-def-affine-group-scheme-2. -/
abbrev FiniteSubcoalgebraAffineGroupScheme : Type _ :=
  ObjectProperty.FullSubcategory fun G : AffineGroupScheme A ↦
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra A H) (I : Type u) (b : Module.Basis I A H)
      (𝒦 : Set (Set I)), (∀ K ∈ 𝒦, K.Finite) ∧ DirectedOn (· ⊆ ·) 𝒦 ∧ ⋃₀ 𝒦 = Set.univ ∧
      (∀ K ∈ 𝒦, (Submodule.span A (b '' K)).map (Coalgebra.comul (R := A)) ≤ LinearMap.range
        (TensorProduct.map (Submodule.span A (b '' K)).subtype
          (Submodule.span A (b '' K)).subtype)) ∧
      Nonempty (G.obj ≅ HopfAlgebra.pointsFunctor A H)

/-- Hazewinkel's `GA_A^c`: the commutative group schemes in `GA_A`, those all of whose groups of
points `G(B)` are abelian (a proper full subcategory: the points functor of `ℤ^{S₃}` is in `GA_ℤ`).
See more: Hazewinkel, *Formal groups and applications*, (37.3.3), The category of (commutative)
affine group schemes over A, p. 493.
See more: Getz–Hahn, An Introduction to Automorphic Representations, Definition 2.1, p. 7.
Catalogue: ht-def-affine-group-scheme-2. -/
abbrev FiniteSubcoalgebraCommAffineGroupScheme : Type _ :=
  ObjectProperty.FullSubcategory fun G : FiniteSubcoalgebraAffineGroupScheme A ↦
    ∀ (B : CommAlgCat.{u} A) (x y : G.obj.obj.obj B), x * y = y * x
