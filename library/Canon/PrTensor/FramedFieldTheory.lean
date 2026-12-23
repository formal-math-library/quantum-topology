/-
Framed field theories with values in the Morita categories of tensor categories and of
braided tensor categories: values in a sub-category, and the vector spaces with actions of
framed mapping class groups assigned to closed manifolds of top dimension.
-/
import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Bordism.Higher.MappingLoop
import Canon.HigherCat.LoopAction
import Canon.PrTensor.Scalar
import Mathlib.RepresentationTheory.Basic

/-!
# Framed field theories with values in the Morita theories

By the cobordism hypothesis a cp-rigid tensor category is the value at the point of a framed
2-dimensional field theory with values in the Morita 3-category `Tens`, and a cp-rigid
braided tensor category of a framed 3-dimensional one with values in the Morita 4-category
`BrTens`. Brochier, Jordan and Snyder call these theories categorified: a closed framed
manifold of top dimension is sent to a top-dimensional endomorphism of the unit, which is an
endofunctor of the category of vector spaces and so a vector space, not a number, and the
framed mapping class group of the manifold acts on it. This file states these properties of a
homotopy coherent map `Z` of `Γ`-objects into a functor `A` from Segal's category `Γ` with a
presentation `P` as `Tens` or `BrTens`.

## Main definitions

* `PrTensor.TensPresentation.IsStrictAtUnit P e`,
  `PrTensor.BrTensPresentation.IsStrictAtUnitTwo P e`: the presentation is strict at the unit
  `e`, for the unit object and its identities below the top dimension of a categorified
  theory, so that the endofunctors of the category of vector spaces are loops at the unit.
* `PrTensor.TensPresentation.HasRigidValues P Z`: the values of `Z` lie in `RigidTens`.
* `PrTensor.BrTensPresentation.HasValuesIn P S Z`: the values of `Z` lie in the sub-4-category
  `S`.
* `PrTensor.TensPresentation.IsCategorified hP Z`,
  `PrTensor.BrTensPresentation.IsCategorified hP Z`: for a presentation strict at the unit,
  the framed field theory `Z`, of dimension 2 or 3, assigns to every closed framed manifold of
  that dimension a vector space with an action of its framed mapping class group.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open scoped Manifold ContDiff

open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

open PrTensor.BrTensPresentation (arrowsOver)

namespace HigherCat.NUpleSimplicialSpace

/-- An object of an n-uple simplicial space, read as an object of an equal one. -/
def objCast {n : ℕ} {X Y : NUpleSimplicialSpace.{v} n} (H : X = Y) (y : X.Obj) : Y.Obj :=
  cast (congrArg NUpleSimplicialSpace.Obj H) y

/-- An arrow of an (n+1)-uple simplicial space, read as an arrow of an equal one, between
the same objects read there. -/
def homCast {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 1)} (H : X = Y) {y y' : X.Obj}
    (w : (X.homSpace y y').Obj) : (Y.homSpace (objCast H y) (objCast H y')).Obj := by
  subst H
  exact w

end HigherCat.NUpleSimplicialSpace

namespace HigherCat.symmMonoidalFun

/-- For an operation `Φ` on n-uple simplicial spaces, such as taking the space of all arrows,
the map `Z` sends the object `c` of `Φ (F⟨1⟩)` to the object `a` of `Φ (A⟨1⟩)` up to
equivalence: the images of `c` under the strict model of `Z` and of `a` under the map from `A`
to its resolution are equivalent objects of `Φ` applied to the value at `⟨1⟩` of the
resolution. -/
def SendsTo {n m : ℕ} (Φ : NUpleSimplicialSpace.{v} n ⥤ NUpleSimplicialSpace.{v} m)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} (Z : (symmMonoidalFun F A).Obj)
    (c : (Φ.obj (F.obj (1 : ℕ))).Obj) (a : (Φ.obj (A.obj (1 : ℕ))).Obj) : Prop :=
  IsEquivalentObj (Φ.obj ((symmMonoidalFun.resolution A).obj (1 : ℕ)))
    (objMap (Φ.map ((symmMonoidalFun.strictify Z).app (1 : ℕ))) c)
    (objMap (Φ.map ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ))) a)

end HigherCat.symmMonoidalFun

namespace HigherBord.PBordFrGamma

/-- The map `j : M → ℝ^r × ℝ^n` marks the vertex `p` of the framed bordisms by the manifold `M`
with the framing `F`: it is a smooth injective map with injective differentials, the manifold
of `p` is its image, and it carries `F` to the framing of `p`, so that for every point `x` and
every vector `v` the framing of `p` sends the image of `F x v` under the differential of `j`
at `x` to `v`. -/
def IsMarking {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x)
    {r : ℕ} (j : M → (Fin r → ℝ) × (Fin n → ℝ)) : Prop :=
  ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j ∧ Function.Injective j ∧
    (∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x)) ∧
    GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0) =
      Set.range (fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0)) ∧
    ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)),
      ((Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0),
          (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).1,
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v)).2)),
          (⟨PUnit.unit, v⟩ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) ∈ p.1.2 0

end HigherBord.PBordFrGamma

namespace PrTensor

variable {k : Type u} [Field k]

namespace TensPresentation

/-- The identity 1-morphism of the unit object of the Morita 3-category of tensor categories:
the identity bimodule category of the category of vector spaces. -/
abbrev unitBimod (k : Type u) [Field k] :
    BimodCatB (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat :=
  BimodCatB.regular (BrTensCat.vect k).toTensCat

/-- The vector space of a 2-endomorphism `g` of the identity 1-morphism of the unit object of
the Morita 3-category of tensor categories, a cocontinuous linear endofunctor of the category
of vector spaces: its value at the one-dimensional space `k`. -/
def unitValue (g : unitBimod k ⟶ unitBimod k) : ModuleCat.{u} k :=
  g.toBimoduleFunctor.toFunctor.obj (ModuleCat.of k k)

/-- The linear endomorphism of the vector space of `g` given by a bimodule transformation of
`g`: its component at the one-dimensional space `k`. -/
def unitEnd {g : unitBimod k ⟶ unitBimod k} (η : g ⟶ g) : unitValue g ⟶ unitValue g :=
  η.1.app (ModuleCat.of k k)

/-- The cells `x`, `f` of `A⟨1⟩` are the unit and its identity at the object `e` of `A⟨0⟩`:
the object `x` is the image of `e` in `A⟨1⟩` and `f` is the identity arrow of `x`, as
equalities. -/
def IsStrictAtUnit.IsUnitCellsAt (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3)
    (e : (A.obj (0 : ℕ)).Obj) (x : (A.obj (1 : ℕ)).Obj)
    (f : ((A.obj (1 : ℕ)).homSpace x x).Obj) : Prop :=
  x = gammaBase A e (1 : ℕ) ∧ f = (A.obj (1 : ℕ)).idHom x

/-- For cells `x`, `f` that are the unit and its identity at `e`, the arrows from `f` to `f`
form the 2-fold looping of `A⟨1⟩` at the image of `e`. -/
theorem IsStrictAtUnit.homSpace_eq_iteratedLooping
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {e : (A.obj (0 : ℕ)).Obj}
    {x : (A.obj (1 : ℕ)).Obj} {f : ((A.obj (1 : ℕ)).homSpace x x).Obj}
    (hp : IsStrictAtUnit.IsUnitCellsAt A e x f) :
    ((A.obj (1 : ℕ)).homSpace x x).homSpace f f =
      iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) := by
  obtain ⟨hx, hf⟩ := hp
  subst hx hf
  rfl

end TensPresentation

/-- The presentation `P` of `A` as the symmetric monoidal Morita 3-category of tensor
categories over `k` is strict at the unit `e`, an object of the unit part `A⟨0⟩`: the image of
`e` in `A⟨1⟩` is the object that `P` assigns to the unit object, the category of vector
spaces, and the 1-morphism that `P` assigns to the identity 1-morphism of the unit object,
the identity bimodule category of the category of vector spaces, is the identity arrow of
that object, both as equalities.

For such a presentation the 2-morphisms that `P` assigns to the cocontinuous linear
endofunctors of the category of vector spaces are 2-fold loops of `A⟨1⟩` at the image of `e`,
which is where a 2-dimensional field theory with values in `A` takes a closed surface: this
is the form of a presentation for which `PrTensor.TensPresentation.IsCategorified` reads the
value of a field theory at a closed surface as a vector space.

See more: brochier-jordan-snyder-dualizability p.10
Convention: the source chooses no model of Tens; here a model is a functor from `Γ` with a presentation, strict at a unit if the unit object and its identity 1-morphism are presented on the nose, by equalities, not equivalences. -/
def TensPresentation.IsStrictAtUnit {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (P : TensPresentation k A) (e : (A.obj (0 : ℕ)).Obj) : Prop :=
  TensPresentation.IsStrictAtUnit.IsUnitCellsAt A e
    (P.obj (BrTensCat.vect k).toTensCat) (P.one (TensPresentation.unitBimod k))

namespace BrTensPresentation

open IsScalarValue

/-- The vector space of a 3-endomorphism `g` of the identity 2-morphism of the identity
1-morphism of the unit object of the Morita 4-category of braided tensor categories, a
cocontinuous linear endofunctor of the category of vector spaces: its value at the
one-dimensional space `k`. -/
def unitValue (g : unitBimod k ⟶ unitBimod k) : ModuleCat.{u} k :=
  g.toHom.toBimoduleFunctor.toFunctor.obj (ModuleCat.of k k)

/-- The linear endomorphism of the vector space of `g` given by a bimodule transformation of
`g`: its component at the one-dimensional space `k`. -/
def unitEnd {g : unitBimod k ⟶ unitBimod k} (η : g ⟶ g) : unitValue g ⟶ unitValue g :=
  η.1.app (ModuleCat.of k k)

/-- The cells `x`, `f`, `g` of `A⟨1⟩` are the unit and its identities at the object `e` of
`A⟨0⟩`: the object `x` is the image of `e` in `A⟨1⟩`, `f` is the identity arrow of `x` and `g`
the identity arrow of `f`, as equalities. -/
def IsStrictAtUnitTwo.IsUnitCellsAt (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4)
    (e : (A.obj (0 : ℕ)).Obj) (x : (A.obj (1 : ℕ)).Obj) (f : EndOne A x) (g : EndTwo A f) :
    Prop :=
  x = gammaBase A e (1 : ℕ) ∧ f = (A.obj (1 : ℕ)).idHom x ∧
    g = ((A.obj (1 : ℕ)).homSpace x x).idHom f

/-- For cells `x`, `f`, `g` that are the unit and its identities at `e`, the arrows from `g`
to `g` form the 3-fold looping of `A⟨1⟩` at the image of `e`. -/
theorem IsStrictAtUnitTwo.homSpace_eq_iteratedLooping
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {e : (A.obj (0 : ℕ)).Obj}
    {x : (A.obj (1 : ℕ)).Obj} {f : EndOne A x} {g : EndTwo A f}
    (hp : IsStrictAtUnitTwo.IsUnitCellsAt A e x f g) :
    (((A.obj (1 : ℕ)).homSpace x x).homSpace f f).homSpace g g =
      iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) := by
  obtain ⟨hx, hf, hg⟩ := hp
  subst hx hf hg
  rfl

end BrTensPresentation

/-- The presentation `P` of `A` as a symmetric monoidal sub-4-category `S` of the Morita
4-category of braided tensor categories over `k` is strict up to dimension 2 at the unit `e`,
an object of the unit part `A⟨0⟩`: the image of `e` in `A⟨1⟩` is the object that `P` assigns
to the unit object, the category of vector spaces, and the cells that `P` assigns to the
identity 1-morphism of the unit object and to the identity 2-morphism of that are the
identity arrow of that object and the identity arrow of this arrow, all as equalities.

For such a presentation the 3-morphisms that `P` assigns to the cocontinuous linear
endofunctors of the category of vector spaces, the centered bimodule functors of the identity
2-morphism, are 3-fold loops of `A⟨1⟩` at the image of `e`, which is where a 3-dimensional
field theory with values in `A` takes a closed 3-manifold. A presentation that is strict at
the unit in the sense of `PrTensor.BrTensPresentation.IsStrictAtUnit`, which asks the same of
the identity 3-morphism as well, at some object, is strict up to dimension 2 at that object.

See more: brochier-jordan-snyder-dualizability p.10
Convention: the source chooses no model of BrTens; here a model is a functor from `Γ` with a presentation, strict up to dimension 2 at a unit if the unit object and its identity 1- and 2-morphisms are presented on the nose, by equalities; the spaces of `A` have their own universe. -/
def BrTensPresentation.IsStrictAtUnitTwo {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
    (e : (A.obj (0 : ℕ)).Obj) : Prop :=
  BrTensPresentation.IsStrictAtUnitTwo.IsUnitCellsAt A e
    (P.obj (BrTensPresentation.IsScalarValue.unitObj S))
    (P.one (BrTensPresentation.IsScalarValue.unitOne S))
    (P.two (BrTensPresentation.IsScalarValue.unitTwo S))

/-- For a choice `obj` of an object of `A⟨1⟩` for each tensor category and `one` of a
1-morphism for each bimodule category, the map `Z` sends every object of `F⟨1⟩` to the object
of some cp-rigid tensor category and every 1-morphism to that of some bimodule category with
enough compact projectives between two cp-rigid tensor categories, up to equivalence. -/
def TensPresentation.HasRigidValues.AreValuesRigid
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (Z : (symmMonoidalFun F A).Obj)
    (obj : TensCat k → (A.obj (1 : ℕ)).Obj)
    (one : ∀ {C D : TensCat k}, BimodCatB C D → ((arrowsFunctor 2).obj (A.obj (1 : ℕ))).Obj) :
    Prop :=
  (∀ c : (F.obj (1 : ℕ)).Obj, ∃ C : TensCat k, IsCpRigid k C.carrier ∧
      symmMonoidalFun.SendsTo (𝟭 _) Z c (obj C)) ∧
  ∀ c : ((arrowsFunctor 2).obj (F.obj (1 : ℕ))).Obj, ∃ (C D : TensCat k) (M : BimodCatB C D),
    IsCpRigid k C.carrier ∧ IsCpRigid k D.carrier ∧ HasEnoughCompactProjectives k M.carrier ∧
      symmMonoidalFun.SendsTo (arrowsFunctor 2) Z c (one M)

/-- The symmetric monoidal functor `Z` from `F` to `A`, a homotopy coherent map of functors
from Segal's category `Γ` to 3-uple simplicial spaces, takes its values in `RigidTens`, for a
presentation `P` of `A` as the Morita 3-category `Tens` of tensor categories over `k`. Here
`RigidTens` is the sub-3-category of `Tens` whose objects are the cp-rigid tensor categories,
whose 1-morphisms are the bimodule categories with enough compact projectives between them
and which contains all the 2-morphisms and 3-morphisms between these. The condition is:

* the value of `Z` at every object of `F⟨1⟩` is equivalent to the object that `P` assigns to
  some cp-rigid tensor category;
* the value of `Z` at every 1-morphism of `F⟨1⟩` is equivalent, in the space of all
  1-morphisms, to the 1-morphism that `P` assigns to some bimodule category with enough
  compact projectives between two cp-rigid tensor categories.

The values of `Z` are taken through its strict model, a natural transformation from `F` to
the resolution of `A`, and compared there with the images of the cells of `A`.

See more: brochier-jordan-snyder-dualizability p.10
Convention: a functor to a sub-category that contains all 2- and 3-morphisms between its 1-morphisms is a functor to `Tens` whose values on objects and 1-morphisms lie in it up to equivalence; values are compared in the resolution of `A`, 1-morphisms in the space of all 1-morphisms. -/
def TensPresentation.HasRigidValues {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (P : TensPresentation k A) (Z : (symmMonoidalFun F A).Obj) : Prop :=
  TensPresentation.HasRigidValues.AreValuesRigid Z P.obj
    (fun M => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one M))

/-- For a choice of a cell of `A⟨1⟩` for each object and each 1-, 2- and 3-morphism of the
sub-4-category `S₀`, the map `Z` sends every object and every 1-, 2- and 3-morphism of
`F⟨1⟩` to the cell of some such cell of `S₀` that is a cell of `S`, up to equivalence. -/
def BrTensPresentation.HasValuesIn.AreValuesIn {S₀ : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (Z : (symmMonoidalFun F A).Obj)
    (S : SubBrTens k) (obj : S₀.Obj → (A.obj (1 : ℕ)).Obj)
    (one : ∀ {X Y : S₀.Obj}, S₀.One X Y → ((arrowsFunctor 3).obj (A.obj (1 : ℕ))).Obj)
    (two : ∀ {X Y : S₀.Obj} {C D : S₀.One X Y}, S₀.Two C D →
      ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj (A.obj (1 : ℕ))).Obj)
    (three : ∀ {X Y : S₀.Obj} {C D : S₀.One X Y} {M N : S₀.Two C D}, S₀.Three M N →
      ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (A.obj (1 : ℕ))).Obj) :
    Prop :=
  (∀ c, ∃ X : S₀.Obj, S.obj X.1 ∧ symmMonoidalFun.SendsTo (𝟭 _) Z c (obj X)) ∧
  (∀ c, ∃ (X Y : S₀.Obj) (C : S₀.One X Y), S.one C.1 ∧
    symmMonoidalFun.SendsTo (arrowsFunctor 3) Z c (one C)) ∧
  (∀ c, ∃ (X Y : S₀.Obj) (C D : S₀.One X Y) (M : S₀.Two C D), S.two M.1 ∧
    symmMonoidalFun.SendsTo (arrowsFunctor 3 ⋙ arrowsFunctor 2) Z c (two M)) ∧
  ∀ c, ∃ (X Y : S₀.Obj) (C D : S₀.One X Y) (M N : S₀.Two C D) (f : S₀.Three M N),
    S.three f.1 ∧
      symmMonoidalFun.SendsTo (arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1) Z c (three f)

/-- The symmetric monoidal functor `Z` from `F` to `A`, a homotopy coherent map of functors
from Segal's category `Γ` to 4-uple simplicial spaces, takes its values in the sub-4-category
`S` of the Morita 4-category of braided tensor categories over `k`, for a presentation `P` of
`A` as a sub-4-category `S₀`, in the cases of use `BrTens` itself:

* the value of `Z` at every object of `F⟨1⟩` is equivalent to the object that `P` assigns to
  some object of `S₀` that is an object of `S`;
* the value of `Z` at every 1-morphism of `F⟨1⟩` is equivalent, in the space of all
  1-morphisms, to the 1-morphism that `P` assigns to some 1-morphism of `S₀` that is one of
  `S`;
* likewise for the 2-morphisms and the 3-morphisms of `F⟨1⟩`, in the spaces of all
  2-morphisms and of all 3-morphisms.

A sub-4-category contains every 4-morphism between its 3-morphisms, so nothing is asked of
the 4-morphisms. The values of `Z` are taken through its strict model, a natural
transformation from `F` to the resolution of `A`, and compared there with the images of the
cells of `A`. With `S.IsRigidBrTens` this says that `Z` is a functor to `RigidBrTens`, and
with `S.IsBrFus` to `BrFus`, viewed in `BrTens`.

See more: brochier-jordan-snyder-dualizability p.10
Convention: a functor to a sub-4-category given by its cells is a functor to the ambient category whose values on cells of dimension at most 3 lie in it up to equivalence; values are compared in the resolution of `A`, morphisms in the spaces of all morphisms of their dimension. -/
def BrTensPresentation.HasValuesIn {S₀ : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (P : BrTensPresentation S₀ A) (S : SubBrTens k) (Z : (symmMonoidalFun F A).Obj) : Prop :=
  BrTensPresentation.HasValuesIn.AreValuesIn Z S P.obj
    (fun C => objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one C))
    (fun M => objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two M))
    (fun f => objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
      (P.three f))

section Categorified

open HigherBord

/-- The `Γ`-object of `n`-framed bordisms as a functor to (n+1)-uple simplicial spaces in the
universe above that of `k`: the `Γ`-object of framed `n`-dimensional bordisms, with its
spaces lifted to that universe, extended by a constant last direction. -/
noncomputable abbrev framedBord (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1) :=
  (PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
    NUpleSimplicialSpace.extensionFunctor n

/-- For a choice `two` of a 2-fold loop of `A⟨1⟩` at the unit `e` for each endofunctor of the
category of vector spaces and `three` of an arrow of loops for each transformation, the monoid
`G` acts by the linear representation `ρ` on the value `g` of `Z` at the 2-morphism `p` of
`F⟨1⟩` through the paths of 2-morphisms `loop a`: there are transformations `η a` of `g`,
whose components at the one-dimensional space are the linear maps `ρ a`, such that the loop
of `g` with the arrows of the `η a` is the value of `Z` at `p` with the loops `loop a`
(`HigherCat.symmMonoidalFun.SendsLoopsTo`). -/
def TensPresentation.IsCategorified.IsAction {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (Z : (symmMonoidalFun F A).Obj) (e : (A.obj (0 : ℕ)).Obj)
    (two : (TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) →
      (iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
    (three : ∀ {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}, (g ⟶ g) →
      ((iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (two g) (two g)).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌) {G : Type*} [Monoid G]
    (loop : G → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop)
    (g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k)
    (ρ : Representation k G (TensPresentation.unitValue g)) : Prop :=
  ∃ η : G → (g ⟶ g), (∀ a, (TensPresentation.unitEnd (η a)).hom = ρ a) ∧
    symmMonoidalFun.SendsLoopsTo 2 Z p e (two g) loop (fun a => three (η a))

/-- For a choice of loops and arrows of loops at the unit `e` as in
`PrTensor.TensPresentation.IsCategorified.IsAction`, the framed 2-dimensional field theory `Z`
assigns a vector space with an action of the framed mapping class group to every closed framed
surface: whenever a 2-morphism `p` of the bordisms is the closed framed surface `M`, its value
is the loop of some endofunctor `g`, and for every marking `j` of `p` by `M` the mapping class
group of `M` acts on `g(k)` through the loops of its classes starting at `j`. -/
def TensPresentation.IsCategorified.AssignsSpaces
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj) (e : (A.obj (0 : ℕ)).Obj)
    (two : (TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k) →
      (iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
    (three : ∀ {g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k}, (g ⟶ g) →
      ((iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (two g) (two g)).Obj) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 2) M]
    (Fr : (x : M) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) x),
    ∀ hFr : Manifold.IsTangentFraming Fr,
      ∀ p : (((framedBord.{u} 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌,
        PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr →
        ∃ g : TensPresentation.unitBimod k ⟶ TensPresentation.unitBimod k,
          symmMonoidalFun.IsLoopValue 2 (n := 1) Z p e (two g) ∧
          ∀ (r : ℕ) (j : M → (Fin r → ℝ) × (Fin 2 → ℝ)),
            PBordFrGamma.IsMarking (ULift.down p) M Fr j →
            ∃ ρ : Representation k (Manifold.FramedMCG hFr) (TensPresentation.unitValue g),
              TensPresentation.IsCategorified.IsAction Z e two three p
                (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) M hFr j a)
                g ρ

open BrTensPresentation.IsScalarValue in
/-- For a choice `three` of a 3-fold loop of `A⟨1⟩` at the unit `e` for each endofunctor of the
category of vector spaces in `S` and `four` of an arrow of loops for each transformation, the
monoid `G` acts by the linear representation `ρ` on the value `g` of `Z` at the 3-morphism `p`
of `F⟨1⟩` through the paths of 3-morphisms `loop a`: there are transformations `η a` of `g`,
whose components at the one-dimensional space are the linear maps `ρ a`, such that the loop
of `g` with the arrows of the `η a` is the value of `Z` at `p` with the loops `loop a`
(`HigherCat.symmMonoidalFun.SendsLoopsTo`). -/
def BrTensPresentation.IsCategorified.IsAction {S : SubBrTens k}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (Z : (symmMonoidalFun F A).Obj) (e : (A.obj (0 : ℕ)).Obj)
    (three : S.Three (unitTwo S) (unitTwo S) →
      (iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
    (four : ∀ {g : S.Three (unitTwo S) (unitTwo S)}, (g.1 ⟶ g.1) →
      ((iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (three g) (three g)).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌) {G : Type*} [Monoid G]
    (loop : G → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex 3 ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop)
    (g : S.Three (unitTwo S) (unitTwo S))
    (ρ : Representation k G (BrTensPresentation.unitValue g.1)) : Prop :=
  ∃ η : G → (g.1 ⟶ g.1), (∀ a, (BrTensPresentation.unitEnd (η a)).hom = ρ a) ∧
    symmMonoidalFun.SendsLoopsTo 3 Z p e (three g) loop (fun a => four (η a))

open BrTensPresentation.IsScalarValue in
/-- For a choice of loops and arrows of loops at the unit `e` as in
`PrTensor.BrTensPresentation.IsCategorified.IsAction`, the framed 3-dimensional field theory
`Z` assigns a vector space with an action of the framed mapping class group to every closed
framed 3-manifold: whenever a 3-morphism `p` of the bordisms is the closed framed manifold
`M`, its value is the loop of some endofunctor `g`, and for every marking `j` of `p` by `M`
the mapping class group of `M` acts on `g(k)` through the loops of its classes starting at
`j`. -/
def BrTensPresentation.IsCategorified.AssignsSpaces {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) (e : (A.obj (0 : ℕ)).Obj)
    (three : S.Three (unitTwo S) (unitTwo S) →
      (iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
    (four : ∀ {g : S.Three (unitTwo S) (unitTwo S)}, (g.1 ⟶ g.1) →
      ((iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (three g) (three g)).Obj) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M]
    (Fr : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x),
    ∀ hFr : Manifold.IsTangentFraming Fr,
      ∀ p : (((framedBord.{u} 3).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌,
        PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr →
        ∃ g : S.Three (unitTwo S) (unitTwo S),
          symmMonoidalFun.IsLoopValue 3 (n := 1) Z p e (three g) ∧
          ∀ (r : ℕ) (j : M → (Fin r → ℝ) × (Fin 3 → ℝ)),
            PBordFrGamma.IsMarking (ULift.down p) M Fr j →
            ∃ ρ : Representation k (Manifold.FramedMCG hFr) (BrTensPresentation.unitValue g.1),
              BrTensPresentation.IsCategorified.IsAction Z e three four p
                (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) M hFr j a)
                g ρ

/-- The framed 2-dimensional field theory `Z` with values in `A`, a homotopy coherent map of
`Γ`-objects from the 2-framed bordisms, extended by a constant last direction and lifted to
the universe of `A`, is categorified, for a presentation `P` of `A` as the Morita 3-category
of tensor categories over `k` that is strict at the unit `e`: its value at a closed framed
surface is a vector space over `k`, not a number, with an action of the framed mapping class
group of the surface. The strictness makes the 2-morphisms that `P` assigns to the
cocontinuous linear endofunctors of the category of vector spaces 2-fold loops of `A⟨1⟩` at
the image of `e`, where `Z` takes closed surfaces. The condition is, for every closed
2-manifold `M` with a framing `Fr` and every vertex `p` of the level `(1, 1)` of the framed
bordisms that is this closed framed manifold:

* there is a cocontinuous linear endofunctor `g` of the category of vector spaces, a
  2-endomorphism of the identity 1-morphism of the unit object, such that the value of `Z` at
  `p` is, up to equivalence, the 2-fold loop that `P` assigns to `g`; the vector space is
  `g(k)`;
* for every marking `j` of `p` by `M`, an embedding of `M` onto the manifold of `p` that
  carries `Fr` to the framing of `p` (`HigherBord.PBordFrGamma.IsMarking`), there is a linear
  representation `ρ` of the framed mapping class group of `M` on `g(k)` by which the classes
  act through their loops starting at `j` (`HigherBord.PBordFrGamma.IsMappingLoop`): the
  loops of a class `a` of closed 2-morphisms at `p`, of which every class has one, are sent to
  the arrow that `P` assigns to a bimodule transformation of `g` with component `ρ a` at `k`,
  one identification of the two values serving all classes.

See more: brochier-jordan-snyder-dualizability p.10
Convention: the word is a property of one theory, as the source explains it, in a model of Tens strict at a unit (a hypothesis): the vector space of a closed surface is the value at `k` of the endofunctor it goes to up to equivalence; the framed mapping class group acts through each identification with `M`. -/
def TensPresentation.IsCategorified {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
    {P : TensPresentation k A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj) : Prop :=
  TensPresentation.IsCategorified.AssignsSpaces Z e
    (fun g => objCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP) (P.two g))
    (fun η => homCast (TensPresentation.IsStrictAtUnit.homSpace_eq_iteratedLooping hP)
      (P.three η))

open BrTensPresentation.IsScalarValue in
/-- The framed 3-dimensional field theory `Z` with values in `A`, a homotopy coherent map of
`Γ`-objects from the 3-framed bordisms, extended by a constant last direction and lifted to
the universe of `A`, is categorified, for a presentation `P` of `A` as a sub-4-category `S` of
the Morita 4-category of braided tensor categories over `k`, in the cases of use `BrTens`
itself, that is strict up to dimension 2 at the unit `e`: its value at a closed framed
3-manifold is a vector space over `k`, not a number, with an action of the framed mapping
class group of the manifold. The strictness makes the 3-morphisms that `P` assigns to the
cocontinuous linear endofunctors of the category of vector spaces 3-fold loops of `A⟨1⟩` at
the image of `e`, where `Z` takes closed 3-manifolds. The condition is, for every closed
3-manifold `M` with a framing `Fr` and every vertex `p` of the level `(1, 1, 1)` of the framed
bordisms that is this closed framed manifold:

* there is a cocontinuous linear endofunctor `g` of the category of vector spaces, a
  3-endomorphism in `S` of the identity 2-morphism of the identity 1-morphism of the unit
  object, such that the value of `Z` at `p` is, up to equivalence, the 3-fold loop that `P`
  assigns to `g`; the vector space is `g(k)`;
* for every marking `j` of `p` by `M`, an embedding of `M` onto the manifold of `p` that
  carries `Fr` to the framing of `p` (`HigherBord.PBordFrGamma.IsMarking`), there is a linear
  representation `ρ` of the framed mapping class group of `M` on `g(k)` by which the classes
  act through their loops starting at `j` (`HigherBord.PBordFrGamma.IsMappingLoop`): the
  loops of a class `a` of closed 3-morphisms at `p`, of which every class has one, are sent to
  the arrow that `P` assigns to a bimodule transformation of `g` with component `ρ a` at `k`,
  one identification of the two values serving all classes.

See more: brochier-jordan-snyder-dualizability p.10
Convention: the source fixes no model of BrTens; `hP` is the choice of one labelling the unit and its identities up to dimension 2 on the nose, where `Z` takes closed manifolds; a space is `g(k)`, `g` the value up to equivalence; the group is the framed MCG, acting through each identification with `M`. -/
def BrTensPresentation.IsCategorified {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {P : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}
    (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) : Prop :=
  BrTensPresentation.IsCategorified.AssignsSpaces Z e
    (fun g => objCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
      (P.three g))
    (fun {g} η => homCast (BrTensPresentation.IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP)
      (P.four (f := g) (g := g) η))

end Categorified

end PrTensor
