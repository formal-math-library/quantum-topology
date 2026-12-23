/-
The value of a field theory on a closed 3-manifold as a scalar.
-/
import Canon.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.LoopTransport
import Canon.TensorCat.TC.Presentation
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The scalar that a field theory assigns to a closed 3-manifold

A field theory with values in the symmetric monoidal 3-category of finite tensor categories
over a field `k` sends the empty manifold to the unit and a closed 3-manifold to a
3-dimensional endomorphism of the unit. The unit object is the category `Vect` of
finite-dimensional vector spaces, its identity 1-morphism is `Vect` as a bimodule category
over itself, the identity 2-morphism of that is the identity functor, and a 3-morphism from
the identity functor to itself is a natural transformation of the identity functor of
`Vect`: multiplication by one scalar of `k`. So the value of the field theory on a closed
3-manifold is a scalar.

This file says which scalar, for a functor `A` from Segal's category `Γ` with a presentation
`P` as that 3-category (`TensorCat.TCPresentation`) and a homotopy coherent map `Z` of
functors from `Γ` into `A`. A presentation labels cells up to equivalence: the object of
`Vect`, the 1-morphism of the regular bimodule category and the 2-morphism of the identity
functor are equivalent to the unit and to identities, and need not be equal to them. So the
3-morphism that `P` assigns to a scalar is carried to a 3-fold loop at the unit along paths
between these cells, one path for each of the three dimensions
(`TensorCat.TCPresentation.IsScalarValue.IsUnitLoop`). No such choice matters: loops of cells
act trivially on the higher loops at the unit of a symmetric monoidal object, so the loop is
one up to paths at each point of the unit part, and these agree as closed cells.
`HigherCat.symmMonoidalFun.IsLoopValue` says when such a loop is the value of `Z` at a
closed 3-morphism of the source.

## Main definitions

* `TensorCat.TCPresentation.IsScalarValue P Z p z`: the value of `Z` at the 3-morphism `p`, a
  closed one, is the scalar `z`.
-/

namespace TensorCat

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace MonoidalCategory
open HigherCat.NUpleSimplicialSpace

universe w

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k]

/-- The scalar `z`, as a bimodule transformation of the identity functor of a finite bimodule
category `M`: the natural transformation with components `z • 𝟙 m`. -/
def TCPresentation.IsScalarValue.scalar {C D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C D) (z : k) : (𝟙 M : M ⟶ M) ⟶ 𝟙 M :=
  ⟨z • 𝟙 (𝟭 M.carrier), by
    have hl := fun c : C.carrier => (M.leftAction_bilinear.1 c).2.1
    have hr := fun d : D.carrier => (M.rightAction_bilinear.1 d).2.1
    constructor
    · intro c m
      have h := (hl c).map_smul (𝟙 m) z
      change 𝟙 (c ⊙ₗ m) ≫ (c ⊴ₗ (z • 𝟙 m)) = (z • 𝟙 (c ⊙ₗ m)) ≫ 𝟙 (c ⊙ₗ m)
      rw [Category.id_comp, Category.comp_id]
      refine h.trans ?_
      congr 1
      exact MonoidalLeftAction.actionHomRight_id c m
    · intro m d
      have h := (hr d).map_smul (𝟙 m) z
      change 𝟙 (m ⊙ᵣ d) ≫ ((z • 𝟙 m) ⊵ᵣ d) = (z • 𝟙 (m ⊙ᵣ d)) ≫ 𝟙 (m ⊙ᵣ d)
      rw [Category.id_comp, Category.comp_id]
      refine h.trans ?_
      congr 1
      exact MonoidalRightAction.id_actionHomLeft d m⟩

/-- The loop `ℓ` at the image of `e` is, up to a path, the value of `Z` at the 3-morphism `p` of
`F⟨1⟩`: it lies in the path component of some loop that is the value of `Z` at `p` in the sense of
`HigherCat.symmMonoidalFun.IsLoopValue`. The multi-index `(1, 1, 1)` of `p` is the one of three
entries `⦋1⦌` put in front of the empty multi-index, and `p` is carried along that equality. -/
def TCPresentation.IsScalarValue.IsCellValue {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (Z : (symmMonoidalFun F A).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (e : (A.obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) : Prop :=
  ∃ ℓ₀ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
    symmMonoidalFun.IsLoopValue 3 Z
        (((F.obj (1 : ℕ)).map (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) p) e ℓ₀ ∧
      IsEquivalentObj (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) ℓ₀ ℓ

/-- The 3-morphism `y` of `A⟨1⟩`, from a 2-morphism `g` to itself over a 1-morphism `f` over an
object `x`, is read as the 3-fold loop `ℓ` of `A⟨1⟩` at the image of the object `e` of `A⟨0⟩`.

It is reached from `ℓ` in three moves, each along some path
(`HigherCat.NUpleSimplicialSpace.IsTransport`: a loop in the paths whose two ends lie in the path
components of the two loops): from the image of `e` to `x` in the space of objects of `A⟨1⟩`;
then from the identity 1-morphism of `x` to `f` in the space of 1-morphisms from `x` to itself;
then from the identity 2-morphism of `f` to `g` in the space of 2-morphisms from `f` to itself.
For the cells that a presentation assigns to `Vect`, to its regular bimodule category and to the
identity functor such paths exist, as these cells are equivalent to the unit and its identities
and `A` is complete. -/
def TCPresentation.IsScalarValue.IsUnitLoop (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
    (e : (A.obj (0 : ℕ)).Obj) {x : (A.obj (1 : ℕ)).Obj} {f : (oneHom (A.obj (1 : ℕ)) x x).Obj}
    {g : (twoHom (A.obj (1 : ℕ)) f f).Obj} (y : ((twoHom (A.obj (1 : ℕ)) f f).homSpace g g).Obj)
    (ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) : Prop :=
  ∃ (c : (iteratedLooping 3 (A.obj (1 : ℕ)) x).Obj)
    (d : (iteratedLooping 2 (oneHom (A.obj (1 : ℕ)) x x) f).Obj),
    IsTransport (n := 0) 3 ℓ c ∧
      IsTransport (n := 0) 2 (X := oneHom (A.obj (1 : ℕ)) x x) (x := (A.obj (1 : ℕ)).idHom x) c d ∧
        IsTransport (n := 0) 1 (X := twoHom (A.obj (1 : ℕ)) f f)
          (x := (oneHom (A.obj (1 : ℕ)) x x).idHom f) (x' := g) d y

/-- For a presentation `P` of `A` as the symmetric monoidal 3-category of finite tensor
categories over `k` and a homotopy coherent map `Z` of functors from Segal's category `Γ` from
`F` to `A` (a field theory when `F` is a bordism category): the value of `Z` at the 3-morphism
`p` of `F⟨1⟩` is the scalar `z` of `k`.

A closed manifold, a bordism from the empty manifold to itself, goes to an endomorphism of the
unit: here a bimodule transformation of the identity functor of `Vect`, the unit, as a bimodule
category over itself, and `z` is `z` times the identity. The presentation assigns it a 3-morphism
of `A⟨1⟩`, carried along paths to a 3-fold loop at the image of an object `e` of the unit part
(`TensorCat.TCPresentation.IsScalarValue.IsUnitLoop`). The relation says that for some such `e`
this loop is, up to a path, the value of `Z` at `p` in the sense of
`HigherCat.symmMonoidalFun.IsLoopValue`: `p` is closed, with the faces of the unit cell under it
in its three directions, and `Z` sends the closed cell on `p` to the closed cell of a loop in the
path component of this one.

See more: dsps-dualizable-tensor-categories p.9
See more: ben-zvi-sakellaridis-venkatesh-relative p.415
Convention: the value as a relation, n = 3; the cells of Vect and its identities are identified with the unit along any paths between them, as a presentation gives cells up to equivalence, so no point or path is chosen; `z` acts as `z` times the identity; any domain. -/
def TCPresentation.IsScalarValue [PerfectField k]
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TCPresentation k A)
    (Z : (symmMonoidalFun F A).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) (z : k) :
    Prop :=
  ∃ (e : (A.obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping 3 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj),
    IsScalarValue.IsUnitLoop A e
        (P.three (IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect k)) z)) ℓ ∧
      IsScalarValue.IsCellValue Z p e ℓ

end TensorCat
