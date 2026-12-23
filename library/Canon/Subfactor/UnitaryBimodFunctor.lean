import Canon.Lemmas.Subfactor.ComapComplete
import Canon.Subfactor.EvenPart
import Canon.Subfactor.InnerProductBimodule
import Canon.TensorCat.Functor
import Canon.TensorCat.Unitary
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Unitary monoidal equivalences onto categories of bimodules

The bimodules of finite type over a factor of type II₁ with the adjoints of their maps form a
unitary tensor category, and the Hilbert space structure of such a bimodule is carried by an
inner product with values in the factor on its bounded vectors (`Subfactor.BimodForm`).
This file defines the unitary monoidal equivalences from a monoidal category with a dagger onto a
category of algebraic bimodules with such inner products: a tensor equivalence `G` together with
inner products on the bimodules `G u` for which `G` sends daggers to adjoints and has isometric
structure maps, and such that every bimodule with every inner product is isometrically isomorphic
to one of them.

For a subfactor `N ≤ M` the algebra is `N`, seen as a subalgebra of the algebra `M`; it is a
C⋆-algebra with the operator norm and the adjoint of operators. That involution and that
C⋆-algebra structure are definitions, not instances.

## Main definitions

* `Subfactor.IsUnitaryBimodFunctor G φ`: the monoidal functor `G`, from a monoidal category with
  a dagger to a class of bimodules over an algebra with an involution, is unitary for the inner
  products `φ` on its values.
* `Subfactor.IsUnitaryBimodEquivalence G φ`: `G` with the inner products `φ` is a unitary
  monoidal equivalence onto the bimodules of the class with their inner products.
* `Subfactor.comapStarRing N M`: the adjoint of operators as the involution of `N` inside `M`.
* `Subfactor.comapCStarAlgebra N M`: `N` inside `M` as a C⋆-algebra, with the operator norm and
  that involution.
* `Subfactor.EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin`: the unitary monoidal
  equivalences of `U` onto the even part of a subfactor `N ≤ M`: a monoidal functor with inner
  products on its values.
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite

universe v₁ u₁ u

namespace Subfactor

section Algebra

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

variable {U : Type u₁} [Category.{v₁} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [TensorCat.DaggerCategory U] {K : ObjectProperty (BimodCatB ℂ A)} [K.IsMonoidal]

/-- A monoidal functor `G` from a monoidal category `U` with a dagger to the bimodules of a
class `K` over an algebra `A` with an involution is **unitary for inner products** `φ u` with
values in `A` on the bimodules `G u` (`Subfactor.BimodPairing`) when

* `G` sends daggers to adjoints: `⟨G (g†) y, x⟩ = ⟨y, G g x⟩`;
* the structure maps `G u ⊗ G v ⟶ G (u ⊗ v)` are isometric for the inner product
  `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩` of a tensor product over `A`;
* the structure map `A ⟶ G 𝟙` is isometric for the inner product `⟨a, b⟩ = a⋆ b` of `A`. -/
def IsUnitaryBimodFunctor (G : U ⥤ K.FullSubcategory) [G.Monoidal]
    (φ : ∀ u : U, BimodPairing (G.obj u).obj.toModuleCat) : Prop :=
  (∀ {u v : U} (g : u ⟶ v) (y : (G.obj v).obj) (x : (G.obj u).obj),
    φ u ((G.map (TensorCat.DaggerCategory.dagger g)).hom.hom y) x =
      φ v y ((G.map g).hom.hom x)) ∧
  (∀ (u v : U) (x x' : (G.obj u).obj) (y y' : (G.obj v).obj),
    φ (u ⊗ v) ((Functor.LaxMonoidal.μ G u v).hom.hom (bimodTensor.tmul x y))
        ((Functor.LaxMonoidal.μ G u v).hom.hom (bimodTensor.tmul x' y')) =
      φ v y ((φ u x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y')) ∧
  ∀ a b : A, φ (𝟙_ U) ((Functor.LaxMonoidal.ε G).hom.hom (regularBimod.equiv ℂ A a))
    ((Functor.LaxMonoidal.ε G).hom.hom (regularBimod.equiv ℂ A b)) = star a * b

/-- A monoidal functor `G` from a monoidal category `U` with a dagger to the bimodules of a
class `K` over an algebra `A` with an involution, together with inner products `φ u` on the
bimodules `G u`, is a **unitary monoidal equivalence onto the bimodules of `K` with their inner
products** when

* `G` is a tensor functor and an equivalence of categories;
* `G` is unitary for the inner products `φ` (`Subfactor.IsUnitaryBimodFunctor`);
* every bimodule `X` of `K` with every inner product `ψ` on it is isometrically isomorphic to
  some `G u` with `φ u`: there is an isomorphism `i : G u ≅ X` with `⟨i x, i y⟩ = ⟨x, y⟩`. -/
def IsUnitaryBimodEquivalence (G : U ⥤ K.FullSubcategory) [G.Monoidal]
    (φ : ∀ u : U, BimodPairing (G.obj u).obj.toModuleCat) : Prop :=
  TensorCat.IsTensorFunctor ℂ G ∧ G.IsEquivalence ∧ IsUnitaryBimodFunctor G φ ∧
    ∀ (X : K.FullSubcategory) (ψ : BimodPairing X.obj.toModuleCat),
      ∃ (u : U) (i : G.obj u ≅ X), ∀ x y : (G.obj u).obj,
        ψ (i.hom.hom.hom x) (i.hom.hom.hom y) = φ u x y

end Algebra

section Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The involution of the algebra `N`, seen as a subalgebra of the algebra `M`, for von Neumann
algebras `N` and `M` on one Hilbert space: the adjoint of operators. -/
noncomputable abbrev comapStarRing (N M : VonNeumannAlgebra H) :
    StarRing (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) where
  star a := ⟨⟨star ((a : M.toSubalgebra) : H →L[ℂ] H), star_mem (s := M) (a : M.toSubalgebra).2⟩,
    star_mem (s := N) (show ((a : M.toSubalgebra) : H →L[ℂ] H) ∈ N from a.2)⟩
  star_involutive _ := Subtype.ext (Subtype.ext (star_star _))
  star_mul _ _ := Subtype.ext (Subtype.ext (star_mul _ _))
  star_add _ _ := Subtype.ext (Subtype.ext (star_add _ _))

/-- The algebra `N`, seen as a subalgebra of the algebra `M`, for von Neumann algebras `N` and
`M` on one Hilbert space, as a C⋆-algebra: with the operator norm, in which it is complete, and
with the adjoint of operators as its involution. -/
noncomputable abbrev comapCStarAlgebra (N M : VonNeumannAlgebra H) :
    CStarAlgebra (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) :=
  letI := comapStarRing N M
  { toNormedRing := inferInstance
    toStarRing := comapStarRing N M
    toCompleteSpace := completeSpace_comap N M
    toCStarRing := ⟨fun a => CStarRing.norm_mul_self_le ((a : M.toSubalgebra) : H →L[ℂ] H)⟩
    toNormedAlgebra := inferInstance
    toStarModule := ⟨fun c _ => Subtype.ext (Subtype.ext (star_smul c _))⟩ }

/-- A **unitary monoidal equivalence of `U` onto the even part** of a subfactor `N ≤ M` of finite
index, for a monoidal category `U` with a dagger: a monoidal functor `L` from `U` to the even
part together with inner products `φ u` with values in `N` on the even bimodules `L u`
(`Subfactor.BimodForm`, `N` being a C⋆-algebra with the operator norm and the adjoint of
operators) such that

* `L` is a tensor functor and an equivalence of categories;
* `L` sends daggers to adjoints: `⟨L (g†) y, x⟩ = ⟨y, L g x⟩`;
* the structure maps `L u ⊗ L v ⟶ L (u ⊗ v)` are isometric for the inner product
  `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩` of a tensor product over `N`, and the structure map
  `N ⟶ L 𝟙` is isometric for the inner product `⟨a, b⟩ = a⋆ b` of `N`;
* every even bimodule `X` with every inner product `ψ` on it is isometrically isomorphic to some
  `L u` with `φ u`: there is an isomorphism of bimodules `i : L u ≅ X` with
  `⟨i x, i y⟩ = ⟨x, y⟩`.

The even part is a category of algebraic bimodules, and adjoints of maps are no part of it. An
even bimodule with an inner product with values in `N` and a finite frame is the module of
bounded vectors of a Hilbert bimodule, with the scalar product `τ ⟨x, y⟩` for the trace `τ` of
`N`; on the bimodule `M` the inner product of the subfactor is `⟨x, y⟩ = E (x⋆ y)` for the
conditional expectation `E` of `M` onto `N` that preserves the trace. The even bimodules with an
inner product, with all maps of bimodules and their adjoints, form the unitary tensor category
of the Hilbert bimodules generated by `M`, and the conditions say that `u ↦ (L u, φ u)` is a
unitary monoidal equivalence of `U` with that category: a functor of categories with daggers,
with unitary structure maps, full, faithful and surjective on objects up to unitary
isomorphisms.

See more: standard textbooks
Convention: the target is the even part with inner products with values in N on its bimodules as Hilbert space structures; the inner products on the functor's values are data, none is singled out on an even bimodule, and every inner product on every even bimodule is reached up to isometric isomorphism. -/
structure EvenPart.UnitaryMonoidalEquivalence (U : Type u₁) [Category.{v₁} U] [Preadditive U]
    [Linear ℂ U] [MonoidalCategory U] [TensorCat.DaggerCategory U] (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) where
  /-- The functor from `U` to the even part. -/
  functor : U ⥤ EvenPart N M hN hM hNM hfin
  /-- The monoidal structure of the functor. -/
  [monoidal : functor.Monoidal]
  /-- The inner products with values in `N` on the values of the functor. -/
  form : ∀ u : U, @BimodForm _ (comapCStarAlgebra N M) (functor.obj u).obj.toModuleCat
  /-- The functor with these inner products is a unitary monoidal equivalence onto the even
  bimodules with their inner products. -/
  isUnitaryBimodEquivalence : @IsUnitaryBimodEquivalence _ _ _ (comapStarRing N M) U _ _ _ _ _
    (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) _ functor monoidal form

/-- The functor of a unitary monoidal equivalence onto the even part of a subfactor is
monoidal. -/
instance EvenPart.UnitaryMonoidalEquivalence.instMonoidal {U : Type u₁} [Category.{v₁} U]
    [Preadditive U] [Linear ℂ U] [MonoidalCategory U] [TensorCat.DaggerCategory U]
    {N M : VonNeumannAlgebra H} {hN : N.IsIIOneFactor} {hM : M.IsIIOneFactor} {hNM : N ≤ M}
    {hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤}
    (E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) : E.functor.Monoidal :=
  E.monoidal

end Subfactor

end Subfactor
