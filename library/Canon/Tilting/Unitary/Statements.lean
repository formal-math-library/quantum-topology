/-
The positive forms and the C*-structure of the category of a quantum group at exp(πi/l).
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Tilting.Category
import Canon.RootSystem.Highest
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.Unitary
import Canon.TensorCat.UnitaryDimension
import Canon.TensorCat.UnitarySpherical
import Canon.TensorCat.Modular
import Canon.TensorCat.QuotientBraided
import Canon.Tilting.RibbonStructure
import Canon.RootSystem.Alcove
import Canon.RootSystem.LevelWeights

/-!
# Quantum group categories at `exp(πi/l)` are unitary

The quotient of the tilting modules of the restricted quantum group of a simple Lie algebra at
`q = exp(πi/l)` by the negligible morphisms has adjoints of morphisms for which the quantum trace
gives positive definite Hermitian forms; on an equivalent strict category the adjoint respects the
tensor product, so that the quotient is a C*-fusion category.  With the braiding and the twist of
the R-matrix it is a unitary modular category.

As in `Canon.Tilting.Category.Statements`, each statement begins by asserting that the tilting
modules are closed under duals and under tensor products and contain the unit.  They then form a
pivotal monoidal category with the pivotal structure of `K_{2ρ}`, whose right trace of an
endomorphism `e` is `Tr (K_{2ρ} e)`.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **Positivity of the Hermitian forms on the morphisms of `C(g, q, l)` at `q = exp(πi/l)`.**
Let `C` be the Cartan datum of a simple Lie algebra, short roots of square length `2`, with lacing
number `d`, and let `l` be a positive multiple of `d` with `l / d` at least the dual Coxeter number.
Let `Q` be the quotient of the tilting modules at `q = exp(πi/l)` by the morphisms `f : X ⟶ Y`
with `Tr_q (f ≫ h) = 0` for all `h : Y ⟶ X`, which form a tensor ideal.  Then `Q` has a dagger, an
involutive conjugate-linear map on morphisms which reverses composition, such that for all objects
the form `⟨f, h⟩ = Tr_q (f ≫ h†)` on their morphisms is Hermitian and positive definite.

Catalogue: qt-thm-w-positivity-of-the-hermitian-forms-on-morphisms-o
Convention: a trace is a morphism of the unit object, read as a complex number `a` through `a • 𝟙`; `Tr_q` is the trace of the pivotal structure of `K_{2ρ}` which closes the strand on the right, `e ↦ Tr (K_{2ρ} e)`.
First proved or stated (we believe): Kirillov (1996), On an inner product in modular tensor categories [*-operation, positivity conjectured]; Wenzl (1998), C* tensor categories from quantum groups [all Lie types]; Xu (1998), Standard λ-lattices from quantum groups [independently, except F4 and E8]. -/
theorem exists_dagger_forms_positive (hC : C.IsSimple) (l : ℕ) (hd : C.lacingNumber ∣ l)
    (hl : C.dualCoxeterNumber ≤ l / C.lacingNumber) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / l)) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C q M → isTilting C q Mᘁ))
      (_ : (isTilting C q).IsMonoidal),
      (∀ (X Y : (isTilting C q).FullSubcategory) (f : X ⟶ Y),
        f ∈ (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).hom X Y ↔
          ∀ h : Y ⟶ X, PivotalCategoryB.rightTrace (f ≫ h) = 0) ∧
      ∃ _ : TensorCat.DaggerCategory
          (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).Quotient,
        ∀ X Y : (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).Quotient,
          (∀ f h : X ⟶ Y, ∃ a : ℂ,
            PivotalCategoryB.rightTrace (f ≫ TensorCat.DaggerCategory.dagger h) = a • 𝟙 _ ∧
            PivotalCategoryB.rightTrace (h ≫ TensorCat.DaggerCategory.dagger f) =
              starRingEnd ℂ a • 𝟙 _) ∧
          ∀ f : X ⟶ Y, f ≠ 0 → ∃ r : ℝ, 0 < r ∧
            PivotalCategoryB.rightTrace (f ≫ TensorCat.DaggerCategory.dagger f) = (r : ℂ) • 𝟙 _ :=
  sorry

/-- **Quantum group fusion categories at `q = exp(πi/l)` are C*-fusion categories.**
Let `C` be the Cartan datum of a simple Lie algebra, short roots of square length `2`, with lacing
number `m`, and let `l` be a multiple of `m` with `l / m` greater than the dual Coxeter number.
At `q = exp(πi/l)` the negligible tilting morphisms, those `f : X ⟶ Y` with `Tr_q (f ≫ h) = 0` for
all `h : Y ⟶ X`, form a tensor ideal, whose quotient `Q` is a semisimple fusion category over `ℂ`.
`Q` is equivalent, as a `ℂ`-linear monoidal category, to a strict monoidal category `D` with a
dagger which makes it a unitary fusion category (adjoints respect identities, composition and
tensor products) and for which the forms `(f, h) ↦ Tr (f ≫ h†)` are Hermitian and positive
definite, the trace of `D` being that of `Q` transported along the equivalence.

Catalogue: qt-thm-w-quantum-group-fusion-categories-at-q-e-i-l-are-c
Convention: strict means that Mathlib's one-object bicategory of `D` is strict: tensoring of objects is associative and unital on the nose and the coherence isomorphisms are these equalities; transported trace: `e ↦ Tr_q` of the image of `e` under the inverse equivalence.
First proved or stated (we believe): Andersen, Paradowski (1995), Fusion categories arising from semisimple Lie algebras [fusion quotient]; Wenzl (1998), C* tensor categories from quantum groups [all Lie types]; Xu (1998), Standard λ-lattices from quantum groups [independently, except F4 and E8]. -/
theorem exists_strict_cstar_model (hC : C.IsSimple) (l : ℕ) (hd : C.lacingNumber ∣ l)
    (hl : C.dualCoxeterNumber < l / C.lacingNumber) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / l)) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C q M → isTilting C q Mᘁ))
      (_ : (isTilting C q).IsMonoidal),
      (∀ (X Y : (isTilting C q).FullSubcategory) (f : X ⟶ Y),
        f ∈ (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).hom X Y ↔
          ∀ h : Y ⟶ X, PivotalCategoryB.rightTrace (f ≫ h) = 0) ∧
      TensorCat.IsFusion ℂ (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).Quotient ∧
      ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
        (_ : MonoidalCategory D) (_ : Bicategory.Strict (MonoidalSingleObj D))
        (_ : TensorCat.IsFusion ℂ D) (_ : TensorCat.DaggerCategory D)
        (E : (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).Quotient ≌ D)
        (_ : E.functor.Monoidal),
        E.functor.Additive ∧ E.functor.Linear ℂ ∧ TensorCat.IsUnitaryFusion D ∧
        ∀ X Y : D,
          (∀ f h : X ⟶ Y, ∃ a : ℂ,
            PivotalCategoryB.rightTrace
              (E.inverse.map (f ≫ TensorCat.DaggerCategory.dagger h)) = a • 𝟙 _ ∧
            PivotalCategoryB.rightTrace
              (E.inverse.map (h ≫ TensorCat.DaggerCategory.dagger f)) =
                starRingEnd ℂ a • 𝟙 _) ∧
          ∀ f : X ⟶ Y, f ≠ 0 → ∃ r : ℝ, 0 < r ∧
            PivotalCategoryB.rightTrace
              (E.inverse.map (f ≫ TensorCat.DaggerCategory.dagger f)) = (r : ℂ) • 𝟙 _ :=
  sorry

/-- **Quantum group categories at `q = exp(πi/ℓ)` are unitary modular.**
Let `C` be the Cartan datum of a simple Lie algebra, short roots of square length `2`, with lacing
number `m`, let `ℓ` be a multiple of `m` with `ℓ / m` greater than the dual Coxeter number `h^∨`,
`k = ℓ / m - h^∨`, and let `s = exp(πi/(ℓ D))`, `D` the determinant of the Cartan matrix, so that
`q = s ^ D = exp(πi/ℓ)`.  The tilting modules at `q` form a ribbon category with the braiding of the
R-matrix and a twist `θ`, which is `q^(x, x + 2ρ)` on every simple tilting module of highest weight
`x`.  Their quotient `Q` by the tensor ideal of negligible morphisms is a fusion category, modular
with the braiding and the twist it inherits.  Its simple objects are the images `V_x` of the
indecomposable tilting modules of the highest weights `x` of the alcove at `ℓ`, which are the
dominant weights of level at most `k`; two images are isomorphic exactly when their weights are
equal, and the twist is `q^(x, x + 2ρ)` on `V_x`.

Finally `Q` is unitary modular, its objects being taken with a chosen presentation.  There are a
ribbon category `U` and a linear braided functor `F` from `U` to `Q` that is bijective on morphisms,
surjective on objects and strict monoidal (`Functor.Monoidal.IsStrict`) and preserves the twist and
the trace: `U` is `Q` with its objects allowed to repeat.  One dagger on `U` has all the required
properties.  It is the identity on objects and makes `U` a unitary modular category, in which the
twist is unitary and the trace of `f` followed by `f†` is a positive number for every morphism
`f ≠ 0`.  The dimension of every object for the ribbon structure is its unitary dimension
(`TensorCat.IsUnitaryDim`), a positive number unless the object is zero, and the pivotal structure
`u ∘ η` of the twist `η` of `U` is the canonical spherical structure of the unitary category
(`TensorCat.IsUnitarySphericalFusion`).

Catalogue: qt-thm-w-quantum-group-categories-at-q-exp-i-l-are-unitar
Convention: `q^(x, y) = exp(πi (x, y)/ℓ)`, short roots of square length `2`; a trace is read through `a • 𝟙`; S has the entries `Tr (c ∘ c)`; the dagger of `Q` is given on `U`, `Q` with objects allowed to repeat: on `Q` itself one respecting `⊗` would need a tensor product of modules to determine its factors.
First proved or stated (we believe): Turaev, Wenzl (1993), Quantum invariants of 3-manifolds associated with classical simple Lie algebras [modularity, classical types]; Wenzl (1998), C* tensor categories from quantum groups [unitarity, all Lie types]; Sawin (2006), Quantum groups at roots of unity and modularity [modularity, all types and weights]. -/
theorem exists_isUnitaryModular (hC : C.IsSimple) (l : ℕ) (hd : C.lacingNumber ∣ l)
    (hl : C.dualCoxeterNumber < l / C.lacingNumber) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (l * C.index))) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ))
      (_ : (isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (isTilting C (s ^ C.index)).FullSubcategory),
      IsRibbonStructure C s (fun X Y => β_ X Y) θ ∧ TensorCat.IsRibbon θ ∧
      (∀ (x : I → ℤ) (T : (isTilting C (s ^ C.index)).FullSubcategory), Simple T.obj →
        IsIndecomposableTilting C (s ^ C.index) x T.obj →
          θ.hom.app T =
            Complex.exp (Real.pi * Complex.I * (C.weightForm x (x + 2 • C.rho) : ℂ) / l) • 𝟙 T) ∧
      (∀ (X Y : (isTilting C (s ^ C.index)).FullSubcategory) (f : X ⟶ Y),
        f ∈ (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).hom X Y ↔
          ∀ h : Y ⟶ X, PivotalCategoryB.rightTrace (h ≫ f) = 0) ∧
      C.alcove l = C.levelWeights (l / C.lacingNumber - C.dualCoxeterNumber) ∧
      let N := TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory
      let V := N.quotientMonoidalFunctor.1.obj
      (∀ x ∈ C.alcove l,
        (∃ T : (isTilting C (s ^ C.index)).FullSubcategory,
          IsIndecomposableTilting C (s ^ C.index) x T.obj) ∧
        ∀ T : (isTilting C (s ^ C.index)).FullSubcategory,
          IsIndecomposableTilting C (s ^ C.index) x T.obj →
            Simple (V T) ∧
            (TensorIdeal.Quotient.natIsoId N θ).hom.app (V T) =
              Complex.exp (Real.pi * Complex.I * (C.weightForm x (x + 2 • C.rho) : ℂ) / l) •
                𝟙 (V T)) ∧
      (∀ x ∈ C.alcove l, ∀ y ∈ C.alcove l,
        ∀ T T' : (isTilting C (s ^ C.index)).FullSubcategory,
        IsIndecomposableTilting C (s ^ C.index) x T.obj →
        IsIndecomposableTilting C (s ^ C.index) y T'.obj →
        (Nonempty (V T ≅ V T') ↔
          x = y)) ∧
      (∀ X : N.Quotient, Simple X → ∃ x ∈ C.alcove l,
        ∃ T : (isTilting C (s ^ C.index)).FullSubcategory,
          IsIndecomposableTilting C (s ^ C.index) x T.obj ∧
          Nonempty (X ≅ V T)) ∧
      TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId N θ) ∧
      TensorCat.IsFusion ℂ N.Quotient ∧
      ∃ (U : Type 1) (_ : Category.{0} U) (_ : Preadditive U) (_ : Linear ℂ U)
        (_ : MonoidalCategory U) (_ : BraidedCategory U) (_ : RightRigidCategory U)
        (_ : PivotalCategoryB U) (_ : TensorCat.IsFusion ℂ U) (_ : TensorCat.DaggerCategory U)
        (η : 𝟭 U ≅ 𝟭 U) (F : U ⥤ N.Quotient) (_ : F.Braided),
        (F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧ Function.Surjective F.obj ∧
          Functor.Monoidal.IsStrict F ∧
          TensorCat.IsRibbonFunctor F η (TensorIdeal.Quotient.natIsoId N θ) ∧
          ∀ (X : U) (f : X ⟶ X) (a : ℂ), PivotalCategoryB.rightTrace f = a • 𝟙 (𝟙_ U) ↔
            PivotalCategoryB.rightTrace (F.map f) = a • 𝟙 (𝟙_ N.Quotient)) ∧
        TensorCat.IsUnitaryModular U ∧
        (∀ X : U, TensorCat.DaggerCategory.dagger (η.hom.app X) = η.inv.app X) ∧
        (∀ (X Y : U) (f : X ⟶ Y), f ≠ 0 → ∃ r : ℝ, 0 < r ∧
          PivotalCategoryB.rightTrace (f ≫ TensorCat.DaggerCategory.dagger f) =
            (r : ℂ) • 𝟙 (𝟙_ U)) ∧
        (∀ X : U, ∃ d : ℝ, (0 < d ∨ Limits.IsZero X) ∧ TensorCat.IsUnitaryDim X d ∧
          TensorCat.ribbonDim η X = (d : ℂ) • 𝟙 (𝟙_ U)) ∧
        TensorCat.IsUnitarySphericalFusion U ∧
        ∀ X : U, (PivotalCategoryB.pivotalIso X).hom =
          η.hom.app X ≫ TensorCat.drinfeldMorphism X :=
  sorry

end Tilting
