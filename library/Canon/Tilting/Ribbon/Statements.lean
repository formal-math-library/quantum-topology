import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Canon.Tilting.Category
import Canon.QuantumGroup.RestrictedBraiding
import Canon.RootSystem.ReducedWord
import Canon.TensorCat.Ribbon

/-!
# Tilting modules at roots of unity form a ribbon category

The tilting modules of the restricted quantum group of a simple Lie algebra at a complex root of
unity other than `1` and `-1` contain the trivial module and are closed under tensor products
and duals, and the R-matrix and the ribbon element of the quantum group make them a ribbon
category.

The root of unity is written `q = s ^ D`, with `D` the determinant of the Cartan matrix, and the
scalars `q^(x, y)` of the R-matrix and of the ribbon element, for weights `x` and `y`, are the
integer powers `s ^ (D (x, y))`.  The least positive integer `L` with `L (x, y)` an integer for
all weights divides `D`, and `s ^ (D (x, y)) = (s ^ (D / L)) ^ (L (x, y))`; every `L`-th root of
`q` is `s ^ (D / L)` for some `D`-th root `s` of `q`.  So the choice of `s` is the choice of an
`L`-th root of `q` together with a root of that root on which nothing depends.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **Tilting modules form a ribbon category.** Let `C` be the Cartan datum of a simple Lie
algebra, with the short roots of square length `2`, let `s` be a nonzero complex number and `D`
the determinant of the Cartan matrix, and suppose that `q = s ^ D` is a root of unity other than
`1` and `-1`.  Among the finite-dimensional representations of the restricted quantum group at
`q`, the tilting modules are closed under duals, contain the trivial representation and are
closed under tensor products; so they form a monoidal category with duals.  This category has a
braiding and an automorphism `θ` of its identity functor such that, along every reduced word of
the longest element of the Weyl group, the braiding of two tilting modules is the action of the
R-matrix followed by the exchange of the factors and the component of `θ` at a tilting module is
the action of the inverse of the ribbon element, with `q^(x, y)` read as `s ^ (D (x, y))`; and
`θ` is a ribbon structure: a twist compatible with duals.

Catalogue: qt-thm-tilting-modules-form-a-ribbon-category
Convention: `s` is a root of `q` of order `D`, a multiple of the source's `L`: every `L`-th root of `q` is `s ^ (D / L)` for such an `s`, and `s ^ (D (x, y))` is its power of exponent `L (x, y)`; a simple Lie algebra has reduced words of the longest element, so the formulas fix the braiding and `θ`.
First proved or stated (we believe): Paradowski (1994), Filtrations of modules over the quantum algebra [closure under tensor products]; Kirillov (1996), On an inner product in modular tensor categories [ribbon category of tilting modules]; Sawin (2003), Quantum groups at roots of unity and modularity [general roots of unity]. -/
theorem exists_braidedCategory_isRibbon (hC : C.IsSimple) (s : ℂˣ)
    (hq : IsOfFinOrder (s ^ C.index)) (hq1 : s ^ C.index ≠ 1) (hq2 : s ^ C.index ≠ -1) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ))
      (_ : (isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (isTilting C (s ^ C.index)).FullSubcategory),
      (∀ w, C.IsLongestWord w → ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
        (∀ t : TensorProduct ℂ X.obj.V Y.obj.V,
          (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t) ∧
        ∀ x : X.obj.V, (θ.hom.app X).hom x = RestrictedUq.twist C s X.obj.ρ w x) ∧
      TensorCat.IsRibbon θ :=
  sorry

end Tilting
