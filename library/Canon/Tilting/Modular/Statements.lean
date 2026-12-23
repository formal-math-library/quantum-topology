import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.Tilting.Category
import Canon.Tilting.RibbonStructure
import Canon.RootSystem.Highest
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.Modular
import Canon.TensorCat.GlobalDim

/-!
# Tilting modules at roots of unity: modularity of the semisimple quotient

The quotient of the category of tilting modules of the restricted quantum group of a simple Lie
algebra at the root of unity `q = exp(πi/(dκ))` by the negligible morphisms is a modular tensor
category, and its fusion coefficients are given by the Verlinde formula.

As in `Canon.Tilting.Category.Statements`, the first two assertions of the statement are that the
tilting modules are closed under duals and under tensor products and contain the unit; with the
pivotal element `K_{2ρ}` of the quantum group they make the tilting modules a pivotal monoidal
category.  The next two give a braiding of this category and an automorphism of its identity
functor that are its ribbon structure, `Tilting.IsRibbonStructure`: the braiding of the R-matrix
and the twist made from it.  The quotient carries the images of all these structures.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **Modularity of the tilting modules modulo negligible morphisms, and the Verlinde formula.**
Let `C` be the Cartan datum of a simple Lie algebra with lacing number `d`, let `f` be the
determinant of its Cartan matrix, let `κ` be an integer at least the dual Coxeter number, and let
`s = exp(πi/(dκf))`, so that `q = s ^ f = exp(πi/(dκ))` and `q^(x, y) = exp(πi (x, y)/(dκ))`
for weights `x`, `y`.  Then the tilting modules of the restricted quantum group at `q` form a
pivotal monoidal category, and this category has a braiding and a twist that are its ribbon
structure, the one given by the R-matrix.
With the induced braiding, duals, pivotal structure and twist, the quotient by the tensor ideal
of negligible morphisms is a spherical fusion category over `ℂ` and a modular category: the twist
is a ribbon structure, there are finitely many classes of simple objects and the S-matrix `S` is
non-degenerate.
Moreover, for `D` a square root of the global dimension of the quotient, the fusion coefficients
satisfy the Verlinde formula `N_{ab}^c = ∑ m, (S_{am}/D) (S_{bm}/D) (S_{c* m}/D) / (S_{0m}/D)`,
the sum over the classes of simple objects, `0` the class of the unit and `c*` the class dual to
`c`.

Catalogue: qt-thm-newst-144
Convention: `q^x` is `s ^ (f x)`, `s = exp(πi/(dκf))`; `d`, `κ`, `f` are positive; the ribbon structure of the tilting modules is `Tilting.IsRibbonStructure`: the braiding and the twist of the R-matrix; the classes are finitely many, `D` and `S_{0m}` are not zero: no default of `finsum` or division is reached.
First proved or stated (we believe): Andersen, Paradowski (1995), Fusion categories arising from semisimple Lie algebras [semisimple quotient, root-lattice weights]; Kirillov (1996), On an inner product in modular tensor categories [non-degenerate S-matrix, all weights]; Sawin (2003), Quantum groups at roots of unity and modularity [semisimple quotient for all weights, modularity]. -/
theorem isModular_quotient_negligible (hC : C.IsSimple) (κ : ℕ) (hκ : C.dualCoxeterNumber ≤ κ)
    (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ))
      (_ : (isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (isTilting C (s ^ C.index)).FullSubcategory),
      IsRibbonStructure C s (fun X Y => β_ X Y) θ ∧
      ∃ _ : TensorCat.IsFusion ℂ
          (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient,
        IsSpherical
          (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient ∧
        TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId
          (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ) ∧
        ∀ D : ℂ, D ^ 2 = TensorCat.globalDim ℂ
            (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient →
          ∀ a b c : TensorCat.SimpleClass
              (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient,
            (TensorCat.fusionCoeff ℂ a.out b.out c.out : ℂ) =
              ∑ᶠ m : TensorCat.SimpleClass
                  (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient,
                TensorCat.sMatrix ℂ (TensorIdeal.Quotient.natIsoId
                    (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ)
                    a m / D *
                  (TensorCat.sMatrix ℂ (TensorIdeal.Quotient.natIsoId
                    (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ)
                    b m / D) *
                  (TensorCat.sMatrix ℂ (TensorIdeal.Quotient.natIsoId
                    (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ)
                    (TensorCat.SimpleClass.dual ℂ c) m / D) /
                  (TensorCat.sMatrix ℂ (TensorIdeal.Quotient.natIsoId
                    (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ)
                    (TensorCat.SimpleClass.unit ℂ (TensorIdeal.negligible ℂ
                      (isTilting C (s ^ C.index)).FullSubcategory).Quotient) m / D) :=
  sorry

end Tilting
