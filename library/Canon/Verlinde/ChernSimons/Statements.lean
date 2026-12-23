/-
The Chern–Simons theory of Reshetikhin and Turaev and the Verlinde theory: statement.
-/
import Canon.Bordism.CircleReduction
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.ReshetikhinTuraev.Invariant
import Canon.ReshetikhinTuraev.StateSpace
import Canon.RootSystem.Highest
import Canon.Surface.Basic
import Canon.TensorCat.Grothendieck
import Canon.TensorCat.Modular
import Canon.Tilting.QuantumGroupRibbon
import Canon.Verlinde.Basic
import Canon.Verlinde.Theory

/-!
# The Chern–Simons theory of Reshetikhin and Turaev

* The modular category of a simple Lie algebra at a level `k`, the category of the quantum group
  at a root of unity (the tilting modules modulo the negligible morphisms), gives a topological
  quantum field theory of dimension three on extended surfaces and extended bordisms, whose
  vector spaces are the state spaces of the category and whose numbers are its
  Reshetikhin–Turaev invariants.  The dimensions of its vector spaces are the Verlinde numbers,
  and its reduction along the circle is the two-dimensional theory of the Verlinde ring, which
  is also that of the Grothendieck ring of the category.
-/

open QuantumGroup CategoryTheory MonoidalCategory BordismB
open scoped Manifold ContDiff TensorProduct

namespace Verlinde

/-- **The Chern–Simons theory of Reshetikhin and Turaev.**  Let `C` be the Cartan datum of a simple
Lie algebra, with lacing number `m`, dual Coxeter number `h^∨` and Cartan matrix of determinant
`D`, let `k ≥ 0` be a level, `q = exp(π i / (m (k + h^∨)))` and `s = exp(π i / (m (k + h^∨) D))`,
so that `q = s ^ D`.

*The modular category.*  Let `Q` be the category of the quantum group at `q`, the tilting modules
of the restricted quantum group modulo the negligible morphisms.  `Q` has a braiding and a twist
`θ` that are those of the R-matrix, where `q^(x, y)` is read as `s ^ (D (x, y))`, and it has
duals and finite direct sums; with these, `Q` is a modular category, with finitely many classes
of simple objects, and the sum `w` of the squares of the dimensions of its simple objects is a
positive real number.

*The theory.*  There are complex vector spaces `V(S)` of finite dimension, one for every
extended surface `S`, and a topological quantum field theory `Z` on extended surfaces with these
state spaces, with the following properties.  The number `Z(X)` of a closed `X`, an extended
bordism from the empty extended surface to itself, is the image of `1` under
`ℂ ≅ V(∅) → V(∅) ≅ ℂ`.

* The theory comes from the construction of Reshetikhin and Turaev for `Q`, in its vector
  spaces, in its numbers, in its linear maps and, in the last item, in the algebra of its
  reduction along the circle.  If the surface of `S` has genus `g`, then `V(S)` is isomorphic
  to the state space of genus `g` of `Q`, the space of the morphisms from the unit object to
  the `g`-th tensor power of `H = ⨁ X ⊗ X*`, the sum over the classes of simple objects of
  `Q`.  For every closed `X` of weight `0` the number `Z(X)` is the Reshetikhin–Turaev
  invariant of the 3-manifold of `X` for the category `Q` and the square root `√w`.  The map
  of every extended bordism `X` from `S` to `S'` has such invariants as its matrix
  coefficients: for extended bordisms `Y` from the empty surface to `S` and `Y'` from `S'` to
  the empty surface, the number `Z(Y') (Z(X) (Z(Y) 1))` is the Reshetikhin–Turaev invariant,
  for `Q` and `√w`, of the closed 3-manifold glued from `Y`, `X` and `Y'`, if the gluing has
  weight `0`.
* If the surface of `S` has genus `g`, then the dimension of `V(S)` is the Verlinde number `N_g`
  of `C` at level `k`, and so is the number `Z(X)` of every closed `X` of weight `0` whose
  3-manifold is homeomorphic to the product of this surface with the circle.
* The reduction of `Z` along the circle, the theory `Y ↦ Z(Y × S¹)` of dimension two, is the
  Verlinde theory: `Z` has a reduction `R` along the circle which is the Verlinde theory of `C`
  at level `k`, the two-dimensional theory of the commutative Frobenius algebra `Ver_k ⊗ ℂ`,
  the Verlinde ring with complex coefficients and its Frobenius trace.  The value `R(S¹)`, with
  the product, the unit and the trace that `R` induces, is also isomorphic to the
  complexification of the Grothendieck ring of `Q`, with its product and its unit, the trace of
  the class of an object `X` of `Q` being the dimension of the space of the morphisms from the
  unit object to `X`, the multiplicity of the unit object in `X`.

Catalogue: qt-thm-reshetikhin-turaev-construction-of-chern-simons-theory
Convention: the group enters by the Cartan datum of its Lie algebra; extended surfaces and bordisms (Lagrangian subspace, integer weight) fix the framing anomaly, via representatives as in `BordismB.ExtendedTQFTB`; the circle is the second factor; the R-matrix is taken with the root `s` of `q`.
First proved or stated (we believe): Witten (1989), Quantum field theory and the Jones polynomial [proposal]; Reshetikhin, Turaev (1991), Invariants of 3-manifolds via link polynomials and quantum groups [sl2]; Turaev (1994), Quantum Invariants of Knots and 3-Manifolds [field theory of a modular category]. -/
theorem exists_chernSimons_tqft {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index))) :
    ∃ (_ : BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index)))
      (_ : RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index)))
      (_ : Limits.HasFiniteBiproducts (Tilting.quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
        𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))),
      Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ ∧
      TensorCat.IsModular ℂ θ ∧
      ∃ (_ : Finite (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index))))
        (w : ℝ), 0 < w ∧
        (w : ℂ) = TensorCat.premodularDim ℂ θ ∧
        ∃ (V : ExtendedSurface → ModuleCat.{0} ℂ) (Z : ExtendedTQFTB fun S => V S),
          (∀ S : ExtendedSurface, Module.Finite ℂ (V S)) ∧
          (∀ (g : ℕ) (S : ExtendedSurface), Surface.IsOfType S.surface.carrier g 0 0 →
            Nonempty (V S ≃ₗ[ℂ] ReshetikhinTuraev.stateSpace ℂ
              (Tilting.quantumGroupCategory C (s ^ C.index)) g)) ∧
          (∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, X.weight = 0 →
            ReshetikhinTuraev.IsInvariant ℂ θ ((√w : ℝ) : ℂ) X.toBordismB.carrier
              X.toBordismB.orientation
              (Z.unit (Z.map X (Z.unit.symm 1)))) ∧
          (∀ (S S' : ExtendedSurface) (Y : ExtendedBordismB ExtendedSurface.empty S)
              (X : ExtendedBordismB S S') (Y' : ExtendedBordismB S' ExtendedSurface.empty)
              (W₁ : ExtendedBordismB ExtendedSurface.empty S')
              (W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
              (j₁ : Y.toBordismB.carrier → W₁.toBordismB.carrier)
              (j₂ : X.toBordismB.carrier → W₁.toBordismB.carrier)
              (j₃ : W₁.toBordismB.carrier → W.toBordismB.carrier)
              (j₄ : Y'.toBordismB.carrier → W.toBordismB.carrier),
            Y.IsGluing X W₁ j₁ j₂ → W₁.IsGluing Y' W j₃ j₄ → W.weight = 0 →
            ReshetikhinTuraev.IsInvariant ℂ θ ((√w : ℝ) : ℂ) W.toBordismB.carrier
              W.toBordismB.orientation
              (Z.unit (Z.map Y' (Z.map X (Z.map Y (Z.unit.symm 1)))))) ∧
          (∀ (g : ℕ) (S : ExtendedSurface), Surface.IsOfType S.surface.carrier g 0 0 →
            (Module.finrank ℂ (V S) : ℂ) = number C k g ∧
            ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, X.weight = 0 →
              Nonempty (X.toBordismB.carrier ≃ₜ S.surface.carrier × Circle) →
              Z.unit (Z.map X (Z.unit.symm 1)) = number C k g) ∧
          ∃ R : TQFT 1 (ModuleCat.{0} ℂ), Z.IsCircleReduction R ∧ IsVerlindeTheory C k R ∧
            ∃ γ : ℂ ⊗[ℤ] TensorCat.GrothendieckRing
                (Tilting.quantumGroupCategory C (s ^ C.index)) ≃ₗ[ℂ] R.obj circle,
              γ (1 ⊗ₜ 1) = R.circleUnit 1 ∧
              (∀ a b : TensorCat.GrothendieckRing (Tilting.quantumGroupCategory C (s ^ C.index)),
                γ (1 ⊗ₜ (a * b)) = R.circleMul (γ (1 ⊗ₜ a) ⊗ₜ γ (1 ⊗ₜ b))) ∧
              ∀ X : Tilting.quantumGroupCategory C (s ^ C.index),
                R.circleCounit (γ (1 ⊗ₜ TensorCat.GrothendieckRing.mk X)) =
                  (Module.finrank ℂ (𝟙_ (Tilting.quantumGroupCategory C (s ^ C.index)) ⟶ X) : ℂ) :=
  sorry

end Verlinde
