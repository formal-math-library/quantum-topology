import Canon.QuantumGroup.IdempotentedCanonical
import Canon.KLR.OrientedDatum
import Canon.KLR.IndecomposableProjective
import Canon.KacMoody.DividedPower
import Canon.KacMoody.IdempotentCompletion
import Canon.QuantumGroup.LusztigIntegralForm
import Canon.RootSystem.SimplyLaced
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# Canonical bases and indecomposable objects in simply laced type: statements

For a Cartan datum of type `A`, `D` or `E`, a field of characteristic zero and the polynomials
`Q i j` of an orientation of the Dynkin graph, the isomorphism `γ` from Lusztig's integral
form `A_f` to the Grothendieck group of the Khovanov–Lauda–Rouquier algebras sends the
canonical basis of `f` onto the classes of the self-dual indecomposable graded projective
modules, and the isomorphism `γ̇` from the integral form `AU̇` of the idempotented quantum group
to the Grothendieck group of the 2-category `U̇` sends the canonical basis of `U̇` onto the
classes of suitable grading shifts of the indecomposable 1-morphisms (Webster).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents CategoryTheory.Limits
open scoped DirectSum

namespace KacMoody

open KLRAlgebra QuantumGroup in
/-- **Webster's theorem on canonical bases in simply laced type.** Let `D` be an orientation
of a graph on the finite set `I` whose Cartan datum is of type `A`, `D`, `E` (simply laced of
finite type; the graph is a union of Dynkin graphs of these types), and let `k` be a field of characteristic zero. Let
`Q` be the matrix `orientedDatum` of the quiver of the orientation, which has one arrow from
`i` to `j` exactly when `D.Adj i j`: `Q i i = 0`, `Q i j = 1` off the edges and
`Q i j = ±(u - v)` on the edges, with the sign `-` on an arrow from `i` to `j`.

(1) There is a ring homomorphism `γ` from Lusztig's integral form `A_f` to the Grothendieck
ring `K₀(R) = ⨁_ν K₀(R(ν))`, linear over `ℤ[q, q⁻¹]` and sending each product of divided powers
to the class of its projective module, and `γ` is bijective. An element of `A_f` belongs to
the canonical basis of `f` exactly when `γ` sends it to the class of an indecomposable
finitely generated graded projective module that is self-dual; and every indecomposable
finitely generated graded projective module has exactly one grading shift that is self-dual.

(2) Let `X` be the weights, with simple roots `α i` and coroots `h i` pairing to the Cartan
matrix, and let `U` be the 2-category of Khovanov, Lauda and Rouquier for the same `Q`, with
bubble parameters `c` compatible with `Q`: adding `α j` to the weight changes the sign of
`c · i` when there is an arrow from `i` to `j` and leaves it unchanged otherwise. There are
bijective `ℤ[q, q⁻¹]`-linear maps `γ̇` from the spaces `1_μ (AU̇) 1_λ` to the morphisms from `λ`
to `μ` of the split Grothendieck category of `U̇` that send `1_λ` to `[1_λ]`, products to
composites and the divided powers `E_i^(a) 1_λ`, `F_i^(a) 1_λ` to the classes of the
divided-power 1-morphisms. Here `U̇` is `U.idempotentCompletion`, the idempotent completion
of the formal direct sums of shifted 1-morphisms of `U`. For every indecomposable 1-morphism
`P` of `U̇` there is exactly one
integer `s` such that the class of `P` is `γ̇(q ^ s b) = q ^ s γ̇(b)` for an element `b` of the
canonical basis of `U̇`, that is, such that the class of the grading shift `P{-s}` is the image
of an element of the canonical basis; and the image of every element of the canonical basis is
the class of an indecomposable 1-morphism, which is unique up to isomorphism.

Catalogue: qt-thm-newst-082
Convention: an orientation is a digraph with no two opposite arrows, read as a quiver, the Cartan datum that of its underlying graph; the class of a shift `P{t}` is `q ^ t` times that of `P`; bubble parameters are any units with `c (λ + α_j) i = t_ij c λ i`, `t_ij` the coefficient of `u ^ (-a_ij)` in `Q i j`.
First proved or stated (we believe): Varagnolo, Vasserot (2011), Canonical bases and KLR-algebras [positive half]; Rouquier (2012), Quiver Hecke algebras and 2-Lie algebras [positive half, independently]; Webster (2015), Canonical bases and higher representation theory [idempotented form]. -/
theorem canonicalBasis_classes_indecomposable {I : Type u} [Fintype I] [DecidableEq I]
    (D : Digraph I) [Fact (D.toSimpleGraphStrict = ⊥)]
    (hADE : (graphCartanDatum D.toSimpleGraphInclusive).IsADE)
    (k : Type w) [Field k] [CharZero k] {X : Type v} [AddCommGroup X] (α : I → X)
    (h : I → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = (graphCartanDatum D.toSimpleGraphInclusive).cartan i j)
    (c : X → I → kˣ)
    (hc : ∀ lam i j, i ≠ j → D.Adj i j → c (lam + α j) i = -c lam i)
    (hc' : ∀ lam i j, ¬ (i ≠ j ∧ D.Adj i j) → c (lam + α j) i = c lam i) :
    (∃ γ : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive) →+*
        grothendieckAlgebra (graphForm D.toSimpleGraphInclusive)
          (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
      (∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
        (y : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
          (RatFunc.X : RatFunc ℚ) •
            (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) →
        γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x) ∧
      (∀ (w : List (I × ℕ))
          (x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive)),
        (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
          (w.map fun p => dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta (graphCartanDatum D.toSimpleGraphInclusive) p.1) p.2).prod →
        γ x = K0.divClass (graphForm D.toSimpleGraphInclusive)
          (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) w) ∧
      Function.Bijective γ ∧
      (∀ x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
        (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) ∈
            LusztigAlgebraB.canonicalBasis (graphCartanDatum D.toSimpleGraphInclusive) ↔
          ∃ P : IndecomposableProjective (graphForm D.toSimpleGraphInclusive)
              (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
            P.IsSelfDualShift 0 ∧ γ x = P.k0) ∧
      ∀ P : IndecomposableProjective (graphForm D.toSimpleGraphInclusive)
          (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
        ∃! s : ℤ, P.IsSelfDualShift s) ∧
    (haveI : Fact (IsBubbleCompatible α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c) :=
      ⟨fun mu i => hc' mu i i fun e => e.1 rfl, fun mu i j hij => by
        classical
        rw [hα, coeff_single_orientedDatum_oriented D Fact.out hij, card_plift_prop]
        split <;> simp_all⟩
    letI := U.grading k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c
      (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out
    ∃ γ' : ∀ lam mu : X,
        AUdot.Hom (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk
            (U.obj k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c lam)) :
          SplitGrothendieck (Shifted (U k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c))) ⟶
            SplitGrothendieck.mk (Shifted.mk (U.obj k α h _ c mu))),
      (∀ lam : X, γ' lam lam (AUdot.one (graphCartanDatum D.toSimpleGraphInclusive) α h lam) =
        𝟙 _) ∧
      (∀ (lam mu nu : X) (x : AUdot.Hom (graphCartanDatum D.toSimpleGraphInclusive) α h mu nu)
          (y : AUdot.Hom (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu),
        γ' lam nu (AUdot.comp (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu nu x y) =
          γ' lam mu y ≫ γ' mu nu x) ∧
      (∀ (ε : ℤˣ) (i : I) (a : ℕ) (lam mu : X) (hw : lam + Udot.wtDiv α [(ε, i, a)] = mu),
        γ' lam mu (AUdot.divWord (graphCartanDatum D.toSimpleGraphInclusive) α h [(ε, i, a)]
            lam mu hw) =
          U.divClass k α h _ c (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out
            [(ε, i, a)] lam mu hw) ∧
      (∀ lam mu : X, Function.Bijective (γ' lam mu)) ∧
      (∀ (lam mu : X) (P : U.completedHom k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c
            (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out lam mu),
        Indecomposable P →
        ∃! s : ℤ, ∃ b ∈ AUdot.canonicalBasis (graphCartanDatum D.toSimpleGraphInclusive) α h
            lam mu,
          γ' lam mu ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • b) = KTheory.SplitK0.of P) ∧
      ∀ (lam mu : X),
        ∀ b ∈ AUdot.canonicalBasis (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu,
        ∃ P : U.completedHom k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c
            (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out lam mu,
          Indecomposable P ∧ γ' lam mu b = KTheory.SplitK0.of P ∧
          ∀ P' : U.completedHom k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c
            (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out lam mu, Indecomposable P' → γ' lam mu b = KTheory.SplitK0.of P' →
            Nonempty (P ≅ P')) :=
  sorry

end KacMoody
