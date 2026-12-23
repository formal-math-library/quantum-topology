/-
Proof of the theorem on canonical bases and indecomposable objects in simply laced type.
-/
import Canon.QuantumGroup.IdempotentedCanonical.Statements
import Canon.Bridge.Proofs.KacMoody.Canonical.ClassesOfEvaluations
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.LowestEvaluations
import Canon.Bridge.Proofs.KacMoody.Canonical.TensorPositive
import Canon.Lemmas.KacMoody.Canonical.Gamma.HalfBasis

/-!
# Canonical bases and indecomposable objects in simply laced type: proofs

Both parts of Webster's theorem are deduced from the positivity of the Khovanov–Lauda–Rouquier
algebras and of the tensor product algebras of an orientation of a Dynkin graph, and from the
action of the 2-category on modules over the tensor product algebras of two red strands.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents CategoryTheory.Limits
open scoped DirectSum

namespace KacMoody

open KLRAlgebra QuantumGroup in
/-- Webster's theorem on canonical bases in simply laced type.

Route: Webster, *Canonical bases and higher representation theory*. Part (1) is
`KLRAlgebra.exists_gamma_canonicalBasis`: the algebras of an orientation have positive frames, so
the self-dual shifts of indecomposable projectives are almost orthonormal and are the canonical
basis up to signs, which positivity fixes
(`QuantumGroup.LusztigAlgebraB.IsCanonicalBasisUpToSign.canonicalBasis_eq_of_positive`); that `γ` is
an isomorphism is the theorem of Khovanov and Lauda, `KLRAlgebra.exists_gamma_orientedDatum`. Part
(2) is `KacMoody.canonicalBasis_classes_indecomposable_of_evaluations`. That `γ̇` is an isomorphism,
which Webster cites, is `KacMoody.exists_bijective_linearMap_AUdot_oriented`. For each pair of
weights the self-dual shifts of indecomposable 1-morphisms are fixed by the bar involution, span,
and are almost orthonormal for Lusztig's form, which characterises the canonical basis of `U̇` up to
signs, by Lusztig (`QuantumGroup.AUdot.canonicalBasis_eq_range_of_positive`); the positivity of
products of divided powers (`KLRAlgebra.divMonomial_mem_positiveSpan`) fixes them. The graded
dimensions between words in the `F_i` come from the independence
`KacMoody.U.eq_zero_of_downLift_mem_divisible`. Positivity comes from the modules
`Canon.Stendhal.Components.exists_lowestModules` over the tensor product algebras of two large
highest weights, a lowest weight one first, on which the 2-morphisms act fully and in the limit
faithfully up to bubbles, and from their positive frames
`KLR.TensorProductAlgebra.hasPositiveFrame_degreePiece_oriented`. Departures: positivity does not
come from perverse sheaves on quiver varieties, but is proved algebraically over the reals
(`KLRAlgebra.hasPositiveFrame_real`) and carried to the given field
(`KLRAlgebra.hasPositiveFrame_of_hasPositiveFrame`), and the grading shifts are fixed by a
contravariant symmetry, `KacMoody.U.reflect`. -/
theorem canonicalBasis_classes_indecomposable_proved {I : Type u} [Fintype I] [DecidableEq I]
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
          (w.map fun p => QuantumGroup.dividedPowerB
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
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
            (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out lam mu,
              Indecomposable P' → γ' lam mu b = KTheory.SplitK0.of P' →
            Nonempty (P ≅ P')) := by
  have hfin := hADE.2
  have hF : Fact (IsBubbleCompatible α h
      (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c) :=
    ⟨fun mu i => hc' mu i i fun e => e.1 rfl, fun mu i j hij => by
      classical
      rw [hα, coeff_single_orientedDatum_oriented D Fact.out hij, card_plift_prop]
      split <;> simp_all⟩
  have hP := isParameterPolynomials_orientedDatum (k := k) D
  choose μ Λ hw M hkill hkill' hproj hfull hfaith using fun a : X =>
    Canon.Stendhal.Components.exists_lowestModules (c := c) hP hfin hα Fact.out Fact.out
      (orientedDatum_swap _) a
  exact ⟨exists_gamma_canonicalBasis D hfin k,
    canonicalBasis_classes_indecomposable_of_evaluations D hfin k α h hα c hc hc' (hF := hF)
      (fun a b => Canon.Stendhal.Components.evaluations
        (Canon.Stendhal.Components.linearIndependent_root hfin hα) (M a) (hkill a) (hkill' a)
        (hproj a)
        (fun m ν => KLR.TensorProductAlgebra.hasPositiveFrame_degreePiece_oriented D hfin k _ ν)
        hα Fact.out Fact.out (fun i j => orientedDatum_swap _ j i)
        (fun i j hij => isUnit_coeff_oriented D k hij) Filter.atTop
        (fun m f g n φ hφ => hfull a m b f g n φ hφ) (fun f g n => hfaith a b f g n))
      fun _ _ _ _ _ => rfl⟩

end KacMoody
