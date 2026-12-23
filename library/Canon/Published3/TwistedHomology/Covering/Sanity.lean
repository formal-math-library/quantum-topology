/-
Tests of the isomorphisms between the twisted chains of a space and of a covering space.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Homology
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Published3.TwistedHomology.Covering

/-!
# Twisted chains of a covering space, tested

* The values on the classes of simplices of the universal covers.
* The homology of the covering space with local coefficients.
* The equality of twisted Alexander polynomials of a space and of a covering space.
-/

noncomputable section

namespace Published3.CoveringChainsSanity

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology Published3.TwistedHomology
open scoped LaurentPolynomial TensorProduct

section General

variable {k X Y : Type u} [CommRing k] [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}
  (cov : IsCoveringMap q) (y₀ : Y)

/-- The class of `(σ, c) ⊗ a` goes to the class of `(q ∘ σ, q ∘ c) ⊗ a`. -/
theorem coveringTwistedChainsIso_twistedChain (T : Subgroup (FundamentalGroup Y y₀))
    (A : Rep.{u} k (T.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀))) (n : ℕ)
    (s : LiftedSimplex Y y₀ (op ⦋n⦌)) (a : A.V) :
    (coveringTwistedChainsIso cov y₀ T A).hom.f n (twistedChain
        (Rep.res ((FundamentalGroup.map ⟨q, cov.continuous⟩ y₀).subgroupMap T) A)
        (liftedSimplicesAction Y y₀ ⋙ Action.res (Type u) T.subtype) n s a) =
      twistedChain A (liftedSimplicesAction X (q y₀) ⋙
        Action.res (Type u) (T.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)).subtype) n
        (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨q, cov.continuous⟩)).app (op ⦋n⦌) s.simplex,
          s.lift.map ⟨q, cov.continuous⟩⟩ : LiftedSimplex X (q y₀) (op ⦋n⦌)) a :=
  twistedChainsMap_f_twistedChain _ _ _ n _ _

/-- **Local coefficients.**  For a representation `A` of the fundamental group of `X` the homology
of the covering space `Y` with local coefficients in `A` is the homology of the chains of the
universal cover of `X` twisted by `A` for the action of the subgroup `q_*(π₁(Y))`. -/
theorem nonempty_localCoefficientHomology_iso (A : Rep.{u} k (FundamentalGroup X (q y₀))) (n : ℕ) :
    Nonempty (localCoefficientHomology k Y y₀
        (Rep.res (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀) A) n ≅
      (twistedChains
        (Rep.res (Subgroup.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀) ⊤).subtype A)
        (liftedSimplicesAction X (q y₀) ⋙ Action.res (Type u)
          (Subgroup.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀) ⊤).subtype)).homology n) := by
  let f := FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y₀
  let B := Rep.res (Subgroup.map f ⊤).subtype A
  let i : Rep.res (f.subgroupMap ⊤) B ⟶
      Rep.res (⊤ : Subgroup (FundamentalGroup Y y₀)).subtype (Rep.res f A) := 𝟙 _
  have : IsIso (twistedChainsMap (L := liftedSimplicesAction Y y₀ ⋙ Action.res (Type u) _)
      (M := liftedSimplicesAction Y y₀) (⊤ : Subgroup (FundamentalGroup Y y₀)).subtype (𝟙 _) i) :=
    isIso_twistedChainsMap (fun g => ⟨⟨g, trivial⟩, rfl⟩) (fun _ => Function.bijective_id)
      Function.bijective_id
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((asIso (twistedChainsMap (L := liftedSimplicesAction Y y₀ ⋙ Action.res (Type u) _)
      (M := liftedSimplicesAction Y y₀) (⊤ : Subgroup (FundamentalGroup Y y₀)).subtype (𝟙 _)
        i)).symm ≪≫ coveringTwistedChainsIso cov y₀ ⊤ B)⟩

end General

section Coset

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}
  (cov : IsCoveringMap q) (y₀ : Y) (H : Subgroup (FundamentalGroup Y y₀))
  (φ : FundamentalGroup X (q y₀) →* Multiplicative ℤ) (R : Type) [CommRing R]

/-- The class of `(σ, c) ⊗ (p ⊗ g H)` goes to the class of `(q ∘ σ, q ∘ c) ⊗ (p ⊗ q_*(g) q_*(H))`.
-/
theorem coveringCosetChainsIso_twistedChain (n : ℕ) (s : LiftedSimplex Y y₀ (op ⦋n⦌))
    (p : R[T;T⁻¹]) (g : FundamentalGroup Y y₀) :
    (coveringCosetChainsIso cov y₀ H φ R).hom.f n (twistedChain
        (cosetCoefficients H (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)) R)
        (liftedSimplicesAction Y y₀) n s (p ⊗ₜ[R] MonoidAlgebra.single (QuotientGroup.mk g) 1)) =
      twistedChain (cosetCoefficients (H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)) φ R)
        (liftedSimplicesAction X (q y₀)) n
        (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨q, cov.continuous⟩)).app (op ⦋n⦌) s.simplex,
          s.lift.map ⟨q, cov.continuous⟩⟩ : LiftedSimplex X (q y₀) (op ⦋n⦌))
        (p ⊗ₜ[R] MonoidAlgebra.single
          (QuotientGroup.mk (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀ g)) 1) := by
  refine (twistedChainsMap_f_twistedChain _ _ _ n _ _).trans ?_
  exact congrArg _ (cosetCoefficientsLinearMap_tmul _ H R p g)

/-- The isomorphism of twisted Alexander modules sends the class of a cycle to the class of its
image under the isomorphism of chains. -/
theorem coveringCosetModuleEquiv_homologyπ (i : ℕ)
    (z : (twistedChains
      (cosetCoefficients H (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)) R)
      (liftedSimplicesAction Y y₀)).cycles i) :
    coveringCosetModuleEquiv cov y₀ H φ R i (((twistedChains
      (cosetCoefficients H (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)) R)
      (liftedSimplicesAction Y y₀)).homologyπ i).hom z) =
      ((twistedChains
        (cosetCoefficients (H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)) φ R)
        (liftedSimplicesAction X (q y₀))).homologyπ i).hom
        ((HomologicalComplex.cyclesMap (coveringCosetChainsIso cov y₀ H φ R).hom i).hom z) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (coveringCosetChainsIso cov y₀ H φ R).hom i) z

-- The modules in the definition of the polynomials are compared with the homology of the chains.
set_option maxHeartbeats 4000000 in
/-- **The covering formula for twisted Alexander polynomials.**  The `i`-th twisted Alexander
polynomials of the covering space `Y` for the cosets of `H` and the pullback of `φ` are the `i`-th
twisted Alexander polynomials of `X` for the cosets of `q_*(H)` and `φ`. -/
theorem isTwistedAlexanderPolynomial_iff (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀))
        (Representation.ofMulAction R (FundamentalGroup Y y₀) (FundamentalGroup Y y₀ ⧸ H)) i Δ ↔
      IsTwistedAlexanderPolynomial φ (Representation.ofMulAction R (FundamentalGroup X (q y₀))
        (FundamentalGroup X (q y₀) ⧸ H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀))) i Δ := by
  have e : ∀ (χ : FundamentalGroup X (q y₀) →* Multiplicative ℤ)
      (ψ : FundamentalGroup Y y₀ →* Multiplicative ℤ),
      ψ = χ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀) →
      ((twistedChains (cosetCoefficients H ψ R) (liftedSimplicesAction Y y₀)).homology i
        ≃ₗ[R[T;T⁻¹]]
      (twistedChains
        (cosetCoefficients (H.map (FundamentalGroup.map ⟨q, cov.continuous⟩ y₀)) χ R)
        (liftedSimplicesAction X (q y₀))).homology i) := by
    intro χ ψ hψ
    subst hψ
    exact coveringCosetModuleEquiv cov y₀ H χ R i
  refine ⟨fun h => Module.IsOrderB.map_linearEquiv (e _ _ ?_) h,
    fun h => Module.IsOrderB.map_linearEquiv (e _ _ ?_).symm h⟩
  · exact MonoidHom.ext fun _ => rfl
  · exact MonoidHom.ext fun _ => rfl

end Coset

end Published3.CoveringChainsSanity

end
