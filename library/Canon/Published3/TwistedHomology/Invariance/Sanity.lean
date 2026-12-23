/-
Tests of the invariance of homology with local coefficients.
-/
import Canon.Published3.TwistedHomology.Invariance
import Canon.Published3.TwistedHomology.Zero

/-!
# Invariance of homology with local coefficients, tested

* The isomorphisms are determined by their effect on simplices of the universal cover: any map of
  complexes that sends the class of `(σ, c) ⊗ a` to the class of `(σ, γ⁻¹ c) ⊗ a`, respectively of
  `(h ∘ σ, h ∘ c) ⊗ a`, induces them.
* In degree zero, where the homology is the module of coinvariants, they send the class of `a` to
  the class of `a`.
-/

noncomputable section

namespace Published3.InvarianceSanity

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology Published3.TwistedHomology

variable {k X Y : Type u} [CommRing k] [TopologicalSpace X] [TopologicalSpace Y]

/-- **The change of base point on simplices.**  A map of complexes that sends the class of
`(σ, c) ⊗ a` to the class of `(σ, γ⁻¹ c) ⊗ a` induces the isomorphism. -/
theorem basePointHomologyIso_hom_eq {x₀ x₁ : X} (γ : Path x₀ x₁)
    (A : Rep.{u} k (FundamentalGroup X x₁)) (n : ℕ)
    (f : twistedChains (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom A)
      (liftedSimplicesAction X x₀) ⟶ twistedChains A (liftedSimplicesAction X x₁))
    (hf : ∀ (m : ℕ) (s : LiftedSimplex X x₀ (op ⦋m⦌)) (a : A.V),
      f.f m (twistedChain (Rep.res _ A) (liftedSimplicesAction X x₀) m s a) =
        twistedChain A (liftedSimplicesAction X x₁) m
          (⟨s.simplex, (Path.Homotopic.Quotient.mk γ).symm.trans s.lift⟩ :
            LiftedSimplex X x₁ (op ⦋m⦌)) a) :
    (basePointHomologyIso γ A n).hom = HomologicalComplex.homologyMap f n := by
  have h : f = twistedChainsMap (B := A) _ (liftedSimplicesBasePointChange γ) (𝟙 _) :=
    HomologicalComplex.hom_ext _ _ fun m => twistedChains_hom_ext fun s a => (hf m s a).trans
      (twistedChainsMap_f_twistedChain (B := A) (M := liftedSimplicesAction X x₁) _
        (liftedSimplicesBasePointChange γ) (𝟙 _) m s a).symm
  rw [h]
  rfl

/-- **Homeomorphisms on simplices.**  A map of complexes that sends the class of `(σ, c) ⊗ a` to the
class of `(h ∘ σ, h ∘ c) ⊗ a` induces the isomorphism. -/
theorem homeomorphHomologyIso_hom_eq (h : X ≃ₜ Y) (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup Y (h x₀))) (n : ℕ)
    (f : twistedChains (Rep.res (FundamentalGroup.map (h : C(X, Y)) x₀) A)
      (liftedSimplicesAction X x₀) ⟶ twistedChains A (liftedSimplicesAction Y (h x₀)))
    (hf : ∀ (m : ℕ) (s : LiftedSimplex X x₀ (op ⦋m⦌)) (a : A.V),
      f.f m (twistedChain (Rep.res _ A) (liftedSimplicesAction X x₀) m s a) =
        twistedChain A (liftedSimplicesAction Y (h x₀)) m
          (⟨(TopCat.toSSet.map (TopCat.ofHom (h : C(X, Y)))).app (op ⦋m⦌) s.simplex,
            s.lift.map (h : C(X, Y))⟩ : LiftedSimplex Y (h x₀) (op ⦋m⦌)) a) :
    (homeomorphHomologyIso h x₀ A n).hom = HomologicalComplex.homologyMap f n := by
  have h : f = twistedChainsMap (B := A) _ (liftedSimplicesMap (h : C(X, Y)) x₀) (𝟙 _) :=
    HomologicalComplex.hom_ext _ _ fun m => twistedChains_hom_ext fun s a => (hf m s a).trans
      (twistedChainsMap_f_twistedChain (B := A) (M := liftedSimplicesAction Y (h x₀)) _
        (liftedSimplicesMap (h : C(X, Y)) x₀) (𝟙 _) m s a).symm
  rw [h]
  rfl

/-- **Degree zero, base points.**  The class of `a` in the coinvariants goes to the class of `a`. -/
theorem basePointHomologyIso_zero {x₀ x₁ : X} (γ : Path x₀ x₁)
    (A : Rep.{u} k (FundamentalGroup X x₁)) (a : A.V) :
    (basePointHomologyIso γ A 0).hom (coinvariantsEquivHomologyZero
        (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom A)
        (Representation.Coinvariants.mk _ a)) =
      coinvariantsEquivHomologyZero A (Representation.Coinvariants.mk A.ρ a) :=
  (homologyMap_zeroClass _ _).trans ((congrArg (zeroClass _)
    (twistedChainsMap_f_twistedChain (B := A) (M := liftedSimplicesAction X x₁) _
      (liftedSimplicesBasePointChange γ) (𝟙 _) 0 (liftedBasePoint X x₀) a)).trans
    (vertexClass_eq A (exists_edge_liftedBasePoint X x₁) _ a))

/-- **Degree zero, homeomorphisms.**  The class of `a` in the coinvariants goes to the class of `a`.
-/
theorem homeomorphHomologyIso_zero (h : X ≃ₜ Y) (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup Y (h x₀))) (a : A.V) :
    (homeomorphHomologyIso h x₀ A 0).hom (coinvariantsEquivHomologyZero
        (Rep.res (FundamentalGroup.map (h : C(X, Y)) x₀) A) (Representation.Coinvariants.mk _ a)) =
      coinvariantsEquivHomologyZero A (Representation.Coinvariants.mk A.ρ a) :=
  (homologyMap_zeroClass _ _).trans ((congrArg (zeroClass _)
    (twistedChainsMap_f_twistedChain (B := A) (M := liftedSimplicesAction Y (h x₀)) _
      (liftedSimplicesMap (h : C(X, Y)) x₀) (𝟙 _) 0 (liftedBasePoint X x₀) a)).trans
    (vertexClass_eq A (exists_edge_liftedBasePoint Y (h x₀)) _ a))

end Published3.InvarianceSanity

end
