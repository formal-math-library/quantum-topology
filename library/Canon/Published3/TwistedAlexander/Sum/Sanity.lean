/-
Tests of the twisted Alexander modules of direct sums.
-/
import Canon.Published3.TwistedAlexander.Group.Sanity
import Canon.Published3.TwistedAlexander.Sum

/-!
# Twisted Alexander modules of direct sums, tested

* The isomorphism sends the image of a class `x` of the first summand to `(x, 0)` and the image of a
  class `y` of the second summand to `(0, y)`.
* In degree zero it sends the class of `p ⊗ (v, w)` to the classes of `p ⊗ v` and `p ⊗ w`.
* The products of the twisted Alexander polynomials of the summands are twisted Alexander
  polynomials of the direct sum.  For the trefoil group and the trivial representation on `ℤ × ℤ`
  this gives `(t² - t + 1)²`.
-/

noncomputable section

namespace Published3.SumSanity

open LaurentPolynomial Published3.TwistedAlexander TwistedAlexanderB
open scoped LaurentPolynomial TensorProduct

variable {G R V W : Type} [Group G] [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] (φ : G →* Multiplicative ℤ) (ρ : Representation R G V) (σ : Representation R G W)

/-- **The first summand.**  The inclusion of `V` in `V × W` induces the inclusion of the first
summand. -/
theorem groupAlexanderModuleProdEquiv_inl (i : ℕ) (x : groupAlexanderModule φ ρ i) :
    groupAlexanderModuleProdEquiv φ ρ σ i
      (moduleMap φ (ρ := ρ) (σ := ρ.prod σ) (LinearMap.inl R V W) (fun g => by ext <;> simp) i x) =
        (x, 0) :=
  Prod.ext ((moduleMap_moduleMap φ i _ _ _ _ (fun _ => rfl) x).trans (moduleMap_id φ i x))
    ((moduleMap_moduleMap φ i _ _ _ _ (fun g => (LinearMap.comp_zero (σ g)).symm) x).trans
      (moduleMap_zero φ i x))

/-- **The second summand.**  The inclusion of `W` in `V × W` induces the inclusion of the second
summand. -/
theorem groupAlexanderModuleProdEquiv_inr (i : ℕ) (y : groupAlexanderModule φ σ i) :
    groupAlexanderModuleProdEquiv φ ρ σ i
      (moduleMap φ (ρ := σ) (σ := ρ.prod σ) (LinearMap.inr R V W) (fun g => by ext <;> simp) i y) =
        (0, y) :=
  Prod.ext ((moduleMap_moduleMap φ i _ _ _ _ (fun g => (LinearMap.comp_zero (ρ g)).symm) y).trans
    (moduleMap_zero φ i y))
    ((moduleMap_moduleMap φ i _ _ _ _ (fun _ => rfl) y).trans (moduleMap_id φ i y))

/-- **Classes in degree zero.**  The class of `p ⊗ (v, w)` goes to the classes of `p ⊗ v` and
`p ⊗ w`. -/
theorem groupAlexanderModuleProdEquiv_H0π (p : R[T;T⁻¹]) (v : V) (w : W) :
    groupAlexanderModuleProdEquiv φ ρ σ 0
      (groupHomology.H0π (Rep.of (coefficientRep φ (ρ.prod σ))) (p ⊗ₜ[R] (v, w))) =
      (groupHomology.H0π (Rep.of (coefficientRep φ ρ)) (p ⊗ₜ[R] v),
        groupHomology.H0π (Rep.of (coefficientRep φ σ)) (p ⊗ₜ[R] w)) :=
  Prod.ext
    (groupHomology.H0π_comp_map_apply (B := Rep.of (coefficientRep φ ρ))
      (MonoidHom.id G) (coefficientMap φ (LinearMap.fst R V W) fun _ => rfl) (p ⊗ₜ[R] (v, w)))
    (groupHomology.H0π_comp_map_apply (B := Rep.of (coefficientRep φ σ))
      (MonoidHom.id G) (coefficientMap φ (LinearMap.snd R V W) fun _ => rfl) (p ⊗ₜ[R] (v, w)))

/-- **Polynomials.**  Over a unique factorisation domain the product of twisted Alexander
polynomials of `ρ` and `σ` is one of their direct sum. -/
theorem isGroupTwistedAlexanderPolynomial_prod [IsDomain R] [UniqueFactorizationMonoid R] (i : ℕ)
    {Δ Δ' : R[T;T⁻¹]} (h : IsGroupTwistedAlexanderPolynomial φ ρ i Δ)
    (h' : IsGroupTwistedAlexanderPolynomial φ σ i Δ') :
    IsGroupTwistedAlexanderPolynomial φ (ρ.prod σ) i (Δ * Δ') :=
  haveI := LaurentPolynomial.uniqueFactorizationMonoid R
  Module.IsOrderB.map_linearEquiv (groupAlexanderModuleProdEquiv φ ρ σ i).symm
    (Module.IsOrderB.prod h h')

/-- **The trefoil group** `⟨a, b | a b a = b a b⟩`.  For the class that sends both generators to `1`
and the trivial representation on `ℤ × ℤ`, the square of `t² - t + 1` is a twisted Alexander
polynomial of degree one. -/
theorem isGroupTwistedAlexanderPolynomial_trefoil_prod
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    IsGroupTwistedAlexanderPolynomial φ
      ((Representation.trivial ℤ _ ℤ).prod (Representation.trivial ℤ _ ℤ)) 1
      ((T 2 - T 1 + 1) * (T 2 - T 1 + 1)) :=
  have h := (GroupAlexanderSanity.isGroupTwistedAlexanderPolynomial_trefoil_iff φ hφ _).2 (.refl _)
  isGroupTwistedAlexanderPolynomial_prod φ _ _ 1 h h

end Published3.SumSanity

end
