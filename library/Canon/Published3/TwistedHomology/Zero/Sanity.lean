/-
Tests of the homology with local coefficients in degree zero.
-/
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Published3.TwistedHomology.Zero

/-!
# Homology with local coefficients in degree zero, tested

* The class of `a` in the coinvariants goes to the class of `w ⊗ a` for every point `w` of the
  universal cover.
* For coefficients with the trivial action the homology of degree zero is the module of the
  coefficients.
* If the positive generator of the fundamental group of the circle acts on `k` as multiplication by
  `u`, then the homology of degree zero is `k / (u - 1)`.
-/

noncomputable section

namespace Published3.HomologyZeroSanity

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology Published3.TwistedHomology

section General

variable {k X : Type u} [CommRing k] [TopologicalSpace X] {x₀ : X}
  (A : Rep.{u} k (FundamentalGroup X x₀))

/-- **The value on a class.**  The class of `a` goes to the class of the cycle `w ⊗ a`, for every
point `w` of the universal cover. -/
theorem coinvariantsEquivHomologyZero_mk (w : ((liftedSimplicesAction X x₀).obj (op ⦋0⦌)).V)
    (a : A.V) :
    coinvariantsEquivHomologyZero A (Representation.Coinvariants.mk A.ρ a) =
      ((twistedChains A (liftedSimplicesAction X x₀)).pOpcycles 0 ≫
        (twistedChains A (liftedSimplicesAction X x₀)).isoHomologyι₀.inv)
        (twistedChain A (liftedSimplicesAction X x₀) 0 w a) :=
  (vertexClass_eq A (exists_edge_liftedBasePoint X x₀) w a).symm

/-- **Trivial coefficients.**  If the fundamental group acts trivially on `A`, then the homology of
degree zero is `A`. -/
def equivOfIsTrivial [A.ρ.IsTrivial] : A.V ≃ₗ[k] localCoefficientHomology k X x₀ A 0 :=
  (Submodule.quotEquivOfEqBot (Representation.Coinvariants.ker A.ρ) (by
    rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
    rintro _ ⟨⟨g, a⟩, rfl⟩
    exact sub_eq_zero.2 (A.ρ.isTrivial_apply g a))).symm.trans (coinvariantsEquivHomologyZero A)

end General

/-- **The circle.**  If the class of the loop that runs once around the circle in the positive
direction acts on a module `A ≃ k` of rank one as multiplication by `u`, then the homology of degree
zero of the circle is `k / (u - 1)`. -/
def quotientSpanEquiv {k : Type} [CommRing k] (z : Circle)
    (A : Rep.{0} k (FundamentalGroup Circle z)) (e : A.V ≃ₗ[k] k) (u : k)
    (h : ∀ a : A.V, e (A.ρ (Circle.positiveGenerator z) a) = u * e a) :
    (k ⧸ Ideal.span {u - 1}) ≃ₗ[k] localCoefficientHomology k Circle z A 0 :=
  (Submodule.Quotient.equiv (Representation.Coinvariants.ker A.ρ) (Ideal.span {u - 1}) e (by
    have he (a : A.V) : e (A.ρ (Circle.positiveGenerator z) a - a) = (u - 1) * e a := by
      rw [map_sub, h, sub_one_mul]
    rw [Representation.coinvariantsKer_eq_range_of_forall_mem_zpowers A.ρ _
      (Circle.mem_zpowers_positiveGenerator z)]
    ext c
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨e a, (mul_comm _ _).trans (he a).symm⟩
    · rintro ⟨b, rfl⟩
      refine ⟨_, ⟨e.symm b, rfl⟩, (he (e.symm b)).trans ?_⟩
      rw [e.apply_symm_apply, mul_comm])).symm.trans (coinvariantsEquivHomologyZero A)

end Published3.HomologyZeroSanity

end
