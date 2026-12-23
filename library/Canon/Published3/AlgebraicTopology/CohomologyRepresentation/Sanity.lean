/-
Tests for the representations of a transformation group on singular cochains and cohomology.
-/
import Canon.Published3.AlgebraicTopology.CohomologyRepresentation
import Canon.Lemmas.RelativeCohomology.OrientationInvariance
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Tests for the action of a transformation group on cohomology

* The reflection of the circle acts on its first cohomology by the sign `-1`, and the reflection of
  the line reverses the generator of `H^1(ℝ, ℝ ∖ 0)`.
* The value of a class moved by `g` on a loop is the value of the class on the loop moved by `g⁻¹`.
* The actions on `H^n(X, S; A)` and on `H^n(X; A)` agree under the forgetful homomorphism, and an
  element that moves no point acts trivially.
* The average of a cochain takes on a simplex the mean of the values of the cochain on the
  translates of the simplex; it projects the cochains onto the invariant ones and commutes with the
  coboundary.
-/

namespace Published3

universe u v w

open AlgebraicTopology CategoryTheory Simplicial Opposite

variable (R : Type w) [CommRing R] (G : Type*) [Group G] (X : Type u) [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] (A : Type v) [AddCommGroup A] [Module R A]

/-- **The reflection of the circle** acts on its first cohomology by the sign `-1`. -/
theorem singularCohomologyRep_circle [MulAction G Circle] [ContinuousConstSMul G Circle] {g : G}
    (hg : ∀ z : Circle, g • z = z⁻¹) (c : singularCohomologyB R Circle A 1) :
    singularCohomologyRep R G Circle A 1 g c = -c := by
  have h : inverseAction Circle g = Circle.zpowMap (-1) := ContinuousMap.ext fun z => by
    show g⁻¹ • z = z ^ (-1 : ℤ)
    rw [inv_smul_eq_iff, hg, zpow_neg_one, inv_inv]
  refine (singularCohomologyOneCircle R A).injective ?_
  rw [map_neg, show singularCohomologyRep R G Circle A 1 g =
    singularCohomologyB.map R A 1 (inverseAction Circle g) from rfl, h,
    singularCohomologyOneCircle_map_zpow, neg_one_smul]

/-- **The reflection of the line** reverses the generator of `H^1(ℝ, ℝ ∖ 0)`. -/
theorem relativeCohomologyRep_line (R : Type) [CommRing R]
    (hS : ∀ g : ℤˣ, Set.MapsTo (g • ·) ({0}ᶜ : Set ℝ) ({0}ᶜ : Set ℝ)) :
    relativeCohomologyRep R ℤˣ R hS 1 (-1) (relativeCohomology.lineGenerator R) =
      -relativeCohomology.lineGenerator R := by
  have h1 : inverseAction ℝ (-1 : ℤˣ) = relativeCohomology.negLine := ContinuousMap.ext fun x => by
    show (-1 : ℤˣ)⁻¹ • x = -x
    simp [Units.smul_def]
  have h2 : ∀ (f : C(ℝ, ℝ)) (hf : Set.MapsTo f ({0}ᶜ : Set ℝ) {0}ᶜ), f = relativeCohomology.negLine →
      relativeCohomology.map R R 1 f hf =
        relativeCohomology.map R R 1 relativeCohomology.negLine relativeCohomology.mapsTo_negLine := by
    rintro f hf rfl
    rfl
  rw [← relativeCohomology.map_negLine_lineGenerator R, ← h2 _ (hS (-1)⁻¹) h1]
  rfl

/-- The value of a class moved by `g` on a loop is the value of the class on the loop moved by
`g⁻¹`. -/
theorem evalLoop_singularCohomologyRep (g : G) (c : singularCohomologyB R X A 1) {x : X}
    (γ : Path x x) : singularCohomologyB.evalLoop R A γ (singularCohomologyRep R G X A 1 g c) =
      singularCohomologyB.evalLoop R A (γ.map (continuous_const_smul g⁻¹)) c :=
  singularCohomologyB.evalLoop_map _ γ c

/-- An element that moves no point acts trivially. -/
theorem singularCohomologyRep_eq_one {g : G} (hg : ∀ x : X, g • x = x) (n : ℕ) :
    singularCohomologyRep R G X A n g = 1 := by
  have h : inverseAction X g = .id X := ContinuousMap.ext fun x => by
    show g⁻¹ • x = x
    rw [inv_smul_eq_iff, hg]
  refine Eq.trans ?_ (singularCohomologyB.map_id R A n)
  rw [← h]
  rfl

variable {X} in
/-- The actions on relative and on absolute cohomology agree under the forgetful homomorphism. -/
theorem forget_relativeCohomologyRep {S : Set X} (hS : ∀ g : G, Set.MapsTo (g • ·) S S) (n : ℕ)
    (g : G) (c : relativeCohomology R X A S n) :
    relativeCohomology.forget R X A S n (relativeCohomologyRep R G A hS n g c) =
      singularCohomologyRep R G X A n g (relativeCohomology.forget R X A S n c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

variable [Fintype G] [Invertible (Fintype.card G : R)]

/-- The average of a cochain is the sum of its translates divided by the order of the group. -/
theorem averageCochain_eq (n : ℕ) (φ : singularCochain X A n) :
    averageCochain R G X A n φ = ⅟(Fintype.card G : R) • ∑ g : G, singularCochainRep R G X A n g φ := by
  simp [averageCochain, GroupAlgebra.average, map_sum]

/-- The average of a cochain takes on a simplex the mean of the values of the cochain on the
translates of the simplex. -/
theorem averageCochain_apply (n : ℕ) (φ : singularCochain X A n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    averageCochain R G X A n φ σ = ⅟(Fintype.card G : R) • ∑ g : G,
      φ ((TopCat.toSSet.map (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)).app (op ⦋n⦌) σ) := by
  rw [averageCochain_eq, Pi.smul_apply, Finset.sum_apply]
  exact congrArg _ (Fintype.sum_equiv (Equiv.inv G) _ _ fun g => rfl)

/-- The average projects the cochains onto the invariant ones. -/
theorem isProj_averageCochain (n : ℕ) : LinearMap.IsProj (singularCochainRep R G X A n).invariants
    (averageCochain R G X A n) :=
  Representation.isProj_averageMap _

/-- The average commutes with the coboundary. -/
theorem singularCoboundary_averageCochain (n : ℕ) (φ : singularCochain X A n) :
    singularCoboundary R X A n (averageCochain R G X A n φ) =
      averageCochain R G X A (n + 1) (singularCoboundary R X A n φ) := by
  rw [averageCochain_eq, averageCochain_eq, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ =>
    (singularCochainMap_singularCoboundary R A n (inverseAction X g) φ).symm)

end Published3
