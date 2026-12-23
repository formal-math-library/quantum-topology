import Canon.Lemmas.Links2.LocalCoefficients.Acyclic
import Canon.Lemmas.Links2.LocalCoefficients.ConstantCone
import Canon.Published2.LocalCoefficients.Acyclic
import Canon.Published2.LocalCoefficients.Chains.Sanity
import Canon.Published2.LocalCoefficients.Relative.Sanity

/-!
# Tests for acyclic pairs

* A pair is acyclic exactly if every relative cycle is a relative boundary.
* A space is acyclic relative to itself, and a star convex set relative to a smaller one about the
  same point; for constant coefficients a space is not acyclic relative to the empty set.
* The circle is acyclic relative to the empty set if the positive loop acts by a unit `a` such that
  `a - 1` is a unit, as for the rational numbers with the sign.
-/

namespace Published2.LocalCoefficients.AcyclicTests

universe u v w

open CategoryTheory

/-- A pair is acyclic exactly if its complex of relative chains is acyclic. -/
theorem isAcyclicPair_iff_acyclic {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
    (L : LocalSystem.{u, v, w} R X) (A : Set X) :
    IsAcyclicPair L A ↔ (relativeChainComplex L A).Acyclic :=
  forall_congr' fun _ => (HomologicalComplex.exactAt_iff_isZero_homology ..).symm

/-- A space is acyclic relative to itself, for all coefficients. -/
theorem isAcyclicPair_univ {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
    (L : LocalSystem.{u, v, w} R X) : IsAcyclicPair L Set.univ :=
  isAcyclicPair_iff.2 ⟨fun _ => ⟨0, fun _ _ => Set.subset_univ _⟩,
    fun _ _ _ => ⟨0, fun _ _ => Set.subset_univ _⟩⟩

/-- A nonempty space is not acyclic relative to the empty set, for constant coefficients other than
zero. -/
theorem not_isAcyclicPair_empty {R : Type v} [CommRing R] (M : ModuleCat.{w} R) [Nontrivial M]
    {X : Type u} [TopologicalSpace X] [Nonempty X] : ¬ IsAcyclicPair (constant X M) ∅ := fun h =>
  Constant.not_isZero_relativeHomology_empty M (h 0)

/-- A star convex set is acyclic relative to a smaller set that is star convex about the same point,
for constant coefficients. -/
theorem isAcyclicPair_of_starConvex {R : Type v} [CommRing R] (M : ModuleCat.{w} R)
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {Y : Set E} {b : Y} (hb : StarConvex ℝ (b : E) Y) {S : Set Y} (hbS : b ∈ S)
    (hS : StarConvex ℝ (b : E) (Subtype.val '' S)) : IsAcyclicPair (constant Y M) S :=
  Constant.isZero_relativeHomology_of_starConvex M hb hbS hS

/-- The circle is acyclic relative to the empty set for a system of rank one on which the positive
loop acts by a unit `a` such that `a - 1` is a unit. -/
theorem isAcyclicPair_circle {R : Type} [CommRing R]
    (χ : FundamentalGroupoid Circle ⥤ SingleObj Rˣ) (z : Circle) {a : Rˣ}
    (hχ : χ.map (Circle.positiveGenerator z) = a) (ha : IsUnit ((a : R) - 1)) :
    IsAcyclicPair (ofUnits χ) ∅ := by
  intro n
  have h : Subsingleton ((chainComplex (ofUnits χ)).homology n) := by
    obtain ⟨e⟩ := Tests.nonempty_homology_iso (ofUnits χ) z n
    suffices Subsingleton (AlgebraicTopology.localCoefficientHomology R Circle z
      (fibreRep (ofUnits χ) z) n) from e.toLinearEquiv.subsingleton
    have hρ (x : R) : (fibreRep (ofUnits χ) z).ρ (Circle.positiveGenerator z) x = (a : R) * x :=
      congrArg (fun u : Rˣ => (u : R) * x) hχ
    match n with
    | 0 =>
      have : Subsingleton (R ⧸ Ideal.span {(a : R) - 1}) :=
        Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 ha)
      exact (AlgebraicTopology.quotientSpanEquivCircleTwistedHomologyZero z
        (fibreRep (ofUnits χ) z) (LinearEquiv.refl R R) a hρ).symm.subsingleton
    | 1 =>
      refine AlgebraicTopology.subsingleton_circleTwistedHomology_one z _ fun (x : R) hx => ?_
      exact ha.mul_right_eq_zero.1 ((sub_one_mul _ _).trans (sub_eq_zero.2 ((hρ x).symm.trans hx)))
    | n + 2 => exact AlgebraicTopology.subsingleton_circleTwistedHomology_of_two_le z _ _ (by omega)
  have := RelativeTests.isIso_projection_empty (ofUnits χ)
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (asIso (HomologicalComplex.homologyMap
    (RelativeTests.projection (ofUnits χ) ∅) n)).symm

/-- There is a system on the circle with the rational numbers as fibres on which the positive loop
acts by the sign. The circle is acyclic relative to the empty set for it. -/
theorem exists_isAcyclicPair_circle : ∃ χ : FundamentalGroupoid Circle ⥤ SingleObj ℚˣ,
    χ.map (Circle.positiveGenerator 1) = (-1 : ℚˣ) ∧ IsAcyclicPair (ofUnits χ) ∅ := by
  obtain ⟨χ, hχ⟩ := Tests.exists_map_eq 1
    ((zpowersHom ℚˣ (-1)).comp (Circle.fundamentalGroupEquiv 1).toMonoidHom)
  have h : χ.map (Circle.positiveGenerator 1) = (-1 : ℚˣ) := (hχ _).trans <| by
    change zpowersHom ℚˣ (-1) (Circle.fundamentalGroupEquiv _ _) = -1
    rw [Circle.fundamentalGroupEquiv_positiveGenerator]
    rfl
  exact ⟨χ, h, isAcyclicPair_circle χ 1 h (by norm_num)⟩

end Published2.LocalCoefficients.AcyclicTests
