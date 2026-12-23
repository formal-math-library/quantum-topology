import Canon.PlanarAlgebra.Trace.Statements
import Canon.PlanarAlgebra.Trace.Proofs.LoopOne
import Canon.Lemmas.GJS.ClauseStraight
import Canon.Lemmas.GJS.ClauseCapLeft
import Canon.Lemmas.GJS.ClauseCloseRight
import Canon.Lemmas.PlanarAlgebra.RightTrace

/-!
# Planar algebras give subfactors: proof

A spherical C*-planar algebra with loop parameter `δ` is the standard invariant of a subfactor
of index `δ ^ 2`. For `δ > 1` the subfactor is built from the planar algebra itself: the boxes
with `k` points on their left and right sides and any number of points on their top form a
graded algebra with a trace, the von Neumann algebras of these algebras for `k = 0, 1, 2, …`
are factors of type II₁, and they form the Jones tower of the first inclusion, with the
relative commutants of the first one equal to the levels of the planar algebra. For `δ = 1`
all levels of the planar algebra are one-dimensional and any factor of type II₁ serves. A loop
parameter below `1` does not occur.
-/

open scoped ENNReal
open Subfactor

universe u v

namespace PlanarAlgebraB

/-- The subfactor of a spherical C*-planar algebra with loop parameter greater than `1`: the
von Neumann algebras of the boxes of level `0` and `1`, with the tower of the levels. -/
theorem exists_jonesTower_of_one_lt_loopParameter {L : ℕ → Type u} {P : ℕ → Type v}
    [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
    [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} (Φ : Presentation ℂ L P incl)
    (hs : Φ.IsSpherical) (hc : Φ.IsCStar) (δ : ℝ) (hδ : 1 < δ)
    (hloop : Φ.loopParameter false = (δ : ℂ)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (Ω : ∀ i, relativeCommutant (T 0) (T i) ≃ₐ[ℂ] P i),
      IsJonesTower N M T e tr ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)) (x' : relativeCommutant (T 0) (T (i + 1))),
        (x' : B) = x → Ω (i + 1) x' = incl i (Ω i x)) ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)), Φ.trace i (Ω i x) = tr x) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ x : relativeCommutant (T 0) (T i),
        (x : B) ∈ relativeCommutant (T 1) (T i) ↔ Ω i x ∈ Φ.straight 1 i) ∧
      (∀ i : ℕ, 1 ≤ i → ∃ x : relativeCommutant (T 0) (T (i + 1)), (x : B) = e i ∧
        Ω (i + 1) x =
          (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i))) ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2) ∧
      (∀ i : ℕ,
        (∃ E : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
          (relativeCommutant (T 0) (T (i + 1))) E) ∧
        ∀ E : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
            (relativeCommutant (T 0) (T (i + 1))) E →
          ∀ (x : relativeCommutant (T 0) (T (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : relativeCommutant (T 0) (T (i + 1)), (x' : B) = E x ∧
              Ω (i + 1) x' =
                (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y)) ∧
      ∀ i : ℕ,
        (∃ E : B → B, IsTraceExpectation tr (T i) (T (i + 1)) E) ∧
        ∀ E : B → B, IsTraceExpectation tr (T i) (T (i + 1)) E →
          ∀ (x : relativeCommutant (T 0) (T (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : relativeCommutant (T 0) (T i), (x' : B) = E x ∧
              Ω i x' = (δ : ℂ)⁻¹ • Φ.toFun i (MonoidAlgebra.mapDomain TangleB.closeRight y) := by
  have h : GJS.Std Φ δ := ⟨hs, hc, one_pos.trans hδ, hloop⟩
  obtain ⟨K, _, _, _, vec, π, R⟩ := GJS.exists_isRep h
  obtain ⟨Ω, hΩ⟩ := R.exists_isIdent h hδ
  exact ⟨(R.data h).Space, inferInstance, inferInstance, inferInstance,
    (R.data h).subAlg (R.lev h 0), (R.data h).subAlg (R.lev h 1),
    (R.data h).Space →L[ℂ] (R.data h).Space, inferInstance, inferInstance, inferInstance,
    inferInstance, R.tow h, (R.data h).jonesProj (R.jones h), (R.data h).vecTr, Ω,
    R.isJonesTower h hδ, hΩ.map_incl hδ, hΩ.trace_eq hδ, hΩ.mem_straight_iff hδ,
    hΩ.jones_eq hδ, R.jonesIndex_eq h hδ, hΩ.capLeft_eq hδ, hΩ.closeRight_eq hδ⟩

/-- **Planar algebras give subfactors** (Jones, Planar algebras I, Theorem 4.3.1).

Route: the source obtains the pair `N ⊆ M` from Theorem 3.1 of Popa's axiomatization of the
lattices of higher relative commutants ([Po2]), applied to the system `A i j = P_{i,j}` after its
conditions are checked on pictures. Departure: Popa's theorem is not used; the subfactor is
constructed from the planar algebra itself by the method of Guionnet, Jones and Shlyakhtenko, who
build a tower of factors from the graded algebra of the boxes of a planar algebra.

* Boxes. A list of slices from `k` points to `d + k` points is read as a box with `k` points on
  its left and right sides and `d` points on its top (`PlanarAlgebraB.GJS.IsAt`); these boxes are
  multiplied by joining neighbouring top points (`PlanarAlgebraB.GJS.mulW`,
  `PlanarAlgebraB.GJS.lmul`), have adjoints (`PlanarAlgebraB.GJS.starW`) and carry the trace of the
  planar algebra in degree zero (`PlanarAlgebraB.GJS.tauL`); the inner product
  `PlanarAlgebraB.GJS.gram` is positive semidefinite (`PlanarAlgebraB.GJS.gram_self_nonneg`, from
  `PlanarAlgebraB.GJS.tauL_mul_starL_nonneg`).
* Operators. The left multiplications are bounded (`PlanarAlgebraB.GJS.exists_bound_lmul`, from a
  bound in the finite-dimensional levels, `PlanarAlgebraB.GJS.exists_bound_hom`), adjoint to the
  multiplications by the adjoint boxes (`PlanarAlgebraB.GJS.gram_lmul`) and multiplicative
  (`PlanarAlgebraB.GJS.gram_lmul_lmul_sub`); this gives the representation on the completion,
  `PlanarAlgebraB.GJS.exists_isRep`. By the trace property (`PlanarAlgebraB.GJS.gram_starW_comm`)
  the vacuum vector is tracial (`PlanarAlgebraB.GJS.IsRep.inner_one_mul_comm`), which gives the
  tracial data `PlanarAlgebraB.GJS.IsRep.data`.
* Factors and relative commutants, for `δ > 1`: a vector that is central for the boxes of level
  `0` is the vector of a combination of tangles
  (`PlanarAlgebraB.GJS.IsRep.exists_eq_vec_of_central`: the cup is a sum of two commuting
  isometries, `mem_closure_span_pow_of_two_isometries`, and the double cup is treated in
  `PlanarAlgebraB.GJS.IsRep.exists_eq_vec_of_comm_dcup`), which gives
  `PlanarAlgebraB.GJS.IsRep.isFactor_lev` and
  `PlanarAlgebraB.GJS.IsRep.mem_relativeCommutant_iff`.
* The tower. The tangles `E` give projections in the algebras of boxes that implement the
  conditional expectations, have the Markov property and pull the next level down
  (`PlanarAlgebraB.GJS.IsRep.jones_exp`, `PlanarAlgebraB.GJS.IsRep.jones_markov`,
  `PlanarAlgebraB.GJS.IsRep.jones_pull`), and a chain of factors with such projections is a Jones
  tower whose index is the inverse of the Markov constant (`TracialData.isJonesTower_subAlg`,
  `TracialData.jonesIndex_subAlg_eq_inv`): `PlanarAlgebraB.GJS.IsRep.isJonesTower` and (v)
  `PlanarAlgebraB.GJS.IsRep.jonesIndex_eq`.
* The isomorphisms are `PlanarAlgebraB.GJS.IsRep.exists_isIdent`; (i)
  `PlanarAlgebraB.GJS.IsRep.IsIdent.map_incl`, (ii) `PlanarAlgebraB.GJS.IsRep.IsIdent.trace_eq`,
  for the function `PlanarAlgebraB.Presentation.trace`, which is the normalised trace
  (`PlanarAlgebraB.Presentation.normalizedTrace_eq_trace`), (iii)
  `PlanarAlgebraB.GJS.IsRep.IsIdent.mem_straight_iff`, (iv)
  `PlanarAlgebraB.GJS.IsRep.IsIdent.jones_eq`, (vi)
  `PlanarAlgebraB.GJS.IsRep.IsIdent.capLeft_eq`, (vii)
  `PlanarAlgebraB.GJS.IsRep.IsIdent.closeRight_eq`; together
  `PlanarAlgebraB.exists_jonesTower_of_one_lt_loopParameter`.
* Departure: the source does not separate the loop parameter `1`. The loop parameter is at least
  `1` (`PlanarAlgebraB.GJS.one_le_delta`); for `δ = 1` every level is one-dimensional and the
  constant tower of a factor of type II₁ is taken
  (`PlanarAlgebraB.exists_jonesTower_of_loopParameter_eq_one`, over the constant tower
  `Subfactor.exists_isJonesTower_const` of the factor
  `GroupVonNeumann.isIIOneFactor_groupVN_perm_nat`). -/
theorem exists_jonesTower_of_isCStar_proved {L : ℕ → Type u} {P : ℕ → Type v}
    [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
    [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} (Φ : Presentation ℂ L P incl)
    (hs : Φ.IsSpherical) (hc : Φ.IsCStar) (δ : ℝ) (hδ : 0 < δ)
    (hloop : Φ.loopParameter false = (δ : ℂ)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (Ω : ∀ i, relativeCommutant (T 0) (T i) ≃ₐ[ℂ] P i),
      IsJonesTower N M T e tr ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)) (x' : relativeCommutant (T 0) (T (i + 1))),
        (x' : B) = x → Ω (i + 1) x' = incl i (Ω i x)) ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)), Φ.normalizedTrace i (Ω i x) = tr x) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ x : relativeCommutant (T 0) (T i),
        (x : B) ∈ relativeCommutant (T 1) (T i) ↔ Ω i x ∈ Φ.straight 1 i) ∧
      (∀ i : ℕ, 1 ≤ i → ∃ x : relativeCommutant (T 0) (T (i + 1)), (x : B) = e i ∧
        Ω (i + 1) x =
          (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i))) ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2) ∧
      (∀ i : ℕ,
        (∃ E : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
          (relativeCommutant (T 0) (T (i + 1))) E) ∧
        ∀ E : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
            (relativeCommutant (T 0) (T (i + 1))) E →
          ∀ (x : relativeCommutant (T 0) (T (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : relativeCommutant (T 0) (T (i + 1)), (x' : B) = E x ∧
              Ω (i + 1) x' =
                (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y)) ∧
      ∀ i : ℕ,
        (∃ E : B → B, IsTraceExpectation tr (T i) (T (i + 1)) E) ∧
        ∀ E : B → B, IsTraceExpectation tr (T i) (T (i + 1)) E →
          ∀ (x : relativeCommutant (T 0) (T (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : relativeCommutant (T 0) (T i), (x' : B) = E x ∧
              Ω i x' = (δ : ℂ)⁻¹ • Φ.toFun i (MonoidAlgebra.mapDomain TangleB.closeRight y) := by
  rw [show Φ.normalizedTrace = Φ.trace from
    funext fun k => funext fun x => Presentation.normalizedTrace_eq_trace Φ k x]
  rcases (GJS.one_le_delta ⟨hs, hc, hδ, hloop⟩).lt_or_eq with h1 | h1
  · exact exists_jonesTower_of_one_lt_loopParameter Φ hs hc δ h1 hloop
  · exact exists_jonesTower_of_loopParameter_eq_one Φ hs hc δ h1.symm hloop

end PlanarAlgebraB
