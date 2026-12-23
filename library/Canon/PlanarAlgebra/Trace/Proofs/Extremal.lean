/-
The reconstruction theorem with extremality and compatibility with adjoints.
-/
import Canon.PlanarAlgebra.Trace.Proofs
import Canon.Lemmas.JonesPlanar.Extremal
import Canon.Lemmas.JonesPlanar.StarIdent

/-!
# The subfactor of a planar algebra is extremal and its identification respects adjoints

The subfactor built from a spherical C*-planar algebra is extremal, and the isomorphisms of its
higher relative commutants onto the levels of the planar algebra commute with the adjoint.

## Main results

* `PlanarAlgebraB.exists_extremal_jonesTower_of_isCStar`: the reconstruction with these two
  properties.
-/

open scoped ENNReal
open Subfactor

universe u v

namespace PlanarAlgebraB

/-- **Reconstruction.** The Jones tower and the isomorphisms `Ω` of the reconstruction theorem
can be chosen with `N ≤ M` extremal and every `Ω i` commuting with the adjoint. -/
theorem exists_extremal_jonesTower_of_isCStar {L : ℕ → Type u} {P : ℕ → Type v}
    [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
    [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} (Φ : Presentation ℂ L P incl)
    (hs : Φ.IsSpherical) (hc : Φ.IsCStar) (δ : ℝ) (hδ : 0 < δ)
    (hloop : Φ.loopParameter false = (δ : ℂ)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (Ω : ∀ i, relativeCommutant (T 0) (T i) ≃ₐ[ℂ] P i),
      IsJonesTower N M T e tr ∧ IsExtremal N M ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)), Ω i (star x) = star (Ω i x)) ∧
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
  have key : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {N M : VonNeumannAlgebra H} {B : Type} [Ring B] [StarRing B] [Algebra ℂ B]
      [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
      (Ω : ∀ i, relativeCommutant (T 0) (T i) ≃ₐ[ℂ] P i), IsJonesTower N M T e tr →
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2) →
      (∀ i : ℕ, 1 ≤ i → ∃ x : relativeCommutant (T 0) (T (i + 1)), (x : B) = e i ∧
        Ω (i + 1) x =
          (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i))) →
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
                (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y)) →
      IsExtremal N M := by
    intro H _ _ _ N M B _ _ _ _ T e tr Ω hJ hidx h4 h6
    obtain ⟨E, hE⟩ := (h6 1).1
    exact Tower.isExtremal_of_capLeft_eq hJ hδ hidx Φ (Ω 2) (h4 1 le_rfl) hE ((h6 1).2 E hE)
  rw [show Φ.normalizedTrace = Φ.trace from
    funext fun k => funext fun x => Presentation.normalizedTrace_eq_trace Φ k x]
  rcases (GJS.one_le_delta ⟨hs, hc, hδ, hloop⟩).eq_or_lt with h1 | h1
  · obtain ⟨H, _, _, _, N, M, B, _, _, _, _, T, e, tr, Ω, hJ, h1', h2, h3, h4, h5, h6, h7⟩ :=
      exists_jonesTower_of_loopParameter_eq_one Φ hs hc δ h1.symm hloop
    refine ⟨H, inferInstance, inferInstance, inferInstance, N, M, B, inferInstance, inferInstance,
      inferInstance, inferInstance, T, e, tr, Ω, hJ, key Ω hJ h5 h4 h6, fun i x => ?_,
      h1', h2, h3, h4, h5, h6, h7⟩
    exact hc.algEquiv_map_star_of_loopParameter_eq_one hs (by rw [hloop, ← h1, Complex.ofReal_one])
      (Ω i) x
  · have h : GJS.Std Φ δ := ⟨hs, hc, hδ, hloop⟩
    obtain ⟨K, _, _, _, vec, π, R⟩ := GJS.exists_isRep h
    obtain ⟨Ω, hΩ⟩ := R.exists_isIdent h h1
    exact ⟨(R.data h).Space, inferInstance, inferInstance, inferInstance,
      (R.data h).subAlg (R.lev h 0), (R.data h).subAlg (R.lev h 1),
      (R.data h).Space →L[ℂ] (R.data h).Space, inferInstance, inferInstance, inferInstance,
      inferInstance, R.tow h, (R.data h).jonesProj (R.jones h), (R.data h).vecTr, Ω,
      R.isJonesTower h h1,
      key Ω (R.isJonesTower h h1) (R.jonesIndex_eq h h1) (hΩ.jones_eq h1) (hΩ.capLeft_eq h1),
      hΩ.map_star h1, hΩ.map_incl h1, hΩ.trace_eq h1, hΩ.mem_straight_iff h1,
      hΩ.jones_eq h1, R.jonesIndex_eq h h1, hΩ.capLeft_eq h1, hΩ.closeRight_eq h1⟩

end PlanarAlgebraB
