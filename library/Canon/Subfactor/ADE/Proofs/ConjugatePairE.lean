import Canon.Lemmas.Subfactor.ComplexConjugation
import Canon.Lemmas.Subfactor.Transport.Normality
import Canon.Subfactor.ADE.Proofs.BasePosition
import Canon.Subfactor.ADE.Proofs.ClassificationE
import Canon.Subfactor.ADE.Proofs.Existence
import Canon.Subfactor.ADE.Statements

/-!
# Proof that there are two complex conjugate subfactors for each of `E₆` and `E₈`
-/

universe u v w z

namespace Subfactor

open PointedGraph

/-- **Two complex conjugate subfactors for each of `E₆` and `E₈`.**

Route: the source gives no proof; it refers to Ocneanu, and for details to Goodman, de la Harpe and
Jones, to Bion-Nadal, Izumi and Kawahigashi.  The existence theorems of these papers are replaced by
the subfactor of the connection on the diagram
(`exists_isPrincipalGraph_dynkinTypeE`), which is flat by a count of the flat fields
(`ArmAngle.finrank_flat_power_typeE6`, `ArmAngle.finrank_flat_power_typeE8`); the base is at the end
of a longest arm by the phase of the rotation (`isomorphic_dynkinTypeE_of_underlyingIsomorphic`);
the standard invariant has one new element whose phase `ω` is fixed up to complex conjugation by the
modulus, is not real, and goes to its conjugate on passing to the complex conjugate subfactor
(`LambdaLattice.classification_of_walkCount_dynkinTypeE`), so by Popa's classification at finite
depth (`areConjugate_of_realisations`) there are exactly the two classes
(`classification_dynkinTypeE`).
A complex conjugate is conjugate to the algebras of the conjugate Hilbert space
(`areConjugate_complexConjugate_of_via`), so its ambient algebra is a factor of type II₁.
Departures: the phase is found inside the λ-lattice of relative commutants, with no connection or
planar algebra; hyperfiniteness of the subfactor is proved, without Connes' theorem.

Catalogue: qt-thm-w-two-complex-conjugate-hyperfinite-subfactors-for -/
theorem two_complexConjugate_subfactors_dynkinTypeE_proved :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (N M : VonNeumannAlgebra H), IsFiniteIndexHyperfiniteSubfactor N M →
        ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
          (_ : CompleteSpace K) (P Q : VonNeumannAlgebra K)
          (θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra),
          IsComplexConjugateVia N M P Q θ ∧ IsFiniteIndexHyperfiniteSubfactor P Q) ∧
      ∀ n, n = 6 ∨ n = 8 →
        (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (N M : VonNeumannAlgebra H) (V : Type) (Γ : PointedGraph V),
          IsFiniteIndexHyperfiniteSubfactor N M ∧ VonNeumannAlgebra.IsPrincipalGraph N M Γ ∧
            Γ.UnderlyingIsomorphic (dynkinTypeE n)) ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (N M : VonNeumannAlgebra H) (V : Type v) (Γ : PointedGraph V),
          IsFiniteIndexHyperfiniteSubfactor N M →
          VonNeumannAlgebra.IsPrincipalGraph N M Γ → Γ.UnderlyingIsomorphic (dynkinTypeE n) →
          Γ.Isomorphic (dynkinTypeE n) ∧
            ∀ (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
              (P Q : VonNeumannAlgebra K) (θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra),
              IsComplexConjugateVia N M P Q θ →
              VonNeumannAlgebra.IsPrincipalGraph P Q Γ ∧ ¬ AreConjugate N M P Q ∧
                ∀ (L : Type z) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
                  (R S : VonNeumannAlgebra L) (W : Type v) (Δ : PointedGraph W),
                  IsFiniteIndexHyperfiniteSubfactor R S →
                  VonNeumannAlgebra.IsPrincipalGraph R S Δ →
                  Δ.UnderlyingIsomorphic (dynkinTypeE n) →
                  AreConjugate R S N M ∨ AreConjugate R S P Q := by
  refine ⟨fun H _ _ _ N M ⟨hNM, hN, hM, hyp, hidx⟩ =>
    ⟨ConjugateSpace H, inferInstance, inferInstance, inferInstance, N.complexConjugate,
      M.complexConjugate, M.complexConjugateEquiv, isComplexConjugateVia_complexConjugateEquiv hNM,
      (isComplexConjugateVia_complexConjugateEquiv hNM).2.1,
      hN.complexConjugate, hM.complexConjugate, hyp.complexConjugate,
      (VonNeumannAlgebra.jonesIndex_complexConjugate N M).trans_ne hidx⟩, fun n hn => ⟨?_, ?_⟩⟩
  · obtain ⟨H, _, _, _, N, M, hM, hΓ⟩ := exists_isPrincipalGraph_dynkinTypeE.{u} hn
    exact ⟨H, _, _, _, N, M, _, _, ⟨hΓ.2.2.1, hΓ.1, hΓ.2.1, hM, hΓ.2.2.2.1⟩, hΓ,
      Equiv.refl _, fun _ _ => rfl⟩
  · rintro H _ _ _ N M V Γ ⟨-, -, -, hM, -⟩ hΓ hu
    have hiso := isomorphic_dynkinTypeE_of_underlyingIsomorphic hΓ hn hu
    refine ⟨hiso, fun K _ _ _ P Q θ hθ => ?_⟩
    have hc := areConjugate_complexConjugate_of_via hθ
    have hQ : Q.IsIIOneFactor := hΓ.2.1.complexConjugate.of_starAlgEquiv hc.choose
    refine ⟨hΓ.complexConjugate.of_areConjugate hc hQ hθ.2.1, fun h => ?_,
      fun L _ _ _ R S W Δ hSub hΔ huΔ => ?_⟩
    · obtain ⟨α, hα⟩ := h
      obtain ⟨β, hβ⟩ := hc
      refine (classification_dynkinTypeE.{u, v, u, v} hn hM hΓ hiso).1
        ⟨α.trans β.symm, fun x => Iff.trans ?_ (hα x)⟩
      simpa using (hβ (β.symm (α x))).symm
    · refine ((classification_dynkinTypeE hn hM hΓ hiso).2 hSub.2.2.2.1 hΔ
        (isomorphic_dynkinTypeE_of_underlyingIsomorphic hΔ hn huΔ)).imp_right fun h => ?_
      obtain ⟨α, hα⟩ := h
      obtain ⟨β, hβ⟩ := hc
      exact ⟨α.trans β, fun x => (hβ (α x)).trans (hα x)⟩

end Subfactor
