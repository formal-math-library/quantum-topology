/-
The pentagon identity of Faddeev's quantum dilogarithm.
-/
import Canon.Analysis.InnerProductSpace.EssentiallySelfAdjoint
import Canon.Analysis.UnitaryGroup.FunctionalCalculus
import Canon.Analysis.UnitaryGroup.HeisenbergPair
import Canon.StateIntegral.UnitaryLine

/-!
# The pentagon identity on a Heisenberg pair
-/

noncomputable section

open Complex
open scoped LinearPMap

/-- For real `b > 0` and a Heisenberg pair `P`, `X`, the function `Φ_b` is continuous of modulus
one on the line, so that `Φ_b(A)` is unitary for every self-adjoint `A`, the generator of a unitary
group; the sum `P + X` on the common domain is essentially self-adjoint, the operators
`Φ_b(P)`, `Φ_b(X)`, `Φ_b(P + X)` are unitary, and they satisfy the pentagon identity.

Catalogue: qt-thm-w-pentagon-identity-for-faddeev-s-non-compact-quan
First proved or stated (we believe): Faddeev (1994), Current-like variables in massive and massless integrable models [stated the identity]; Woronowicz (2000), Quantum exponential function [proof]; Faddeev, Kashaev, Volkov (2000), Strongly coupled quantum discrete Liouville theory. I: Algebraic approach and duality [proof by different methods]. -/
theorem faddeevPhi_pentagon_heisenbergPair {b : ℝ} (hb : 0 < b) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {P X : ℝ → H →L[ℂ] H} (h : IsHeisenbergPair P X) :
    (Continuous fun x : ℝ => faddeevPhi b x) ∧ (∀ x : ℝ, ‖faddeevPhi b x‖ = 1) ∧
      (∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (U : ℝ → K →L[ℂ] K) (hU : UnitaryGroup U),
        hU.functionalCalculus (faddeevPhiLine b) ∈ unitary (K →L[ℂ] K)) ∧
      h.fst.functionalCalculus (faddeevPhiLine b) ∈ unitary (H →L[ℂ] H) ∧
      h.snd.functionalCalculus (faddeevPhiLine b) ∈ unitary (H →L[ℂ] H) ∧
      (UnitaryGroup.generator P + UnitaryGroup.generator X).IsEssentiallySelfAdjoint ∧
      (∃ S : ℝ → H →L[ℂ] H, UnitaryGroup S ∧
        UnitaryGroup.generator S =
          (UnitaryGroup.generator P + UnitaryGroup.generator X).closure) ∧
      ∀ (S : ℝ → H →L[ℂ] H) (hS : UnitaryGroup S),
        UnitaryGroup.generator S =
            (UnitaryGroup.generator P + UnitaryGroup.generator X).closure →
          hS.functionalCalculus (faddeevPhiLine b) ∈ unitary (H →L[ℂ] H) ∧
            h.fst.functionalCalculus (faddeevPhiLine b) *
                h.snd.functionalCalculus (faddeevPhiLine b) =
              h.snd.functionalCalculus (faddeevPhiLine b) *
                hS.functionalCalculus (faddeevPhiLine b) *
                h.fst.functionalCalculus (faddeevPhiLine b) :=
  sorry
