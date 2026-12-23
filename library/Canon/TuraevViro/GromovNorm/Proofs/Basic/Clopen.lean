/-
The upper growth rate of a manifold in two open and closed parts.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.TuraevViro.OfOther
import Canon.Bridge.Proofs.TuraevViro.Transport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Components
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Rate

/-!
# Growth rates over open and closed parts

A triangulation of a manifold restricts to each open and closed part, and the SO(3) state sum is
the product of the state sums of the parts.  So upper growth rates of the parts add.

## Main results

* `TuraevViro.GluedTetrahedra.exists_parts`: the parts of a triangulation, with their state sums.
* `TuraevViro.GluedTetrahedra.upperGrowthRate_le_of_clopen`
-/

noncomputable section

open Filter TopologicalSpace
open scoped Real

namespace TuraevViro.GluedTetrahedra

variable {M : Type} [TopologicalSpace M]

/-- Triangulations of two complementary open and closed parts whose SO(3) state sums multiply to
that of the manifold. -/
theorem exists_parts [T2Space M] (T : GluedTetrahedra M)
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) {U V : Opens M}
    (h : IsCompl (U : Set M) (V : Set M)) :
    ∃ (TU : GluedTetrahedra U) (TV : GluedTetrahedra V), ∀ r : ℕ, 2 ≤ r → ∀ A : ℂˣ,
      T.invariantSO3 r A = TU.invariantSO3 r A * TV.invariantSO3 r A := by
  have hUc : IsClosed (U : Set M) := h.symm.compl_eq ▸ V.isOpen.isClosed_compl
  have hVc : IsClosed (V : Set M) := h.compl_eq ▸ U.isOpen.isClosed_compl
  set G := T.toOtherTriangulation hM
  obtain ⟨TU, hTU⟩ := exists_toOtherGluing_eq _ (G.restrict U hUc).homeomorph
  obtain ⟨TV, hTV⟩ := exists_toOtherGluing_eq _ (G.restrict V hVc).homeomorph
  refine ⟨TU, TV, fun r hr A => ?_⟩
  have key : ∀ {N : Type} [TopologicalSpace N] (S : GluedTetrahedra N)
      (hN : Canon.IsTopologicalManifoldWithBoundary 3 N) (R : Canon.GluedTriangulation N),
      S.toOtherGluing = R.toTetrahedralGluing →
        S.invariantSO3 r A = R.so3TuraevViroSum r (A ^ 2) := by
    intro N _ S hN R hR
    refine (S.turaevViroSO3_eq_other hN hr A).trans ?_
    obtain ⟨R, hR'⟩ := R
    subst hR
    rfl
  rw [key TU (hM.of_isOpenEmbedding U.isOpen.isOpenEmbedding_subtypeVal) _ hTU,
    key TV (hM.of_isOpenEmbedding V.isOpen.isOpenEmbedding_subtypeVal) _ hTV,
    ← G.so3TuraevViroSum_eq_mul_restrict U V hUc hVc h]
  exact T.turaevViroSO3_eq_other hM hr A

/-- **Upper growth rates of open and closed parts add.**  If all triangulations of two
complementary open and closed parts grow at most at the rates `A` and `B`, a triangulation of the
manifold grows at most at the rate `A + B`. -/
theorem upperGrowthRate_le_of_clopen (T : GluedTetrahedra M)
    (hM : TopManifold.IsTopologicalManifold 3 M) {U V : Opens M}
    (h : IsCompl (U : Set M) (V : Set M)) {A B : ℝ}
    (hA : ∀ TU : GluedTetrahedra U, TU.upperGrowthRate ≤ (A : EReal))
    (hB : ∀ TV : GluedTetrahedra V, TV.upperGrowthRate ≤ (B : EReal)) :
    T.upperGrowthRate ≤ ((A + B : ℝ) : EReal) := by
  have := hM.t2Space
  obtain ⟨TU, TV, hmul⟩ := T.exists_parts hM.toOther h
  have hU := hA TU
  have hV := hB TV
  rw [upperGrowthRate_eq_upperRate_invariantSO3] at hU hV ⊢
  exact upperRate_le_add_of_norm_le_mul (OddLevels.eventually_iff.2 ⟨3, fun r h3 _ => by
    rw [hmul r (by omega), norm_mul]⟩) hU hV

end TuraevViro.GluedTetrahedra

end
