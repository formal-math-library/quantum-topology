/-
Signs and orientations in the simplicial volume.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Duality
import Canon.Manifold3.GromovNorm.Proofs.OpenVolume.Chains

/-!
# The simplicial volume and the choice of orientation

The simplicial volume is not negative, a chain bounds the norm of its class from above, and on a
compact connected manifold the two orientations give the same simplicial volume.

## Main results

* `TuraevViro.Assembly.simplicialVolume_nonneg`
* `TuraevViro.Assembly.gromovNorm_ofChain_le`
* `TuraevViro.Assembly.simplicialVolume_eq_of_connectedSpace`
-/

noncomputable section

open Set TopManifold AlgebraicTopology
open Manifold3.GromovThurston Manifold3.Additivity SingularSubdivision

namespace TuraevViro.Assembly

variable {M : Type} [TopologicalSpace M] {n : ℕ}

/-- The simplicial volume is not negative. -/
theorem simplicialVolume_nonneg (μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ) :
    0 ≤ simplicialVolume μ :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ => hr ▸ Real.sInf_nonneg
    fun _ ⟨c, _, _, hc⟩ => hc ▸ SingularSubdivision.relativeChainNorm_nonneg c

/-- A chain bounds the norm of its class. -/
theorem gromovNorm_ofChain_le {B : Set M} {c : (singularChainComplexB ℝ (univ : Set M)).X n}
    (hc : IsCycleModulo ℝ univ B (subset_univ _) n c) :
    relativeHomology.gromovNorm univ B (subset_univ _) n
        (relativeHomology.ofChain ℝ univ B (subset_univ _) n c) ≤
      relativeChainNorm univ B n c :=
  csInf_le ⟨0, fun _ ⟨a, _, _, ha⟩ => ha ▸ SingularSubdivision.relativeChainNorm_nonneg a⟩
    ⟨c, hc, rfl, rfl⟩

/-- A class and its negative have one norm. -/
theorem gromovNorm_neg_le {B : Set M}
    (γ : relativeHomology ℝ (univ : Set M) B (subset_univ _) n) :
    relativeHomology.gromovNorm univ B (subset_univ _) n (-γ) ≤
      relativeHomology.gromovNorm univ B (subset_univ _) n γ := by
  obtain ⟨c, hc, rfl⟩ := exists_ofChain_eq γ
  refine le_csInf ⟨_, c, hc, rfl, rfl⟩ ?_
  rintro _ ⟨a, ha, hγ, rfl⟩
  obtain ⟨hna, hne⟩ := isCycleModulo_neg ℝ ha
  rw [← hγ, ← hne]
  refine (gromovNorm_ofChain_le hna).trans_eq ?_
  rw [← neg_one_smul ℝ a, SingularSubdivision.relativeChainNorm_smul, abs_neg, abs_one, one_mul]

variable [CompactSpace M] [ConnectedSpace M]

/-- Orientations of a compact connected manifold give one simplicial volume, one direction. -/
theorem simplicialVolume_le_of_connectedSpace (hM : IsTopologicalManifold (n + 1) M)
    (μ ν : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
    simplicialVolume ν ≤ simplicialVolume μ := by
  obtain ⟨z, hz, hzμ⟩ := exists_fundamental_chain hM μ
  refine le_csInf ⟨_, _, isCycle_univChain z hz, hzμ, rfl⟩ ?_
  rintro _ ⟨c₀, hc₀, hfund, rfl⟩
  obtain ⟨γ, hγ⟩ := exists_isRelativeFundamentalClass hM ν
  have hbdd : BddBelow {r | ∃ c : (singularChainComplexB ℤ (univ : Set M)).X (n + 1),
      IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c ∧
      IsRelativeFundamentalClass ν
        (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c) ∧
      relativeHomology.gromovNorm univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
        (relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c)) = r} :=
    ⟨0, fun _ ⟨_, _, _, hr⟩ => hr ▸ Real.sInf_nonneg
      fun _ ⟨a, _, _, ha⟩ => ha ▸ SingularSubdivision.relativeChainNorm_nonneg a⟩
  rcases eq_or_eq_neg_of_isRelativeFundamentalClass hM hfund hγ with h | h
  · exact csInf_le hbdd ⟨c₀, hc₀, h ▸ hγ, rfl⟩
  · obtain ⟨hn₀, hne₀⟩ := isCycleModulo_neg ℤ hc₀
    refine (csInf_le hbdd ⟨-c₀, hn₀, ?_, rfl⟩).trans ?_
    · rw [hne₀, ← h]
      exact hγ
    · rw [map_neg, (isCycleModulo_neg ℝ (isCycleModulo_changeCoeff (Int.castRingHom ℝ) hc₀)).2]
      exact gromovNorm_neg_le _

/-- The simplicial volume of a compact connected manifold does not depend on the orientation. -/
theorem simplicialVolume_eq_of_connectedSpace (hM : IsTopologicalManifold (n + 1) M)
    (μ ν : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
    simplicialVolume ν = simplicialVolume μ :=
  le_antisymm (simplicialVolume_le_of_connectedSpace hM μ ν)
    (simplicialVolume_le_of_connectedSpace hM ν μ)

end TuraevViro.Assembly
