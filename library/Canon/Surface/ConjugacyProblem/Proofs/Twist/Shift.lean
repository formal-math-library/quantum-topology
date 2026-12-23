/-
Positions of ends beyond one line, and of translated ends.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Position

/-!
# Ends beyond one line

Ends beyond one line beside `L` have the same position up to one against every line across `L`,
and conjugating by a power of the translation moves a position by the power.  So twists along
disjoint bands shift positions by their exponents up to one.

## Main results

* `NormalSurfaces.Conjugacy.endPos_conj_zpow`: translated ends.
* `NormalSurfaces.Conjugacy.EndsBeyond.natAbs_endPos_sub_le`: ends beyond one line.
-/

noncomputable section

open Set Function Filter Topology Canon Surface
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

section

variable {F : Type} {E : Type} [TopologicalSpace E] {p : E → F}

/-- Conjugating an element moves its position by the power. -/
theorem endPos_conj_zpow {γ g : Canon.deckTransformations p} {S : Set E} {k : ℤ}
    (hk : ∀ m : ℤ, ¬ SameEnds (γ ^ m • S) g γ⁻¹ ↔ m ≤ k) (i : ℤ) :
    endPos γ S (γ ^ i * g * (γ ^ i)⁻¹) = k + i := by
  refine endPos_eq fun m => ?_
  rw [← sub_le_iff_le_add, ← hk (m - i)]
  refine not_congr ?_
  rw [show γ ^ m • S = γ ^ i • γ ^ (m - i) • S by
    rw [smul_smul, ← zpow_add, add_sub_cancel], sameEnds_smul]
  rw [show (γ ^ i)⁻¹ * (γ ^ i * g * (γ ^ i)⁻¹) * γ ^ i = g by group,
    show (γ ^ i)⁻¹ * γ⁻¹ * γ ^ i = γ⁻¹ by group]

end

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier} {L D X : Line p}
  {g h : Canon.deckTransformations p}

/-- **Ends beyond one line have one position up to one.** -/
theorem EndsBeyond.natAbs_endPos_sub_le (hp : IsCoveringMap p) (hps : Surjective p)
    (hg : EndsBeyond L D g) (hh : EndsBeyond L D h) (hX : InPosition L X)
    (hXL : (L.range ∩ X.range).Nonempty) (hXD : InPosition D X) :
    (endPos L.elt X.range g - endPos L.elt X.range h).natAbs ≤ 1 := by
  by_cases hmeet : ∃ k : ℤ, (D.range ∩ L.elt ^ k • X.range).Nonempty
  · obtain ⟨k, hk⟩ := hmeet
    have h₁ := hg.endPos_bounds hp hps hX hXL hXD hk
    have h₂ := hh.endPos_bounds hp hps hX hXL hXD hk
    omega
  -- no translate separates the two ends
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨τ, a, hτ, hLa, hγ, -⟩ := hg.beside.exists_side hp
  obtain ⟨σ, hσ⟩ := exists_isSide o hp X
  obtain ⟨_, ⟨s₀, rfl⟩, hzX⟩ := hXL
  obtain ⟨b, -, -, -, hγX⟩ := hX.symm.exists_eventually o hp hps hσ hzX
  obtain ⟨c, hc⟩ := hτ.exists_eventually (g := g) (D.zpow_notMem_of_sameEnds hp hg.same)
    (D.smul_lift_zero_mem hp)
  obtain ⟨n, hn⟩ := (hc (L.lift 0)).exists
  have hca : c = !a := by
    rw [Bool.eq_not]
    exact fun e => hg.beyond ((hτ.sameEnds_iff hc hγ).2 e)
  have key : ∀ {f : Canon.deckTransformations p}, EndsBeyond L D f → ∀ m : ℤ,
      SameEnds (L.elt ^ m • X.range) f L.elt⁻¹ ↔ σ (L.elt ^ (-m) • g ^ n • L.lift 0) = !b :=
    fun hf m => hf.behind_iff_side hp hτ hLa hγ hσ hγX ⟨_, mem_range_self s₀, hzX⟩
      (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hne => hmeet ⟨m, hne⟩))
      hn.1 (hn.2.trans hca)
  simp only [endPos, key hg, key hh, sub_self, Int.natAbs_zero, zero_le]

end NormalSurfaces.Conjugacy

end
