/-
Ambient isotopy of subsets of a smooth manifold, with compact support.
-/
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Ambient isotopy of subsets of a manifold

Two subsets of a smooth manifold `M` are ambient isotopic when a smooth isotopy of `M` with
compact support, starting at the identity, carries one onto the other.  The subsets are
arbitrary: links, framed links recorded as unions of bands, surfaces.

## Main definitions

* `Skein.AmbientIsotopic I S T`: the subsets `S` and `T` of `M` are ambient isotopic.

## Main statements

* `Skein.AmbientIsotopic.refl`, `Skein.AmbientIsotopic.symm`, `Skein.AmbientIsotopic.trans`:
  ambient isotopy is an equivalence relation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two subsets `S` and `T` of a manifold `M` are ambient isotopic: some smooth isotopy of `M`
with compact support, starting at the identity, moves `S` onto `T`.  The isotopy is given as a
diffeomorphism `Φ` of `ℝ × M` which preserves the first coordinate (the time); its time-`t` map
is `x ↦ (Φ (t, x)).2`.  It is the identity at time `0`, at every time it fixes every point
outside one compact subset of `M`, and its time-`1` map carries `S` onto `T`.

See more: przytycki-fundamentals-kbsm p.4
See more: fkl-unicity p.12
Convention: the time of an isotopy runs over the whole real line and only the times 0 and 1 are used; the isotopy has compact support, which for links in a vector space gives the same relation as smooth ambient isotopy without it. -/
def AmbientIsotopic (S T : Set M) : Prop :=
  ∃ Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M),
    (∀ p, (Φ p).1 = p.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧
    (∃ K : Set M, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = (t, x)) ∧
    (fun x => (Φ (1, x)).2) '' S = T

variable {I}

/-- Every subset is ambient isotopic to itself, by the constant isotopy. -/
theorem AmbientIsotopic.refl (S : Set M) : AmbientIsotopic I S S :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩,
    by simp⟩

/-- Ambient isotopy is symmetric: run the inverse diffeomorphisms. -/
theorem AmbientIsotopic.symm {S T : Set M} (h : AmbientIsotopic I S T) :
    AmbientIsotopic I T S := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, rfl⟩ := h
  have key : ∀ t x, Φ (t, x) = (t, (Φ (t, x)).2) := fun t x => Prod.ext (h1 (t, x)) rfl
  refine ⟨Φ.symm, fun p => ?_, fun x => ?_, ⟨K, hK, fun t x hx => ?_⟩, ?_⟩
  · have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  · rw [← h0 x, Φ.symm_apply_apply, h0]
  · rw [← hKΦ t x hx, Φ.symm_apply_apply, hKΦ t x hx]
  · rw [Set.image_image]
    have : ∀ x, (Φ.symm (1, (Φ (1, x)).2)).2 = x := fun x => by
      rw [← key 1 x, Φ.symm_apply_apply]
    simp [this]

/-- Ambient isotopy is transitive: compose the two isotopies time by time. -/
theorem AmbientIsotopic.trans {S T U : Set M} (h : AmbientIsotopic I S T)
    (h' : AmbientIsotopic I T U) : AmbientIsotopic I S U := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, rfl⟩ := h
  obtain ⟨Ψ, k1, k0, ⟨K', hK', hKΨ⟩, rfl⟩ := h'
  have key : ∀ t x, Φ (t, x) = (t, (Φ (t, x)).2) := fun t x => Prod.ext (h1 (t, x)) rfl
  refine ⟨Φ.trans Ψ, fun p => ?_, fun x => ?_, ⟨K ∪ K', hK.union hK', fun t x hx => ?_⟩, ?_⟩
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [k1, h1]
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [h0, k0]
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [hKΦ t x fun h => hx (Or.inl h), hKΨ t x fun h => hx (Or.inr h)]
  · rw [Set.image_image]
    congr 1
    funext x
    simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [← key 1 x]

end Skein
