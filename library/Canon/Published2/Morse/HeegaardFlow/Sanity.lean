import Canon.Lemmas.Links2.Morse.Increase
import Canon.Published2.Morse.GradientLike.Sanity
import Canon.Published2.Morse.HeegaardFlow

/-!
# Tests for Heegaard flows

The three-sphere has a Heegaard flow of genus one. The genus is the number of critical points of
index one. Trajectories between critical points lead to a greater index, so those into a point of
index one come from the minimum and those out of a point of index two go to the maximum. The zero
field gives no Heegaard flow, and the values at the minimum and the maximum are zero and three.
-/

namespace Published2.HeegaardFlowSanity

open Published2.Morse Published2.Morse.GradientLikeSanity Set Manifold
open scoped Manifold ContDiff Topology

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {f : M → ℝ}
  {ξ : ∀ x : M, TangentSpace (𝓡 3) x} {p q x : M}

/-- The three-sphere has a Heegaard flow. -/
theorem exists_isHeegaardFlow_sphere :
    ∃ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) (ξ : ∀ x, TangentSpace (𝓡 3) x),
      IsHeegaardFlow f ξ ∧ splittingGenus f = 1 := by
  obtain ⟨f, ξ, h₁, h₂, h₃⟩ := exists_isGradientLike_sphere
  have hcard : ∀ k ≤ 3, {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k}.ncard = 1 :=
    fun k hk => by
      obtain ⟨p, hp, hu⟩ := h₃ k hk
      exact ncard_eq_one.2 ⟨p, eq_singleton_iff_unique_mem.2 ⟨hp, hu⟩⟩
  refine ⟨f, ξ, ⟨h₂, h₁, fun k hk => h₃ k ?_⟩, ?_⟩
  · rcases hk with rfl | rfl <;> norm_num
  · rw [splittingGenus, hcard 1 (by norm_num), hcard 0 (by norm_num)]
    norm_num

/-- The genus of a Heegaard flow is the number of critical points of index one. -/
theorem splittingGenus_eq (h : IsHeegaardFlow f ξ) :
    splittingGenus f = {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1}.ncard := by
  obtain ⟨p, hp, hu⟩ := h.existsUnique 0 (by simp)
  have : {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 0}.ncard = 1 :=
    ncard_eq_one.2 ⟨p, eq_singleton_iff_unique_mem.2 ⟨hp, hu⟩⟩
  rw [splittingGenus, this]
  push_cast
  ring

/-- A trajectory from one critical point to another leads to a greater index. -/
theorem index_lt (h : IsHeegaardFlow f ξ) (hp : IsCriticalPoint (𝓡 3) f p)
    (hq : IsCriticalPoint (𝓡 3) f q) (hpq : p ≠ q) (hx : x ∈ unstableManifold ξ p)
    (hx' : x ∈ stableManifold ξ q) : morseIndexB (𝓡 3) f p < morseIndexB (𝓡 3) f q := by
  have := h.isGradientLike.lt_of_mem hx hx' hpq
  rw [h.isSelfIndexing.apply_eq p hp, h.isSelfIndexing.apply_eq q hq] at this
  exact_mod_cast this

/-- A trajectory into a critical point of index one, other than the point itself, comes from the
minimum. -/
theorem index_eq_zero (h : IsHeegaardFlow f ξ) (hp : IsCriticalPoint (𝓡 3) f p)
    (hq : IsCriticalPoint (𝓡 3) f q) (hq' : morseIndexB (𝓡 3) f q = 1) (hxq : x ≠ q)
    (hx : x ∈ unstableManifold ξ p) (hx' : x ∈ stableManifold ξ q) :
    morseIndexB (𝓡 3) f p = 0 := by
  rcases eq_or_ne p q with rfl | hpq
  · exact absurd (h.isGradientLike.eq_of_le hx hx' le_rfl).1 hxq
  · exact Nat.lt_one_iff.1 (hq' ▸ index_lt h hp hq hpq hx hx')

/-- The function of a Heegaard flow has the value zero at its minimum. -/
theorem exists_apply_eq_zero (h : IsHeegaardFlow f ξ) :
    ∃ p, IsCriticalPoint (𝓡 3) f p ∧ f p = 0 := by
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := h.existsUnique 0 (by simp)
  exact ⟨p, hp, by rw [h.isSelfIndexing.apply_eq p hp, hp', Nat.cast_zero]⟩

/-- The function of a Heegaard flow has the value three at its maximum. -/
theorem exists_apply_eq_three (h : IsHeegaardFlow f ξ) :
    ∃ p, IsCriticalPoint (𝓡 3) f p ∧ f p = 3 := by
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := h.existsUnique 3 (by simp)
  exact ⟨p, hp, by rw [h.isSelfIndexing.apply_eq p hp, hp', Nat.cast_ofNat]⟩

omit [CompactSpace M] [T2Space M] in
/-- The zeros of a gradient-like field are isolated; so the zero field is gradient-like for no
function with a critical point. -/
theorem not_isGradientLike_zero (hp : IsCriticalPoint (𝓡 3) f p) :
    ¬ IsGradientLike (𝓡 3) f (fun _ => 0) := fun h => by
  obtain ⟨n, k, φ, -, hφ⟩ := h.exists_chart p hp
  have h₁ : φ.source = {p} := eq_singleton_iff_unique_mem.2
    ⟨hφ.mem_source, fun x hx => (eq_zero_iff_of_isLinearChart hφ hx).1 rfl⟩
  obtain rfl : 3 = n := finrank_euclideanSpace_fin.symm.trans (finrank_eq hφ.toIsCentredChart)
  have h₂ : IsOpen ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← hφ.apply_eq_zero, ← image_singleton, ← h₁, φ.image_source_eq_target]
    exact φ.open_target
  exact not_isOpen_singleton _ h₂

/-- The zero field gives no Heegaard flow. -/
theorem not_isHeegaardFlow_zero : ¬ IsHeegaardFlow f (fun _ => 0) := fun h => by
  obtain ⟨p, ⟨hp, -⟩, -⟩ := h.existsUnique 0 (by simp)
  exact not_isGradientLike_zero hp h.isGradientLike

end Published2.HeegaardFlowSanity
