import Canon.Published2.Morse.HandlebodyLevel
import Canon.Published2.Morse.HeegaardFlow.Sanity

/-!
# Tests for handlebody levels

The level `3/2` of a Heegaard flow is a handlebody level, and its genus is the genus of the
splitting. The genus of a handlebody level is unique, and it is zero below all points of index one.
The values at critical points and the levels above points of index two are no handlebody levels, nor
are the levels below the minimum, and the zero field has none.
-/

namespace Published2.HandlebodyLevelSanity

open Published2.Morse Published2.Morse.GradientLikeSanity Published2.HeegaardFlowSanity Set Manifold
open scoped Manifold ContDiff Topology

section Three

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {f : M → ℝ}
  {ξ : ∀ x : M, TangentSpace (𝓡 3) x} {c : ℝ} {g : ℕ}

/-- The level `3/2` of a Heegaard flow with finitely many critical points of index one is a
handlebody level, of the genus of the splitting. -/
theorem isHandlebodyLevel_of_isHeegaardFlow (h : IsHeegaardFlow f ξ)
    (hg : {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1}.encard = g) :
    IsHandlebodyLevel f ξ (3 / 2) g ∧ splittingGenus f = g := by
  have hlt (n : ℕ) : (n : ℝ) < 3 / 2 ↔ n ≤ 1 := by
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · have : (n : ℝ) < (2 : ℕ) := hn.trans (by norm_num)
      exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 this)
    · have : (n : ℝ) ≤ (1 : ℕ) := Nat.cast_le.2 hn
      exact this.trans_lt (by norm_num)
  have hlt' : ∀ p, IsCriticalPoint (𝓡 3) f p → (f p < 3 / 2 ↔ morseIndexB (𝓡 3) f p ≤ 1) :=
    fun p hp => by rw [h.isSelfIndexing.apply_eq p hp, hlt]
  refine ⟨⟨h.isGradientLike, fun p hp h' => ?_, ?_, ?_, fun p hp => (hlt' p hp).1⟩, ?_⟩
  · rw [h.isSelfIndexing.apply_eq p hp, eq_div_iff two_ne_zero] at h'
    have : morseIndexB (𝓡 3) f p * 2 = 3 := by exact_mod_cast h'
    omega
  · obtain ⟨p, ⟨hp, hp'⟩, hu⟩ := h.existsUnique 0 (by simp)
    exact ⟨p, ⟨hp, (hlt' p hp).2 (by omega), hp'⟩, fun q hq => hu q ⟨hq.1, hq.2.2⟩⟩
  · rw [← hg]
    congr 1
    ext p
    exact ⟨fun hp => ⟨hp.1, hp.2.2⟩, fun hp => ⟨hp.1, (hlt' p hp.1).2 hp.2.le, hp.2⟩⟩
  · rw [splittingGenus_eq h, Set.ncard_def, hg]
    rfl

/-- The three-sphere has a function with a handlebody level of genus one. -/
theorem exists_isHandlebodyLevel_sphere :
    ∃ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) (ξ : ∀ x, TangentSpace (𝓡 3) x),
      IsHandlebodyLevel f ξ (3 / 2) 1 := by
  obtain ⟨f, ξ, h, h'⟩ := exists_isHeegaardFlow_sphere
  refine ⟨f, ξ, (isHandlebodyLevel_of_isHeegaardFlow h ?_).1⟩
  rw [splittingGenus_eq h] at h'
  have : {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1}.ncard = 1 := by
    exact_mod_cast h'
  obtain ⟨p, hp⟩ := ncard_eq_one.1 this
  rw [hp, encard_singleton]
  rfl

/-- The zero field has no handlebody level. -/
theorem not_isHandlebodyLevel_zero : ¬ IsHandlebodyLevel (n := 3) f (fun _ => 0) c g := fun h => by
  obtain ⟨p, ⟨hp, -⟩, -⟩ := h.existsUnique_minimum
  exact not_isGradientLike_zero hp h.isGradientLike

end Three

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] {f : M → ℝ}
  {ξ : ∀ x : M, TangentSpace (𝓡 n) x} {c : ℝ} {g : ℕ}

/-- The genus of a handlebody level is unique. -/
theorem genus_unique {g' : ℕ} (h : IsHandlebodyLevel f ξ c g) (h' : IsHandlebodyLevel f ξ c g') :
    g = g' := by
  exact_mod_cast h.encard_saddles.symm.trans h'.encard_saddles

/-- A handlebody level below all critical points of index one has genus zero. -/
theorem genus_eq_zero (h : IsHandlebodyLevel f ξ c g)
    (h' : ∀ p, IsCriticalPoint (𝓡 n) f p → morseIndexB (𝓡 n) f p = 1 → c ≤ f p) : g = 0 := by
  have h₁ : {p | IsCriticalPoint (𝓡 n) f p ∧ f p < c ∧ morseIndexB (𝓡 n) f p = 1} = ∅ :=
    eq_empty_of_forall_notMem fun p hp => (h' p hp.1 hp.2.2).not_gt hp.2.1
  have h₂ := h.encard_saddles
  rw [h₁, encard_empty] at h₂
  exact_mod_cast h₂.symm

/-- Below a handlebody level the function takes values. -/
theorem exists_lt (h : IsHandlebodyLevel f ξ c g) : ∃ x, f x < c := by
  obtain ⟨p, hp, -⟩ := h.existsUnique_minimum
  exact ⟨p, hp.2.1⟩

/-- The value of a self-indexing function at its points of index two and the levels above it are no
handlebody levels. -/
theorem lt_two_of_isHandlebodyLevel (hf : IsSelfIndexing (𝓡 n) f) {p : M}
    (hp : IsCriticalPoint (𝓡 n) f p) (hp' : morseIndexB (𝓡 n) f p = 2)
    (h : IsHandlebodyLevel f ξ c g) : c < 2 := by
  have h₁ : f p = 2 := by rw [hf.apply_eq p hp, hp', Nat.cast_two]
  by_contra hc
  rcases (not_lt.1 hc).eq_or_lt with rfl | hc
  · exact h.apply_ne p hp h₁
  · have := h.index_le_one p hp (h₁.trans_lt hc)
    omega

end Published2.HandlebodyLevelSanity
