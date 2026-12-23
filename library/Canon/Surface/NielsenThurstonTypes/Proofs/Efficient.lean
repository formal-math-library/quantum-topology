/-
Efficient representatives of a mapping class.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Collapsible
import Canon.Lemmas.Surface.FatGraph.Efficient.Existence
import Canon.Lemmas.Surface.FatGraph.GrowthDecrease
import Canon.Surface.NielsenThurstonTypes.Proofs.Normal
import Canon.Surface.NielsenThurstonTypes.Proofs.Periodic
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible
import Canon.Surface.NielsenThurstonTypes.Proofs.Representative
import Canon.Surface.NielsenThurstonTypes.Proofs.Split

/-!
# Efficient representatives

Among the normal representatives of a class take one least in growth, then in darts, then in the
lengths of the images.  Unless the class is periodic or reducible it is irreducible and tight, all
its iterates are immersed and it carries gluing data.

* `Surface.FatGraph.exists_minimal`: the least representative.
* `Surface.FatGraph.exists_unit_or_efficient`: representatives with words of one dart, or efficient
  ones.
* `Surface.FatGraph.exists_efficient`: efficient representatives.
-/

noncomputable section

open scoped Manifold

namespace Surface

namespace FatGraph

variable {G : FatGraph}
variable {S Sbar : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] {o : Manifold.Orientation (𝓡 2) S}
  {ι : S → Sbar} {n₀ n : ℕ} {f : HomeoMod o (∅ : Set S)}

/-- A proper invariant subgraph lies in a maximal one. -/
theorem FatMap.exists_maximal_isInvariant {g : FatMap G G} {A : Set G.Dart} (hne : A.Nonempty)
    (hs : G.IsSubgraph A) (hi : g.IsInvariant A) (hu : A ≠ Set.univ) :
    ∃ B : Set G.Dart, B.Nonempty ∧ G.IsSubgraph B ∧ g.IsInvariant B ∧ B ≠ Set.univ ∧
      ∀ C : Set G.Dart, G.IsSubgraph C → g.IsInvariant C → B ⊆ C → C = B ∨ C = Set.univ := by
  obtain ⟨B, hB⟩ := (Set.toFinite {B : Set G.Dart | A ⊆ B ∧ G.IsSubgraph B ∧ g.IsInvariant B ∧
    B ≠ Set.univ}).exists_maximal ⟨A, subset_rfl, hs, hi, hu⟩
  obtain ⟨⟨hAB, h₁, h₂, h₃⟩, hmax⟩ := hB
  refine ⟨B, hne.mono hAB, h₁, h₂, h₃, fun C c₁ c₂ hBC => ?_⟩
  by_cases hC : C = Set.univ
  · exact Or.inr hC
  · exact Or.inl (subset_antisymm (hmax ⟨hAB.trans hBC, c₁, c₂, hC⟩ hBC) hBC)

/-- A representative least in growth, then in darts, then in the lengths of the images. -/
theorem exists_minimal (hS : IsPuncturedSurface ι n₀ n) (hn : 1 ≤ n) (hχ : 2 < 2 * n₀ + n)
    (f : HomeoMod o (∅ : Set S)) :
    ∃ (G : FatGraph) (g : FatMap G G), Represents g f ∧ G.IsNormal ∧
      (∀ (G' : FatGraph) (g' : FatMap G' G'), Represents g' f → g.growth ≤ g'.growth) ∧
      (∀ (G' : FatGraph) (g' : FatMap G' G'), Represents g' f → g'.growth ≤ g.growth →
        Nat.card G.Dart ≤ Nat.card G'.Dart ∧
        (Nat.card G'.Dart = Nat.card G.Dart → G'.IsNormal → g.totalLength ≤ g'.totalLength)) := by
  classical
  have hnormal := fun {G : FatGraph} {g : FatMap G G} (h : Represents g f) =>
    h.exists_normal_of_isPuncturedSurface hS hχ
  obtain ⟨G₁, g₁, hn₁, h₁⟩ := exists_represents hS hn hχ f
  have hcard : ∀ (G : FatGraph) (g : FatMap G G), Represents g f → G.IsNormal →
      Nat.card G.Dart ≤ 6 * (2 * n₀ + n - 2) := fun G g ⟨θ, _⟩ hG => by
    have := card_dart_le hS θ hG
    omega
  -- least growth
  let R : Set ℝ := {r | r ≤ g₁.growth ∧ ∃ (G : FatGraph) (g : FatMap G G),
    Represents g f ∧ G.IsNormal ∧ g.growth = r}
  have hfin : R.Finite := (finite_growth (6 * (2 * n₀ + n - 2)) g₁.growth).subset
    fun r ⟨hr, G, g, hg, hG, e⟩ => ⟨hr, G, g, hcard G g hg hG, e⟩
  obtain ⟨L, ⟨hL, G₂, g₂, h₂, hn₂, rfl⟩, hmin⟩ :=
    hfin.exists_minimal ⟨g₁.growth, le_rfl, G₁, g₁, h₁, hn₁, rfl⟩
  have hle : ∀ (G' : FatGraph) (g' : FatMap G' G'), Represents g' f → g₂.growth ≤ g'.growth := by
    intro G' g' hg'
    obtain ⟨G'', g'', hg'', hn'', he'', -⟩ := hnormal hg'
    by_contra hlt
    push Not at hlt
    exact absurd (hmin ⟨(he''.trans_lt hlt).le.trans hL, G'', g'', hg'', hn'', rfl⟩
      (he''.trans_lt hlt).le) (not_le.2 (he''.trans_lt hlt))
  -- least size
  let P : ℕ → Prop := fun c => ∃ (G : FatGraph) (g : FatMap G G), Represents g f ∧ G.IsNormal ∧
    g.growth ≤ g₂.growth ∧ Nat.card G.Dart = c
  have hP : ∃ c, P c := ⟨_, G₂, g₂, h₂, hn₂, le_rfl, rfl⟩
  let c := Nat.find hP
  let Q : ℕ → Prop := fun t => ∃ (G : FatGraph) (g : FatMap G G), Represents g f ∧ G.IsNormal ∧
    g.growth ≤ g₂.growth ∧ Nat.card G.Dart = c ∧ g.totalLength = t
  have hQ : ∃ t, Q t := by
    obtain ⟨G, g, a1, a2, a3, a4⟩ := Nat.find_spec hP
    exact ⟨_, G, g, a1, a2, a3, a4, rfl⟩
  obtain ⟨G, g, hg, hG, hgr, hc, ht⟩ := Nat.find_spec hQ
  refine ⟨G, g, hg, hG, fun G' g' hg' => hgr.trans (hle G' g' hg'), fun G' g' hg' hg'le => ?_⟩
  refine ⟨?_, fun hceq hn' => ?_⟩
  · obtain ⟨G'', g'', hg'', hn'', he'', hcard'⟩ := hnormal hg'
    rw [hc]
    exact (Nat.find_min' hP ⟨G'', g'', hg'', hn'', he''.trans (hg'le.trans hgr), rfl⟩).trans hcard'
  · rw [ht]
    exact Nat.find_min' hQ ⟨G', g', hg', hn', hg'le.trans hgr, hceq.trans hc, rfl⟩

/-- A class which is not reducible has an irreducible representative whose words have one dart, or
an irreducible one of growth above one, all iterates immersed, with gluing data. -/
theorem exists_unit_or_efficient (hS : IsPuncturedSurface ι n₀ n) (hn : 1 ≤ n)
    (hχ : 2 < 2 * n₀ + n) {f : HomeoMod o (∅ : Set S)} (hred : ¬ IsReducibleClass f) :
    (∃ (G : FatGraph) (g : FatMap G G), Represents g f ∧ g.IsIrreducible ∧
        ∀ d, (g.word d).length = 1) ∨
      ∃ (G : FatGraph) (g : FatMap G G), Represents g f ∧ G.IsNormal ∧ g.IsIrreducible ∧
        1 < g.growth ∧ g.IsTight ∧ (∀ k, (g.iter k).IsImmersed) ∧ Nonempty g.GluingData := by
  classical
  have hsp : ∀ (G : FatGraph) (g : FatMap G G), Represents g f →
      G.IsConnected ∧ ¬ G.IsContractible Set.univ := fun G g ⟨θ, _⟩ =>
    ⟨⟨nonempty_dart_of_homeomorph hS θ, exists_isWalk_of_homeomorph hS θ⟩,
      not_isContractible_univ hS hχ θ⟩
  obtain ⟨G, g, hg, hG, hmin, hmin'⟩ := exists_minimal hS hn hχ f
  have : ConnectedSpace S := hS.connectedSpace
  have : Nonempty G.Dart := let ⟨θ, _⟩ := hg; nonempty_dart_of_homeomorph hS θ
  have hirr : g.IsIrreducible := by
    intro A hne hs hi
    by_contra hA
    obtain ⟨B, hB, hBs, hBi, hBu, hmax⟩ := g.exists_maximal_isInvariant hne hs hi hA
    rcases hg.isReducibleClass_or_collapse hS hG hBs hBi hBu hmax with h | ⟨hc, hw⟩
    · exact hred h
    · obtain ⟨G', g', a, b, c⟩ := hg.exists_collapse hc hB hBu hBi hw
      exact absurd (hmin' G' g' a b).1 (not_le.2 c)
  rcases (g.one_le_growth).eq_or_lt with h1 | h1
  · exact Or.inl ⟨G, g, hg, hirr, hirr.length_word_eq_one h1.symm⟩
  have htight : g.IsTight := by
    by_contra ht
    obtain ⟨G', g', a, ⟨hb, hb'⟩, -⟩ :=
      exists_isSmaller_of_not_isTight (hsp G g hg).1 (hsp G g hg).2 hg ht
    obtain ⟨hc, hc'⟩ := hmin' G' g' a hb
    rcases hb' with h | ⟨h, hlt, hn'⟩
    · exact absurd hc (not_le.2 h)
    · exact absurd (hc' h (hn' hG)) (not_le.2 hlt)
  have himm : ∀ k, (g.iter k).IsImmersed := fun k => by
    by_contra hk
    obtain ⟨G', g', a, b⟩ := exists_growth_lt_of_not_isImmersed hsp hg hirr h1 hk
    exact absurd (hmin G' g' a) (not_le.2 b)
  rcases hg.nonempty_gluingData_or_exists_isSplit hirr h1 himm htight with hD | ⟨E, hE⟩
  · exact Or.inr ⟨G, g, hg, hG, hirr, h1, htight, himm, hD⟩
  · exact absurd (hg.isReducibleClass_of_isSplit hS hirr h1 hE) hred

/-- **Efficient representatives.** A class which is neither periodic nor reducible has an
irreducible representative of growth above one, all iterates immersed, with gluing data. -/
theorem exists_efficient (hS : IsPuncturedSurface ι n₀ n) (hn : 1 ≤ n) (hχ : 2 < 2 * n₀ + n)
    (f : HomeoMod o (∅ : Set S)) :
    IsPeriodicClass f ∨ IsReducibleClass f ∨ ∃ (G : FatGraph) (g : FatMap G G),
      Represents g f ∧ G.IsNormal ∧ g.IsIrreducible ∧ 1 < g.growth ∧ g.IsTight ∧
        (∀ k, (g.iter k).IsImmersed) ∧ Nonempty g.GluingData := by
  by_cases hred : IsReducibleClass f
  · exact Or.inr (Or.inl hred)
  rcases exists_unit_or_efficient hS hn hχ hred with ⟨G, g, hg, hirr, h1⟩ | h
  · exact Or.inl (hg.isPeriodicClass_of_isIrreducible hS hχ h1 hirr)
  · exact Or.inr (Or.inr h)

end FatGraph

end Surface

end
