/-
Surfaces cut through arcs that are run backwards.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.MonotoneArcs

/-!
# Arcs run backwards

A surface cut through arcs is cut through the same arcs run backwards, the vertices along a
reversed arc in the opposite order.  So some renumbering makes the vertices inside every arc
increase in the direction in which it is to be run: then the steps of paths through surfaces cut
in this way, the axis of a cylinder from one end and the arcs of pants from the other, have their
ends in one order.

## Main results

* `TuraevViro.Surfaces.IsParametrisedEdge.symm`: an edge run backwards.
* `TuraevViro.Surfaces.IsCutThrough.reverseArcs`, `TuraevViro.Surfaces.IsApart.reverseArcs`:
  **the arcs of `rev` run backwards.**
* `TuraevViro.Surfaces.IsCutThrough.exists_numberedBackwards`: the numbering increasing backwards.
-/

open Function Set BordismB TuraevViro AbstractSimplicialComplex ShortProofs.TuraevViroExtended
  ShortProofs.TuraevViroExtended.Pieces
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

/-- An edge run backwards. -/
theorem IsParametrisedEdge.symm {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {v w : Fin T.numVertices} {α β : ℝ → X} (h : IsParametrisedEdge T v w α)
    (hβ : ∀ s ∈ Icc (0 : ℝ) 1, β s = α (1 - s)) : IsParametrisedEdge T w v β := by
  refine ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2.1, fun s hs hy => ?_⟩
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have e : (Pi.single w (1 - s) + Pi.single v s : Fin T.numVertices → ℝ) =
      Pi.single v (1 - (1 - s)) + Pi.single w (1 - s) := by rw [sub_sub_cancel, add_comm]
  exact (congrArg T.toHomeomorph (Subtype.ext e)).trans
    ((h.2.2 _ hs' (e ▸ hy)).trans (hβ s hs).symm)

variable {n k N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k → ℝ → S.carrier} {κ : Type} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices}

/-- **A surface cut through arcs is cut through the arcs of `rev` run backwards.** -/
theorem IsCutThrough.reverseArcs (hcut : IsCutThrough U ℓ γ N φ v) (rev : Fin k → Bool) :
    IsCutThrough U ℓ (fun i t => if rev i then γ i (1 - t) else γ i t) N φ
      fun i a => if rev i then v i (N - a) else v i a := by
  refine ⟨hcut.strictMono, hcut.circle, fun i a ha => ?_, fun s hs hx => ?_⟩
  · cases hi : rev i
    · simpa using hcut.arc i a ha
    · have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have h := hcut.arc i (N - (a + 1)) (by omega)
      rw [show N - (a + 1) + 1 = N - a by omega] at h
      simp only [↓reduceIte]
      refine h.symm fun s _ => congrArg (γ i) ?_
      rw [Nat.cast_sub (by omega : a + 1 ≤ N)]
      push_cast
      field_simp
      ring
  · rcases hcut.full s hs (fun x hxs => (hx x hxs).imp_right fun ⟨i, a, ha, e⟩ => by
      cases hi : rev i
      · exact ⟨i, a, ha, by simpa [hi] using e⟩
      · exact ⟨i, N - a, N.sub_le a, by simpa [hi] using e⟩) with h | ⟨i, a, ha, h⟩ | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_)
      cases hi : rev i
      · exact ⟨i, a, ha, by simpa [hi] using h⟩
      · refine ⟨i, N - (a + 1), by omega, ?_⟩
        simp only [hi, ↓reduceIte]
        rw [h, Finset.pair_comm, show N - (N - (a + 1)) = a + 1 by omega,
          show N - (N - (a + 1) + 1) = a by omega]
    · exact Or.inr (Or.inr h)

/-- **The arcs of `rev` run backwards are apart**, from the other loop. -/
theorem IsApart.reverseArcs {st en : Fin k → Fin n} (hap : IsApart φ v st en)
    (rev : Fin k → Bool) :
    IsApart φ (fun i a => if rev i then v i (N - a) else v i a)
      (fun i => if rev i then en i else st i) (fun i => if rev i then st i else en i) := by
  refine ⟨fun i a h0 h => ?_, fun i i' a b h0 h hb e => ?_, fun i h => ?_, fun i h => ?_⟩
  · cases hi : rev i
    · simpa [hi] using hap.notMem_range i a h0 h
    · simpa [hi] using hap.notMem_range i (N - a) (by omega) (by omega)
  · cases hi : rev i <;> cases hi' : rev i' <;> simp only [hi, hi', ↓reduceIte,
      Bool.false_eq_true] at e
    · exact hap.eq_of_eq i i' a b h0 h hb e
    · obtain ⟨rfl, -⟩ := hap.eq_of_eq i i' a (N - b) h0 h (N.sub_le b) e
      simp [hi] at hi'
    · obtain ⟨rfl, -⟩ := hap.eq_of_eq i i' (N - a) b (by omega) (by omega) hb e
      simp [hi] at hi'
    · obtain ⟨rfl, h'⟩ := hap.eq_of_eq i i' (N - a) (N - b) (by omega) (by omega) (N.sub_le b) e
      exact ⟨rfl, by omega⟩
  · cases hi : rev i
    · simpa [hi] using hap.start i h
    · simpa [hi] using hap.finish i h
  · cases hi : rev i
    · simpa [hi] using hap.finish i h
    · simpa [hi] using hap.start i h

/-- **A numbering with the arcs increasing backwards**: the loops first, each arc increasing inside
when run from its finish. -/
theorem IsCutThrough.exists_numberedBackwards (hcut : IsCutThrough U ℓ γ N φ v)
    {st en : Fin k → Fin n} (hap : IsApart φ v st en) (hN : 1 < N) :
    ∃ (U₁ : SurfaceTriangulation false S q)
      (e : Fin U.triangulation.numVertices ≃ Fin U₁.triangulation.numVertices),
      IsRelabelling U.closure U₁.closure e (Equiv.refl κ) ∧
      (∀ s, s.image e ∈ U₁.triangulation.faces ↔ s ∈ U.triangulation.faces) ∧
      (∀ (y : U.triangulation.complex.stdRealization)
        (y' : U₁.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin U₁.triangulation.numVertices → ℝ) (e u) =
          (y : Fin U.triangulation.numVertices → ℝ) u) →
        U₁.triangulation.toHomeomorph y' = U.triangulation.toHomeomorph y) ∧
      (∀ a b c, U₁.triangulation.IsPositiveOrdering S.orientation ![e a, e b, e c] ↔
        U.triangulation.IsPositiveOrdering S.orientation ![a, b, c]) ∧
      IsCutThrough U₁ ℓ γ N (e ∘ φ) (fun i a => e (v i a)) ∧
      IsApart (e ∘ φ) (fun i a => e (v i a)) st en ∧
      ∀ i a, a < N → (e (v i (N - a)) < e (v i (N - (a + 1))) ↔ a + 1 ≠ N) := by
  obtain ⟨U₁, e, hrel, hfaces, hpt, hpos, hcut₁, -, hstep⟩ :=
    (hcut.reverseArcs fun _ => true).exists_numberedAlike (hap.reverseArcs fun _ => true) hN
  simp only [↓reduceIte] at hcut₁ hstep
  have h := hcut₁.reverseArcs fun _ => true
  simp only [↓reduceIte, sub_sub_cancel] at h
  refine ⟨U₁, e, hrel, hfaces, hpt, hpos, ⟨h.strictMono, h.circle, fun i a ha => ?_,
    fun s hs hx => ?_⟩, ⟨fun i a h0 ha ⟨m, hm⟩ => hap.notMem_range i a h0 ha ⟨m, e.injective hm⟩,
    fun i i' a b h0 ha hb he => hap.eq_of_eq i i' a b h0 ha hb (e.injective he),
    fun i hi => congrArg e (hap.start i hi), fun i hi => congrArg e (hap.finish i hi)⟩, hstep⟩
  · simpa [Nat.sub_sub_self ha.le, Nat.sub_sub_self (Nat.succ_le_of_lt ha)] using h.arc i a ha
  · rcases h.full s hs (fun x hxs => (hx x hxs).imp_right fun ⟨i, a, ha, e'⟩ =>
      ⟨i, a, ha, by rw [Nat.sub_sub_self ha]; exact e'⟩) with h' | ⟨i, a, ha, h'⟩ | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨i, a, ha, by
        simpa [Nat.sub_sub_self ha.le, Nat.sub_sub_self (Nat.succ_le_of_lt ha)] using h'⟩)
    · exact Or.inr (Or.inr h')

end TuraevViro.Surfaces
