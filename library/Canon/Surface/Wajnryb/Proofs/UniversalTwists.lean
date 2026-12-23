/-
Configurations of twists and the second homology of the mapping class group.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.SecondHomologyRep
import Canon.Surface.Wajnryb.Proofs.PresentationUniversal

/-!
# Configurations of twists and the second homology of the mapping class group

On a closed oriented surface of genus three or more there is a configuration with its left twists,
which are a universal family for Wajnryb's relations.  An integer two-cocycle whose chain value at
such a family is not zero makes the second homology of the mapping class group infinite cyclic in
genus four and more, and in genus three and more makes the second cohomology infinite cyclic, the
class of the cocycle being its chain value times a generator.

## Main results

* `Surface.ClosedOriented.exists_twistConfiguration`
* `Surface.ClosedOriented.nonempty_H2_addEquiv_int_of_chainValue`
* `Surface.ClosedOriented.exists_generator_H2_of_chainValue`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Surface

open Wajnryb

/-- **Configurations exist.** A chain with a chain neighbourhood and the left twists about its
curves. -/
theorem ClosedOriented.exists_twistConfiguration {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}
    (Sg : ClosedOriented S g) (hg : 3 ≤ g) :
    ∃ (c : ℕ → Set S) (d N : Set S) (T : Fin (2 * g + 1) → HomeoMod Sg.orientation (∅ : Set S)),
      IsCurveChain (fun i : Fin (2 * g) => c (i + 1)) ∧ IsWajnrybNeighbourhood g c d N ∧
      ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c i) (T i) := by
  have := Sg.isOfType.compactSpace
  obtain ⟨c₀, hc₀⟩ := Sg.exists_isCurveChain (by omega)
  obtain ⟨c, d, N, hcc, hN⟩ := hc₀.exists_isChainNeighbourhood Sg (by omega)
  have hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1) := by
    rw [show (fun i : Fin (2 * g) => c (i + 1)) = fun i : Fin (2 * g) => c₀ (i + 1) from
      funext fun i => hcc _ (by omega)]
    exact hc₀
  have hsimple : ∀ i : Fin (2 * g + 1), IsSimpleClosedCurve (c i) := fun i => by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · exact h ▸ hN.isSimpleClosedCurve_fst
    · exact isSimpleClosedCurve_chain hc h (by have := i.isLt; omega)
  choose T hT using fun i => (Sg.existsUnique_isLeftDehnTwist (hsimple i)).exists
  exact ⟨c, d, N, T, hc, hN, hT⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (Sg : ClosedOriented S g) {c : ℕ → Set S}
  {d N : Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
  (hN : IsWajnrybNeighbourhood g c d N)
  {T : Fin (2 * g + 1) → HomeoMod Sg.orientation (∅ : Set S)}
  (hT : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c i) (T i))
  (R : Relations g fun i => T (Fin.ofNat _ i))
  {k : Type} [CommRing k] (e : k ≃+* ℤ)
include hc hN hT e

/-- **The second homology from one cocycle.** In genus four and more an integer cocycle with
non-zero chain value makes it infinite cyclic. -/
theorem ClosedOriented.nonempty_H2_addEquiv_int_of_chainValue (hg : 4 ≤ g)
    (τ : GroupTwoCocycle (HomeoMod Sg.orientation (∅ : Set S)) ℤ) (hτ : R.chainValue τ ≠ 0) :
    Nonempty (groupHomology.H2 (Rep.trivial k (HomeoMod Sg.orientation (∅ : Set S)) k) ≃+ ℤ) := by
  obtain ⟨-, htop, huniv⟩ := Sg.twists_universal (by omega) hc hN hT
  exact R.nonempty_H2_addEquiv_int htop huniv e hg τ hτ

/-- **The second cohomology from one cocycle.** In genus three and more a cocycle with non-zero
chain value makes it infinite cyclic and is its chain value times a generator. -/
theorem ClosedOriented.exists_generator_H2_of_chainValue (hg : 3 ≤ g)
    (τ : groupCohomology.cocycles₂ (Rep.trivial k (HomeoMod Sg.orientation (∅ : Set S)) k))
    {m : ℤ} (hm : m ≠ 0) (hτ : R.chainValue (GroupHomologyTwo.cocycleOfRep e τ) = m) :
    ∃ v : groupCohomology.H2 (Rep.trivial k (HomeoMod Sg.orientation (∅ : Set S)) k),
      (∀ y, ∃ n : ℤ, y = n • v) ∧ (∀ n : ℤ, n • v = 0 → n = 0) ∧
      groupCohomology.H2π (Rep.trivial k (HomeoMod Sg.orientation (∅ : Set S)) k) τ = m • v := by
  obtain ⟨-, htop, huniv⟩ := Sg.twists_universal hg hc hN hT
  exact R.exists_generator_H2_of_chainValue htop huniv e τ hm hτ

end Surface
