/-
Smooth representatives of cut systems.
-/
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Basic
import Canon.Surface.CutSystem

/-!
# Smooth representatives of cut systems

Every cut system of a closed smooth surface is the set of classes of smooth disjoint curves with
connected complement: the curves are smoothed one at a time by isotopies that fix the others.

## Main results

* `Surface.CutSystem.exists_smooth`: the smooth curves of a cut system.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.CutSystem

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Every cut system is given by smooth disjoint curves with connected complement. -/
theorem exists_smooth (s : CutSystem S g) :
    ∃ (x : Fin g → Canon.SimpleClosedCurve (𝓡 2) S)
      (hx : ∀ i, IsSimpleClosedCurve (x i).range), Canon.IsCutSystem x ∧
        s.curves = Set.range fun i => CurveClass.mk (x i).range (hx i) := by
  classical
  obtain ⟨c, hc, hd, hconn, hs⟩ := s.exists_curves
  suffices h : ∀ A : Finset (Fin g), ∃ (c' : Fin g → Set S)
      (hc' : ∀ i, IsSimpleClosedCurve (c' i)), Pairwise (Disjoint on c') ∧
      IsConnected (⋃ i, c' i)ᶜ ∧ (∀ i, IsotopicWithCompactSupport (c i) (c' i)) ∧
      ∀ i ∈ A, ∃ x : Canon.SimpleClosedCurve (𝓡 2) S, c' i = x.range by
    obtain ⟨c', hc', hd', hconn', hiso, hA⟩ := h Finset.univ
    choose x hx using fun i => hA i (Finset.mem_univ i)
    obtain rfl : c' = fun i => (x i).range := funext hx
    refine ⟨x, hc', ⟨hd', hconn'⟩, hs.trans (congrArg _ (funext fun i => ?_))⟩
    exact CurveClass.mk_eq_mk_iff.2 (hiso i)
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨c, hc, hd, hconn, fun i => .refl _, fun i hi => absurd hi (by simp)⟩
  | @insert a A ha ih =>
    obtain ⟨c', hc', hd', hconn', hiso, hA⟩ := ih
    set P : Set S := ⋃ i ∈ {i | i ≠ a}, c' i with hP
    have hclosed : IsClosed P := (Set.toFinite _).isClosed_biUnion fun i _ => by
      obtain ⟨η, hη, hr⟩ := hc' i
      exact hr ▸ (isCompact_range hη.continuous).isClosed
    have hdisj : Disjoint (c' a) P := disjoint_iUnion₂_right.2 fun i hi => (hd' hi).symm
    obtain ⟨x, F, hF, h0, hfix, h1⟩ := exists_isotopy_image_eq_smooth hclosed (hc' a) hdisj
    have hmove : ∀ i, IsotopicWithCompactSupport (c' i) (F 1 '' c' i) := fun i =>
      IsotopicWithCompactSupport.of_family F hF h0 isCompact_univ
        (fun _ y hy => absurd trivial hy) _
    refine ⟨fun i => F 1 '' c' i, fun i => (hc' i).image (F 1).isEmbedding,
      fun i j hij => (disjoint_image_iff (F 1).injective).2 (hd' hij), ?_,
      fun i => (hiso i).trans (hmove i), fun i hi => ?_⟩
    · rw [← image_iUnion, ← (F 1).image_compl]
      exact hconn'.image _ (F 1).continuous.continuousOn
    · rcases eq_or_ne i a with rfl | hne
      · exact ⟨x, h1⟩
      · obtain ⟨y, hy⟩ := hA i ((Finset.mem_insert.1 hi).resolve_left hne)
        refine ⟨y, (?_ : F 1 '' c' i = c' i).trans hy⟩
        exact (EqOn.image_eq fun z hz => hfix 1 z (mem_biUnion (s := {i | i ≠ a}) hne hz)).trans
          (image_id _)

end Surface.CutSystem
