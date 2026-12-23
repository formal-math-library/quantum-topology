/-
Uniqueness of smooth structures on 3-manifolds up to isotopy: proof.
-/
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Topology.LocalIsotopy
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs
import Canon.Topology.ThreeManifold.SmoothUniqueness.Statements

/-!
# Uniqueness of smooth structures on 3-manifolds up to isotopy: proof

A homeomorphism of smooth three-manifolds is made regular on one compact piece by composing it with
homeomorphisms supported in small balls.  By the Alexander trick each of these is isotopic to the
identity inside its ball, so the composite is isotopic to the identity near the piece.  The compact
shells of an exhaustion are treated in three steps, the shells of one step having disjoint
neighbourhoods, and the isotopies of one step make one isotopy.

## Main results

* `Manifold3.SmoothUniqueness.exists_isotopic_diffeomorph_eqOn`
* `Manifold3.munkresWhitehead_exists_isotopic_diffeomorph_proved`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Manifold3.SmoothUniqueness

open Canon.Smoothing DecompositionSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space M]

/-- A homeomorphism regular on a closed set is made regular on a compact set as well by an isotopy
supported in a compact part of a given open neighbourhood of the compact set, the end of which fixes
the closed set. -/
theorem exists_isotopy_regular_on_compact (G : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet G) {R U : Set M} (hR : IsCompact R) (hU : IsOpen U) (hRU : R ⊆ U) :
    ∃ (C : Set M) (Φ : SupportedIsotopy M C), IsCompact C ∧ C ⊆ U ∧ EqOn (Φ.slice 1) id P ∧
      P ∪ R ⊆ regularSet ((Φ.slice 1).trans G) := by
  classical
  choose ι hι hιd hι0 hιU using fun x : R => exists_parametrization_mapsTo hU (hRU x.2)
  obtain ⟨t, ht⟩ := hR.elim_finite_subcover (fun x : R => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, mem_ball_self (by norm_num), hι0 _⟩
  suffices key : ∀ t : Finset R, ∃ Φ : SupportedIsotopy M (⋃ a ∈ t, ι a '' closedBall 0 1),
      EqOn (Φ.slice 1) id P ∧
        P ∪ ⋃ a ∈ t, ι a '' closedBall 0 (1 / 2) ⊆ regularSet ((Φ.slice 1).trans G) by
    obtain ⟨Φ, hΦP, hreg⟩ := key t
    exact ⟨_, Φ, t.isCompact_biUnion fun a _ => (isCompact_closedBall _ _).image (hι a).continuous,
      iUnion₂_subset fun a _ => (hιU a).image_subset, hΦP, (union_subset_union_right _
        (ht.trans (iUnion₂_mono fun a _ => image_mono ball_subset_closedBall))).trans hreg⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have h : (SupportedIsotopy.refl : SupportedIsotopy M (⋃ a ∈ (∅ : Finset R),
        ι a '' closedBall 0 1)).slice 1 = Homeomorph.refl M := rfl
    refine ⟨.refl, fun _ _ => rfl, ?_⟩
    rw [h]
    simpa [show ((Homeomorph.refl M).trans G : M → N) = G from rfl] using hPr
  | @insert a t _ ih =>
    obtain ⟨Φ, hΦP, hreg⟩ := ih
    obtain ⟨S, σ, hσ, hSι, hS, hSP, hreg'⟩ := exists_regular_union (hι a) (hιd a)
      ((Φ.slice 1).trans G) (hP.union (t.finite_toSet.isClosed_biUnion fun x _ =>
        ((isCompact_closedBall _ _).image (hι x).continuous).isClosed)) hreg
      (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨Ψ, hΨ⟩ := exists_supportedIsotopy_of_ball (hι a) S σ hσ hSι hS
    let Ψ' := supportedIsotopyMono Ψ (P := ⋃ b ∈ insert a t, ι b '' closedBall 0 1)
      (subset_biUnion_of_mem (u := fun b => ι b '' closedBall 0 1) (Finset.mem_insert_self a t))
    let Φ' := supportedIsotopyMono Φ (P := ⋃ b ∈ insert a t, ι b '' closedBall 0 1)
      (biUnion_subset_biUnion_left fun b hb => Finset.mem_insert_of_mem hb)
    have h : ((Ψ'.trans Φ').slice 1) = S.trans (Φ.slice 1) := Homeomorph.ext fun x => by
      rw [Ψ'.trans_slice, Homeomorph.trans_apply, ← hΨ x]
      rfl
    refine ⟨Ψ'.trans Φ', fun x hx => ?_, ?_⟩
    · rw [h, Homeomorph.trans_apply, hSP (.inl hx)]
      exact hΦP hx
    · rw [h, Finset.set_biUnion_insert, union_comm (ι a '' _), ← union_assoc]
      exact hreg'

/-- A homeomorphism of smooth three-manifolds, the first second countable, which is a local
diffeomorphism at each point of a closed set is isotopic to a diffeomorphism that agrees with it on
that set. -/
theorem exists_isotopic_diffeomorph_eqOn [SecondCountableTopology M] (F : M ≃ₜ N) {P : Set M}
    (hP : IsClosed P) (hPr : P ⊆ regularSet F) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, EqOn f F P ∧ F.IsotopicB f.toHomeomorph := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E3 M
  have hsteps : HasSteps (fun (f : M → N) x => x ∈ regularSet f) P := fun G Q R U hPQ hQ hQr hR hU
      hRU => by
    obtain ⟨C, Φ, hC, hCU, hΦ, hreg⟩ := exists_isotopy_regular_on_compact G hQ hQr hR hU hRU
    exact ⟨C, Φ, hC, hCU, hΦ.mono hPQ, hreg⟩
  obtain ⟨Φ, hΦP, hΦ⟩ := hsteps.exists_isotopy_forall
    (fun _ _ _ h h' => IsLocalDiffeomorphAt.congr_of_eventuallyEq h' h) F hP hPr
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ((Φ.slice 1).trans F) := hΦ
  refine ⟨hloc.diffeomorphOfBijective ((Φ.slice 1).trans F).bijective,
    fun x hx => congrArg F (hΦP hx), Homeomorph.isotopic_iff.2
    ⟨⟨fun q => F (Φ.track q).2, by fun_prop⟩, fun x => congrArg F (Φ.slice_zero x), fun _ => rfl,
      fun t => ((Φ.slice t).trans F).isHomeomorph⟩⟩

end Manifold3.SmoothUniqueness

namespace Manifold3

universe u v

/-- Uniqueness of smooth structures in dimension three up to isotopy; proved: a homeomorphism of
smooth 3-manifolds without boundary is isotopic to a diffeomorphism.

Route: the source quotes the theorem from Munkres and Whitehead without proof. The proof here
follows Hamilton: every handle of index at most three in space is straightened by the torus trick
and the loop theorem (`Canon.Smoothing.handleStraightens`), so a homeomorphism is made a local
diffeomorphism on a ball by a homeomorphism supported in a larger one
(`Canon.Smoothing.exists_regular_union`), which the Alexander trick joins to the identity
(`Manifold3.SmoothUniqueness.exists_supportedIsotopy_of_ball`). Departure: the smoothing theory
(`PL/O` is 6-connected) from which the source gets the compact case is not used, and the manifolds
are not triangulated, only tori for the handles of index zero
(`Canon.nonempty_diffeomorph_of_homeomorph`); non-compact manifolds are treated by the shells of a
compact exhaustion, in three steps
(`Manifold3.SmoothUniqueness.exists_isotopic_diffeomorph_eqOn`). -/
theorem munkresWhitehead_exists_isotopic_diffeomorph_proved {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {N : Type v} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (e : M ≃ₜ N) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, e.IsotopicB f.toHomeomorph :=
  let ⟨f, _, hf⟩ := SmoothUniqueness.exists_isotopic_diffeomorph_eqOn e isClosed_empty
    (empty_subset _)
  ⟨f, hf⟩

end Manifold3
