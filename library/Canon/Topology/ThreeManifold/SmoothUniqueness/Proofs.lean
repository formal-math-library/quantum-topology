/-
Uniqueness of smooth structures on 3-manifolds: proof.
-/
import Canon.Topology.ThreeManifold.SmoothUniqueness.Statements
import Canon.Lemmas.Topology.DisjointlySupportedHomeomorph
import Canon.Lemmas.Topology.SupportedHomotopicId
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Uniqueness of smooth structures on 3-manifolds: proof

A homeomorphism of smooth three-manifolds is made regular on one compact piece by composing it
with a homeomorphism supported near the piece, the handles being straightened in finitely many
balls.  A second countable manifold is covered by the compact shells of an exhaustion.  Shells
three steps apart have disjoint neighbourhoods, so each of the three classes of shells is treated
at once, and after three steps the homeomorphism is a local diffeomorphism everywhere.

## Main results

* `Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn`,
  `Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic`
* `Manifold3.munkresWhitehead_nonempty_diffeomorph_proved`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Pointwise

namespace Manifold3.SmoothUniqueness

open Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- About every point of an open set there is an open embedding of space which is a local
diffeomorphism and carries the closed unit ball into the open set. -/
theorem exists_parametrization_mapsTo {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ ι : E3 → M, IsOpenEmbedding ι ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧ ι 0 = x ∧
      MapsTo ι (closedBall 0 1) U := by
  obtain ⟨ι, hι, hιd, rfl⟩ := exists_isOpenEmbedding_apply_zero x
  obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1
    ((hU.preimage hι.continuous).mem_nhds (show (0 : E3) ∈ ι ⁻¹' U from hx))
  let L : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne')
  refine ⟨ι ∘ L, hι.comp L.toHomeomorph.isOpenEmbedding,
    fun y => (L.toDiffeomorph.isLocalDiffeomorph y).comp (K := 𝓡 3) (P := M) (hιd _),
    by simp, fun y hy => hsU ?_⟩
  have hy' : ‖y‖ ≤ 1 := by simpa using hy
  rw [mem_closedBall, dist_zero_right, show L y = s • y from rfl, norm_smul,
    Real.norm_of_nonneg hs.le]
  exact mul_le_of_le_one_right hs.le hy'

variable [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A homeomorphism that rests outside the closed unit ball of a parametrisation is homotopic to
the identity. -/
theorem homotopic_id_of_eq_id_off_ball {ι : E3 → M} (hι : IsOpenEmbedding ι) (T : M ≃ₜ M)
    (hT : ∀ p ∉ ι '' closedBall 0 1, T p = p) :
    (T : C(M, M)).Homotopic (ContinuousMap.id M) :=
  (hι.toOpenPartialHomeomorph ι).symm.homotopic_id_of_supported (isCompact_closedBall _ _)
    (convex_closedBall 0 1) (by simp) T fun x hx => hT x fun h => hx (by simpa using h)

/-- A homeomorphism regular on a closed set is made regular on a compact set as well by composing
it with a homeomorphism that is homotopic to the identity, fixes the closed set and is supported in
a compact part of a given open neighbourhood of the compact set. -/
theorem exists_regular_on_compact (G : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet G) {R U : Set M} (hR : IsCompact R) (hU : IsOpen U) (hRU : R ⊆ U) :
    ∃ (T : M ≃ₜ M) (C : Set M), IsCompact C ∧ C ⊆ U ∧ (∀ x ∉ C, T x = x) ∧ EqOn T id P ∧
      P ∪ R ⊆ regularSet (T.trans G) ∧ (T : C(M, M)).Homotopic (ContinuousMap.id M) := by
  classical
  choose ι hι hιd hι0 hιU using fun x : R => exists_parametrization_mapsTo hU (hRU x.2)
  obtain ⟨t, ht⟩ := hR.elim_finite_subcover (fun x : R => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, mem_ball_self (by norm_num), hι0 _⟩
  suffices key : ∀ t : Finset R, ∃ T : M ≃ₜ M,
      (∀ x ∉ ⋃ a ∈ t, ι a '' closedBall 0 1, T x = x) ∧ EqOn T id P ∧
        P ∪ ⋃ a ∈ t, ι a '' closedBall 0 (1 / 2) ⊆ regularSet (T.trans G) ∧
        (T : C(M, M)).Homotopic (ContinuousMap.id M) by
    obtain ⟨T, hT, hTP, hreg, hTh⟩ := key t
    refine ⟨T, _, t.isCompact_biUnion fun a _ => (isCompact_closedBall _ _).image
      (hι a).continuous, iUnion₂_subset fun a _ => (hιU a).image_subset, hT, hTP,
      (union_subset_union_right _ ?_).trans hreg, hTh⟩
    exact ht.trans (iUnion₂_mono fun a _ => image_mono ball_subset_closedBall)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Homeomorph.refl M, fun _ _ => rfl, fun _ _ => rfl, ?_, .refl _⟩
    simpa [show ((Homeomorph.refl M).trans G : M → N) = G from rfl] using hPr
  | @insert a t _ ih =>
    obtain ⟨T, hT, hTP, hreg, hTh⟩ := ih
    obtain ⟨S, -, -, -, hS, hSP, hreg'⟩ := exists_regular_union (hι a) (hιd a) (T.trans G)
      (hP.union (t.finite_toSet.isClosed_biUnion fun x _ =>
        ((isCompact_closedBall _ _).image (hι x).continuous).isClosed)) hreg
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨S.trans T, fun x hx => ?_, fun x hx => ?_, ?_,
      hTh.comp (homotopic_id_of_eq_id_off_ball (hι a) S hS)⟩
    · simp only [Finset.set_biUnion_insert, mem_union, not_or] at hx
      rw [Homeomorph.trans_apply, hS x hx.1, hT x hx.2]
    · rw [Homeomorph.trans_apply, hSP (.inl hx)]
      exact hTP hx
    · rw [Finset.set_biUnion_insert, union_comm (ι a '' _), ← union_assoc]
      exact hreg'

/-- A homeomorphism of compact smooth three-manifolds which is a local diffeomorphism at each
point of a closed set agrees on that set with a diffeomorphism to which it is homotopic. -/
theorem exists_diffeomorph_eqOn_homotopic [CompactSpace M] (F : M ≃ₜ N) {P : Set M}
    (hP : IsClosed P) (hPr : P ⊆ regularSet F) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, EqOn Φ F P ∧
      (Φ.toHomeomorph : C(M, N)).Homotopic (F : C(M, N)) := by
  obtain ⟨T, -, -, -, -, hTP, hreg, hTh⟩ :=
    exists_regular_on_compact F hP hPr isCompact_univ isOpen_univ Subset.rfl
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (T.trans F) :=
    fun x => hreg (.inr (mem_univ x))
  exact ⟨hloc.diffeomorphOfBijective (T.trans F).bijective,
    fun x hx => congrArg F (hTP hx),
    (ContinuousMap.Homotopic.refl (F : C(M, N))).comp hTh⟩

/-- A homeomorphism regular on a closed set is made regular on all the members of a locally
finite family of compact sets as well, when these have pairwise disjoint open neighbourhoods
forming a locally finite family. -/
theorem exists_regular_on_family {ι : Type*} (G : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet G) {R U : ι → Set M} (hR : ∀ i, IsCompact (R i))
    (hU : ∀ i, IsOpen (U i)) (hRU : ∀ i, R i ⊆ U i) (hfin : LocallyFinite U)
    (hd : Pairwise (Disjoint on U)) :
    ∃ H : M ≃ₜ M, EqOn H id P ∧ P ∪ ⋃ i, R i ⊆ regularSet (H.trans G) := by
  classical
  choose T C hC hCU hT hTP hreg _ using fun i =>
    exists_regular_on_compact G hP hPr (hR i) (hU i) (hRU i)
  have hCcl : ∀ i, IsClosed (C i) := fun i => (hC i).isClosed
  obtain ⟨H, hH, hH'⟩ := Homeomorph.exists_eq_of_disjoint_supports T hCcl (hfin.subset hCU)
    (fun i j hij => (hd hij).mono (hCU i) (hCU j)) hT
  -- near a point off the other supports the glued map is the member
  have hnear : ∀ i x, (∀ j, j ≠ i → x ∉ C j) → x ∈ regularSet ((T i).trans G) →
      x ∈ regularSet (H.trans G) := fun i x hx hx' => by
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq hx' ?_
    filter_upwards [(hfin.subset hCU).iInter_compl_mem_nhds hCcl x] with y hy
    exact congrArg G (hH i y fun j hj => mem_iInter₂.1 hy j (hx j hj))
  have hsep : ∀ {i x}, x ∈ U i → ∀ j, j ≠ i → x ∉ C j := fun hx j hj hxC =>
    disjoint_left.1 (hd hj) (hCU j hxC) hx
  refine ⟨H, fun x hx => ?_, union_subset (fun x hx => ?_) (iUnion_subset fun i x hx => ?_)⟩
  · by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i, hi⟩ := h
      rw [hH i x (hsep (hCU i hi))]
      exact hTP i hx
    · exact hH' x fun i hi => h ⟨i, hi⟩
  · by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i, hi⟩ := h
      exact hnear i x (hsep (hCU i hi)) (hreg i (.inl hx))
    · refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (hPr hx) ?_
      filter_upwards [(hfin.subset hCU).iInter_compl_mem_nhds hCcl x] with y hy
      exact congrArg G (hH' y fun j => mem_iInter₂.1 hy j fun hj => h ⟨j, hj⟩)
  · exact hnear i x (hsep (hRU i hx)) (hreg i (.inr hx))

/-- A homeomorphism of smooth three-manifolds, the first second countable, which is a local
diffeomorphism at each point of a closed set agrees on that set with a diffeomorphism. -/
theorem exists_diffeomorph_eqOn [SecondCountableTopology M] (F : M ≃ₜ N) {P : Set M}
    (hP : IsClosed P) (hPr : P ⊆ regularSet F) : ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, EqOn Φ F P := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E3 M
  set L : CompactExhaustion M := (CompactExhaustion.choice M).shiftr
  have hL0 : L 0 = ∅ := rfl
  let R : ℕ → Set M := fun n => L (n + 1) \ interior (L n)
  let U : ℕ → Set M := fun n => interior (L (n + 2)) \ L (n - 1)
  have hRc : ∀ n, IsCompact (R n) := fun n => (L.isCompact _).diff isOpen_interior
  have hUo : ∀ n, IsOpen (U n) := fun n => isOpen_interior.sdiff (L.isCompact _).isClosed
  have hRU : ∀ n, R n ⊆ U n := by
    rintro n x ⟨hx, hx'⟩
    refine ⟨L.subset_interior_succ _ hx, fun h => ?_⟩
    rcases n with _ | m
    · simp [hL0] at h
    · exact hx' (L.subset_interior_succ _ h)
  have hcov : ∀ x, ∃ n, x ∈ R n := by
    intro x
    classical
    have hex := L.exists_mem x
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
      rcases h : Nat.find hex with _ | m
      · exact absurd (h ▸ Nat.find_spec hex) (by simp [hL0])
      · exact ⟨m, rfl⟩
    exact ⟨m, hm ▸ Nat.find_spec hex,
      fun h => Nat.find_min hex (hm ▸ m.lt_succ_self) (interior_subset h)⟩
  have hfin : LocallyFinite U := by
    intro x
    obtain ⟨k, hk⟩ := L.exists_mem x
    refine ⟨interior (L (k + 1)), isOpen_interior.mem_nhds (L.subset_interior_succ _ hk),
      (finite_Iic (k + 1)).subset fun n hn => ?_⟩
    obtain ⟨y, hyU, hy⟩ := hn
    by_contra h
    exact hyU.2 (L.subset (show k + 1 ≤ n - 1 by simp only [mem_Iic] at h; omega)
      (interior_subset hy))
  have hdis : ∀ n m, n + 3 ≤ m → Disjoint (U n) (U m) := fun n m h =>
    disjoint_left.2 fun x hx hx' => hx'.2 (L.subset (show n + 2 ≤ m - 1 by omega)
      (interior_subset hx.1))
  -- one class of shells at a time
  have key : ∀ c, c ≤ 3 → ∃ G : M ≃ₜ N, EqOn G F P ∧
      P ∪ ⋃ n ∈ {n | n % 3 < c}, R n ⊆ regularSet G := by
    intro c
    induction c with
    | zero => exact fun _ => ⟨F, fun _ _ => rfl, by simpa using hPr⟩
    | succ c ih =>
      intro hc
      obtain ⟨G, hGF, hG⟩ := ih (by omega)
      have hQ : IsClosed (P ∪ ⋃ n ∈ {n | n % 3 < c}, R n) := by
        refine hP.union ?_
        rw [biUnion_eq_iUnion]
        exact ((hfin.subset hRU).comp_injective Subtype.val_injective).isClosed_iUnion
          fun n => (hRc n).isClosed
      obtain ⟨H, hHP, hH⟩ := exists_regular_on_family G hQ hG
        (R := fun j => R (3 * j + c)) (U := fun j => U (3 * j + c))
        (fun j => hRc _) (fun j => hUo _) (fun j => hRU _)
        (hfin.comp_injective (g := fun j => 3 * j + c) fun a b (hab : 3 * a + c = 3 * b + c) => by
          omega)
        fun a b hab => by
          rcases lt_or_gt_of_ne hab with h | h
          · exact hdis _ _ (by omega)
          · exact (hdis _ _ (by omega)).symm
      refine ⟨H.trans G, fun x hx => (congrArg G (hHP (.inl hx))).trans (hGF hx),
        fun x hx => ?_⟩
      rcases hx with hx | hx
      · exact hH (.inl (.inl hx))
      · obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx
        rcases Nat.lt_succ_iff_lt_or_eq.1 (show n % 3 < c + 1 from hn) with hn' | hn'
        · exact hH (.inl (.inr (mem_iUnion₂.2 ⟨n, hn', hxn⟩)))
        · exact hH (.inr (mem_iUnion.2 ⟨n / 3, by rwa [show 3 * (n / 3) + c = n by omega]⟩))
  obtain ⟨G, hGF, hG⟩ := key 3 le_rfl
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ G := fun x => by
    obtain ⟨n, hn⟩ := hcov x
    exact hG (.inr (mem_iUnion₂.2 ⟨n, show n % 3 < 3 by omega, hn⟩))
  exact ⟨hloc.diffeomorphOfBijective G.bijective, hGF⟩

end Manifold3.SmoothUniqueness

namespace Manifold3

universe u v

/-- Uniqueness of smooth structures in dimension three; proved: homeomorphic smooth 3-manifolds
without boundary are diffeomorphic.

Route: the source quotes the theorem from Moise, Munkres and Whitehead without proof.  The proof
here follows Hamilton: every handle of index at most three in space is straightened by the torus
trick and the loop theorem (`Canon.Smoothing.handleStraightens`), so a homeomorphism is made a
local diffeomorphism on a ball by a homeomorphism supported in a larger one
(`Canon.Smoothing.exists_regular_union`).  Departure: no triangulation is used, nor the smoothing
theory (`PL/O` is 6-connected) from which the source gets the compact case; non-compact manifolds
are treated by the shells of a compact exhaustion in three steps
(`Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn`). -/
theorem munkresWhitehead_nonempty_diffeomorph_proved {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {N : Type v} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (e : M ≃ₜ N) :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :=
  let ⟨Φ, _⟩ := SmoothUniqueness.exists_diffeomorph_eqOn e isClosed_empty (empty_subset _)
  ⟨Φ⟩

end Manifold3
