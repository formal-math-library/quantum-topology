/-
Tests for weakly reducing collections, compressions and reduced compressed surfaces.
-/
import Canon.Lemmas.Manifold3.LevelSurface
import Canon.Lemmas.Schoenflies.Sides
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.WeakReducibility.Sanity
import Canon.Models.QuadrantSeams
import Canon.StandardForms.CassonGordon
import Canon.Lemmas.StandardForms.CassonGordon.FilledTorus
import Canon.Lemmas.StandardForms.CassonGordon.Hemispheres
import Canon.Lemmas.StandardForms.CassonGordon.RoundedCylinder
import Canon.Lemmas.StandardForms.CassonGordon.Shear
import Canon.Lemmas.StandardForms.CassonGordon.TwoSided

/-!
# Tests for compressed Heegaard surfaces

A weakly reducible pair is one with a weakly reducing collection.  The solid cylinder in space,
compressed along its flat disc, gives the upper and lower half cylinders with rounded rims; the
middle of the disc has left the first piece.  Two cylinders on opposite sides of one surface
are compressed along both discs at once.  A compression along the discs of one family alone leaves
nothing of the reduced surface, and the plane compressed along an upper and a lower hemisphere
keeps its middle part only.  The spherical form keeps a plane and a sphere bounding no ball, and
discards the boundary of a ball.  A solid torus whose hole is filled by the neighbourhood of a
disc shows that the ball is looked for in the compressed pieces, not in the original ones.
-/

namespace StandardForms.CassonGordon

open Set Metric Topology
open scoped Manifold ContDiff

section Properties

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {H₁ H₂ H₁' H₂' : Set M} {Δ₁ Δ₂ : Set (Set M)}

/-- A pair has a weakly reducing collection exactly when it is weakly reducible. -/
theorem exists_isWeaklyReducingCollection_iff :
    (∃ Δ₁ Δ₂, IsWeaklyReducingCollection H₁ H₂ Δ₁ Δ₂) ↔
      Manifold3.IsWeaklyReducibleSplitting H₁ H₂ := by
  refine ⟨fun ⟨Δ₁, Δ₂, h⟩ => ?_, fun ⟨D, E, hD, hE, hd⟩ => ⟨{D}, {E}, ⟨finite_singleton _,
    finite_singleton _, singleton_nonempty _, singleton_nonempty _, by simpa, by simpa,
    pairwiseDisjoint_singleton _ _, pairwiseDisjoint_singleton _ _, by simpa⟩⟩⟩
  obtain ⟨D, hD⟩ := h.nonempty_fst
  obtain ⟨E, hE⟩ := h.nonempty_snd
  exact ⟨D, E, h.essential_fst D hD, h.essential_snd E hE, h.disjoint_boundary D hD E hE⟩

/-- The two families play symmetric parts. -/
theorem isWeaklyReducingCollection_comm :
    IsWeaklyReducingCollection H₁ H₂ Δ₁ Δ₂ ↔ IsWeaklyReducingCollection H₂ H₁ Δ₂ Δ₁ :=
  ⟨fun h => ⟨h.2, h.1, h.4, h.3, h.6, h.5, h.8, h.7, fun D hD E hE => (h.9 E hE D hD).symm⟩,
    fun h => ⟨h.2, h.1, h.4, h.3, h.6, h.5, h.8, h.7, fun D hD E hE => (h.9 E hE D hD).symm⟩⟩

/-- Two different discs of one family do not meet, and a family is not empty. -/
theorem not_isWeaklyReducingCollection_of_meet {D D' : Set M} (hne : D ≠ D')
    (hm : (D ∩ D').Nonempty) :
    ¬ IsWeaklyReducingCollection H₁ H₂ {D, D'} Δ₂ ∧
      ¬ IsWeaklyReducingCollection H₁ H₂ Δ₁ {D, D'} ∧
      ¬ IsWeaklyReducingCollection H₁ H₂ ∅ Δ₂ :=
  ⟨fun h => hm.ne_empty (disjoint_iff_inter_eq_empty.1
      (h.pairwiseDisjoint_fst (by simp) (by simp) hne)),
    fun h => hm.ne_empty (disjoint_iff_inter_eq_empty.1
      (h.pairwiseDisjoint_snd (by simp) (by simp) hne)),
    fun h => not_nonempty_empty h.nonempty_fst⟩

/-- Exchanging the pieces exchanges the compressed pieces. -/
theorem IsCompression.symm (h : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂') :
    IsCompression H₂ H₁ Δ₂ Δ₁ H₂' H₁' := by
  obtain ⟨e, σ, h₁, h₂, hd, hσ, e₁, e₂, hS⟩ := h
  exact ⟨e, σ, h₂, h₁, by rwa [union_comm], by rwa [union_comm], e₂, e₁, by rwa [inter_comm]⟩

/-- The compressed pieces of a cover still cover. -/
theorem IsCompression.union_eq_univ (h : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂')
    (hu : H₁ ∪ H₂ = univ) : H₁' ∪ H₂' = univ := by
  obtain ⟨e, σ, -, -, -, -, rfl, rfl, -⟩ := h
  refine eq_univ_of_forall fun x => ?_
  rcases (hu ▸ mem_univ x : x ∈ H₁ ∪ H₂) with hx | hx
  · by_cases hU : x ∈ ⋃ D ∈ Δ₁, e D '' openNeighbourhood (σ D)
    · obtain ⟨D, hD, p, hp, rfl⟩ := mem_iUnion₂.1 hU
      exact Or.inr (Or.inr (mem_biUnion hD ⟨p, ⟨hp.1, hp.2.le⟩, rfl⟩))
    · exact Or.inl (Or.inl ⟨hx, hU⟩)
  · by_cases hU : x ∈ ⋃ D ∈ Δ₂, e D '' openNeighbourhood (σ D)
    · obtain ⟨D, hD, p, hp, rfl⟩ := mem_iUnion₂.1 hU
      exact Or.inl (Or.inr (mem_biUnion hD ⟨p, ⟨hp.1, hp.2.le⟩, rfl⟩))
    · exact Or.inr (Or.inl ⟨hx, hU⟩)

/-- Every point of a disc of the first family has left the first piece for the second. -/
theorem IsCompression.forall_mem_disc (h : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂') {D : Set M}
    (hD : D ∈ Δ₁) (hD' : D ∉ Δ₂) : ∀ x ∈ D, x ∈ H₂' \ H₁' := by
  obtain ⟨e, σ, h₁, -, hd, hσ, rfl, rfl, -⟩ := h
  obtain ⟨-, himg, -⟩ := h₁ D hD
  rintro x hx
  obtain ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩ := himg.symm.subset hx
  obtain rfl : u = 0 := hu
  have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  have hc : ((w, 0) : ℂ × ℝ) ∈ cylinder := ⟨hw, by simp⟩
  have h0 : (0 : ℝ) < σ D w := ((hσ D (Or.inl hD)).2 w hw).1
  refine ⟨Or.inr (mem_biUnion hD ⟨(w, 0), ⟨hw', by simpa using h0.le⟩, rfl⟩), ?_⟩
  rintro (⟨-, hn⟩ | hm)
  · exact hn (mem_biUnion hD ⟨(w, 0), ⟨hw', by simpa using h0⟩, rfl⟩)
  · obtain ⟨E, hE, ⟨z, t⟩, ⟨hz, ht⟩, hp⟩ := mem_iUnion₂.1 hm
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz
    have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (ht.trans ((hσ E (Or.inr hE)).2 z hz').2.1)
    exact disjoint_left.1 (hd (Or.inl hD) (Or.inr hE) fun he => hD' (he ▸ hE))
      (mem_image_of_mem _ hc) ⟨(z, t), ⟨hz', ht'⟩, hp⟩

/-- Finitely many discs change the pieces inside a compact set only. -/
theorem IsCompression.exists_isCompact (h : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂')
    (h₁ : Δ₁.Finite) (h₂ : Δ₂.Finite) :
    ∃ K : Set M, IsCompact K ∧ H₁' \ K = H₁ \ K ∧ H₂' \ K = H₂ \ K := by
  obtain ⟨e, σ, he₁, he₂, -, hσ, rfl, rfl, -⟩ := h
  have hsub : ∀ D ∈ Δ₁ ∪ Δ₂, cylinder ⊆ (e D).source := fun D hD =>
    hD.elim (fun h => (he₁ D h).1) (fun h => (he₂ D h).1)
  refine ⟨⋃ D ∈ Δ₁ ∪ Δ₂, e D '' cylinder, (h₁.union h₂).isCompact_biUnion fun D hD =>
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).image_of_continuousOn
      ((e D).contMDiffOn_toFun.continuousOn.mono (hsub D hD)), ?_⟩
  have hcy : ∀ D ∈ Δ₁ ∪ Δ₂, e D '' closedNeighbourhood (σ D) ⊆
      ⋃ E ∈ Δ₁ ∪ Δ₂, e E '' cylinder := fun D hD => by
    rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz
    exact mem_biUnion hD ⟨(z, t), ⟨hz', abs_le.1 (ht.trans ((hσ D hD).2 z hz').2.1)⟩, rfl⟩
  have hop : ∀ D ∈ Δ₁ ∪ Δ₂, e D '' openNeighbourhood (σ D) ⊆
      ⋃ E ∈ Δ₁ ∪ Δ₂, e E '' cylinder := fun D hD =>
    (image_mono (t := closedNeighbourhood (σ D))
      fun p (hp : p ∈ openNeighbourhood (σ D)) => ⟨hp.1, hp.2.le⟩).trans (hcy D hD)
  constructor <;>
  · ext x
    simp only [mem_sdiff, mem_union, mem_iUnion, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hx, -⟩ | ⟨D, hD, hm⟩, hK⟩
      · exact ⟨hx, hK⟩
      · exact absurd (mem_iUnion₂.1 (hcy D (by simp [hD]) hm)) (by simpa using hK)
    · rintro ⟨hx, hK⟩
      refine ⟨Or.inl ⟨hx, ?_⟩, hK⟩
      rintro ⟨D, hD, hm⟩
      exact absurd (mem_iUnion₂.1 (hop D (by simp [hD]) hm)) (by simpa using hK)

/-- With no discs nothing changes: the only compression is the pair itself, when its common
boundary is smooth. -/
theorem isCompression_empty_iff [Nonempty M] :
    IsCompression H₁ H₂ (∅ : Set (Set M)) ∅ H₁' H₂' ↔
      H₁' = H₁ ∧ H₂' = H₂ ∧ Manifold3.IsSmoothSurface (H₁ ∩ H₂) := by
  constructor
  · rintro ⟨e, σ, -, -, -, -, rfl, rfl, hS⟩
    simp only [mem_empty_iff_false, iUnion_false, iUnion_empty, sdiff_empty, union_empty] at hS ⊢
    exact ⟨trivial, trivial, hS⟩
  · rintro ⟨rfl, rfl, hS⟩
    refine ⟨fun _ => ?_, fun _ _ => 1, by simp, by simp, by simp, by simp, by simp, by simp, hS⟩
    exact ⟨⟨fun _ => Classical.arbitrary M, fun _ => 0, ∅, ∅, by simp, by simp, by simp, by simp⟩,
      isOpen_empty, isOpen_empty, fun x hx => absurd hx (by simp),
      fun x hx => absurd hx (by simp)⟩

/-- A disc of the first family lies in the first piece, one of the second in the second. -/
theorem IsCompression.disc_subset (h : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂') :
    (∀ D ∈ Δ₁, D ⊆ H₁) ∧ ∀ D ∈ Δ₂, D ⊆ H₂ := by
  obtain ⟨e, σ, h₁, h₂, -⟩ := h
  have key : ∀ {H D : Set M} {T : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) M ∞},
      IsTube H D T → D ⊆ H := by
    rintro H D T ⟨hc, himg, hside⟩ x hx
    obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := himg.symm.subset hx
    obtain rfl : t = 0 := ht
    exact (hside _ (hc ⟨hz, by simp⟩)).2 (mem_closedBall_zero_iff.1 hz)
  exact ⟨fun D hD => key (h₁ D hD), fun D hD => key (h₂ D hD)⟩

/-- The discs along which a compression is made do not meet. -/
theorem IsCompression.pairwiseDisjoint (h : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂') :
    (Δ₁ ∪ Δ₂).PairwiseDisjoint id := by
  obtain ⟨e, σ, h₁, h₂, hd, -⟩ := h
  have key : ∀ D ∈ Δ₁ ∪ Δ₂, D ⊆ e D '' cylinder := by
    intro D hD x hx
    have himg : e D '' (closedBall (0 : ℂ) 1 ×ˢ {0}) = D :=
      hD.elim (fun hD => (h₁ D hD).2.1) fun hD => (h₂ D hD).2.1
    refine image_mono ?_ (himg.symm.subset hx)
    exact prod_mono subset_rfl (by simp)
  exact fun D hD E hE hne => (hd hD hE hne).mono (key D hD) (key E hE)

/-- The two sides play symmetric parts in both forms of the reduced surface. -/
theorem reducedSurface_comm (hc : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂')
    (hc' : IsCompression H₂ H₁ Δ₂ Δ₁ H₂' H₁') :
    reducedSurface hc = reducedSurface hc' ∧
      sphereReducedSurface hc = sphereReducedSurface hc' := by
  constructor <;> ext x <;>
    simp only [reducedSurface, sphereReducedSurface, mem_ofPred_eq] <;> rw [inter_comm H₂' H₁']
  · exact and_congr_right fun _ => and_comm
  · exact and_congr_right fun _ => not_congr (and_congr_right fun _ => or_comm)

/-- A compression along discs of one piece alone discards the whole surface: every component then
lies in that piece.  So both families are needed. -/
theorem IsCompression.reducedSurface_eq_empty (h : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂')
    (hΔ : Δ₁ = ∅ ∨ Δ₂ = ∅) : reducedSurface h = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨e, σ, -, -, -, -, h₁, h₂, -⟩ := id h
  rcases hΔ with rfl | rfl
  · refine hx.2.2 fun y hy => ?_
    have hy' := (connectedComponentIn_subset _ _ hy).2
    rw [h₂] at hy'
    simp only [mem_empty_iff_false, iUnion_false, iUnion_empty, union_empty] at hy'
    exact hy'.1
  · refine hx.2.1 fun y hy => ?_
    have hy' := (connectedComponentIn_subset _ _ hy).1
    rw [h₁] at hy'
    simp only [mem_empty_iff_false, iUnion_false, iUnion_empty, union_empty] at hy'
    exact hy'.1

end Properties

section Examples

open Manifold3.WeakReducibilityTest (E3 flat shadow outside)
open RoundedCylinder

/-- **The cylinder compressed along its disc.**  With the flat disc as the one disc of the first
family, some compression of the cylinder and its outside exists; the middle of the disc then lies
in the second piece and not in the first, a point of the cylinder's boundary above the tube stays
on the surface, and the common boundary of the two pieces is the frontier of each. -/
theorem exists_isCompression_cylinder :
    ∃ H₁' H₂' : Set E3,
      IsCompression (Manifold3.WeakReducibilityTest.cylinder 0) outside
        {flat 0 0 '' closedBall 0 1} ∅ H₁' H₂' ∧
      (0 : E3) ∈ H₂' \ H₁' ∧ !₂[(1 : ℝ), 0, 2] ∈ H₁' ∩ H₂' ∧
      frontier H₁' = H₁' ∩ H₂' ∧ frontier H₂' = H₁' ∩ H₂' := by
  set U := spaceTube '' openNeighbourhood rimProfile with hU
  set V := spaceTube '' closedNeighbourhood rimProfile with hV
  have hinv : ∀ (A : Set (ℂ × ℝ)) (q : E3), q ∈ spaceTube '' A ↔ (shadow 0 q, q 2) ∈ A :=
    fun A q => ⟨by
        rintro ⟨p, hp, rfl⟩
        rwa [show (shadow 0 (spaceTube p), (spaceTube p) 2) = p from
          spaceTube.left_inv' (mem_univ p)],
      fun h => ⟨_, h, spaceTube.right_inv' (mem_univ q)⟩⟩
  have hcyl : ∀ q : E3, q ∈ Manifold3.WeakReducibilityTest.cylinder 0 ↔ ‖shadow 0 q‖ ≤ 1 :=
    fun q => by rw [(Manifold3.WeakReducibilityTest.frontier_cylinder 0).1]; simp
  have hout : ∀ q : E3, q ∈ outside ↔ 1 ≤ ‖shadow 0 q‖ := fun q => by
    have := Manifold3.WeakReducibilityTest.norm_shadow_sq 0 q
    simp only [sub_zero] at this
    rw [outside, mem_ofPred_eq, ← this]
    constructor <;> intro h <;> nlinarith [norm_nonneg (shadow 0 q)]
  set P := (Manifold3.WeakReducibilityTest.cylinder 0 \ U) ∪ (∅ : Set E3) with hP₁
  set Q := outside ∪ V with hP₂
  have hzero : P ∩ Q = {q | rimEquation q = 0} := by
    ext q
    have hF : rimEquation q =
        1 - ‖shadow 0 q‖ ^ 2 - 2 * Real.exp 1 * expNegInvGlue (1 - q 2 ^ 2) := by
      rw [Manifold3.WeakReducibilityTest.norm_shadow_sq, rimEquation]
      ring
    have hnn := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
      (expNegInvGlue.nonneg (1 - q 2 ^ 2))
    simp only [hP₁, hP₂, hU, hV, union_empty, mem_inter_iff, mem_sdiff, mem_union, hinv, hcyl,
      hout, mem_ofPred_eq, hF, openNeighbourhood, closedNeighbourhood]
    rcases lt_trichotomy ‖shadow 0 q‖ 1 with h | h | h
    · have hs := (rimProfile_spec h.le).2.2.2 h (q 2)
      rw [sub_eq_zero, hs]
      constructor
      · rintro ⟨⟨-, hn⟩, h' | ⟨-, h'⟩⟩
        · exact absurd h h'.not_gt
        · exact le_antisymm h' (not_lt.1 fun h'' => hn ⟨h.le, h''⟩)
      · exact fun h' => ⟨⟨h.le, fun h'' => h''.2.ne h'⟩, Or.inr ⟨h.le, h'.le⟩⟩
    · rw [(rimProfile_spec h.le).2.2.1 h, h]
      simp only [le_refl, true_and, not_lt, true_or, and_true, one_pow, sub_self, zero_sub,
        neg_eq_zero, mul_eq_zero, Real.exp_ne_zero, two_ne_zero, false_or,
        expNegInvGlue]
      rw [ite_eq_left_iff]
      constructor
      · intro h1 h2
        exact absurd (by nlinarith [sq_abs (q 2)] : 1 - q 2 ^ 2 ≤ 0) h2
      · intro h1
        by_contra hlt
        exact Real.exp_ne_zero _ (h1 (by nlinarith [sq_abs (q 2), abs_nonneg (q 2)]))
    · refine iff_of_false (fun hh => hh.1.1.not_gt h) fun h0 => ?_
      nlinarith
  have hF : ∀ q : E3, rimEquation q =
      1 - ‖shadow 0 q‖ ^ 2 - 2 * Real.exp 1 * expNegInvGlue (1 - q 2 ^ 2) := fun q => by
    rw [Manifold3.WeakReducibilityTest.norm_shadow_sq, rimEquation]
    ring
  have hnn : ∀ q : E3, 0 ≤ 2 * Real.exp 1 * expNegInvGlue (1 - q 2 ^ 2) := fun q =>
    mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
  have hPeq : P = {q | 0 ≤ rimEquation q} := by
    ext q
    simp only [hP₁, hU, union_empty, mem_sdiff, hinv, hcyl, mem_ofPred_eq, hF, openNeighbourhood,
      sub_nonneg]
    constructor
    · rintro ⟨h, hn⟩
      exact (rimProfile_le_iff h (q 2)).2 (not_lt.1 fun ht => hn ⟨h, ht⟩)
    · intro h'
      have h : ‖shadow 0 q‖ ≤ 1 := by nlinarith [norm_nonneg (shadow 0 q), hnn q]
      exact ⟨h, fun ht => ((rimProfile_le_iff h (q 2)).1 h').not_gt ht.2⟩
  have hQeq : Q = {q | rimEquation q ≤ 0} := by
    ext q
    simp only [hP₂, hV, mem_union, hinv, hout, mem_ofPred_eq, hF, closedNeighbourhood]
    constructor
    · rintro (h | ⟨h, ht⟩)
      · nlinarith [hnn q]
      · rcases h.lt_or_eq with hlt | he
        · rcases ht.lt_or_eq with ht' | ht'
          · have := mt (rimProfile_le_iff h (q 2)).1 (not_le.2 ht')
            linarith [not_le.1 this]
          · have := ((rimProfile_spec h).2.2.2 hlt (q 2)).2 ht'
            linarith
        · rw [he]
          linarith [hnn q]
    · intro h'
      rcases le_or_gt 1 ‖shadow 0 q‖ with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h.le, not_lt.1 fun ht => ?_⟩
        have h1 := (rimProfile_le_iff h.le (q 2)).2 ht.le
        exact ht.ne' (((rimProfile_spec h.le).2.2.2 h (q 2)).1 (by linarith))
  have hfront : frontier P = P ∩ Q ∧ frontier Q = P ∩ Q := by
    rw [hzero, hPeq, hQeq]
    exact frontier_sides_of_regular rimEquation_regular.1 rimEquation_regular.2
  refine ⟨P, Q, ⟨fun _ => spaceTube, fun _ => rimProfile, ?_, by simp, by simp, fun D _ =>
    ⟨continuousOn_rimProfile, fun z hz => ?_⟩, by simp [hP₁, hU], by simp [hP₂, hV], ?_⟩, ?_, ?_,
    hfront⟩
  · rintro D rfl
    refine ⟨fun p _ => mem_univ p, ?_, fun p _ => ?_⟩
    · ext q
      rw [hinv]
      constructor
      · rintro ⟨hq, hq2⟩
        refine ⟨shadow 0 q, hq, ?_⟩
        ext i
        fin_cases i <;> simp_all [flat, shadow, Manifold3.WeakReducibilityTest.param]
      · rintro ⟨z, hz, rfl⟩
        exact ⟨by simpa [flat, shadow, Manifold3.WeakReducibilityTest.param,
          Complex.re_add_im] using hz, by simp [flat, Manifold3.WeakReducibilityTest.param]⟩
    · rw [hcyl, show shadow 0 (spaceTube p) = p.1 from
        congrArg Prod.fst (spaceTube.left_inv' (mem_univ p))]
  · obtain ⟨h1, h2, h3, -⟩ := rimProfile_spec (mem_closedBall_zero_iff.1 hz)
    exact ⟨h1, h2, h3⟩
  · rw [hzero]
    exact Manifold3.exists_flat_chart_zeroSet rimEquation_regular.1 rimEquation_regular.2
  · have h0 := (rimProfile_spec (z := 0) (by simp)).1
    refine ⟨Or.inr ((hinv _ _).2 ⟨by simp [shadow], by simpa [shadow] using h0.le⟩), ?_⟩
    simp only [hP₁, union_empty, mem_sdiff, not_and_or, not_not]
    exact Or.inr ((hinv _ _).2 ⟨by simp [shadow], by simpa [shadow] using h0⟩)
  · rw [hzero]
    simp [rimEquation, expNegInvGlue.zero_of_nonpos]

/-- A disc across a cylinder is essential in a piece agreeing with the cylinder near it, when
the piece's boundary misses the axis. -/
theorem isEssentialDiscIn_of_near {H : Set E3} (c : ℝ) (hH : flat c 0 '' closedBall 0 1 ⊆ H)
    (hD : flat c 0 '' closedBall 0 1 ∩ frontier H = flat c 0 '' sphere 0 1)
    (hne : ∀ x ∈ frontier H, shadow c x ≠ 0) :
    Manifold3.IsEssentialDiscIn H (flat c 0 '' closedBall 0 1) := by
  have hl : ∀ w, shadow c (flat c 0 w) = w := fun w => by
    simp [shadow, flat, Manifold3.WeakReducibilityTest.param, Complex.re_add_im]
  refine ⟨?_, hH, ?_⟩
  · rw [hD, ← (Manifold3.WeakReducibilityTest.flat_cylinder c 0).2.1]
    exact (Manifold3.isEssentialDiscIn_cylinder c 0).1
  let γ : C(Circle, ↥(frontier H)) :=
    ⟨fun u => ⟨flat c 0 u, (hD.ge (mem_image_of_mem _
      (mem_sphere_zero_iff_norm.2 u.norm_coe))).2⟩,
      ((Manifold3.WeakReducibilityTest.flat_spec c 0).1.continuous.comp
        continuous_subtype_val).subtype_mk _⟩
  have hn : ∀ x : ↥(frontier H), ‖shadow c (x : E3)‖ ≠ 0 := fun x =>
    norm_ne_zero_iff.2 (hne x x.2)
  let r : C(↥(frontier H), Circle) :=
    ⟨fun x => ⟨(‖shadow c (x : E3)‖⁻¹ : ℝ) • shadow c (x : E3), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (hn x)])⟩,
      ((((Manifold3.WeakReducibilityTest.continuous_shadow c).comp
        continuous_subtype_val).norm.inv₀ hn).smul
          ((Manifold3.WeakReducibilityTest.continuous_shadow c).comp
            continuous_subtype_val)).subtype_mk _⟩
  refine Manifold3.WeakReducibilityTest.not_boundsDisk_of_retraction γ r (fun u => Circle.ext ?_) ?_
  · change (‖shadow c (flat c 0 u)‖⁻¹ : ℝ) • shadow c (flat c 0 u) = (u : ℂ)
    rw [hl, u.norm_coe, inv_one, one_smul]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 u.norm_coe.le)
  · intro hx
    obtain ⟨z, hz, hzx⟩ := hD.le ⟨hx, x.2⟩
    exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩

/-- **Both families at once.**  The two pieces cover space and have one boundary, the flat discs
across their cylinders are a weakly reducing collection, and some compression along it exists: the
middle of each disc changes sides. -/
theorem exists_isCompression_both_sides :
    ∃ (H₁ H₂ H₁' H₂' : Set E3) (Δ₁ Δ₂ : Set (Set E3)),
      H₁ ∪ H₂ = univ ∧ frontier H₁ = H₁ ∩ H₂ ∧ IsWeaklyReducingCollection H₁ H₂ Δ₁ Δ₂ ∧
      IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂' ∧ frontier H₁' = H₁' ∩ H₂' ∧
      flat 0 0 0 ∈ (H₁ \ H₂) ∩ (H₂' \ H₁') ∧ flat 5 0 0 ∈ (H₂ \ H₁) ∩ (H₁' \ H₂') := by
  -- the pieces as the sides of their equations
  have hW0 : ∀ c q, wallEquation c 0 q = 1 - ‖shadow c q‖ ^ 2 := fun c q => by simp [wallEquation]
  have hwall : ∀ c q, (0 ≤ wallEquation c 0 q ↔ ‖shadow c q‖ ≤ 1) ∧
      (wallEquation c 0 q ≤ 0 ↔ 1 ≤ ‖shadow c q‖) := fun c q => by
    rw [hW0]
    constructor <;> constructor <;> intro h <;> nlinarith [norm_nonneg (shadow c q)]
  have h₁ : twoSidedFst = {q | 0 ≤ twoSidedEquation 0 q} := by
    ext q
    obtain ⟨hm, hlt, hgt⟩ := twoSidedEquation_sign le_rfl q
    rcases lt_trichotomy (q 0) (5 / 2) with h | h | h
    · rw [mem_ofPred_eq, (hlt h).1, (hwall 0 q).1]
      exact ⟨fun h' => h'.elim id fun h' => absurd h'.1 h.not_ge, Or.inl⟩
    · refine iff_of_true (Or.inr ⟨h.ge, ?_⟩) (hm h).ge
      refine le_of_not_gt fun h5 => ?_
      linarith [(coord_of_norm_shadow_le h5.le).1]
    · rw [mem_ofPred_eq, (hgt h).1, (hwall 5 q).2]
      refine ⟨fun h' => h'.elim (fun h0 => ?_) And.right, fun h' => Or.inr ⟨h.le, h'⟩⟩
      linarith [(coord_of_norm_shadow_le h0).2]
  have h₂ : twoSidedSnd = {q | twoSidedEquation 0 q ≤ 0} := by
    ext q
    obtain ⟨hm, hlt, hgt⟩ := twoSidedEquation_sign le_rfl q
    rcases lt_trichotomy (q 0) (5 / 2) with h | h | h
    · rw [mem_ofPred_eq, (hlt h).2, (hwall 0 q).2]
      refine ⟨fun h' => h'.elim (fun h0 => ?_) And.right, fun h' => Or.inr ⟨h.le, h'⟩⟩
      linarith [(coord_of_norm_shadow_le h0).1]
    · refine iff_of_true (Or.inr ⟨h.le, ?_⟩) (hm h).le
      refine le_of_not_gt fun h0 => ?_
      linarith [(coord_of_norm_shadow_le h0.le).2]
    · rw [mem_ofPred_eq, (hgt h).2, (hwall 5 q).1]
      exact ⟨fun h' => h'.elim id fun h' => absurd h'.1 h.not_ge, Or.inl⟩
  -- the compressed pieces
  set σ := rimProfile
  have hop : openNeighbourhood σ ⊆ ball 0 2 ×ˢ univ := fun p hp =>
    ⟨mem_ball_zero_iff.2 (hp.1.trans_lt one_lt_two), mem_univ _⟩
  have hcl : closedNeighbourhood σ ⊆ ball 0 2 ×ˢ univ := fun p hp =>
    ⟨mem_ball_zero_iff.2 (hp.1.trans_lt one_lt_two), mem_univ _⟩
  set U : ℝ → Set E3 := fun c => tubeAt c '' openNeighbourhood σ with hU
  set V : ℝ → Set E3 := fun c => tubeAt c '' closedNeighbourhood σ with hV
  have hin : ∀ c q, ((‖shadow c q‖ ≤ 1 ∧ q ∉ U c) ↔ 0 ≤ wallEquation c 1 q) := by
    intro c q
    simp only [hU]
    rw [mem_image_tubeAt_iff c hop]
    simp only [openNeighbourhood, mem_ofPred_eq, not_and, not_lt, wallEquation, one_mul, sub_nonneg]
    refine ⟨fun h => (rimProfile_le_iff h.1 (q 2)).2 (h.2 h.1), fun h => ?_⟩
    have hn : ‖shadow c q‖ ≤ 1 := norm_le_of_wallEquation zero_le_one (c := c)
      (by rw [wallEquation, one_mul]; linarith)
    exact ⟨hn, fun _ => (rimProfile_le_iff hn (q 2)).1 h⟩
  have hout : ∀ c q, ((1 ≤ ‖shadow c q‖ ∨ q ∈ V c) ↔ wallEquation c 1 q ≤ 0) := by
    intro c q
    simp only [hV]
    rw [mem_image_tubeAt_iff c hcl]
    simp only [closedNeighbourhood, mem_ofPred_eq, wallEquation, one_mul, sub_nonpos]
    rcases lt_trichotomy ‖shadow c q‖ 1 with h | h | h
    · rw [or_iff_right h.not_ge, and_iff_right h.le]
      have h1 := rimProfile_le_iff h.le (q 2)
      have h4 := (rimProfile_spec h.le).2.2.2 h (q 2)
      rcases lt_trichotomy |q 2| (σ (shadow c q)) with ht | ht | ht
      · exact iff_of_true ht.le (not_le.1 (mt h1.1 ht.not_ge)).le
      · exact iff_of_true ht.le (h4.2 ht).le
      · refine iff_of_false ht.not_ge fun h' => ht.ne' (h4.1 ?_)
        exact le_antisymm h' (h1.2 ht.le)
    · refine iff_of_true (Or.inl h.ge) ?_
      rw [h]
      norm_num
      exact mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
    · refine iff_of_true (Or.inl h.le) ?_
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
        (expNegInvGlue.nonneg (1 - q 2 ^ 2))]
  have hnear : ∀ c q, q ∈ U c ∪ V c → c - 1 ≤ q 0 ∧ q 0 ≤ c + 1 := by
    rintro c q (h | h)
    · exact coord_of_norm_shadow_le ((mem_image_tubeAt_iff c hop q).1 h).1
    · exact coord_of_norm_shadow_le ((mem_image_tubeAt_iff c hcl q).1 h).1
  have g₁ : (twoSidedFst \ U 0) ∪ V 5 = {q | 0 ≤ twoSidedEquation 1 q} := by
    ext q
    obtain ⟨hm, hlt, hgt⟩ := twoSidedEquation_sign zero_le_one q
    simp only [mem_union, mem_sdiff, mem_ofPred_eq, twoSidedFst]
    rcases lt_trichotomy (q 0) (5 / 2) with h | h | h
    · rw [(hlt h).1, ← hin 0 q, or_iff_left fun hv => by linarith [(hnear 5 q (Or.inr hv)).1],
        or_iff_left fun h' => h.not_ge h'.1]
    · refine iff_of_true (Or.inl ⟨Or.inr ⟨h.ge, ?_⟩,
        fun hu => by linarith [(hnear 0 q (Or.inl hu)).2]⟩) (hm h).ge
      refine le_of_not_gt fun h5 => ?_
      linarith [(coord_of_norm_shadow_le h5.le).1]
    · rw [(hgt h).1, ← hout 5 q]
      have hu : q ∉ U 0 := fun hu => by linarith [(hnear 0 q (Or.inl hu)).2]
      refine ⟨fun h' => h'.elim (fun h' => h'.1.elim (fun h0 => ?_) fun h' => Or.inl h'.2) Or.inr,
        fun h' => h'.imp_left fun h' => ⟨Or.inr ⟨h.le, h'⟩, hu⟩⟩
      linarith [(coord_of_norm_shadow_le h0).2]
  have g₂ : (twoSidedSnd \ U 5) ∪ V 0 = {q | twoSidedEquation 1 q ≤ 0} := by
    ext q
    obtain ⟨hm, hlt, hgt⟩ := twoSidedEquation_sign zero_le_one q
    simp only [mem_union, mem_sdiff, mem_ofPred_eq, twoSidedSnd]
    rcases lt_trichotomy (q 0) (5 / 2) with h | h | h
    · rw [(hlt h).2, ← hout 0 q]
      have hu : q ∉ U 5 := fun hu => by linarith [(hnear 5 q (Or.inl hu)).1]
      refine ⟨fun h' => h'.elim (fun h' => h'.1.elim (fun h0 => ?_) fun h' => Or.inl h'.2) Or.inr,
        fun h' => h'.imp_left fun h' => ⟨Or.inr ⟨h.le, h'⟩, hu⟩⟩
      linarith [(coord_of_norm_shadow_le h0).1]
    · refine iff_of_true (Or.inl ⟨Or.inr ⟨h.le, ?_⟩,
        fun hu => by linarith [(hnear 5 q (Or.inl hu)).1]⟩) (hm h).le
      refine le_of_not_gt fun h0 => ?_
      linarith [(coord_of_norm_shadow_le h0.le).2]
    · rw [(hgt h).2, ← hin 5 q, or_iff_left fun hv => by linarith [(hnear 0 q (Or.inr hv)).2],
        or_iff_left fun h' => h.not_ge h'.1]
  have hinter : ∀ F : E3 → ℝ, {q | 0 ≤ F q} ∩ {q | F q ≤ 0} = {q | F q = 0} := fun F => by
    ext q
    exact ⟨fun h => le_antisymm h.2 h.1, fun h : F q = 0 => ⟨h.ge, h.le⟩⟩
  -- the discs
  have hl : ∀ c w, shadow c (flat c 0 w) = w := fun c w => by
    simp [shadow, flat, Manifold3.WeakReducibilityTest.param, Complex.re_add_im]
  have hx : ∀ (c : ℝ) (z : ℂ), flat c 0 z 0 = c + z.re := fun c z => by
    simp [flat, Manifold3.WeakReducibilityTest.param]
  have hre : ∀ z ∈ closedBall (0 : ℂ) 1, -1 ≤ z.re ∧ z.re ≤ 1 := fun z hz =>
    abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
  have reg0 := twoSidedEquation_regular (s := 0) (Or.inl rfl)
  have reg1 := twoSidedEquation_regular (s := 1) (Or.inr rfl)
  have f₁ : frontier twoSidedFst = {q | twoSidedEquation 0 q = 0} := by
    rw [h₁]; exact (frontier_sides_of_regular reg0.1 reg0.2).1
  have f₂ : frontier twoSidedSnd = {q | twoSidedEquation 0 q = 0} := by
    rw [h₂]; exact (frontier_sides_of_regular reg0.1 reg0.2).2
  have hzero : ∀ q, twoSidedEquation 0 q = 0 →
      q 0 = 5 / 2 ∨ ‖shadow 0 q‖ = 1 ∨ ‖shadow 5 q‖ = 1 := fun q hq => by
    simp only [twoSidedEquation, hW0, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, or_assoc] at hq
    exact hq
  have hzero0 : ∀ c, c = 0 ∨ c = 5 →
      flat c 0 '' closedBall 0 1 ∩ {q | twoSidedEquation 0 q = 0} = flat c 0 '' sphere 0 1 := by
    intro c hc
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx0⟩
      refine ⟨z, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      have := hre z hz
      rcases hzero _ hx0 with h | h | h
      · rw [hx] at h
        rcases hc with rfl | rfl <;> linarith
      · rcases hc with rfl | rfl
        · rwa [hl] at h
        · linarith [(coord_of_norm_shadow_le h.le).2, hx 5 z]
      · rcases hc with rfl | rfl
        · linarith [(coord_of_norm_shadow_le h.le).1, hx 0 z]
        · rwa [hl] at h
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_image_of_mem _ (sphere_subset_closedBall hz), ?_⟩
      have hw : wallEquation c 0 (flat c 0 z) = 0 := by
        rw [hW0, hl, mem_sphere_zero_iff_norm.1 hz]
        norm_num
      rcases hc with rfl | rfl <;> simp [twoSidedEquation, hw]
  have hne : ∀ c, c = 0 ∨ c = 5 → ∀ q, twoSidedEquation 0 q = 0 → shadow c q ≠ 0 := by
    intro c hc q hq hq0
    have h1 := coord_of_norm_shadow_le (r := 0) (by rw [hq0, norm_zero] : ‖shadow c q‖ ≤ 0)
    rcases hzero q hq with h | h | h
    · rcases hc with rfl | rfl <;> linarith
    · rcases hc with rfl | rfl
      · simp [hq0] at h
      · linarith [(coord_of_norm_shadow_le h.le).2]
    · rcases hc with rfl | rfl
      · linarith [(coord_of_norm_shadow_le h.le).1]
      · simp [hq0] at h
  set D := flat 0 0 '' closedBall (0 : ℂ) 1
  set E := flat 5 0 '' closedBall (0 : ℂ) 1
  have hDE : D ≠ E := fun h => by
    obtain ⟨z, hz, he⟩ := h.subset (mem_image_of_mem (flat 0 0) (mem_closedBall_self zero_le_one))
    have := congrArg (fun q : E3 => q 0) he
    simp only [hx] at this
    linarith [(hre z hz).1, Complex.zero_re]
  have hcoll : IsWeaklyReducingCollection twoSidedFst twoSidedSnd {D} {E} := by
    refine ⟨finite_singleton _, finite_singleton _, singleton_nonempty _, singleton_nonempty _,
      ?_, ?_, pairwiseDisjoint_singleton _ _, pairwiseDisjoint_singleton _ _, ?_⟩
    · rintro _ rfl
      refine isEssentialDiscIn_of_near 0 ?_ (by rw [f₁, hzero0 0 (Or.inl rfl)])
        (f₁ ▸ hne 0 (Or.inl rfl))
      rintro _ ⟨z, hz, rfl⟩
      exact Or.inl (by rwa [hl, ← mem_closedBall_zero_iff])
    · rintro _ rfl
      refine isEssentialDiscIn_of_near 5 ?_ (by rw [f₂, hzero0 5 (Or.inr rfl)])
        (f₂ ▸ hne 5 (Or.inr rfl))
      rintro _ ⟨z, hz, rfl⟩
      exact Or.inl (by rwa [hl, ← mem_closedBall_zero_iff])
    · rintro _ rfl _ rfl
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨z, hz, rfl⟩, -⟩ ⟨⟨w, hw, he⟩, -⟩
      have := congrArg (fun q : E3 => q 0) he
      simp only [hx] at this
      linarith [(hre z hz).2, (hre w hw).1]
  have hσ := fun z (hz : z ∈ closedBall (0 : ℂ) 1) =>
    rimProfile_spec (mem_closedBall_zero_iff.1 hz)
  classical
  let e : Set E3 → _ := fun A => if A = D then tubeAt 0 else tubeAt 5
  have heD : e D = tubeAt 0 := if_pos rfl
  have heE : e E = tubeAt 5 := if_neg hDE.symm
  have hcomp : IsCompression twoSidedFst twoSidedSnd {D} {E} ((twoSidedFst \ U 0) ∪ V 5)
      ((twoSidedSnd \ U 5) ∪ V 0) := by
    have hdisc : ∀ c, tubeAt c '' (closedBall (0 : ℂ) 1 ×ˢ {0}) = flat c 0 '' closedBall 0 1 := by
      intro c
      ext q
      constructor
      · rintro ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
        refine ⟨z, hz, ?_⟩
        ext i
        fin_cases i <;> simp [flat, tubeAt, spaceTube, Manifold3.WeakReducibilityTest.param,
          add_comm]
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(z, 0), ⟨hz, rfl⟩, ?_⟩
        ext i
        fin_cases i <;> simp [flat, tubeAt, spaceTube, Manifold3.WeakReducibilityTest.param,
          add_comm]
    have hsrc : ∀ c, cylinder ⊆ (tubeAt c).source := fun c p hp =>
      ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).trans_lt one_lt_two), mem_univ _⟩
    have hsh : ∀ c p, p ∈ (tubeAt c).source →
        shadow c (tubeAt c p) = p.1 ∧ c - 2 < tubeAt c p 0 ∧ tubeAt c p 0 < c + 2 := by
      intro c p hp
      have h1 : shadow c (tubeAt c p) = p.1 := congrArg Prod.fst ((tubeAt c).left_inv' hp)
      have h2 : ‖p.1‖ < 2 := mem_ball_zero_iff.1 hp.1
      have h3 := coord_of_norm_shadow_le (le_refl ‖shadow c (tubeAt c p)‖)
      rw [h1] at h3
      exact ⟨h1, by linarith, by linarith⟩
    refine ⟨e, fun _ => σ, ?_, ?_, ?_, fun _ _ =>
      ⟨continuousOn_rimProfile, fun z hz => ⟨(hσ z hz).1, (hσ z hz).2.1, (hσ z hz).2.2.1⟩⟩,
      ?_, ?_, ?_⟩
    · rintro _ rfl
      rw [heD]
      refine ⟨hsrc 0, hdisc 0, fun p hp => ?_⟩
      obtain ⟨h1, -, h3⟩ := hsh 0 p hp
      simp only [twoSidedFst, mem_ofPred_eq, h1]
      exact or_iff_left fun h => by linarith [h.1]
    · rintro _ rfl
      rw [heE]
      refine ⟨hsrc 5, hdisc 5, fun p hp => ?_⟩
      obtain ⟨h1, h2, -⟩ := hsh 5 p hp
      simp only [twoSidedSnd, mem_ofPred_eq, h1]
      exact or_iff_left fun h => by linarith [h.1]
    · have hd : Disjoint (tubeAt 0 '' cylinder) (tubeAt 5 '' cylinder) := by
        refine disjoint_left.2 ?_
        rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
        have := congrArg (fun q : E3 => q 0) he
        simp only at this
        linarith [(hsh 0 p (hsrc 0 hp)).2.2, (hsh 5 p' (hsrc 5 hp')).2.1]
      rintro A (rfl | rfl) B (rfl | rfl) hAB <;> simp only [Function.onFun, heD, heE] <;>
        first
          | exact absurd rfl hAB
          | exact hd
          | exact hd.symm
    · simp [U, V, heD, heE]
    · simp [U, V, heD, heE]
    · rw [g₁, g₂, hinter]
      exact Manifold3.exists_flat_chart_zeroSet reg1.1 reg1.2
  have hmid : ∀ c, flat c 0 0 ∈ U c ∧ flat c 0 0 ∈ V c := fun c => by
    have h2 : flat c 0 (0 : ℂ) 2 = 0 := by simp [flat, Manifold3.WeakReducibilityTest.param]
    have h0 := (hσ 0 (mem_closedBall_self zero_le_one)).1
    refine ⟨(mem_image_tubeAt_iff c hop _).2 ⟨?_, ?_⟩,
      (mem_image_tubeAt_iff c hcl _).2 ⟨?_, ?_⟩⟩ <;> simp only [hl, h2, norm_zero, abs_zero]
    · exact zero_le_one
    · exact h0
    · exact zero_le_one
    · exact h0.le
  refine ⟨twoSidedFst, twoSidedSnd, _, _, {D}, {E}, ?_, ?_, hcoll, hcomp, ?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [h₁, h₂]
    exact eq_univ_of_forall fun q => le_total 0 (twoSidedEquation 0 q)
  · rw [f₁, h₁, h₂, hinter]
  · rw [g₁, g₂, hinter]
    exact (frontier_sides_of_regular reg1.1 reg1.2).1
  · exact Or.inl (by simp [hl])
  · rintro (h | ⟨-, h⟩)
    · linarith [(coord_of_norm_shadow_le h).1, hx 0 0, Complex.zero_re]
    · simp [hl] at h; linarith
  · exact Or.inr (hmid 0).2
  · rintro (⟨-, h⟩ | h)
    · exact h (hmid 0).1
    · linarith [(hnear 5 _ (Or.inr h)).1, hx 0 0, Complex.zero_re]
  · exact Or.inl (by simp [hl])
  · rintro (h | ⟨-, h⟩)
    · linarith [(coord_of_norm_shadow_le h).2, hx 5 0, Complex.zero_re]
    · simp [hl] at h; linarith
  · exact Or.inr (hmid 5).2
  · rintro (⟨-, h⟩ | h)
    · exact h (hmid 5).1
    · linarith [(hnear 0 _ (Or.inr h)).2, hx 5 0, Complex.zero_re]

/-- Two cylinders side by side, each with its flat disc, form a weakly reducing collection; a
ball and a cylinder have none. -/
theorem isWeaklyReducingCollection_two_cylinders :
    (∃ Δ₁ Δ₂, IsWeaklyReducingCollection (Manifold3.WeakReducibilityTest.cylinder 0)
      (Manifold3.WeakReducibilityTest.cylinder 5) Δ₁ Δ₂) ∧
    ¬ ∃ Δ₁ Δ₂, IsWeaklyReducingCollection (Manifold3.WeakReducibilityTest.cylinder 0)
      (closedBall (0 : E3) 1) Δ₁ Δ₂ :=
  ⟨exists_isWeaklyReducingCollection_iff.2 Manifold3.isWeaklyReducibleSplitting_two_cylinders.1,
    fun h => Manifold3.not_reducible_ball_cylinder.2.2.2.1
      (exists_isWeaklyReducingCollection_iff.1 h)⟩

/-- A collection is finite: all the flat discs of a cylinder at whole heights, which are pairwise
disjoint and essential, are none, in either place. -/
theorem not_isWeaklyReducingCollection_infinite :
    ¬ IsWeaklyReducingCollection (Manifold3.WeakReducibilityTest.cylinder 0)
        (Manifold3.WeakReducibilityTest.cylinder 5)
        (range fun n : ℕ => flat 0 n '' closedBall 0 1) {flat 5 0 '' closedBall 0 1} ∧
      ¬ IsWeaklyReducingCollection (Manifold3.WeakReducibilityTest.cylinder 5)
        (Manifold3.WeakReducibilityTest.cylinder 0)
        {flat 5 0 '' closedBall 0 1} (range fun n : ℕ => flat 0 n '' closedBall 0 1) := by
  have hinj : Function.Injective fun n : ℕ => flat 0 n '' closedBall (0 : ℂ) 1 := fun m n h => by
    obtain ⟨z, -, hz⟩ := h.subset (mem_image_of_mem (flat 0 m) (mem_closedBall_self zero_le_one))
    have := congrArg (fun q : E3 => q 2) hz
    simp [flat, Manifold3.WeakReducibilityTest.param] at this
    exact_mod_cast this.symm
  have hinf := (infinite_range_of_injective hinj).not_finite
  exact ⟨fun h => hinf h.finite_fst, fun h => hinf h.finite_snd⟩

/-- The boundary circles of opposite families must be disjoint, not merely different: the flat
discs of two tangent cylinders, whose circles touch in one point, are no collection. -/
theorem not_isWeaklyReducingCollection_touching :
    ¬ IsWeaklyReducingCollection (Manifold3.WeakReducibilityTest.cylinder 0)
      (Manifold3.WeakReducibilityTest.cylinder 2) {flat 0 0 '' closedBall 0 1}
      {flat 2 0 '' closedBall 0 1} := fun h => by
  have h₁ : flat 0 0 1 ∈ flat 0 0 '' closedBall 0 1 ∩
      frontier (Manifold3.WeakReducibilityTest.cylinder 0) := by
    refine ⟨mem_image_of_mem _ (by simp), ?_⟩
    rw [(Manifold3.WeakReducibilityTest.frontier_cylinder 0).2]
    simp [flat, shadow, Manifold3.WeakReducibilityTest.param]
  have h₂ : flat 0 0 1 ∈ flat 2 0 '' closedBall 0 1 ∩
      frontier (Manifold3.WeakReducibilityTest.cylinder 2) := by
    refine ⟨⟨-1, by simp, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp [flat, Manifold3.WeakReducibilityTest.param]
      norm_num
    · rw [(Manifold3.WeakReducibilityTest.frontier_cylinder 2).2]
      simp [flat, shadow, Manifold3.WeakReducibilityTest.param]
      norm_num
  exact disjoint_left.1 (h.disjoint_boundary _ rfl _ rfl) h₁ h₂

open Manifold.SpunDomain Manifold3.GenusBound in
/-- The genus one splitting of a copy of `S² × S¹` has a weakly reducing collection. -/
theorem exists_isWeaklyReducingCollection_double :
    ∃ H₁ H₂ : Set (isDefining_profileFun 1 Finset.univ).Carrier,
      Manifold3.IsSmoothHeegaardSplitting 1 H₁ H₂ ∧
        ∃ Δ₁ Δ₂, IsWeaklyReducingCollection H₁ H₂ Δ₁ Δ₂ := by
  obtain ⟨H₁, H₂, h, -, -, hw⟩ := Manifold3.exists_reducible_splitting_double
  exact ⟨H₁, H₂, h, exists_isWeaklyReducingCollection_iff.2 hw⟩

/-- A pair whose common boundary has a corner is no compression of itself along no discs: the
compressed surface is asked to be smooth. -/
theorem not_isCompression_folded :
    ¬ IsCompression {q : E3 | q 2 ≤ |q 0|} {q : E3 | |q 0| ≤ q 2} ∅ ∅
      {q : E3 | q 2 ≤ |q 0|} {q : E3 | |q 0| ≤ q 2} := fun h => by
  refine Manifold3.not_isSmoothSurface_folded ?_
  convert (isCompression_empty_iff.1 h).2.2 using 1
  ext q
  simp [Manifold3.WeakReducibilityTest.folded, le_antisymm_iff]

/-- **A compression with a kept component.**  The plane between the half-spaces is compressed along
the upper hemisphere of radius `1` and the lower one of radius `5`.  The middle part of the plane,
carrying a cap on each side, is kept; the part about the origin lies above and is discarded. -/
theorem exists_isCompression_kept :
    ∃ (D E H₁' H₂' : Set E3)
      (hc : IsCompression {q : E3 | 0 ≤ q 2} {q : E3 | q 2 ≤ 0} {D} {E} H₁' H₂'),
      (0 : E3) ∈ (H₁' ∩ H₂') \ reducedSurface hc ∧
      !₂[(5 / 2 : ℝ), 0, 0] ∈ reducedSurface hc := by
  set T := hemiTube 1 1 (mul_one 1)
  set T' := hemiTube 5 (-1) (by norm_num)
  set D := T '' (closedBall (0 : ℂ) 1 ×ˢ {0})
  set E := T' '' (closedBall (0 : ℂ) 1 ×ˢ {0})
  have hside : ∀ (c ε : ℝ) (hε : ε * ε = 1), ∀ p ∈ (hemiTube c ε hε).source,
      (0 ≤ ε * hemiTube c ε hε p 2 ↔ ‖p.1‖ ≤ 1) := by
    intro c ε hε p hp
    have hR : 0 < c + p.2 / 4 := by
      have : -(4 * c) < p.2 := hp.2
      linarith
    have he : hemiTube c ε hε p = (c + p.2 / 4) • hemiPoint ε p.1 := rfl
    have hd : 0 < 1 + ‖p.1‖ ^ 2 := by positivity
    rw [he, PiLp.smul_apply, smul_eq_mul, (hemiPoint_apply ε p.1).2.2,
      show ε * ((c + p.2 / 4) * (ε * (1 - ‖p.1‖ ^ 2) / (1 + ‖p.1‖ ^ 2))) =
        (c + p.2 / 4) / (1 + ‖p.1‖ ^ 2) * (ε * ε * (1 - ‖p.1‖ ^ 2)) by ring, hε, one_mul,
      mul_nonneg_iff_of_pos_left (div_pos hR hd), sub_nonneg,
      pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  have hcyl : ∀ (c ε : ℝ) (hε : ε * ε = 1), 1 ≤ c → cylinder ⊆ (hemiTube c ε hε).source := by
    intro c ε hε hc p hp
    refine ⟨mem_univ _, show -(4 * c) < p.2 from ?_⟩
    have : -1 ≤ p.2 := hp.2.1
    linarith
  have hrad : ∀ (c ε : ℝ) (hε : ε * ε = 1), 1 ≤ c → ∀ x ∈ hemiTube c ε hε '' cylinder,
      c - 1 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ c + 1 / 4 := by
    rintro c ε hε hc x ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ : -1 ≤ p.2 ∧ p.2 ≤ 1 := hp.2
    rw [show hemiTube c ε hε p = (c + p.2 / 4) • hemiPoint ε p.1 from rfl, norm_smul,
      norm_hemiPoint hε, mul_one, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith
  have hne : D ≠ E := by
    intro h
    have hmem : T (0, 0) ∈ D := mem_image_of_mem _ ⟨mem_closedBall_self zero_le_one, rfl⟩
    rw [h] at hmem
    obtain ⟨p, ⟨hp, hp2⟩, he⟩ := hmem
    have hc : ∀ q : ℂ × ℝ, q.1 ∈ closedBall (0 : ℂ) 1 → q.2 = 0 → q ∈ cylinder := fun q h1 h2 =>
      ⟨h1, by rw [h2]; simp⟩
    linarith [(hrad 5 (-1) (by norm_num) (by norm_num) _ ⟨p, hc p hp hp2, rfl⟩).1,
      (hrad 1 1 (mul_one 1) le_rfl _ ⟨(0, 0), hc (0, 0) (mem_closedBall_self zero_le_one) rfl,
        he.symm⟩).2]
  have hfr := Manifold3.exists_flat_chart_zeroSet contDiff_hemiEquation hemiEquation_regular
  obtain ⟨g₁, g₂⟩ := hemi_sides
  have hzero : {q : E3 | 0 ≤ hemiEquation q} ∩ {q | hemiEquation q ≤ 0} =
      {q | hemiEquation q = 0} :=
    ext fun q => ⟨fun h => le_antisymm h.2 h.1, fun h : hemiEquation q = 0 => ⟨h.ge, h.le⟩⟩
  classical
  refine ⟨D, E, {q | 0 ≤ hemiEquation q}, {q | hemiEquation q ≤ 0},
    ⟨fun A => if A = D then T else T', fun _ => rimProfile, ?_, ?_, ?_, fun _ _ =>
      ⟨continuousOn_rimProfile, fun z hz =>
        ⟨(rimProfile_spec (mem_closedBall_zero_iff.1 hz)).1,
          (rimProfile_spec (mem_closedBall_zero_iff.1 hz)).2.1,
          (rimProfile_spec (mem_closedBall_zero_iff.1 hz)).2.2.1⟩⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro A rfl
    simp only [if_pos]
    exact ⟨hcyl 1 1 _ le_rfl, rfl, fun p hp => by simpa using hside 1 1 (mul_one 1) p hp⟩
  · rintro A rfl
    simp only [if_neg hne.symm]
    exact ⟨hcyl 5 (-1) _ (by norm_num), rfl, fun p hp => by
      simpa using hside 5 (-1) (by norm_num) p hp⟩
  · have hd : Disjoint (T '' cylinder) (T' '' cylinder) := disjoint_left.2 fun x h h' => by
      linarith [(hrad 1 1 (mul_one 1) le_rfl x h).2,
        (hrad 5 (-1) (by norm_num) (by norm_num) x h').1]
    rintro A (rfl | rfl) B (rfl | rfl) hAB <;> simp only [Function.onFun, if_pos, if_neg hne.symm]
    exacts [absurd rfl hAB, hd, hd.symm, absurd rfl hAB]
  · simp only [biUnion_singleton, if_pos, if_neg hne.symm]
    exact g₁.symm
  · simp only [biUnion_singleton, if_pos, if_neg hne.symm]
    exact g₂.symm
  · rw [hzero]
    exact hfr
  · have h0 : hemiEquation 0 = 0 := by simp [hemiEquation]
    refine ⟨hzero.symm ▸ h0, fun h => h.2.1 ?_⟩
    rw [hzero]
    intro y hy
    have hy0 : y ∈ {q : E3 | hemiEquation q = 0} := connectedComponentIn_subset _ _ hy
    have hcont : Continuous fun q : E3 => ‖q‖ := continuous_norm
    have hsplit : connectedComponentIn {q | hemiEquation q = 0} (0 : E3) ⊆ {q : E3 | ‖q‖ < 1} := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (isOpen_lt hcont continuous_const) (isOpen_lt continuous_const hcont)
        (disjoint_left.2 fun q (h : ‖q‖ < 1) (h' : 1 < ‖q‖) => h.not_gt h') (fun q hq => ?_)
        ⟨0, mem_connectedComponentIn h0, by simp⟩
      have hq0 : q ∈ {q : E3 | hemiEquation q = 0} := connectedComponentIn_subset _ _ hq
      refine (lt_or_gt_of_ne fun h1 : ‖q‖ = 1 => ?_).imp id id
      have ha : hemiDepth 1 1 = 1 := by simp [hemiDepth, expNegInvGlue, ← Real.exp_add]
      have hb : hemiDepth 5 1 = 0 := (hemiDepth_eq_zero_or 1).resolve_left (by rw [ha]; norm_num)
      rw [mem_ofPred_eq, hemiEquation, h1, ha, hb] at hq0
      linarith
    have hr : ‖y‖ < 1 := hsplit hy
    have hb : hemiDepth 5 ‖y‖ = 0 := le_antisymm (not_lt.1 fun hp => by
      linarith [(abs_lt.1 ((hemiDepth_pos_iff _ _).1 hp)).1]) (hemiDepth_nonneg _ _)
    have hy2 := abs_le.1 (PiLp.norm_apply_le y 2 : |y 2| ≤ ‖y‖)
    rw [mem_ofPred_eq, hemiEquation, hb] at hy0
    show 0 ≤ y 2
    nlinarith [hemiDepth_nonneg 1 ‖y‖]
  · obtain ⟨C, hC, hCZ, hx, ⟨q, hqC, hq⟩, q', hqC', hq'⟩ := exists_middle
    have hsub := hC.subset_connectedComponentIn hx hCZ
    refine ⟨hzero.symm ▸ hCZ hx, fun h => ?_, fun h => ?_⟩
    · rw [hzero] at h
      exact (show (0 : ℝ) ≤ q 2 from h (hsub hqC)).not_gt hq
    · rw [hzero] at h
      exact (show q' 2 ≤ (0 : ℝ) from h (hsub hqC')).not_gt hq'

/-- The round sphere is a smooth surface. -/
theorem isSmoothSurface_sphere : Manifold3.IsSmoothSurface (sphere (0 : E3) 1) := by
  have hF : ContDiff ℝ ∞ fun q : E3 => ‖q‖ ^ 2 - 1 := (contDiff_norm_sq ℝ).sub contDiff_const
  have h := Manifold3.exists_flat_chart_zeroSet hF fun q hq => by
    rw [fderiv_sub_const]
    intro h0
    have h1 := DFunLike.congr_fun h0 q
    rw [fderiv_norm_sq_apply] at h1
    simp only [smul_apply, coe_innerSL_apply, inner_self_eq_norm_sq_to_K, nsmul_eq_mul,
      Nat.cast_ofNat, zero_apply, RCLike.ofReal_real_eq_id, id_eq] at h1
    linarith
  have he : sphere (0 : E3) 1 = {q : E3 | ‖q‖ ^ 2 - 1 = 0} := by
    ext q
    rw [mem_sphere_zero_iff_norm, mem_ofPred_eq, sub_eq_zero, pow_eq_one_iff_of_nonneg
      (norm_nonneg q) two_ne_zero]
  rw [he]
  exact h

/-- The round sphere bounds a ball in the closed unit ball. -/
theorem boundsBall_sphere_closedBall :
    Manifold3.BoundsBall (M := ↥(closedBall (0 : E3) 1)) (Subtype.val ⁻¹' sphere (0 : E3) 1) :=
  ⟨id, IsEmbedding.id,
    by rw [image_id]; exact isOpen_lt continuous_subtype_val.norm continuous_const,
    by rw [image_id]; ext x; simp⟩

/-- Where the rest of a piece is connected, a set bounds a ball in it only if the piece is
compact: the ball is all of it. -/
theorem isCompact_of_boundsBall {A S : Set E3}
    (h : Manifold3.BoundsBall (M := ↥A) (Subtype.val ⁻¹' S)) (hA : IsPreconnected (A \ S)) :
    IsCompact A := by
  obtain ⟨f, hf, hopen, hS⟩ := h
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  set B := f '' {x | ‖(x : E3)‖ < 1}
  have hrange : B ∪ Subtype.val ⁻¹' S = range f := by
    rw [← hS, ← image_union, ← image_univ]
    refine congrArg _ (eq_univ_of_forall fun x => ?_)
    exact (mem_closedBall_zero_iff.1 x.2).lt_or_eq
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hdisj : Disjoint B (Subtype.val ⁻¹' S) := by
    rw [← hS, disjoint_image_iff hf.injective]
    exact disjoint_left.2 fun x (h1 : ‖(x : E3)‖ < 1) (h2 : ‖(x : E3)‖ = 1) => h1.ne h2
  have hpre : IsPreconnected ((Subtype.val ⁻¹' S)ᶜ : Set ↥A) := by
    rw [IsInducing.subtypeVal.isPreconnected_image.symm]
    convert hA using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · exact fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩
  have hsub : ((Subtype.val ⁻¹' S)ᶜ : Set ↥A) ⊆ B := by
    refine hpre.subset_left_of_subset_union hopen hclosed.isOpen_compl
      (disjoint_left.2 fun z hz hn => hn (hrange ▸ Or.inl hz)) (fun z hz => ?_) ?_
    · exact (em (z ∈ range f)).imp (fun hr => (hrange.ge hr).resolve_right hz) id
    · exact ⟨f ⟨0, by simp⟩, disjoint_left.1 hdisj (mem_image_of_mem f (by simp)),
        mem_image_of_mem f (by simp)⟩
  have huniv : range f = univ := eq_univ_of_forall fun z => hrange ▸
    (em (z ∈ Subtype.val ⁻¹' S)).elim Or.inr fun hz => Or.inl (hsub hz)
  have : CompactSpace ↥A := isCompact_univ_iff.1 (huniv ▸ isCompact_range hf.continuous)
  exact isCompact_iff_compactSpace.2 this

/-- The sphere bounds no ball in the punctured ball. -/
theorem not_boundsBall_sphere_punctured :
    ¬ Manifold3.BoundsBall (M := ↥{q : E3 | ‖q‖ ≤ 1 ∧ q ≠ 0})
      (Subtype.val ⁻¹' sphere (0 : E3) 1) := fun h => by
  have hc := (isCompact_of_boundsBall h ?_).isClosed
  · have hlim : Filter.Tendsto (fun t : ℝ => EuclideanSpace.single (0 : Fin 3) t)
        (𝓝[>] 0) (𝓝 (0 : E3)) := by
      refine (Continuous.tendsto' (f := fun t : ℝ => EuclideanSpace.single (0 : Fin 3) t) ?_ 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
      exact (PiLp.continuous_toLp 2 _).comp (continuous_single (A := fun _ : Fin 3 => ℝ) 0)
    refine (hc.mem_of_tendsto hlim ?_).2 rfl
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact ⟨by simpa [abs_of_pos ht.1] using ht.2.le, by simpa using ht.1.ne'⟩
  · rw [show {q : E3 | ‖q‖ ≤ 1 ∧ q ≠ 0} \ sphere 0 1 = ball 0 1 \ {0} from Set.ext fun q => by
      simp only [mem_sdiff, mem_ofPred_eq, mem_sphere_zero_iff_norm, mem_ball_zero_iff,
        mem_singleton_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨lt_of_le_of_ne h1 h3, h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨h1.le, h2⟩, h1.ne⟩⟩]
    exact Canon.Models.QuadrantSeams.isPreconnected_ball_diff_center
      (by simp [← Module.finrank_eq_rank]) (0 : E3) one_pos

/-- The sphere bounds no ball in the outside of the ball. -/
theorem not_boundsBall_sphere_outside :
    ¬ Manifold3.BoundsBall (M := ↥{q : E3 | 1 ≤ ‖q‖})
      (Subtype.val ⁻¹' sphere (0 : E3) 1) := fun h => by
  have hA : IsPreconnected ({q : E3 | 1 ≤ ‖q‖} \ sphere 0 1) := by
    rw [show {q : E3 | 1 ≤ ‖q‖} \ sphere 0 1 = {q : E3 | 1 < ‖q‖} from Set.ext fun q => by
      simp only [mem_sdiff, mem_ofPred_eq, mem_sphere_zero_iff_norm]
      exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 (Ne.symm h2), fun h1 => ⟨h1.le, h1.ne'⟩⟩]
    exact Schoenflies.isPreconnected_norm_gt (by simp [← Module.finrank_eq_rank]) zero_le_one
  obtain ⟨R, hR⟩ := (isCompact_of_boundsBall h hA).isBounded.subset_closedBall 0
  have := hR (show EuclideanSpace.single (0 : Fin 3) (|R| + 1) ∈ {q : E3 | 1 ≤ ‖q‖} by
    simp [abs_of_pos (by positivity : 0 < |R| + 1)])
  rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at this
  linarith [le_abs_self R]

/-- **Only spheres bounding balls are left out by the spherical form.**  The plane between the
half-spaces, compressed along no discs, is kept by it and discarded by the other form. -/
theorem exists_sphereReducedSurface_plane :
    ∃ hc : IsCompression {q : E3 | 0 ≤ q 2} {q : E3 | q 2 ≤ 0} ∅ ∅
        {q : E3 | 0 ≤ q 2} {q : E3 | q 2 ≤ 0},
      sphereReducedSurface hc = {q : E3 | q 2 = 0} ∧ reducedSurface hc = ∅ := by
  have hP : {q : E3 | 0 ≤ q 2} ∩ {q : E3 | q 2 ≤ 0} = {q : E3 | q 2 = 0} :=
    ext fun q => ⟨fun h => le_antisymm h.2 h.1, fun h : q 2 = 0 => ⟨h.ge, h.le⟩⟩
  refine ⟨isCompression_empty_iff.2 ⟨rfl, rfl, ?_⟩, ?_, IsCompression.reducedSurface_eq_empty _
    (Or.inl rfl)⟩
  · rw [hP]
    exact Manifold3.isSmoothSurface_plane.1
  refine Subset.antisymm (fun x hx => hP.subset hx.1) fun x hx => ⟨hP.symm.subset hx, ?_⟩
  exact fun h => not_nonempty_homeomorph_sphere 0
    ((isPreconnected_plane 0).subset_connectedComponentIn hx hP.symm.subset) h.1

/-- A sphere is discarded when it bounds a ball in a compressed piece, on whichever side; here the
two forms of the reduced surface agree. -/
theorem sphereReducedSurface_ball :
    ∃ (hc : IsCompression (closedBall (0 : E3) 1) {q : E3 | 1 ≤ ‖q‖} ∅ ∅ (closedBall (0 : E3) 1)
        {q : E3 | 1 ≤ ‖q‖})
      (hc' : IsCompression {q : E3 | 1 ≤ ‖q‖} (closedBall (0 : E3) 1) ∅ ∅ {q : E3 | 1 ≤ ‖q‖}
        (closedBall (0 : E3) 1)),
      sphereReducedSurface hc = ∅ ∧ sphereReducedSurface hc' = ∅ ∧
        reducedSurface hc = sphereReducedSurface hc := by
  have hP : closedBall (0 : E3) 1 ∩ {q : E3 | 1 ≤ ‖q‖} = sphere 0 1 := by
    ext q
    simp [le_antisymm_iff]
  have hS : Manifold3.IsSmoothSurface (sphere (0 : E3) 1) := isSmoothSurface_sphere
  have hc : IsCompression (closedBall (0 : E3) 1) {q : E3 | 1 ≤ ‖q‖} ∅ ∅ (closedBall (0 : E3) 1)
      {q : E3 | 1 ≤ ‖q‖} := isCompression_empty_iff.2 ⟨rfl, rfl, hP.symm ▸ hS⟩
  refine ⟨hc, hc.symm, ?_⟩
  suffices h : sphereReducedSurface hc = ∅ from
    ⟨h, (reducedSurface_comm hc hc.symm).2 ▸ h,
      (hc.reducedSurface_eq_empty (Or.inl rfl)).trans h.symm⟩
  refine eq_empty_iff_forall_notMem.2 fun x hx => hx.2 ?_
  rw [hP, (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0
    zero_le_one).isPreconnected.connectedComponentIn (hP.subset hx.1)]
  exact ⟨⟨Homeomorph.refl _⟩, Or.inl boundsBall_sphere_closedBall⟩

/-- A sphere bounding a ball in neither piece is kept: both sides of the punctured ball and its
outside are unbounded or punctured. -/
theorem sphereReducedSurface_punctured :
    ∃ hc : IsCompression {q : E3 | ‖q‖ ≤ 1 ∧ q ≠ 0} {q : E3 | 1 ≤ ‖q‖} ∅ ∅
        {q : E3 | ‖q‖ ≤ 1 ∧ q ≠ 0} {q : E3 | 1 ≤ ‖q‖},
      sphereReducedSurface hc = sphere (0 : E3) 1 := by
  have hP : {q : E3 | ‖q‖ ≤ 1 ∧ q ≠ 0} ∩ {q : E3 | 1 ≤ ‖q‖} = sphere 0 1 := by
    ext q
    constructor
    · exact fun h => mem_sphere_zero_iff_norm.2 (le_antisymm h.1.1 h.2)
    · intro h
      have h1 := mem_sphere_zero_iff_norm.1 h
      exact ⟨⟨h1.le, fun h0 => by simp [h0] at h1⟩, h1.ge⟩
  refine ⟨isCompression_empty_iff.2 ⟨rfl, rfl, hP.symm ▸ isSmoothSurface_sphere⟩,
    Subset.antisymm (fun x hx => hP.subset hx.1) fun x hx => ⟨hP.symm.subset hx, ?_⟩⟩
  rw [hP, (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0
    zero_le_one).isPreconnected.connectedComponentIn hx]
  rintro ⟨-, h | h⟩
  · exact not_boundsBall_sphere_punctured h
  · exact not_boundsBall_sphere_outside h

open FilledTorus in
/-- **Balls are looked for in the compressed pieces.**  Compressing the outside of a solid torus
along the disc across its hole leaves one sphere, which bounds a ball in the filled torus and none
in either piece before the compression (`FilledTorus.not_boundsBall_torusPiece`,
`FilledTorus.not_boundsBall_outerPiece`); the spherical form discards it. -/
theorem exists_sphereReducedSurface_filled :
    ∃ hc : IsCompression torusPiece outerPiece ∅ {holeTube '' (closedBall (0 : ℂ) 1 ×ˢ {0})}
        filledBody filledOutside,
      torusPiece ∪ outerPiece = univ ∧ sphereReducedSurface hc = ∅ := by
  have hinj := holeTube.toPartialEquiv.injOn
  have hP : filledBody ∩ filledOutside = boundarySphere :=
    ext fun q => ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have hside : ∀ p ∈ holeTube.source, (holeTube p ∈ outerPiece ↔ ‖p.1‖ ≤ 1) := by
    refine fun p hp => ⟨fun h => le_of_not_gt fun h1 => ?_, fun h1 => ?_⟩
    · rcases h with h | ⟨p', ⟨h2, h3⟩, he⟩
      · exact ((holeTube_sign hp).1 h1).not_ge h
      · rw [hinj (mem_source_of_le h2 h3.le) hp he] at h2
        exact h2.not_gt h1
    · rcases lt_or_ge |p.2| (holeProfile p.1) with h | h
      · exact Or.inr ⟨p, ⟨h1, h⟩, rfl⟩
      · exact Or.inl (((holeTube_sign hp).2 h1).2.2 h)
  have hclosed : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → |p.2| ≤ holeProfile p.1 → holeTube p ∈ filledBody :=
    fun p h1 h2 => ((holeTube_sign (mem_source_of_le h1 h2)).2 h1).2.1 h2
  have hopen : ∀ q ∈ holeTube '' openNeighbourhood holeProfile, 0 < filledEquation q := by
    rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ((holeTube_sign (mem_source_of_le h1 h2.le)).2 h1).1 h2
  have hc : IsCompression torusPiece outerPiece ∅ {holeTube '' (closedBall (0 : ℂ) 1 ×ˢ {0})}
      filledBody filledOutside := by
    refine ⟨fun _ => holeTube, fun _ => holeProfile, by simp, ?_, by simp, fun D _ =>
      ⟨continuousOn_holeProfile, fun z hz => ?_⟩, ?_, ?_, ?_⟩
    · rintro D rfl
      refine ⟨fun p hp => ⟨?_, ?_⟩, rfl, hside⟩
      · exact mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.1) (by norm_num))
      · exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    · obtain ⟨h1, h2, h3, -⟩ := holeProfile_spec (mem_closedBall_zero_iff.1 hz)
      exact ⟨by linarith, h2, h3⟩
    · simp only [biUnion_singleton, biUnion_empty, sdiff_empty]
      refine Subset.antisymm (fun q hq => ?_) (union_subset sdiff_subset ?_)
      · by_cases h : q ∈ holeTube '' closedNeighbourhood holeProfile
        · exact Or.inr h
        · exact Or.inl ⟨hq, fun ⟨p, hp, he⟩ => h ⟨p, ⟨hp.1.le, hp.2⟩, he⟩⟩
      · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
        exact hclosed p h1 h2
    · simp only [biUnion_singleton, biUnion_empty, union_empty]
      exact Subset.antisymm (fun q hq => ⟨Or.inl hq, fun h => (hopen q h).not_ge hq⟩)
        fun q hq => hq.1.resolve_right hq.2
    · rw [hP]
      exact Manifold3.exists_flat_chart_zeroSet contDiff_filledEquation
        fderiv_filledEquation_ne_zero
  refine ⟨hc, eq_univ_of_forall fun q => ?_, eq_empty_iff_forall_notMem.2 fun x hx => hx.2 ?_⟩
  · rcases le_or_gt (filledEquation q) 0 with h | h
    · exact Or.inr (Or.inl h)
    · by_cases hq : q ∈ holeTube '' {p | ‖p.1‖ < 1 ∧ |p.2| ≤ holeProfile p.1}
      · obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := hq
        refine Or.inr (Or.inr ⟨p, ⟨h1.le, h2.lt_of_ne fun he => ?_⟩, rfl⟩)
        exact (((holeTube_sign (mem_source_of_le h1.le h2)).2 h1.le).2.2 he.ge).not_gt h
      · exact Or.inl ⟨h.le, hq⟩
  rw [hP, isConnected_boundarySphere.isPreconnected.connectedComponentIn (hP.subset hx.1)]
  exact ⟨⟨exists_radial_homeomorph.choose⟩, Or.inl boundsBall_filledBody⟩

end Examples

end StandardForms.CassonGordon
