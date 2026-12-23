import Canon.Other.Proofs.Lemmas.Skein.BandModel.Vertex
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods
import Mathlib.Analysis.Convex.PathConnected

/-!
# The band graph of segments in general position

Segments in general position cut one another at their crossings. Small squares at the crossings
and thin bands along the pieces between consecutive crossings form a band graph, and the path
along a segment between two crossings follows its edges.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- A point is met only once along a segment. -/
theorem Segment.injOn_point (S : Segment o) : InjOn S.point (Icc S.lo S.hi) := by
  intro a ha b hb h
  have := S.chart.injOn (S.line_mem a ha) (S.line_mem b hb) h
  exact smul_left_injective ℝ S.dir_ne (add_left_cancel this)

/-- A segment is continuous on its interval. -/
theorem Segment.continuousOn_point (S : Segment o) : ContinuousOn S.point (Icc S.lo S.hi) :=
  S.chart.continuousOn.comp (by unfold Segment.line; fun_prop) fun s hs => S.line_mem s hs

/-- The scaling of the plane by `c`, as an affine frame. -/
theorem affineFrame_smul (c : ℝ) (p : Plane) :
    affineFrame 0 (c • axisVec) (c • crossVec) p = c • p := by
  ext i; fin_cases i <;> simp [affineFrame, axisVec, crossVec, mul_comm]

/-- Finitely many segments in general position. -/
structure Network (o : ManifoldOrientation I F) where
  /-- The number of segments. -/
  size : ℕ
  /-- The segments. -/
  seg : Fin size → Segment o
  transverse : ∀ i j, i < j → (seg j).IsTransverseTo (seg i)
  triple : ∀ i j k, i < j → j < k → ∀ r s t, (r, s) ∈ (seg j).meetings (seg i) →
    t ∈ Icc (seg k).lo (seg k).hi → (seg k).point t ≠ (seg j).point r

namespace Network

variable (N : Network o)

/-- The crossings of a network. -/
def crossings : Set F :=
  {q | ∃ i j, i < j ∧ ∃ p ∈ (N.seg j).meetings (N.seg i), (N.seg j).point p.1 = q}

theorem finite_crossings [T2Space F] : N.crossings.Finite := by
  refine (finite_iUnion fun i => finite_iUnion fun j => ?_).subset
    (s := ⋃ i, ⋃ j, ⋃ (_ : i < j), (fun p => (N.seg j).point p.1) '' (N.seg j).meetings (N.seg i))
    fun q ⟨i, j, hij, p, hp, hq⟩ =>
      mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, p, hp, hq⟩⟩⟩
  exact finite_iUnion fun hij => ((N.seg j).finite_meetings (N.seg i) (N.transverse i j hij)).image
      _

/-- The segment `k` passes through the point `q` at the parameter `s`. -/
def Passes (k : Fin N.size) (q : F) (s : ℝ) : Prop :=
  s ∈ Icc (N.seg k).lo (N.seg k).hi ∧ (N.seg k).point s = q

/-- Two segments have no common point but the crossings. -/
theorem mem_crossings {k l : Fin N.size} {q : F} {s t : ℝ} (hs : N.Passes k q s)
    (ht : N.Passes l q t) (hkl : k ≠ l) : q ∈ N.crossings := by
  rcases hkl.lt_or_gt with h | h
  · exact ⟨k, l, h, (t, s), ⟨⟨ht.1, hs.1⟩, ht.2.trans hs.2.symm⟩, ht.2⟩
  · exact ⟨l, k, h, (s, t), ⟨⟨hs.1, ht.1⟩, hs.2.trans ht.2.symm⟩, hs.2⟩

/-- Only two segments pass through a crossing. -/
theorem eq_or_eq {i j k : Fin N.size} {q : F} {r s t : ℝ} (hij : i < j) (hj : N.Passes j q r)
    (hi : N.Passes i q s) (hk : N.Passes k q t) : k = i ∨ k = j := by
  by_contra h
  rw [not_or] at h
  have hm : ∀ {a b : Fin N.size} {x y : ℝ}, N.Passes a q x → N.Passes b q y →
      (x, y) ∈ (N.seg a).meetings (N.seg b) := fun hx hy =>
    ⟨⟨hx.1, hy.1⟩, hx.2.trans hy.2.symm⟩
  rcases lt_or_gt_of_ne h.2 with h' | h'
  · rcases lt_or_gt_of_ne h.1 with h'' | h''
    · exact N.triple k i j h'' hij s t r (hm hi hk) hj.1 (hj.2.trans hi.2.symm)
    · exact N.triple i k j h'' h' t s r (hm hk hi) hj.1 (hj.2.trans hk.2.symm)
  · exact N.triple i j k hij h' r s t (hm hj hi) hk.1 (hk.2.trans hj.2.symm)

/-- The parameter at which a segment passes through a point. -/
def param (k : Fin N.size) (q : F) : ℝ := Classical.epsilon fun s => N.Passes k q s

theorem passes_param {k : Fin N.size} {q : F} {s : ℝ} (h : N.Passes k q s) :
    N.Passes k q (N.param k q) :=
  Classical.epsilon_spec (p := fun s => N.Passes k q s) ⟨s, h⟩

theorem param_eq {k : Fin N.size} {q : F} {s : ℝ} (h : N.Passes k q s) : N.param k q = s :=
  (N.seg k).injOn_point (N.passes_param h).1 h.1 ((N.passes_param h).2.trans h.2.symm)

/-- At each crossing there is a positive chart in which all segments through it are axes. -/
theorem exists_patch {q : F} (hq : q ∈ N.crossings) :
    ∃ (ψ : Plane → F) (ρ : ℝ) (side : Fin N.size → Fin 4), 0 < ρ ∧
      IsPositivePatch o (openSquare ρ) ψ ∧ ψ 0 = q ∧
      ∀ k s, N.Passes k q s → ∀ x : ℝ, |x| < ρ →
        (N.seg k).point (s + x) = ψ (x • sideVec (side k)) := by
  obtain ⟨i, j, hij, ⟨r, t⟩, hp, hq⟩ := hq
  obtain ⟨ψ, ρ, k', hρ, hψ, h0, hS, hT⟩ :=
    exists_vertexPatch (N.seg j) (N.seg i) hp (N.transverse i j hij _ hp)
  have hj : N.Passes j q r := ⟨hp.1.1, hq⟩
  have hi : N.Passes i q t := ⟨hp.1.2, hp.2.symm.trans hq⟩
  refine ⟨ψ, ρ, Function.update (fun _ => k') j 0, hρ, hψ, h0.trans hq, fun k s hk x hx => ?_⟩
  rcases N.eq_or_eq hij hj hi hk with rfl | rfl
  · rw [← N.param_eq hk, N.param_eq hi, Function.update_of_ne hij.ne]
    exact hT x hx
  · rw [← N.param_eq hk, N.param_eq hj, Function.update_self]
    exact hS x hx

/-- A piece of a segment between consecutive crossings. -/
def IsEdge (x : Fin N.size × F × F) : Prop :=
  x.2.1 ∈ N.crossings ∧ x.2.2 ∈ N.crossings ∧
    N.Passes x.1 x.2.1 (N.param x.1 x.2.1) ∧ N.Passes x.1 x.2.2 (N.param x.1 x.2.2) ∧
      N.param x.1 x.2.1 < N.param x.1 x.2.2 ∧
        ∀ q ∈ N.crossings, ∀ s, N.Passes x.1 q s →
          ¬(N.param x.1 x.2.1 < s ∧ s < N.param x.1 x.2.2)

theorem finite_isEdge [T2Space F] : {x | N.IsEdge x}.Finite :=
  (finite_univ.prod (N.finite_crossings.prod N.finite_crossings)).subset
    fun _ hx => ⟨mem_univ _, hx.1, hx.2.1⟩

/-- An open piece of a segment between consecutive crossings meets no other such piece. -/
theorem edge_unique {x y : Fin N.size × F × F} (hx : N.IsEdge x) (hy : N.IsEdge y) {s t : ℝ}
    (hs : N.param x.1 x.2.1 < s ∧ s < N.param x.1 x.2.2)
    (ht : N.param y.1 y.2.1 < t ∧ t < N.param y.1 y.2.2)
    (h : (N.seg x.1).point s = (N.seg y.1).point t) : x = y := by
  obtain ⟨k, a, b⟩ := x
  obtain ⟨l, a', b'⟩ := y
  obtain ⟨ha, hb, hka, hkb, hlt, hnone⟩ := hx
  obtain ⟨ha', hb', hla, hlb, hlt', hnone'⟩ := hy
  dsimp only at *
  have hsI : s ∈ Icc (N.seg k).lo (N.seg k).hi :=
    ⟨hka.1.1.trans hs.1.le, hs.2.le.trans hkb.1.2⟩
  have htI : t ∈ Icc (N.seg l).lo (N.seg l).hi :=
    ⟨hla.1.1.trans ht.1.le, ht.2.le.trans hlb.1.2⟩
  have hkl : k = l := by
    by_contra hne
    exact hnone _ (N.mem_crossings (s := s) (t := t) ⟨hsI, rfl⟩ ⟨htI, h.symm⟩ hne) s ⟨hsI, rfl⟩ hs
  subst hkl
  obtain rfl : s = t := (N.seg k).injOn_point hsI htI h
  have h1 : N.param k a = N.param k a' := le_antisymm
    (not_lt.1 fun hh => hnone' a ha _ hka ⟨hh, hs.1.trans ht.2⟩)
    (not_lt.1 fun hh => hnone a' ha' _ hla ⟨hh, ht.1.trans hs.2⟩)
  have h2 : N.param k b = N.param k b' := le_antisymm
    (not_lt.1 fun hh => hnone b' hb' _ hlb ⟨hs.1.trans ht.2, hh⟩)
    (not_lt.1 fun hh => hnone' b hb _ hkb ⟨ht.1.trans hs.2, hh⟩)
  rw [← hka.2, ← hla.2, ← hkb.2, ← hlb.2, h1, h2]

/-- Squares small enough: each fits into the chart of its crossing, they are disjoint, they meet
the segments only near their centres and the edges are long in comparison. -/
theorem eventually_scale [T2Space F] {ψ : N.crossings → Plane → F} {ρ : N.crossings → ℝ}
    {side : N.crossings → Fin N.size → Fin 4} (hρ : ∀ q, 0 < ρ q)
    (hψ : ∀ q, IsPositivePatch o (openSquare (ρ q)) (ψ q)) (h0 : ∀ q, ψ q 0 = q.1)
    (haxis : ∀ q : N.crossings, ∀ k s, N.Passes k q s → ∀ x : ℝ, |x| < ρ q →
      (N.seg k).point (s + x) = ψ q (x • sideVec (side q k))) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), (∀ q, 3 * c < ρ q) ∧
      (∀ q q', q ≠ q' → ∀ p ∈ vertexBox, ∀ p' ∈ vertexBox, ψ q (c • p) ≠ ψ q' (c • p')) ∧
      (∀ (q : N.crossings) (k : Fin N.size), ∀ s ∈ Icc (N.seg k).lo (N.seg k).hi,
        ∀ p ∈ vertexSquare, (N.seg k).point s = ψ q (c • p) →
          N.Passes k q (N.param k q) ∧ |s - N.param k q| ≤ c) ∧
      ∀ x, N.IsEdge x → 5 * c ≤ N.param x.1 x.2.2 - N.param x.1 x.2.1 := by
  have : Finite N.crossings := N.finite_crossings.to_subtype
  have hpos : ∀ {a : ℝ}, 0 < a → ∀ b > 0, ∀ᶠ c in 𝓝[>] (0 : ℝ), b * c < a := fun ha b hb =>
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (div_pos ha hb))).mono
      fun c hc => by rwa [lt_div_iff₀ hb, mul_comm] at hc
  -- a neighbourhood of the crossing contains the image of every small square
  have hsmall : ∀ q : N.crossings, ∀ O ∈ 𝓝 q.1, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p ∈ vertexBox,
      c • p ∈ openSquare (ρ q) ∧ ψ q (c • p) ∈ O := by
    intro q O hO
    have hc := ((hψ q).smooth.contMDiffAt (openSquare_mem_nhds (hρ q))).continuousAt
    obtain ⟨δ, hδ, hδs⟩ := exists_openSquare_subset
      (inter_mem (openSquare_mem_nhds (hρ q)) (hc.preimage_mem_nhds (by rw [h0 q]; exact hO)))
    filter_upwards [hpos hδ 3 (by norm_num), self_mem_nhdsWithin] with c hc hc0 p hp
    refine hδs fun i => ?_
    have hc0 : (0 : ℝ) < c := hc0
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc0]
    nlinarith [hp i]
  refine (eventually_all.2 fun q => hpos (hρ q) 3 (by norm_num)).and (Eventually.and ?_
    (Eventually.and ?_ ?_))
  · refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases hqq : q = q'
    · exact Eventually.of_forall fun c h => absurd hqq h
    obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ := t2_separation (Subtype.coe_ne_coe.2 hqq)
    filter_upwards [hsmall q U (hU.mem_nhds hqU), hsmall q' V (hV.mem_nhds hqV)]
      with c h h' _ p hp p' hp' heq
    exact hUV.ne_of_mem (h p hp).2 (h' p' hp').2 heq
  · refine eventually_all.2 fun q => eventually_all.2 fun k => ?_
    set K := (N.seg k).point '' (Icc (N.seg k).lo (N.seg k).hi ∩
      {s | N.Passes k q (N.param k q) → ρ q ≤ |s - N.param k q|})
    have hK : IsClosed K := by
      refine (IsCompact.image_of_continuousOn ?_
        ((N.seg k).continuousOn_point.mono inter_subset_left)).isClosed
      refine isCompact_Icc.inter_right ?_
      by_cases h : N.Passes k q (N.param k q)
      · simpa [h] using isClosed_le continuous_const (by fun_prop : Continuous fun s : ℝ =>
          |s - N.param k q|)
      · simp [h]
    have hqK : q.1 ∉ K := by
      rintro ⟨s, ⟨hs, hfar⟩, hsq⟩
      have := hfar (N.passes_param ⟨hs, hsq⟩)
      rw [N.param_eq ⟨hs, hsq⟩, sub_self, abs_zero] at this
      linarith [hρ q]
    filter_upwards [hsmall q Kᶜ (hK.isOpen_compl.mem_nhds hqK), self_mem_nhdsWithin]
      with c hc (hc0 : (0 : ℝ) < c) s hs p hp heq
    have hpb : p ∈ vertexBox := fun i => (hp i).trans_lt (by norm_num)
    obtain ⟨hmem, hnot⟩ := hc p hpb
    rw [← heq] at hnot
    by_cases hnear : N.Passes k q (N.param k q) ∧ |s - N.param k q| < ρ q
    · obtain ⟨hpass, hlt⟩ := hnear
      refine ⟨hpass, ?_⟩
      have hax := haxis q k _ hpass _ hlt
      rw [add_sub_cancel, heq] at hax
      obtain ⟨i, hi⟩ := exists_abs_smul_sideVec (side q k) (s - N.param k q)
      have hin : (s - N.param k q) • sideVec (side q k) ∈ openSquare (ρ q) := fun j => by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
        nlinarith [abs_sideVec_le (side q k) j, abs_nonneg (sideVec (side q k) j),
          abs_nonneg (s - N.param k q)]
      rw [← hi, ← (hψ q).injOn hmem hin hax, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos hc0]
      nlinarith [hp i]
    · exact absurd ⟨s, ⟨hs, fun h => not_lt.1 fun hlt => hnear ⟨h, hlt⟩⟩, rfl⟩ hnot
  · refine N.finite_isEdge.eventually_all.2 fun x hx => ?_
    exact (hpos (sub_pos.2 hx.2.2.2.2.1) 5 (by norm_num)).mono fun c hc => hc.le

end Network

end Canon.Skein.BandModel
