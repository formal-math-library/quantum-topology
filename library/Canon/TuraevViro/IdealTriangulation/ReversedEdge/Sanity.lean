/-
Tests of the reversed edges of glued tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Cone
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.ReversedEdge
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Twist
import Canon.TuraevViro.IdealTriangulation.ConeNeighbourhood
import Canon.TuraevViro.IdealTriangulation.Coordinates.Sanity
import Canon.TuraevViro.IdealTriangulation.ReversedEdge
import Canon.TuraevViro.IdealTriangulation.Sanity

/-!
# Tests of the reversed edges of glued tetrahedra

Whether an edge is reversed depends only on the edge of the triangulation that it gives.  An edge is
reversed exactly when its points are glued to their mirror images in the midpoint, and exactly when
the midpoint has neighbourhoods that are cones on the projective plane in place of a chart.  The
folded and the twisted triangulation have one reversed edge each; the triangulation of the
complement of the figure-eight knot has none.
-/

namespace ComparisonTheorems.IdealTriangulation.ReversedEdgeSanity

open Topology TuraevViro TuraevViro.GluedTetrahedraSanity TuraevViro.IdealTriangulationSanity

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- Link. A triangulation is ideal exactly when all vertices are cut off and no edge is
reversed. -/
theorem isIdeal_iff :
    T.IsIdeal ↔ (∀ t a, T.ideal t a) ∧ ∀ t b c, ¬ IsReversedEdge T t b c := by
  refine and_congr_right fun _ => ⟨fun h t b c hbc => h ⟨t, b, c, hbc⟩, ?_⟩
  rintro h ⟨t, b, c, hbc⟩
  exact h t b c hbc

/-- Property. The direction of the edge does not matter. -/
theorem symm {t : T.Tet} {b c : Fin 4} (h : IsReversedEdge T t b c) : IsReversedEdge T t c b :=
  ⟨h.1.symm, h.2.symm⟩

/-- The gluings take an edge and the edge in the opposite direction to the same edge. -/
theorem eqvGen_swap {x y : T.Tet × Fin 4 × Fin 4} (h : Relation.EqvGen T.DirectedEdgeStep x y) :
    Relation.EqvGen T.DirectedEdgeStep (x.1, x.2.2, x.2.1) (y.1, y.2.2, y.2.1) := by
  induction h with
  | rel x y h =>
    obtain ⟨f, h1, h2, h3, rfl⟩ := h
    exact .rel _ _ ⟨f, h1, h3, h2, rfl⟩
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The gluings take an edge to another one in one of its two directions. -/
theorem eqvGen_or {x y : T.Tet × TetEdge} (h : Relation.EqvGen T.EdgeStep x y) :
    ∀ b c b' c', x.2.1 = {b, c} → y.2.1 = {b', c'} →
      Relation.EqvGen T.DirectedEdgeStep (x.1, b, c) (y.1, b', c') ∨
        Relation.EqvGen T.DirectedEdgeStep (x.1, b, c) (y.1, c', b') := by
  have pair : ∀ b c b' c' : Fin 4, ({b, c} : Finset (Fin 4)) = {b', c'} →
      b' = b ∧ c' = c ∨ c' = b ∧ b' = c := by decide
  induction h with
  | rel x y h =>
    obtain ⟨f, h1, h2, h3, h4⟩ := h
    intro b c b' c' hx hy
    rw [hx] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    have h5 : T.DirectedEdgeStep (x.1, b, c) (y.1, T.perm f b, T.perm f c) :=
      ⟨f, h1, Ne.symm h2.1, Ne.symm h2.2, by rw [h3]⟩
    rw [hx, hy, Finset.image_insert, Finset.image_singleton] at h4
    rcases pair _ _ _ _ h4 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · exact Or.inl (.rel _ _ (by rwa [h6, h7] at h5))
    · exact Or.inr (.rel _ _ (by rwa [h6, h7] at h5))
  | refl x =>
    intro b c b' c' hx hy
    rcases pair _ _ _ _ (hx.symm.trans hy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl (.refl _), Or.inr (.refl _)]
  | symm x y _ ih =>
    intro b c b' c' hx hy
    rcases ih _ _ _ _ hy hx with h | h
    exacts [Or.inl h.symm, Or.inr (eqvGen_swap T h).symm]
  | trans x y z _ _ ih ih' =>
    intro b c b' c' hx hz
    obtain ⟨b₁, c₁, -, hy⟩ := Finset.card_eq_two.1 y.2.2
    rcases ih _ _ _ _ hx hy with h | h <;> rcases ih' _ _ _ _ hy hz with h' | h'
    · exact Or.inl (h.trans _ _ _ h')
    · exact Or.inr (h.trans _ _ _ h')
    · exact Or.inr (h.trans _ _ _ (eqvGen_swap T h'))
    · exact Or.inl (h.trans _ _ _ (eqvGen_swap T h'))

/-- Property. Two edges of tetrahedra that give the same edge of the triangulation are both reversed
or neither is. -/
theorem iff_of_edge_eq {t t' : T.Tet} {b c b' c' : Fin 4} (hbc : b ≠ c) (hbc' : b' ≠ c')
    (h : T.edge t ⟨{b, c}, Finset.card_pair hbc⟩ = T.edge t' ⟨{b', c'}, Finset.card_pair hbc'⟩) :
    IsReversedEdge T t b c ↔ IsReversedEdge T t' b' c' := by
  rcases eqvGen_or T (Quot.eqvGen_exact h) b c b' c' rfl rfl with h | h
  · have h' := eqvGen_swap T h
    exact ⟨fun h1 => ⟨hbc', h.symm.trans _ _ _ (h1.2.trans _ _ _ h')⟩,
      fun h1 => ⟨hbc, h.trans _ _ _ (h1.2.trans _ _ _ h'.symm)⟩⟩
  · have h' := eqvGen_swap T h
    exact ⟨fun h1 => ⟨hbc', h'.symm.trans _ _ _ (h1.2.symm.trans _ _ _ h)⟩,
      fun h1 => ⟨hbc, h.trans _ _ _ (h1.2.symm.trans _ _ _ h'.symm)⟩⟩

/-- The point of the edge from `b` to `c` with the coordinate `s` at `b`. -/
noncomputable def edgePoint (s : ℝ) (b c : Fin 4) : Fin 4 → ℝ :=
  Pi.single b s + Pi.single c (1 - s)

/-- The coordinate of that point at a vertex. -/
theorem edgePoint_apply (s : ℝ) (b c a : Fin 4) :
    edgePoint s b c a = (if a = b then s else 0) + if a = c then 1 - s else 0 := by
  rw [edgePoint, Pi.add_apply, Pi.single_apply, Pi.single_apply]

/-- A gluing of two sides carries the points of an edge along. -/
theorem edgePoint_symm (s : ℝ) (b c : Fin 4) (σ : Equiv.Perm (Fin 4)) :
    (fun a => edgePoint s b c (σ.symm a)) = edgePoint s (σ b) (σ c) := by
  funext a
  simp only [edgePoint_apply, Equiv.symm_apply_eq]

/-- The middle third of an edge is not cut off. -/
theorem exists_hasCoordinates {s : ℝ} (hs : 1 / 3 ≤ s) (hs' : s ≤ 2 / 3) (t : T.Tet) {b c : Fin 4}
    (h : b ≠ c) : ∃ p, HasCoordinates T t (edgePoint s b c) p := by
  rw [CoordinatesSanity.exists_iff, ← Fin.sum_univ_four]
  refine ⟨fun a => ?_, by simp [edgePoint, Finset.sum_add_distrib], fun a _ => ?_⟩ <;>
  · rw [edgePoint_apply]
    split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) h | linarith

/-- The gluings that take one edge to another take a point of it to the point with the same
coordinates. -/
theorem hasCoordinates_iff_of_eqvGen {s : ℝ} (hs : 1 / 3 ≤ s) (hs' : s ≤ 2 / 3)
    {x y : T.Tet × Fin 4 × Fin 4} (h : Relation.EqvGen T.DirectedEdgeStep x y) :
    (x.2.1 ≠ x.2.2 ↔ y.2.1 ≠ y.2.2) ∧ (x.2.1 ≠ x.2.2 → ∀ p,
      HasCoordinates T x.1 (edgePoint s x.2.1 x.2.2) p ↔
        HasCoordinates T y.1 (edgePoint s y.2.1 y.2.2) p) := by
  induction h with
  | rel x y h =>
    obtain ⟨f, h1, h2, h3, rfl⟩ := h
    refine ⟨(T.perm f).injective.ne_iff.symm, fun hne p => ?_⟩
    have key : ∀ p, HasCoordinates T x.1 (edgePoint s x.2.1 x.2.2) p → HasCoordinates T
        (T.side (f, true)).1 (edgePoint s (T.perm f x.2.1) (T.perm f x.2.2)) p := by
      intro p hp
      rw [← edgePoint_symm]
      rw [h1] at hp
      refine CoordinatesSanity.hasCoordinates_glue T f hp ?_
      rw [edgePoint_apply, if_neg (Ne.symm h2), if_neg (Ne.symm h3), add_zero]
    refine ⟨key p, fun hp => ?_⟩
    obtain ⟨q, hq⟩ := exists_hasCoordinates T hs hs' x.1 hne
    rwa [CoordinatesSanity.eq_of_hasCoordinates T hp (key q hq)]
  | refl _ => exact ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun h p => (ih.2 (ih.1.2 h) p).symm⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h p => (ih.2 h p).trans (ih'.2 (ih.1.1 h) p)⟩

/-- If two points of tetrahedra are glued and one of them lies on an edge, the gluings take this
edge to one on which the other lies. -/
theorem exists_eqvGen_of_hasCoordinates {s : ℝ} (hs : s ≠ 0) (hs' : s ≠ 1) {t t' : T.Tet}
    {b c : Fin 4} {x : Fin 4 → ℝ} {p : M} (hbc : b ≠ c) (h : HasCoordinates T t (edgePoint s b c) p)
    (h' : HasCoordinates T t' x p) : ∃ b' c', b' ≠ c' ∧ x = edgePoint s b' c' ∧
      Relation.EqvGen T.DirectedEdgeStep (t, b, c) (t', b', c') := by
  obtain ⟨hm, rfl⟩ := h
  obtain ⟨hm', h'⟩ := h'
  -- the two ways of following a gluing
  have key : ∀ y z, Relation.EqvGen (GlueStep T.side T.perm T.ideal) y z →
      (∀ b c, b ≠ c → (y.2 : Fin 4 → ℝ) = edgePoint s b c → ∃ b' c', b' ≠ c' ∧
        (z.2 : Fin 4 → ℝ) = edgePoint s b' c' ∧
          Relation.EqvGen T.DirectedEdgeStep (y.1, b, c) (z.1, b', c')) ∧
      ∀ b c, b ≠ c → (z.2 : Fin 4 → ℝ) = edgePoint s b c → ∃ b' c', b' ≠ c' ∧
        (y.2 : Fin 4 → ℝ) = edgePoint s b' c' ∧
          Relation.EqvGen T.DirectedEdgeStep (z.1, b, c) (y.1, b', c') := by
    intro y z hyz
    induction hyz with
    | rel y z h =>
      obtain ⟨f, h1, h2, h3, h4⟩ := h
      -- an edge with a point on a side lies in this side
      have hoff : ∀ b c, b ≠ c → (y.2 : Fin 4 → ℝ) = edgePoint s b c →
          Relation.EqvGen T.DirectedEdgeStep (y.1, b, c) (z.1, T.perm f b, T.perm f c) := by
        intro b c hbc hy
        rw [hy, edgePoint_apply] at h2
        refine .rel _ _ ⟨f, h1, fun hb => ?_, fun hc => ?_, by rw [h3]⟩
        · change b = _ at hb
          rw [← hb, if_pos rfl, if_neg hbc, add_zero] at h2
          exact hs h2
        · change c = _ at hc
          rw [← hc, if_pos rfl, if_neg hbc.symm, zero_add, sub_eq_zero] at h2
          exact hs' h2.symm
      refine ⟨fun b c hbc hy => ⟨_, _, (T.perm f).injective.ne hbc, ?_, hoff b c hbc hy⟩,
        fun b c hbc hz => ?_⟩
      · rw [h4, hy]
        exact edgePoint_symm s b c (T.perm f)
      · have hy : (y.2 : Fin 4 → ℝ) = edgePoint s ((T.perm f).symm b) ((T.perm f).symm c) := by
          rw [← edgePoint_symm, ← hz, h4]
          funext a
          simp
        have hbc' := (T.perm f).symm.injective.ne hbc
        have := hoff _ _ hbc' hy
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
        exact ⟨_, _, hbc', hy, this.symm⟩
    | refl _ =>
      exact ⟨fun b c hbc h => ⟨b, c, hbc, h, .refl _⟩, fun b c hbc h => ⟨b, c, hbc, h, .refl _⟩⟩
    | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ _ _ _ ih ih' =>
      constructor
      · intro b c hbc h
        obtain ⟨b₁, c₁, hbc₁, h₁, e₁⟩ := ih.1 b c hbc h
        obtain ⟨b₂, c₂, hbc₂, h₂, e₂⟩ := ih'.1 b₁ c₁ hbc₁ h₁
        exact ⟨b₂, c₂, hbc₂, h₂, e₁.trans _ _ _ e₂⟩
      · intro b c hbc h
        obtain ⟨b₁, c₁, hbc₁, h₁, e₁⟩ := ih'.2 b c hbc h
        obtain ⟨b₂, c₂, hbc₂, h₂, e₂⟩ := ih.2 b₁ c₁ hbc₁ h₁
        exact ⟨b₂, c₂, hbc₂, h₂, e₁.trans _ _ _ e₂⟩
  exact (key _ _ (Quot.eqvGen_exact (T.homeo.injective h'.symm))).1 b c hbc rfl

/-- Property. An edge is reversed exactly when it is folded: its points, apart from the midpoint,
are glued to their mirror images in the midpoint. -/
theorem iff_edgePoint {t : T.Tet} {b c : Fin 4} (hbc : b ≠ c) {s : ℝ} (hs : 1 / 3 ≤ s)
    (hs' : s ≤ 2 / 3) (h2 : s ≠ 1 / 2) : IsReversedEdge T t b c ↔
      ∃ p, HasCoordinates T t (edgePoint s b c) p ∧ HasCoordinates T t (edgePoint s c b) p := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨p, hp⟩ := exists_hasCoordinates T hs hs' t hbc
    exact ⟨p, hp, ((hasCoordinates_iff_of_eqvGen T hs hs' h).2 hbc p).1 hp⟩
  · rintro ⟨p, hp, hp'⟩
    obtain ⟨b', c', hbc', h, h'⟩ := exists_eqvGen_of_hasCoordinates T (by linarith) (by linarith)
      hbc hp hp'
    have h1 := congrFun h c
    have h3 := congrFun h b
    simp only [edgePoint_apply, if_pos, if_neg hbc, if_neg hbc.symm, add_zero, zero_add] at h1 h3
    obtain rfl : c = b' := by
      by_contra hc
      rw [if_neg hc, zero_add] at h1
      split_ifs at h1
      · exact h2 (by linarith)
      · linarith
    obtain rfl : b = c' := by
      by_contra hb
      rw [if_neg hb, if_neg hbc, add_zero] at h3
      linarith
    exact ⟨hbc, h'⟩

/-- The quotient of the sphere in which opposite points are identified is a projective plane. -/
theorem exists_isProjectivePlane :
    ∃ (P : Type) (_ : TopologicalSpace P), Surface.IsProjectivePlane P := by
  let r : Setoid (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { r := fun v w => v = w ∨ v = -w
      iseqv := ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm fun h => by rw [h, neg_neg], by
        rintro u v w (rfl | rfl) (rfl | rfl)
        exacts [.inl rfl, .inr rfl, .inr rfl, .inl (neg_neg _)]⟩ }
  exact ⟨Quotient r, inferInstance, Quotient.mk r, isQuotientMap_quotient_mk', fun _ _ =>
    Quotient.eq⟩

/-- Property. Let all vertices be cut off.  The midpoint of an edge has arbitrarily small
neighbourhoods that are open cones on the projective plane exactly when the edge is reversed, and it
has a chart exactly when the edge is not reversed. -/
theorem iff_midpoint (hT : ∀ t a, T.ideal t a) {t : T.Tet} {b c : Fin 4} (hbc : b ≠ c) {p : M}
    (hp : HasCoordinates T t (edgePoint (1 / 2) b c) p) :
    (IsReversedEdge T t b c ↔ ∃ (P : Type) (_ : TopologicalSpace P), Surface.IsProjectivePlane P ∧
      ∀ N ∈ 𝓝 p, ∃ V ⊆ N, IsOpenConeNeighbourhood p V P) ∧
    (¬ IsReversedEdge T t b c ↔
      ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), p ∈ Φ.source) := by
  have hb : edgePoint (1 / 2) b c b = 1 / 2 := by
    rw [edgePoint_apply, if_pos rfl, if_neg hbc, add_zero]
  have hc : edgePoint (1 / 2) b c c = 1 / 2 := by
    rw [edgePoint_apply, if_pos rfl, if_neg hbc.symm]
    norm_num
  have h1 : IsReversedEdge T t b c → ∃ (P : Type) (_ : TopologicalSpace P),
      Surface.IsProjectivePlane P ∧ ∀ N ∈ 𝓝 p, ∃ V ⊆ N, IsOpenConeNeighbourhood p V P := by
    rintro ⟨-, h⟩
    obtain ⟨hx, rfl⟩ := hp
    obtain ⟨f, h0, h1, h2, h3⟩ := exists_antipodal_map_of_eqvGen T hT hbc h ⟨_, hx⟩ hb hc
    obtain ⟨P, hP', hP⟩ := exists_isProjectivePlane
    refine ⟨P, hP', hP, fun N hN => ?_⟩
    rw [← h0] at hN ⊢
    exact exists_isOpen_homeomorph_openCone hP (by norm_num) h1 h2 h3 hN
  have h2 : (∃ (P : Type) (_ : TopologicalSpace P), Surface.IsProjectivePlane P ∧
      ∀ N ∈ 𝓝 p, ∃ V ⊆ N, IsOpenConeNeighbourhood p V P) →
      ∀ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), p ∉ Φ.source := by
    rintro ⟨P, _, hP, h⟩ Φ
    obtain ⟨V, -, hV, _, e, he⟩ := h _ Filter.univ_mem
    exact notMem_source_of_homeomorph_openCone hP hV e he (by norm_num) Φ
  have h3 : ¬ IsReversedEdge T t b c →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), p ∈ Φ.source := fun h => by
    obtain ⟨hx, rfl⟩ := hp
    obtain ⟨Φ, hΦ, -⟩ := exists_chart_of_not_eqvGen T hT hbc (fun h' => h ⟨hbc, h'⟩) ⟨_, hx⟩
      ((congrArg₂ _ hb hc).trans (by norm_num))
    exact ⟨Φ, hΦ⟩
  refine ⟨⟨h1, fun h => ?_⟩, h3, fun ⟨Φ, hΦ⟩ h => h2 (h1 h) Φ hΦ⟩
  by_contra hn
  obtain ⟨Φ, hΦ⟩ := h3 hn
  exact h2 h Φ hΦ

/-- A mark on the directed edges that the gluings keep, and that differs on the two directions of an
edge, shows that this edge is not reversed. -/
theorem not_isReversedEdge_of_mark (g : T.Tet × Fin 4 × Fin 4 → Bool)
    (hg : ∀ x y, T.DirectedEdgeStep x y → g x = g y) {t : T.Tet} {b c : Fin 4}
    (h : g (t, b, c) ≠ g (t, c, b)) : ¬ IsReversedEdge T t b c := by
  rintro ⟨-, h'⟩
  refine h (Relation.EqvGen.rec (motive := fun x y _ => g x = g y) hg (fun _ => rfl)
    (fun _ _ _ => Eq.symm) (fun _ _ _ _ _ => Eq.trans) h')

/-- Example. In the folded tetrahedron exactly the edge between `0` and `1` is reversed. -/
theorem folded_iff (b c : Fin 4) :
    IsReversedEdge folded () b c ↔ b = 0 ∧ c = 1 ∨ b = 1 ∧ c = 0 := by
  constructor
  · intro h
    by_contra hbc
    refine not_isReversedEdge_of_mark folded
      (fun x => decide (x.2.1 < x.2.2) || decide (x.2.1 = 1 ∧ x.2.2 = 0)) ?_ ?_ h
    · unfold GluedTetrahedra.DirectedEdgeStep
      decide +kernel
    · have := h.1
      clear h
      revert b c
      decide
  · have h : IsReversedEdge folded () 0 1 :=
      ⟨by decide, .rel _ _ ⟨0, rfl, by decide, by decide, by decide⟩⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h, symm folded h]

/-- Example. Let two tetrahedra be glued along corresponding sides, three of them by the identity of
the vertices and the one opposite to `3` by the transposition of `0` and `1`.  Exactly the edge
between `0` and `1` is reversed, though no single gluing takes it to itself. -/
theorem twist_iff (t : Bool) (b c : Fin 4) :
    IsReversedEdge twist t b c ↔ b = 0 ∧ c = 1 ∨ b = 1 ∧ c = 0 := by
  constructor
  · intro h
    by_contra hbc
    refine not_isReversedEdge_of_mark twist
      (fun x => decide (x.2.1 < x.2.2) || decide (x.2.1 = 1 ∧ x.2.2 = 0)) ?_ ?_ h
    · unfold GluedTetrahedra.DirectedEdgeStep
      decide +kernel
    · have := h.1
      clear h
      revert t b c
      decide
  · have h : IsReversedEdge twist t 0 1 := by
      refine ⟨by decide, ?_⟩
      cases t
      · exact .trans _ (true, 1, 0) _ (.rel _ _ ⟨3, rfl, by decide, by decide, by decide⟩)
          (.symm _ _ (.rel _ _ ⟨2, rfl, by decide, by decide, by decide⟩))
      · exact .trans _ (false, 0, 1) _
          (.symm _ _ (.rel _ _ ⟨2, rfl, by decide, by decide, by decide⟩))
          (.rel _ _ ⟨3, rfl, by decide, by decide, by decide⟩)
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h, symm twist h]

/-- Non-example. The triangulation of the complement of the figure-eight knot by two tetrahedra has
no reversed edge. -/
theorem not_isReversedEdge_figureEight (t : Bool) (b c : Fin 4) :
    ¬ IsReversedEdge figureEight t b c :=
  ((isIdeal_iff figureEight).1 isIdeal_figureEight.1).2 t b c

end ComparisonTheorems.IdealTriangulation.ReversedEdgeSanity
