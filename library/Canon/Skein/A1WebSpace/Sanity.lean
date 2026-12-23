/-
Tests for the A1-web space of `Canon.Skein.A1WebSpace`.
-/
import Canon.Skein.A1WebSpace
import Canon.Lemmas.A1Web.Closed
import Canon.Lemmas.A1Web.Isotopy
import Canon.Lemmas.A1Web.TwoPunctures
import Canon.Lemmas.ComplementaryLemmas.DiscChords
import Canon.Lemmas.ComplementaryLemmas.WebEnds.Even
import Canon.Lemmas.SurfaceDiagram.CircleDisc
import Canon.Lemmas.SurfaceDiagram.Commute
import Canon.Lemmas.SurfaceDiagram.Parabolas
import Canon.Lemmas.SurfaceDiagram.Switch
import Canon.Skein.DiagramSkein.Witnesses.PuncturedPlane
import Canon.Skein.DiagramSkein.Witnesses.TwoArcs
import Canon.Skein.SurfaceDiagram.Witnesses.Circle

/-!
# Tests for the A1-web space

Most examples live on the closed half-plane: the empty web, a round circle in the interior (a
trivial loop), a parabola arc from the boundary to the boundary, and two parabola arcs that cross
once.  In the closed disc with four marked points there are two webs made of parallel chords.  The
general facts are proved in `Canon.Lemmas.A1Web`.

The tests follow the definition: which sets are webs and where they end, namely at every marked
point and nowhere else; isotopy, which fixes the marked points and starts at the identity; the two
smoothings of a crossing, and which of them joins the marked corners; the erasure of a trivial loop;
the two relations in the A1-web space, its universal property and two linear forms which show that
it is not zero. With a single marked point there is no web, and the space is zero. The last section
is about a surface without marked points, where webs are link diagrams: there the A1-web space has a
basis of reduced webs, and it maps onto the skein module of link diagrams of
`Canon.Skein.DiagramSkein`. On the half-plane without the points `(2, 0)` and `(2, 3)` the circles
about the two punctures are exchanged by a reflection of the surface and by no isotopy, and their
classes in the A1-web space are different.
-/

namespace Skein.A1WebSpaceSanity

open scoped Manifold ContDiff Topology

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-! ### Webs -/

/-- The empty set, with nothing marked, is an A1-web when no point is marked. -/
theorem isWeb_empty : A1WebSpace.IsWeb (∅ : Set F) (∅ : Set F) A1WebSpace.noMark :=
  A1WebSpace.isWeb_empty

/-- A web ends at every marked point, so the empty set is not an A1-web when a point is marked. -/
theorem eq_empty_of_isWeb_empty (h : A1WebSpace.IsWeb B (∅ : Set F) A1WebSpace.noMark) : B = ∅ :=
  Set.eq_empty_of_forall_notMem fun p hp => Set.notMem_empty p ((h.2.2.2 p).2 hp).mem

/-- A round circle in the half-plane is an A1-web when no point is marked: it has no end. -/
theorem isWeb_circle (a : ℝ) :
    A1WebSpace.IsWeb (∅ : Set (EuclideanHalfSpace 2)) (Circle.circle a) A1WebSpace.noMark :=
  ⟨Circle.isCompact_circle a, fun _ hp => Or.inl (Circle.isArcAt_circle hp), fun _ _ => rfl,
    fun p => ⟨fun hp => absurd (Circle.isArcAt_circle hp.mem) (not_isArcAt_of_isEndAt hp),
      fun hp => absurd hp (Set.notMem_empty p)⟩⟩

/-- The outer vertices of a web are the marked points, all of them.  The parabola arc
`x₀ = 1 - (x₁ - c)²` of the half-plane, which ends at the boundary points `(0, c + 1)` and
`(0, c - 1)`, is an A1-web exactly when these two points are marked and no other point is. -/
theorem isWeb_arc_iff (B : Set (EuclideanHalfSpace 2)) (c : ℝ) :
    A1WebSpace.IsWeb B (Parabolas.arc c) A1WebSpace.noMark ↔
      B = {Parabolas.pt 0 (c + 1) le_rfl, Parabolas.pt 0 (c + -1) le_rfl} := by
  constructor
  · intro h
    ext p
    exact (h.2.2.2 p).symm.trans Parabolas.isEndAt_arc_iff
  · rintro rfl
    exact ⟨Parabolas.isCompact_arc c, fun _ hp => (Parabolas.isArcAt_or_isEndAt_arc hp).imp_right
      Or.inr, fun _ _ => rfl, fun _ => Parabolas.isEndAt_arc_iff⟩

/-- Without marked points the parabola arc is not an A1-web. -/
theorem not_isWeb_arc (c : ℝ) :
    ¬ A1WebSpace.IsWeb (∅ : Set (EuclideanHalfSpace 2)) (Parabolas.arc c) A1WebSpace.noMark :=
  fun h => (Set.insert_nonempty _ _).ne_empty ((isWeb_arc_iff ∅ c).1 h).symm

/-- The two parabola arcs that cross once end exactly at the four points `(0, 1)`, `(0, -1)`,
`(0, 2)` and `(0, 0)` of the boundary of the half-plane. -/
theorem isEndAt_twoArcs_iff {p : EuclideanHalfSpace 2} :
    IsEndAt (Parabolas.arc 0 ∪ Parabolas.arc 1) p ↔
      p = Parabolas.pt 0 1 le_rfl ∨ p = Parabolas.pt 0 (-1) le_rfl ∨
        p = Parabolas.pt 0 2 le_rfl ∨ p = Parabolas.pt 0 0 le_rfl := by
  have e1 : Parabolas.pt 0 ((0 : ℝ) + 1) le_rfl = Parabolas.pt 0 1 le_rfl := by
    congr 1; norm_num
  have e2 : Parabolas.pt 0 ((0 : ℝ) + -1) le_rfl = Parabolas.pt 0 (-1) le_rfl := by
    congr 1; norm_num
  have e3 : Parabolas.pt 0 ((1 : ℝ) + 1) le_rfl = Parabolas.pt 0 2 le_rfl := by
    congr 1; norm_num
  have e4 : Parabolas.pt 0 ((1 : ℝ) + -1) le_rfl = Parabolas.pt 0 0 le_rfl := by
    congr 1; norm_num
  have key : ∀ (c σ : ℝ), σ ^ 2 = 1 → Parabolas.pt 0 (c + σ) le_rfl ∈
      Parabolas.arc 0 ∪ Parabolas.arc 1 →
      IsEndAt (Parabolas.arc 0 ∪ Parabolas.arc 1) (Parabolas.pt 0 (c + σ) le_rfl) := by
    intro c σ hσ hmem
    have hb : (𝓡∂ 2).IsBoundaryPoint (Parabolas.pt 0 (c + σ) le_rfl) :=
      (isBoundaryPoint_halfSpace_iff _).2 rfl
    have hne : Parabolas.pt 0 (c + σ) le_rfl ≠ Parabolas.c₀ := fun h => by
      have h0 := congrArg (fun q : EuclideanHalfSpace 2 => q.1 0) h
      simp only [Parabolas.pt, Parabolas.c₀, Matrix.cons_val_zero] at h0
      norm_num at h0
    rcases Parabolas.isArcAt_or_isEndAt_of_ne_c₀ hmem hne with h | h
    · exact absurd hb
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (isInteriorPoint_of_isArcAt h))
    · exact h
  constructor
  · intro h
    have h0 : p.1 0 = 0 := (isBoundaryPoint_halfSpace_iff p).1 (isBoundaryPoint_of_isEndAt h)
    rcases h.mem with hm | hm
    · rcases Parabolas.eq_pt_of_mem_arc hm h0 with rfl | rfl
      · exact Or.inl e1
      · exact Or.inr (Or.inl e2)
    · rcases Parabolas.eq_pt_of_mem_arc hm h0 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl e3))
      · exact Or.inr (Or.inr (Or.inr e4))
  · rintro (rfl | rfl | rfl | rfl)
    · rw [← e1]
      exact key 0 1 (by norm_num) (Or.inl (Parabolas.isEndAt_arc 0 1 (by norm_num)).mem)
    · rw [← e2]
      exact key 0 (-1) (by norm_num) (Or.inl (Parabolas.isEndAt_arc 0 (-1) (by norm_num)).mem)
    · rw [← e3]
      exact key 1 1 (by norm_num) (Or.inr (Parabolas.isEndAt_arc 1 1 (by norm_num)).mem)
    · rw [← e4]
      exact key 1 (-1) (by norm_num) (Or.inr (Parabolas.isEndAt_arc 1 (-1) (by norm_num)).mem)

/-- The two parabola arcs that cross once, with the corners marked as in the two-arc link
diagram, form an A1-web exactly when the marked points are the four points at which they end. -/
theorem isWeb_twoArcs_iff (B : Set (EuclideanHalfSpace 2)) :
    A1WebSpace.IsWeb B Parabolas.twoArcs.carrier Parabolas.twoArcs.mark ↔
      B = {Parabolas.pt 0 1 le_rfl, Parabolas.pt 0 (-1) le_rfl, Parabolas.pt 0 2 le_rfl,
        Parabolas.pt 0 0 le_rfl} := by
  constructor
  · intro h
    ext p
    exact (h.2.2.2 p).symm.trans isEndAt_twoArcs_iff
  · rintro rfl
    exact Parabolas.twoArcs.isWeb fun _ => isEndAt_twoArcs_iff

/-- A crossing must record its over strand: the two parabola arcs that cross once, with nothing
marked at their crossing, are not an A1-web. -/
theorem not_isWeb_twoArcs_noMark (B : Set (EuclideanHalfSpace 2)) :
    ¬ A1WebSpace.IsWeb B (Parabolas.arc 0 ∪ Parabolas.arc 1) A1WebSpace.noMark := by
  intro h
  have hc := Parabolas.isCrossingAt_c₀
  rcases h.2.1 Parabolas.c₀ (Or.inl Parabolas.c₀_mem_arc_zero) with h1 | h1 | h1
  · exact not_isCrossingAt_of_isArcAt h1 _ hc
  · exact h1.ne_false rfl
  · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isInteriorPoint_of_isCrossingAt hc) (isBoundaryPoint_of_isEndAt h1)

/-- A web in `(F, B)` meets the boundary of the surface at points of `B` only. -/
theorem mem_of_isBoundaryPoint {K : Set F} {m : (p : F) → Filter.Germ (𝓝 p) Prop}
    (h : A1WebSpace.IsWeb B K m) {p : F} (hp : p ∈ K) (hb : (𝓡∂ 2).IsBoundaryPoint p) : p ∈ B :=
  (A1WebSpace.Web.mk K m h).mem_of_isBoundaryPoint hp hb

/-- The source takes a set `B` of points on the boundary of the surface.  For a set with other
points there is no web. -/
theorem subset_boundary_of_isWeb {K : Set F} {m : (p : F) → Filter.Germ (𝓝 p) Prop}
    (h : A1WebSpace.IsWeb B K m) : B ⊆ (𝓡∂ 2).boundary F :=
  h.subset_boundary

/-- A web has finitely many outer vertices, so there is no web when infinitely many points are
marked. -/
theorem finite_of_isWeb {K : Set F} {m : (p : F) → Filter.Germ (𝓝 p) Prop}
    (h : A1WebSpace.IsWeb B K m) : B.Finite :=
  h.finite

/-- The strands of a web join its outer vertices in pairs, so the number of marked points of a
surface with a web is even. -/
theorem even_ncard_of_isWeb [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {K : Set F}
    {m : (p : F) → Filter.Germ (𝓝 p) Prop} (h : A1WebSpace.IsWeb B K m) : Even B.ncard := by
  have hB : {p | IsEndAt K p} = B := Set.ext h.2.2.2
  exact hB ▸ (ComplementaryLemmas.WebEnds.even_ncard_isEndAt h.1 fun p hp =>
    (h.2.1 p hp).imp_right (Or.imp_left fun h => ⟨_, h⟩)).2

/-- The webs in `(F, ∅)` are the link diagrams on the surface `F` without marked points: the
same images with the same marked corners. -/
theorem isWeb_empty_iff [IsManifold (𝓡∂ 2) ∞ F] {K : Set F}
    {m : (p : F) → Filter.Germ (𝓝 p) Prop} :
    A1WebSpace.IsWeb (∅ : Set F) K m ↔
      ∃ D : SurfaceDiagram (∅ : Set F), D.carrier = K ∧ D.mark = m := by
  constructor
  · exact fun h => ⟨(A1WebSpace.Web.mk K m h).toClosedDiagram, rfl, rfl⟩
  · rintro ⟨D, rfl, rfl⟩
    exact D.isWeb_empty

/-! ### Isotopy -/

/-- Every web is isotopic to itself, by the isotopy that does not move. -/
theorem isotopic_refl (W : A1WebSpace.Web B) : W.Isotopic W :=
  A1WebSpace.Web.Isotopic.refl W

/-- The isotopies fix the marked points: of two isotopic webs in `(F, B)`, the second joins two
points of `B` when the first does. -/
theorem mem_connectedComponentIn_of_isotopic {W W' : A1WebSpace.Web B} (h : W.Isotopic W')
    {b b' : F} (hb : b ∈ B) (hb' : b' ∈ B) (hW : b' ∈ connectedComponentIn W.carrier b) :
    b' ∈ connectedComponentIn W'.carrier b :=
  h.mem_connectedComponentIn hb hb' hW

open Published2 ComplementaryLemmas.DiscChords in
/-- In the closed disc with the marked points `1`, `i`, `-1`, `-i` there are two A1-webs made of two
parallel chords: for `σ = 1` the chords join `1` to `i` and `-1` to `-i`, for `σ = -1` they join `1`
to `-i` and `-1` to `i`. -/
theorem isWeb_chords {σ : ℝ} (hσ : σ ^ 2 = 1) :
    A1WebSpace.IsWeb MarkedDisc.marked (chords σ) A1WebSpace.noMark :=
  ⟨isCompact_chords σ, fun _ hp => (isArcAt_or_isEndAt hσ hp).imp_right Or.inr, fun _ _ => rfl,
    fun _ => isEndAt_iff hσ⟩

open Published2 ComplementaryLemmas.DiscChords in
/-- The two webs made of two parallel chords of the disc are not isotopic, although turning the disc
by a right angle carries one onto the other: the turn moves the marked points. -/
theorem not_isotopic_chords
    (h : A1WebSpace.IsWeb MarkedDisc.marked (chords 1) A1WebSpace.noMark)
    (h' : A1WebSpace.IsWeb MarkedDisc.marked (chords (-1)) A1WebSpace.noMark) :
    ¬ (A1WebSpace.Web.mk _ _ h).Isotopic (A1WebSpace.Web.mk _ _ h') := by
  rintro ⟨Φ, h1, -, hB, him, -⟩
  exact image_ne_of_fixed (timeDiffeo Φ h1 1).toHomeomorph
    (fun x hx => congrArg Prod.snd (hB 1 x hx)) him

/-- An isotopy starts at the identity, so it moves every point along a path: every point of a
web is joined in the surface to a point of each web isotopic to it.  A diffeomorphism that
exchanges two components of a surface carries a web in one of them to a web that is not isotopic
to it. -/
theorem joined_of_isotopic {W W' : A1WebSpace.Web B} (h : W.Isotopic W') {p : F}
    (hp : p ∈ W.carrier) : ∃ q ∈ W'.carrier, _root_.Joined p q := by
  obtain ⟨Φ, -, h0, -, himg, -⟩ := h
  refine ⟨(Φ (1, p)).2, himg ▸ Set.mem_image_of_mem _ hp,
    ⟨⟨⟨fun t => (Φ ((t : ℝ), p)).2, ?_⟩, ?_, ?_⟩⟩⟩
  · exact continuous_snd.comp (Φ.continuous.comp (by fun_prop))
  · simp [h0]
  · simp

open SurfaceDiagram.TwoPunctures in
/-- The circles of radius `1` about the two punctures of the twice-punctured half-plane, the
half-plane without the points `(2, 0)` and `(2, 3)`, are A1-webs without marked points. -/
theorem isWeb_cores :
    A1WebSpace.IsWeb (∅ : Set surface) (Subtype.val ⁻¹' Circle.circle 0)
        A1WebSpace.noMark ∧
      A1WebSpace.IsWeb (∅ : Set surface) (Subtype.val ⁻¹' Circle.circle 3)
        A1WebSpace.noMark :=
  ⟨A1WebSpace.isWeb_preimage_circle circle_zero_subset_surface,
    A1WebSpace.isWeb_preimage_circle circle_three_subset_surface⟩

open SurfaceDiagram.TwoPunctures in
/-- An isotopy starts at the identity, and a diffeomorphism of the surface is not enough.  The
reflection `(x, y) ↦ (x, 3 - y)` is a diffeomorphism of the twice-punctured half-plane, without
marked points, that carries the circle about the first puncture onto the circle about the
second.  The two webs are not isotopic: the first circle goes once round the first puncture,
and the second does not. -/
theorem not_isotopic_cores
    (h : A1WebSpace.IsWeb (∅ : Set surface) (Subtype.val ⁻¹' Circle.circle 0)
      A1WebSpace.noMark)
    (h' : A1WebSpace.IsWeb (∅ : Set surface) (Subtype.val ⁻¹' Circle.circle 3)
      A1WebSpace.noMark) :
    (∃ φ : surface ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ surface,
        φ '' (A1WebSpace.Web.mk _ _ h).carrier = (A1WebSpace.Web.mk _ _ h').carrier) ∧
      ¬ (A1WebSpace.Web.mk _ _ h).Isotopic (A1WebSpace.Web.mk _ _ h') :=
  ⟨⟨reflectDiffeomorph, image_reflectDiffeomorph_core⟩,
    A1WebSpace.not_isotopic_cores h h'⟩

/-- Isotopy of webs in `(F, B)` is an equivalence relation: the inverse of an isotopy that fixes
`B` and the composite of two such isotopies are isotopies that fix `B`, and they carry the marked
corners along. -/
theorem isotopic_equivalence : Equivalence (A1WebSpace.Web.Isotopic (B := B)) :=
  A1WebSpace.Web.isotopic_equivalence

/-- Two webs have the same isotopy class, the same generator of the A1-web space, exactly when
they are isotopic. -/
theorem webClass_eq_iff {W W' : A1WebSpace.Web B} :
    (Quot.mk A1WebSpace.Web.Isotopic W : A1WebSpace.WebClass B) =
      Quot.mk A1WebSpace.Web.Isotopic W' ↔ W.Isotopic W' :=
  A1WebSpace.Web.quot_mk_eq_iff

/-! ### The two smoothings of a crossing -/

/-- A web without crossings has no smoothing: the parabola arc is not the first web of a crossing
triple. -/
theorem not_isCrossingTriple_arc (B : Set (EuclideanHalfSpace 2)) (c : ℝ)
    (h : A1WebSpace.IsWeb B (Parabolas.arc c) A1WebSpace.noMark) (WA WB : A1WebSpace.Web B) :
    ¬ (A1WebSpace.Web.mk _ _ h).IsCrossingTriple WA WB := by
  rintro ⟨p, e, -, hp, hp0, -, -, hm, -⟩
  exact germ_mul_pos_ne_false hp hp0 hm.symm

/-- The two smoothings of a web leave its ends where they are: every point of a smoothing on the
boundary of the surface is a point of the web. -/
theorem mem_of_isCrossingTriple {W WA WB : A1WebSpace.Web B} (h : W.IsCrossingTriple WA WB)
    {p : F} (hb : (𝓡∂ 2).IsBoundaryPoint p) :
    (p ∈ WA.carrier → p ∈ W.carrier) ∧ (p ∈ WB.carrier → p ∈ W.carrier) :=
  h.mem_of_isBoundaryPoint hb

/-- The crossing relation on the two parabola arcs that cross once, where `B` is the set of their
four ends.  The web has a crossing triple, and in the A1-web space
its class is `A` times the class of the first smoothing plus `A⁻¹` times the class of the second
smoothing.  The first smoothing does not enter the region on the same side of both parabolas,
which is the marked pair of corners of the crossing, and the second smoothing passes through
it: the smoothing with the coefficient `A` joins the two marked corners. -/
theorem exists_isCrossingTriple_twoArcs (R : Type*) [Ring R] (A : Rˣ)
    (B : Set (EuclideanHalfSpace 2))
    (h : A1WebSpace.IsWeb B Parabolas.twoArcs.carrier Parabolas.twoArcs.mark) :
    ∃ WA WB : A1WebSpace.Web B, (A1WebSpace.Web.mk _ _ h).IsCrossingTriple WA WB ∧
      Disjoint WA.carrier Parabolas.marked ∧ (WB.carrier ∩ Parabolas.marked).Nonempty ∧
      A1WebSpace.mk R A (A1WebSpace.Web.mk _ _ h) =
        (A : R) • A1WebSpace.mk R A WA + ((A⁻¹ : Rˣ) : R) • A1WebSpace.mk R A WB := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨DA, DB, hT⟩ := exists_isKauffmanTriple Parabolas.twoArcs
    ⟨Parabolas.c₀, Parabolas.c₀_mem_crossings_twoArcs⟩
  have hA : A1WebSpace.IsWeb B DA.carrier DA.mark :=
    DA.isWeb fun _ => (hT.isEndAt_iff _).1.trans (h.2.2.2 _)
  have hB : A1WebSpace.IsWeb B DB.carrier DB.mark :=
    DB.isWeb fun _ => (hT.isEndAt_iff _).2.trans (h.2.2.2 _)
  have hW : (A1WebSpace.Web.mk _ _ h).IsCrossingTriple (A1WebSpace.Web.mk _ _ hA)
      (A1WebSpace.Web.mk _ _ hB) := hT
  exact ⟨_, _, hW, (Parabolas.disjoint_marked_of_isKauffmanTriple hT).1,
    (Parabolas.disjoint_marked_of_isKauffmanTriple hT).2,
    A1WebSpace.mk_eq_of_isCrossingTriple R A hW⟩

/-- In every crossing triple over the two parabola arcs that cross once, whatever the local
coordinates used for the smoothing, the first smoothing does not enter the marked pair of
corners of the crossing and the second smoothing passes through it. -/
theorem disjoint_marked_of_isCrossingTriple_twoArcs (B : Set (EuclideanHalfSpace 2))
    (h : A1WebSpace.IsWeb B Parabolas.twoArcs.carrier Parabolas.twoArcs.mark)
    {WA WB : A1WebSpace.Web B} (hT : (A1WebSpace.Web.mk _ _ h).IsCrossingTriple WA WB) :
    Disjoint WA.carrier Parabolas.marked ∧ (WB.carrier ∩ Parabolas.marked).Nonempty := by
  have hA : ∀ p ∈ WA.carrier, (𝓡∂ 2).IsBoundaryPoint p → p ∉ Parabolas.B₀ ∧
      ∃ b ∈ Parabolas.B₀,
        b ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) p :=
    fun p hp hb => Parabolas.twoArcs.end_mem p ((hT.mem_of_isBoundaryPoint hb).1 hp) hb
  have hB : ∀ p ∈ WB.carrier, (𝓡∂ 2).IsBoundaryPoint p → p ∉ Parabolas.B₀ ∧
      ∃ b ∈ Parabolas.B₀,
        b ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) p :=
    fun p hp hb => Parabolas.twoArcs.end_mem p ((hT.mem_of_isBoundaryPoint hb).2 hp) hb
  have hK : Parabolas.twoArcs.IsKauffmanTriple (WA.toDiagram Parabolas.B₀ hA)
      (WB.toDiagram Parabolas.B₀ hB) := hT
  exact Parabolas.disjoint_marked_of_isKauffmanTriple hK

/-- Switching the crossing exchanges the two smoothings.  The two parabola arcs that cross once
carry a second marking, different from the first, with which they are again a web, and a first
smoothing of either web is a second smoothing of the other: the marked corners of a crossing
decide which smoothing has the coefficient `A`. -/
theorem exists_switch_twoArcs (B : Set (EuclideanHalfSpace 2))
    (h : A1WebSpace.IsWeb B Parabolas.twoArcs.carrier Parabolas.twoArcs.mark) :
    ∃ (m : (p : EuclideanHalfSpace 2) → Filter.Germ (𝓝 p) Prop)
      (h' : A1WebSpace.IsWeb B Parabolas.twoArcs.carrier m) (WA WB : A1WebSpace.Web B),
      m ≠ Parabolas.twoArcs.mark ∧ (A1WebSpace.Web.mk _ _ h).IsCrossingTriple WA WB ∧
        (A1WebSpace.Web.mk _ _ h').IsCrossingTriple WB WA := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨DA, DB, hT⟩ := exists_isKauffmanTriple Parabolas.twoArcs
    ⟨Parabolas.c₀, Parabolas.c₀_mem_crossings_twoArcs⟩
  obtain ⟨D', hc, hne, -, hT'⟩ := hT.exists_switch
  have hA : A1WebSpace.IsWeb B DA.carrier DA.mark :=
    DA.isWeb fun _ => (hT.isEndAt_iff _).1.trans (h.2.2.2 _)
  have hB : A1WebSpace.IsWeb B DB.carrier DB.mark :=
    DB.isWeb fun _ => (hT.isEndAt_iff _).2.trans (h.2.2.2 _)
  have h' : A1WebSpace.IsWeb B Parabolas.twoArcs.carrier D'.mark :=
    hc ▸ D'.isWeb fun p => hc ▸ h.2.2.2 p
  refine ⟨D'.mark, h', A1WebSpace.Web.mk _ _ hA, A1WebSpace.Web.mk _ _ hB, fun hm => ?_, hT, ?_⟩
  · exact hne (SurfaceDiagram.ext' hc hm)
  · obtain ⟨p, e, he, hp, hp0, hball, hW, hm, hWA, hWB, hAo, hBo, hrest⟩ := hT'
    rw [hc] at hW hAo hBo
    exact ⟨p, e, he, hp, hp0, hball, hW, hm, hWA, hWB, hAo, hBo, hrest⟩

/-! ### Erasing a trivial loop -/

/-- A round circle of the half-plane bounds a disc: erasing it from the web that consists of it
leaves the empty web. -/
theorem isLoopErasure_circle (a : ℝ) :
    (A1WebSpace.Web.mk _ _ (isWeb_circle a)).IsLoopErasure (A1WebSpace.Web.mk _ _ isWeb_empty) :=
  ⟨Circle.circle a, Circle.boundsDisk_circle a, subset_rfl, (Set.sdiff_self).symm, rfl⟩

/-- Two disjoint round circles of the half-plane form a web, and erasing the first of them
leaves the second. -/
theorem isLoopErasure_twoCircles :
    (A1WebSpace.Web.mk _ _ (Circle.twoCircles ∅).isWeb_empty).IsLoopErasure
      (A1WebSpace.Web.mk _ _ (isWeb_circle 3)) := by
  refine ⟨Circle.circle 0, Circle.boundsDisk_circle 0, Set.subset_union_left, ?_, rfl⟩
  show Circle.circle 3 = (Circle.circle 0 ∪ Circle.circle 3) \ Circle.circle 0
  rw [Set.union_sdiff_left, Circle.disjoint_circle_zero_three.symm.sdiff_eq_left]

/-- An arc is not a trivial loop: nothing can be erased from the parabola arc. -/
theorem not_isLoopErasure_arc (B : Set (EuclideanHalfSpace 2)) (c : ℝ)
    (h : A1WebSpace.IsWeb B (Parabolas.arc c) A1WebSpace.noMark) (W' : A1WebSpace.Web B) :
    ¬ (A1WebSpace.Web.mk _ _ h).IsLoopErasure W' := by
  rintro ⟨C, hC, hCK, -, -⟩
  exact Parabolas.not_isContractibleCurve_of_subset_arc hCK hC.isContractibleCurve

/-- The loop that is erased meets no other part of the web.  On a Hausdorff surface the web
`W'` is the web `W` with a trivial loop erased exactly when a connected component of `W` bounds
a disc, passes through no crossing of `W`, and `W'` consists of the other components of `W` with
the same marked corners. -/
theorem isLoopErasure_iff [T2Space F] {W W' : A1WebSpace.Web B} :
    W.IsLoopErasure W' ↔ ∃ p ∈ W.carrier,
      Surface.BoundsDisk (connectedComponentIn W.carrier p) ∧
      Disjoint (connectedComponentIn W.carrier p) {q | IsCrossingAt W.carrier q (W.mark q)} ∧
      W'.carrier = W.carrier \ connectedComponentIn W.carrier p ∧ W'.mark = W.mark :=
  A1WebSpace.Web.isLoopErasure_iff

/-! ### The A1-web space -/

section Space

variable [IsManifold (𝓡∂ 2) ∞ F] (R : Type*) [Ring R] (A : Rˣ)

/-- Isotopic webs have the same class in the A1-web space. -/
theorem mk_eq_of_isotopic {W W' : A1WebSpace.Web B} (h : W.Isotopic W') :
    A1WebSpace.mk R A W = A1WebSpace.mk R A W' :=
  A1WebSpace.mk_eq_of_isotopic R A h

/-- The crossing relation: the class of a web is `A` times the class of its first smoothing plus
`A⁻¹` times the class of its second smoothing. -/
theorem mk_eq_of_isCrossingTriple {W WA WB : A1WebSpace.Web B} (h : W.IsCrossingTriple WA WB) :
    A1WebSpace.mk R A W =
      (A : R) • A1WebSpace.mk R A WA + ((A⁻¹ : Rˣ) : R) • A1WebSpace.mk R A WB :=
  A1WebSpace.mk_eq_of_isCrossingTriple R A h

/-- The trivial-loop relation: erasing a trivial loop from a web multiplies its class by
`-(A² + A⁻²)`. -/
theorem mk_eq_of_isLoopErasure {W W' : A1WebSpace.Web B} (h : W.IsLoopErasure W') :
    A1WebSpace.mk R A W =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) • A1WebSpace.mk R A W' :=
  A1WebSpace.mk_eq_of_isLoopErasure R A h

/-- The value of a lone trivial loop: the class of a round circle of the half-plane is
`-(A² + A⁻²)` times the class of the empty web. -/
theorem mk_circle (a : ℝ) :
    A1WebSpace.mk R A (A1WebSpace.Web.mk _ _ (isWeb_circle a)) =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        A1WebSpace.mk R A (A1WebSpace.Web.mk _ _ isWeb_empty) :=
  A1WebSpace.mk_eq_of_isLoopErasure R A (isLoopErasure_circle a)

/-- Two disjoint trivial loops: the class of two disjoint round circles of the half-plane is
`(A² + A⁻²)²` times the class of the empty web. -/
theorem mk_twoCircles :
    A1WebSpace.mk R A (A1WebSpace.Web.mk _ _ (Circle.twoCircles ∅).isWeb_empty) =
      (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
          A1WebSpace.mk R A (A1WebSpace.Web.mk _ _ isWeb_empty) := by
  rw [A1WebSpace.mk_eq_of_isLoopErasure R A isLoopErasure_twoCircles, mk_circle R A 3,
    smul_smul, neg_mul_neg]

/-- The classes of the webs span the A1-web space. -/
theorem span_range_mk : Submodule.span R (Set.range (A1WebSpace.mk R A (B := B))) = ⊤ :=
  A1WebSpace.span_range_mk R A

/-- The universal property of the A1-web space: a function on the webs with values in an
`R`-module which takes the same value on isotopic webs and satisfies the crossing relation and
the trivial-loop relation extends to a linear map on the A1-web space. -/
theorem exists_linearMap {M : Type*} [AddCommGroup M] [Module R M] (g : A1WebSpace.Web B → M)
    (hiso : ∀ W W' : A1WebSpace.Web B, W.Isotopic W' → g W = g W')
    (hcross : ∀ W WA WB : A1WebSpace.Web B, W.IsCrossingTriple WA WB →
      g W = (A : R) • g WA + ((A⁻¹ : Rˣ) : R) • g WB)
    (hloop : ∀ W W' : A1WebSpace.Web B, W.IsLoopErasure W' →
      g W = (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) • g W') :
    ∃ φ : A1WebSpace R A B →ₗ[R] M, ∀ W, φ (A1WebSpace.mk R A W) = g W :=
  A1WebSpace.exists_linearMap R A g hiso hcross hloop

/-- For a unit with `A + A⁻¹ = 1`, for which `-(A² + A⁻²) = 1`, both relations preserve the
number of webs counted with their coefficients: the A1-web space has a linear form that takes
the value `1` on the class of every web. -/
theorem exists_linearMap_apply_mk_eq_one (B : Set F) (h : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ φ : A1WebSpace R A B →ₗ[R] R, ∀ W : A1WebSpace.Web B, φ (A1WebSpace.mk R A W) = 1 :=
  A1WebSpace.exists_linearMap_one R A h

/-- Over a non-zero ring, for a unit with `A + A⁻¹ = 1`, the class of no web is zero. -/
theorem mk_ne_zero_of_add_inv_eq_one [Nontrivial R] (h : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (W : A1WebSpace.Web B) : A1WebSpace.mk R A W ≠ 0 := by
  obtain ⟨φ, hφ⟩ := A1WebSpace.exists_linearMap_one R A (B := B) h
  intro h0
  have h1 := hφ W
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- With a single marked point there is no web, and the A1-web space is zero. -/
theorem subsingleton_singleton [T2Space F] (b : F) : Subsingleton (A1WebSpace R A {b}) := by
  have : IsEmpty (A1WebSpace.Web {b}) := ⟨fun W => by
    have := even_ncard_of_isWeb W.2
    rw [Set.ncard_singleton] at this
    exact absurd this (by decide)⟩
  have : IsEmpty (A1WebSpace.WebClass {b}) := ⟨fun W => W.exists_rep.elim fun W _ => isEmptyElim W⟩
  exact inferInstanceAs (Subsingleton (_ ⧸ Submodule.span R (A1WebSpace.relators R A {b})))

/-- Over a non-zero ring, for a unit with `A² + A⁻² = 0`, the class of the empty web in `(F, ∅)` is
not zero, while the class of a web with a trivial loop is zero: the relations hold between the
webs and their smoothings only, and not between arbitrary webs. -/
theorem mk_ne_zero_of_carrier_eq_empty [Nontrivial R]
    (h : (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) = 0)
    (W : A1WebSpace.Web (∅ : Set F)) (hW : W.carrier = ∅) : A1WebSpace.mk R A W ≠ 0 := by
  obtain ⟨φ, hφ⟩ := A1WebSpace.exists_linearMap_ite (F := F) R A h
  intro h0
  have h1 := hφ W
  rw [h0, map_zero, if_pos hW] at h1
  exact zero_ne_one h1

end Space

/-! ### Surfaces without marked points -/

section Closed

/-- Without marked points nothing is fixed: sliding the half-plane along its boundary carries a
round circle onto any other round circle of the same radius, and the two are isotopic webs. -/
theorem isotopic_circle (a a' : ℝ) :
    (A1WebSpace.Web.mk _ _ (isWeb_circle a)).Isotopic (A1WebSpace.Web.mk _ _ (isWeb_circle a')) :=
  Circle.isotopic_circleDiagram a a'

/-- The empty web is reduced. -/
theorem isReduced_empty : (A1WebSpace.Web.mk _ _ (isWeb_empty (F := F))).IsReduced :=
  ⟨fun _ h => Set.notMem_empty _ h.mem, fun _ hp => absurd hp (Set.notMem_empty _)⟩

/-- A round circle of the half-plane, a trivial loop, is not reduced. -/
theorem not_isReduced_circle (a : ℝ) :
    ¬ (A1WebSpace.Web.mk _ _ (isWeb_circle a)).IsReduced := fun h =>
  h.2 _ (Circle.loop_one_mem_circle a) (by
    show Surface.BoundsDisk (connectedComponentIn (Circle.circle a) _)
    rw [Circle.connectedComponentIn_circle (Circle.loop_one_mem_circle a)]
    exact Circle.boundsDisk_circle a)

/-- The circle about the puncture of the punctured half-plane is a reduced web: it is an
essential loop, which bounds no disc. -/
theorem isReduced_core :
    (A1WebSpace.Web.mk _ _ PuncturedPlane.core.isWeb_empty).IsReduced :=
  A1WebSpace.Web.isReduced_iff.2
    ⟨PuncturedPlane.crossings_core, fun p hp hC =>
      PuncturedPlane.isMulticurve_core.2 p hp hC.isContractibleCurve⟩

/-- An essential loop is not a trivial loop: the circle about the puncture of the punctured
half-plane cannot be erased. -/
theorem not_isLoopErasure_core
    (h : A1WebSpace.IsWeb (∅ : Set PuncturedPlane.surface) PuncturedPlane.core.carrier
      PuncturedPlane.core.mark) (W' : A1WebSpace.Web (∅ : Set PuncturedPlane.surface)) :
    ¬ (A1WebSpace.Web.mk _ _ h).IsLoopErasure W' := by
  intro hl
  obtain ⟨p, hp, hC, -⟩ := A1WebSpace.Web.isLoopErasure_iff.1 hl
  exact isReduced_core.2 p hp hC

/-- Webs in `(F, ∅)` are isotopic exactly when their link diagrams are isotopic. -/
theorem isotopic_iff_toClosedDiagram [IsManifold (𝓡∂ 2) ∞ F]
    {W W' : A1WebSpace.Web (∅ : Set F)} :
    W.Isotopic W' ↔ W.toClosedDiagram.IsotopicB W'.toClosedDiagram :=
  A1WebSpace.Web.isotopic_iff

/-- Webs in `(F, ∅)` form a crossing triple exactly when their link diagrams form a Kauffman
triple: a diagram and its two smoothings at a crossing. -/
theorem isCrossingTriple_iff_toClosedDiagram [IsManifold (𝓡∂ 2) ∞ F]
    {W WA WB : A1WebSpace.Web (∅ : Set F)} :
    W.IsCrossingTriple WA WB ↔
      W.toClosedDiagram.IsKauffmanTriple WA.toClosedDiagram WB.toClosedDiagram :=
  A1WebSpace.Web.isCrossingTriple_iff

/-- For webs in `(F, ∅)` on a Hausdorff surface, erasing a trivial loop is removing from the
link diagram a component without crossings that bounds a disc. -/
theorem isLoopErasure_iff_toClosedDiagram [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
    {W W' : A1WebSpace.Web (∅ : Set F)} :
    W.IsLoopErasure W' ↔
      IsLoopRemovalOf Surface.BoundsDisk W.toClosedDiagram W'.toClosedDiagram :=
  A1WebSpace.Web.isLoopErasure_iff_toClosedDiagram

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (R : Type*) [CommRing R] (A : Rˣ)

/-- On a Hausdorff surface `F` the A1-web space of `(F, ∅)` is the module of the link diagrams
of `F`: the free module on their isotopy classes divided by the Kauffman relation and by the
removal, with the factor `-(A² + A⁻²)`, of the components without crossings that bound a disc.
The isomorphism sends the class of a web to the class of its diagram. -/
theorem exists_linearEquiv_loopSkein :
    ∃ φ : A1WebSpace R A (∅ : Set F) ≃ₗ[R] LoopSkein Surface.BoundsDisk R A (∅ : Set F),
      ∀ W, φ (A1WebSpace.mk R A W) = LoopSkein.mk Surface.BoundsDisk R A W.toClosedDiagram :=
  A1WebSpace.exists_linearEquiv_loopSkein R A

/-- On a Hausdorff surface `F` the A1-web space of `(F, ∅)` is a free module: the isotopy
classes of the reduced webs, those without crossings and without trivial loops, index a basis,
and the basis vector of a class is the class of any reduced web in it. -/
theorem exists_basis :
    ∃ b : Module.Basis
        (Quot fun W W' : {W : A1WebSpace.Web (∅ : Set F) // W.IsReduced} => W.1.Isotopic W'.1) R
        (A1WebSpace R A (∅ : Set F)),
      ∀ (W : A1WebSpace.Web (∅ : Set F)) (hW : W.IsReduced),
        b (Quot.mk _ ⟨W, hW⟩) = A1WebSpace.mk R A W :=
  A1WebSpace.exists_basis R A

/-- Over a non-zero commutative ring the class of a reduced web in `(F, ∅)` is not zero,
whatever the unit `A`. -/
theorem mk_ne_zero_of_isReduced [Nontrivial R] {W : A1WebSpace.Web (∅ : Set F)}
    (hW : W.IsReduced) : A1WebSpace.mk R A W ≠ 0 := by
  obtain ⟨b, hb⟩ := A1WebSpace.exists_basis (F := F) R A
  rw [← hb W hW]
  exact b.ne_zero _

/-- Over a non-zero commutative ring two reduced webs in `(F, ∅)` with the same class in the
A1-web space are isotopic. -/
theorem isotopic_of_mk_eq [Nontrivial R] {W W' : A1WebSpace.Web (∅ : Set F)}
    (hW : W.IsReduced) (hW' : W'.IsReduced)
    (h : A1WebSpace.mk R A W = A1WebSpace.mk R A W') : W.Isotopic W' := by
  obtain ⟨b, hb⟩ := A1WebSpace.exists_basis (F := F) R A
  have h1 : b (Quot.mk _ ⟨W, hW⟩) = b (Quot.mk _ ⟨W', hW'⟩) := by rw [hb W hW, hb W' hW', h]
  have heq : Equivalence fun V V' : {W : A1WebSpace.Web (∅ : Set F) // W.IsReduced} =>
      V.1.Isotopic V'.1 :=
    (isotopic_equivalence (F := F)).comap
      fun V : {W : A1WebSpace.Web (∅ : Set F) // W.IsReduced} => V.1
  exact heq.eqvGen_iff.1 (Quot.eq.1 (b.injective h1))

open SurfaceDiagram.TwoPunctures in
/-- The generators of the A1-web space are the webs up to isotopy, and not up to the
diffeomorphisms of the surface.  The circles about the two punctures of the twice-punctured
half-plane, which a reflection of the surface exchanges, have different classes in the A1-web
space, over any non-zero commutative ring and for any unit `A`. -/
theorem mk_core_zero_ne_mk_core_three [Nontrivial R]
    (h : A1WebSpace.IsWeb (∅ : Set surface) (Subtype.val ⁻¹' Circle.circle 0)
      A1WebSpace.noMark)
    (h' : A1WebSpace.IsWeb (∅ : Set surface) (Subtype.val ⁻¹' Circle.circle 3)
      A1WebSpace.noMark) :
    A1WebSpace.mk R A (A1WebSpace.Web.mk _ _ h) ≠ A1WebSpace.mk R A (A1WebSpace.Web.mk _ _ h') :=
  fun heq => A1WebSpace.not_isotopic_cores h h' (isotopic_of_mk_eq R A
    (A1WebSpace.isReduced_preimage_circle circle_zero_subset_surface
      apply_one_ne_zero)
    (A1WebSpace.isReduced_preimage_circle circle_three_subset_surface
      apply_one_ne_three) heq)

/-- The class of the essential loop about the puncture of the punctured half-plane is not a
multiple of the class of the empty web, over any non-zero commutative ring and for any unit
`A`: only the loops that bound a disc are worth `-(A² + A⁻²)`. -/
theorem mk_core_ne_smul_mk [Nontrivial R] (r : R) :
    A1WebSpace.mk R A (A1WebSpace.Web.mk _ _ PuncturedPlane.core.isWeb_empty) ≠
      r • A1WebSpace.mk R A (A1WebSpace.Web.mk _ _ isWeb_empty) := by
  obtain ⟨b, hb⟩ := A1WebSpace.exists_basis (F := PuncturedPlane.surface) R A
  intro h
  rw [← hb _ isReduced_core, ← hb _ isReduced_empty] at h
  have hne : (Quot.mk _ ⟨_, isReduced_core⟩ : Quot fun W W' :
      {W : A1WebSpace.Web (∅ : Set PuncturedPlane.surface) // W.IsReduced} =>
        W.1.Isotopic W'.1) ≠ Quot.mk _ ⟨_, isReduced_empty⟩ := by
    intro hq
    have heq : Equivalence fun V V' :
        {W : A1WebSpace.Web (∅ : Set PuncturedPlane.surface) // W.IsReduced} =>
          V.1.Isotopic V'.1 :=
      (isotopic_equivalence (F := PuncturedPlane.surface)).comap
        fun V : {W : A1WebSpace.Web (∅ : Set PuncturedPlane.surface) // W.IsReduced} => V.1
    have hiso : PuncturedPlane.core.IsotopicB
        (A1WebSpace.Web.mk _ _ isWeb_empty).toClosedDiagram :=
      heq.eqvGen_iff.1 (Quot.eq.1 hq)
    exact PuncturedPlane.not_isotopic_core_empty _ rfl hiso
  have h2 := congrArg (fun x => b.repr x (Quot.mk _ ⟨_, isReduced_core⟩)) h
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, smul_zero] at h2
  exact one_ne_zero h2

/-- The link with the skein module of link diagrams.  On a Hausdorff surface `F` there is a
linear map from the A1-web space of `(F, ∅)` onto the skein module of link diagrams of `F`
without marked points, `Skein.DiagramSkeinModule`, which sends the class of a web to the class
of the link diagram with the same image and the same marked corners.  The two modules have the
same generators and the same crossing relation; the first erases the loops that bound a disc,
the second the loops that are contractible, and a loop that bounds a disc is contractible. -/
theorem exists_linearMap_diagramSkeinModule :
    ∃ φ : A1WebSpace R A (∅ : Set F) →ₗ[R] DiagramSkeinModule R A (∅ : Set F),
      Function.Surjective φ ∧
        ∀ (W : A1WebSpace.Web (∅ : Set F)) (D : SurfaceDiagram (∅ : Set F)),
          D.carrier = W.carrier → D.mark = W.mark →
            φ (A1WebSpace.mk R A W) = DiagramSkeinModule.mk R A D :=
  A1WebSpace.exists_linearMap_diagramSkeinModule R A

end Closed

end Skein.A1WebSpaceSanity
