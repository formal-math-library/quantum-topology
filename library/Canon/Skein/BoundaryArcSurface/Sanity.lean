/-
Tests for marked surfaces with boundary arcs, their embeddings and the composite of embeddings.
-/
import Canon.Skein.BoundaryArcSurface
import Canon.Skein.BoundaryEdgeSurface
import Canon.Lemmas.Skein.BoundaryArcAnnulus
import Canon.Lemmas.Skein.BoundaryArcComp
import Canon.Skein.BoundaryArcSurface.Witnesses.Disc

/-!
# Tests for marked surfaces with boundary arcs and their embeddings

Most examples are markings of the closed annulus `circle × [0, 1]` with its standard
orientation, for which the boundary circle `circle × {0}` runs by increasing angle.  The point
of this circle at the angle `u` is `Surface.CutExamples.annulusPt u`, and
`Surface.CutExamples.annulusEdgeParam u₀ u₁` is the arc from the angle `u₀` to the angle `u₁`;
the angles are taken in `[0, 6]`, an interval shorter than `2 π`.

* Marked surfaces: the arcs lie in the boundary, are continuous and injective on the open
  interval, two arcs with a common interior point coincide, and the arcs cover a compact part
  of the surface.  On the annulus an arc
  `t ↦ annulusPt (k t)` has `k' > 0` on the unit interval, so that the arcs that run backwards
  and the arcs that stop are refused, and two arcs `annulusEdgeParam` have intervals of angles
  with disjoint interiors.  Conversely every finite family of such intervals gives a marked
  annulus (`annulus`): the punctured monogon and the punctured bigon, an annulus with two arcs
  that share an end point, the unmarked annulus.  In the same way the closed disc gives the
  monogon, the bigon and the triangle (`disc`).  Every marked surface with boundary edges
  (`Skein.BoundaryEdgeSurface`) is a marked surface with boundary arcs.
* Embeddings: an embedding sends every arc onto a closed subarc of its target, with the same
  direction.  For markings of the annulus the identity map sends an arc into another exactly
  when its interval of angles lies in the other one.  The identity map from the punctured bigon
  to the punctured monogon with one long arc carries exactly two embeddings, one for each order
  of the two arcs; in the other direction it carries none.  The collar map `(z, t) ↦ (z, t / 2)`
  of a marked annulus is an embedding that is not surjective and sends boundary points to
  interior points.  The identity map of a marked surface carries exactly one embedding of the
  surface into itself, which for the bigon relates each of the two arcs to itself only; it is
  not an embedding of the annulus with the opposite orientation.
* Composites: the map of a composite is the composite of the maps, and its order is
  lexicographic, as in the composite of two embeddings of marked annuli with three, two and one
  arcs.  The composite is associative, and composing with an embedding whose map is the identity
  does nothing.
-/

namespace Skein.BoundaryArcSurfaceSanity

universe u

open scoped Manifold ContDiff Topology

open Set Manifold MarkedDisc HalfPlaneBoundary BoundaryArcSurface Surface.CutExamples

/-! ### Marked surfaces -/

/-- The boundary arcs of a marked surface lie in the boundary of the surface. -/
theorem mem_boundary (M : BoundaryArcSurface.{u}) {a : unitInterval → M} (ha : a ∈ M.arcs)
    (t : unitInterval) : a t ∈ (𝓡∂ 2).boundary M := by
  obtain ⟨ψ, g, hψ, -, -, h⟩ := (M.isBoundaryArc a ha).1 t
  rw [h.self_of_nhds, hψ.2.2.2]
  simp

/-- The boundary arcs of a marked surface are continuous maps. -/
theorem continuous_of_mem_arcs (M : BoundaryArcSurface.{u}) {a : unitInterval → M}
    (ha : a ∈ M.arcs) : Continuous a := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨ψ, g, hψ, hg, -, h⟩ := (M.isBoundaryArc a ha).1 t
  have hc : Continuous fun s : unitInterval => ψ (bpt (-g s)) :=
    hψ.1.continuous.comp (continuous_bpt.comp
      (hg.continuous.comp continuous_subtype_val).neg)
  exact hc.continuousAt.congr (h.mono fun s hs => hs.symm)

/-- A boundary arc of a marked surface is injective on the open interval. -/
theorem injOn_Ioo (M : BoundaryArcSurface.{u}) {a : unitInterval → M} (ha : a ∈ M.arcs) :
    InjOn a (Ioo 0 1) := fun t ht t' ht' e =>
  congrArg Subtype.val ((M.isBoundaryArc a ha).2.injective (a₁ := ⟨t, ht⟩) (a₂ := ⟨t', ht'⟩) e)

/-- Two boundary arcs of a marked surface that have an interior point in common are the same
arc. -/
theorem eq_of_apply_eq (M : BoundaryArcSurface.{u}) {a b : unitInterval → M} (ha : a ∈ M.arcs)
    (hb : b ∈ M.arcs) {t t' : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1)
    (ht' : t' ∈ Ioo (0 : unitInterval) 1) (e : a t = b t') : a = b := by
  by_contra hne
  exact Set.disjoint_left.1 (M.disjoint a ha b hb hne) ⟨t, ht, rfl⟩ ⟨t', ht', e.symm⟩

/-- The boundary arcs of a marked surface cover a compact part of the surface: there are
finitely many of them, and each is the continuous image of the closed interval. -/
theorem isCompact_iUnion_range_arcs (M : BoundaryArcSurface.{u}) :
    IsCompact (⋃ a ∈ M.arcs, range a) :=
  M.finite_arcs.isCompact_biUnion fun _ ha => isCompact_range (continuous_of_mem_arcs M ha)

/-! ### Markings of the closed annulus -/

/-- The closed annulus with its standard orientation, marked by a finite set `A` of boundary
arcs with disjoint interiors. -/
noncomputable def annulusWith (A : Set (unitInterval → Annulus)) (hf : A.Finite)
    (hb : ∀ a ∈ A, IsBoundaryArc annulusOrientation a)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (a '' Ioo (0 : unitInterval) 1) (b '' Ioo (0 : unitInterval) 1)) :
    BoundaryArcSurface.{0} :=
  ⟨Annulus, annulusOrientation, A, hf, hb, hd⟩

/-- On the closed annulus with its standard orientation, a boundary arc of the form
`t ↦ annulusPt (k t)`, for a differentiable function `k`, runs by increasing angle and never
stops: the derivative of `k` is positive on the unit interval.  Here the marked surface is the
annulus with an arbitrary set `A` of boundary arcs, `annulusWith A`. -/
theorem deriv_pos_of_mem_arcs {A : Set (unitInterval → Annulus)} (hf : A.Finite)
    (hb : ∀ a ∈ A, IsBoundaryArc annulusOrientation a)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (a '' Ioo (0 : unitInterval) 1) (b '' Ioo (0 : unitInterval) 1))
    {k : ℝ → ℝ} (hk : Differentiable ℝ k)
    (h : (fun t : unitInterval => annulusPt (k t)) ∈ (annulusWith A hf hb hd).arcs)
    (t : unitInterval) : 0 < deriv k t := by
  obtain ⟨ψ, g, hψ, hg, hg', he⟩ := (hb _ h).1 t
  obtain ⟨c, hc, e⟩ := exists_deriv_eq_mul_of_eventually_eq_annulusPt hψ
    (hg.differentiable (by simp)).differentiableAt hk.differentiableAt he
  rw [e]
  exact mul_pos hc (hg' t)

/-- On the closed annulus with its standard orientation, an arc `annulusEdgeParam u₀ u₁` of the
boundary circle is a boundary arc only if `u₀ < u₁`: the arcs that run by decreasing angle and
the constant arcs are refused. -/
theorem lt_of_annulusEdgeParam_mem_arcs {A : Set (unitInterval → Annulus)} (hf : A.Finite)
    (hb : ∀ a ∈ A, IsBoundaryArc annulusOrientation a)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (a '' Ioo (0 : unitInterval) 1) (b '' Ioo (0 : unitInterval) 1))
    {u₀ u₁ : ℝ} (h : annulusEdgeParam u₀ u₁ ∈ (annulusWith A hf hb hd).arcs) : u₀ < u₁ := by
  have hk : Differentiable ℝ fun s : ℝ => u₀ + s * (u₁ - u₀) :=
    (differentiable_id.mul_const _).const_add _
  have h1 := deriv_pos_of_mem_arcs hf hb hd hk h 0
  have h2 : HasDerivAt (fun s : ℝ => u₀ + s * (u₁ - u₀)) (1 * (u₁ - u₀))
      ((0 : unitInterval) : ℝ) := ((hasDerivAt_id _).mul_const (u₁ - u₀)).const_add u₀
  rw [h2.deriv, one_mul] at h1
  exact sub_pos.1 h1

/-- On the closed annulus, the curve `t ↦ annulusPt ((t - 1/2)³)` of the boundary circle, which
is injective and stops at `t = 1/2`, is not a boundary arc: a boundary arc is an immersion. -/
theorem cube_not_mem_arcs {A : Set (unitInterval → Annulus)} (hf : A.Finite)
    (hb : ∀ a ∈ A, IsBoundaryArc annulusOrientation a)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (a '' Ioo (0 : unitInterval) 1) (b '' Ioo (0 : unitInterval) 1)) :
    (fun t : unitInterval => annulusPt (((t : ℝ) - 1 / 2) ^ 3)) ∉
      (annulusWith A hf hb hd).arcs := by
  intro h
  have hk : Differentiable ℝ fun s : ℝ => (s - 1 / 2) ^ 3 :=
    (differentiable_id.sub_const _).pow 3
  have h1 := deriv_pos_of_mem_arcs hf hb hd hk h ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 : HasDerivAt (fun s : ℝ => (s - 1 / 2) ^ 3) (3 * (1 / 2 - 1 / 2 : ℝ) ^ 2 * 1)
      (1 / 2) := ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).pow 3
  rw [h2.deriv] at h1
  norm_num at h1

/-- On the closed annulus, two different boundary arcs `annulusEdgeParam u₀ u₁` and
`annulusEdgeParam v₀ v₁` of one marked surface, with angles in `[0, 6]`, have intervals of
angles with disjoint interiors: overlapping arcs are refused. -/
theorem le_or_le_of_annulusEdgeParam_mem_arcs {A : Set (unitInterval → Annulus)}
    (hf : A.Finite) (hb : ∀ a ∈ A, IsBoundaryArc annulusOrientation a)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (a '' Ioo (0 : unitInterval) 1) (b '' Ioo (0 : unitInterval) 1))
    {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : 0 ≤ u₀) (hu₁ : u₁ ≤ 6) (hv₀ : 0 ≤ v₀) (hv₁ : v₁ ≤ 6)
    (h : annulusEdgeParam u₀ u₁ ∈ (annulusWith A hf hb hd).arcs)
    (h' : annulusEdgeParam v₀ v₁ ∈ (annulusWith A hf hb hd).arcs)
    (hne : (u₀, u₁) ≠ (v₀, v₁)) : u₁ ≤ v₀ ∨ v₁ ≤ u₀ := by
  have hu := lt_of_annulusEdgeParam_mem_arcs hf hb hd h
  have hv := lt_of_annulusEdgeParam_mem_arcs hf hb hd h'
  have hne' : annulusEdgeParam u₀ u₁ ≠ annulusEdgeParam v₀ v₁ := fun e => by
    have h2 := (annulusEdgeParam_eq_iff ⟨hu₀, by linarith⟩ ⟨by linarith, hu₁⟩
      ⟨hv₀, by linarith⟩ ⟨by linarith, hv₁⟩).1 e
    exact hne (Prod.ext h2.1 h2.2)
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  exact not_disjoint_image_Ioo_annulusEdgeParam hu hv hcon.1 hcon.2 (hd _ h _ h' hne')

/-- A finite set of intervals `[p.1, p.2]` of `[0, 6]` with disjoint interiors. -/
def IsMarking (s : Set (ℝ × ℝ)) : Prop :=
  s.Finite ∧ (∀ p ∈ s, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 6) ∧
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1

/-- The two end points of an interval of a marking lie in `[0, 6]`. -/
theorem IsMarking.mem_Icc {s : Set (ℝ × ℝ)} (hs : IsMarking s) {p : ℝ × ℝ} (hp : p ∈ s) :
    p.1 ∈ Icc (0 : ℝ) 6 ∧ p.2 ∈ Icc (0 : ℝ) 6 := by
  obtain ⟨h0, h1, h2⟩ := hs.2.1 p hp
  exact ⟨⟨h0, by linarith⟩, ⟨by linarith, h2⟩⟩

/-- An interval lies in at most one interval of a marking. -/
theorem IsMarking.eq_of_le {s : Set (ℝ × ℝ)} (hs : IsMarking s) {q q' : ℝ × ℝ} (hq : q ∈ s)
    (hq' : q' ∈ s) {p : ℝ × ℝ} (hp : p.1 < p.2) (h : q.1 ≤ p.1 ∧ p.2 ≤ q.2)
    (h' : q'.1 ≤ p.1 ∧ p.2 ≤ q'.2) : q = q' := by
  by_contra hne
  rcases hs.2.2 q hq q' hq' hne with h1 | h1
  · linarith [h.2, h'.1]
  · linarith [h.1, h'.2]

/-- The empty set of intervals. -/
theorem isMarking_empty : IsMarking ∅ :=
  ⟨finite_empty, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩

/-- A set of one interval. -/
theorem isMarking_singleton {u₀ u₁ : ℝ} (h0 : 0 ≤ u₀) (h : u₀ < u₁) (h6 : u₁ ≤ 6) :
    IsMarking {(u₀, u₁)} := by
  refine ⟨finite_singleton _, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨h0, h, h6⟩
  · rintro _ rfl _ rfl hne
    exact absurd rfl hne

/-- A set of two intervals, the first of which ends before the second begins, or where it
begins. -/
theorem isMarking_pair {u₀ u₁ v₀ v₁ : ℝ} (h0 : 0 ≤ u₀) (hu : u₀ < u₁) (h : u₁ ≤ v₀)
    (hv : v₀ < v₁) (h6 : v₁ ≤ 6) : IsMarking {(u₀, u₁), (v₀, v₁)} := by
  refine ⟨toFinite _, ?_, ?_⟩
  · rintro _ (rfl | rfl)
    · exact ⟨h0, hu, by linarith⟩
    · exact ⟨by linarith, hv, h6⟩
  · rintro _ (rfl | rfl) _ (rfl | rfl) hne
    · exact absurd rfl hne
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd rfl hne

/-- The closed annulus with its standard orientation, marked by the arcs
`annulusEdgeParam p.1 p.2` of its boundary circle `circle × {0}`, for the intervals `p` of a
finite set of intervals of `[0, 6]` with disjoint interiors. -/
noncomputable def annulus (s : Set (ℝ × ℝ)) (hs : IsMarking s) : BoundaryArcSurface.{0} where
  carrier := Annulus
  orientation := annulusOrientation
  arcs := (fun p : ℝ × ℝ => annulusEdgeParam p.1 p.2) '' s
  finite_arcs := hs.1.image _
  isBoundaryArc := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨ψ, g, hψ, hg, hg', h⟩ := exists_chart_annulusEdgeParam p.1 p.2
    exact ⟨fun t₀ => ⟨ψ, g, hψ, hg, fun s => by rw [hg' s]; exact sub_pos.2 (hs.2.1 p hp).2.1,
      Filter.Eventually.of_forall h⟩,
      isEmbedding_domRestrict_annulusEdgeParam (hs.mem_Icc hp).1 (hs.mem_Icc hp).2
        (hs.2.1 p hp).2.1.ne⟩
  disjoint := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hpq : p ≠ q := fun e => hne (by rw [e])
    rcases hs.2.2 p hp q hq hpq with h | h
    · exact disjoint_image_Ioo_annulusEdgeParam (hs.2.1 p hp).2.1 (hs.2.1 q hq).2.1 h
        (hs.2.1 p hp).1 (hs.2.1 q hq).2.2
    · exact (disjoint_image_Ioo_annulusEdgeParam (hs.2.1 q hq).2.1 (hs.2.1 p hp).2.1 h
        (hs.2.1 q hq).1 (hs.2.1 p hp).2.2).symm

/-- The boundary arcs of the marked annulus `annulus s` are the arcs `annulusEdgeParam u₀ u₁`
for the intervals `(u₀, u₁)` of `s`. -/
theorem annulusEdgeParam_mem_arcs_annulus_iff {s : Set (ℝ × ℝ)} (hs : IsMarking s) {u₀ u₁ : ℝ}
    (h₀ : u₀ ∈ Icc (0 : ℝ) 6) (h₁ : u₁ ∈ Icc (0 : ℝ) 6) :
    annulusEdgeParam u₀ u₁ ∈ (annulus s hs).arcs ↔ (u₀, u₁) ∈ s := by
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨e0, e1⟩ := (annulusEdgeParam_eq_iff (hs.mem_Icc hp).1 (hs.mem_Icc hp).2 h₀ h₁).1 e
    rw [← e0, ← e1]
    exact hp
  · exact fun h => ⟨(u₀, u₁), h, rfl⟩

/-- Two different boundary arcs of a marked surface may have an end point in common: the
annulus with the two arcs of angles `[0, 1]` and `[1, 2]`. -/
theorem exists_ne_and_apply_one_eq_apply_zero :
    ∃ M : BoundaryArcSurface.{0}, ∃ a ∈ M.arcs, ∃ b ∈ M.arcs, a ≠ b ∧ a 1 = b 0 := by
  refine ⟨annulus _ (isMarking_pair (u₀ := 0) (u₁ := 1) (v₀ := 1) (v₁ := 2) le_rfl (by norm_num)
    le_rfl (by norm_num) (by norm_num)), annulusEdgeParam 0 1, ⟨(0, 1), Or.inl rfl, rfl⟩,
    annulusEdgeParam 1 2, ⟨(1, 2), Or.inr rfl, rfl⟩, fun e => ?_, ?_⟩
  · have h := ((annulusEdgeParam_eq_iff ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1 e).1
    norm_num at h
  · change annulusPt (0 + ((1 : unitInterval) : ℝ) * (1 - 0)) =
      annulusPt (1 + ((0 : unitInterval) : ℝ) * (2 - 1))
    congr 1
    simp

/-- A marked surface with boundary edges, in the sense of `Skein.BoundaryEdgeSurface`, as a
marked surface with boundary arcs: the same surface and orientation, with the parametrisations
of the boundary edges as boundary arcs. -/
noncomputable def ofBoundaryEdgeSurface {S : Type u} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {A : Set (Set S)} (M : BoundaryEdgeSurface S A) : BoundaryArcSurface.{u} where
  carrier := S
  orientation := M.orientation
  arcs := range M.param
  finite_arcs := by
    have := M.finite.to_subtype
    exact finite_range _
  isBoundaryArc := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨ψ, hψ, h⟩ := M.isOrientedEmbedding_param a
    refine ⟨fun t₀ => ⟨ψ, id, hψ, contDiff_id, fun s => by rw [deriv_id]; exact one_pos,
      Filter.Eventually.of_forall h⟩, ?_⟩
    have hc : Continuous (M.param a) := by
      rw [funext h]
      exact hψ.1.continuous.comp (continuous_bpt.comp continuous_subtype_val.neg)
    have hi : Function.Injective (M.param a) := by
      intro t t' e
      rw [h t, h t'] at e
      have h1 := hψ.2.2.1
        (bpt_mem_standardHalfDisc (abs_le.2 ⟨by linarith [t.2.2], by linarith [t.2.1]⟩))
        (bpt_mem_standardHalfDisc (abs_le.2 ⟨by linarith [t'.2.2], by linarith [t'.2.1]⟩)) e
      have h2 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h1
      simp only [bpt_val_one] at h2
      exact Subtype.ext (neg_injective h2)
    exact (hc.isClosedEmbedding hi).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  disjoint := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    have hab : (a : Set S) ≠ b := fun e => hne (by rw [Subtype.ext e])
    refine (M.pairwiseDisjoint a.2 b.2 hab).mono ?_ ?_
    · rw [← M.range_param a]
      exact image_subset_range _ _
    · rw [← M.range_param b]
      exact image_subset_range _ _

/-- The images of the boundary arcs of the marked surface made from a marked surface with
boundary edges are its boundary edges. -/
theorem range_image_arcs_ofBoundaryEdgeSurface {S : Type u} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {A : Set (Set S)} (M : BoundaryEdgeSurface S A) :
    (fun a : unitInterval → S => range a) '' (ofBoundaryEdgeSurface M).arcs = A := by
  ext e
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    change range (M.param a) ∈ A
    rw [M.range_param a]
    exact a.2
  · intro he
    exact ⟨M.param ⟨e, he⟩, ⟨⟨e, he⟩, rfl⟩, M.range_param ⟨e, he⟩⟩

/-- In the marked surface made from a marked surface with boundary edges, two different
boundary arcs are disjoint, end points included: this is the special case in which the arcs
are embedded and pairwise disjoint. -/
theorem disjoint_range_of_mem_arcs_ofBoundaryEdgeSurface {S : Type u} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)} (M : BoundaryEdgeSurface S A)
    {a b : unitInterval → S} (ha : a ∈ (ofBoundaryEdgeSurface M).arcs)
    (hb : b ∈ (ofBoundaryEdgeSurface M).arcs) (hne : a ≠ b) : Disjoint (range a) (range b) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [M.range_param a, M.range_param b]
  exact M.pairwiseDisjoint a.2 b.2 fun e => hne (by rw [Subtype.ext e])

/-! ### Embeddings -/

/-- An embedding of marked surfaces sends every boundary arc `a` onto a closed subarc of a
boundary arc `a'` of the target, from the parameter `c` to the parameter `d` with `c < d`, the
initial point to the initial point and the end point to the end point. -/
theorem exists_image_range_eq {M N : BoundaryArcSurface.{u}} (f : Embedding M N)
    {a : unitInterval → M} (ha : a ∈ M.arcs) :
    ∃ a' ∈ N.arcs, ∃ c d : unitInterval, c < d ∧ f.toFun '' range a = a' '' Icc c d ∧
      f.toFun (a 0) = a' c ∧ f.toFun (a 1) = a' d := by
  obtain ⟨a', ha', φ, hφ, hφ', h⟩ := f.exists_sendsInto a ha
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφ'
  obtain ⟨c, hc, ec⟩ := h 0
  obtain ⟨d, hd, ed⟩ := h 1
  rw [Icc.coe_zero] at hc
  rw [Icc.coe_one] at hd
  refine ⟨a', ha', c, d, ?_, ?_, ec, ed⟩
  · rw [← Subtype.coe_lt_coe, hc, hd]
    exact hmono zero_lt_one
  · ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨t', ht', e⟩ := h t
      refine ⟨t', ⟨?_, ?_⟩, e.symm⟩
      · rw [← Subtype.coe_le_coe, hc, ht']
        exact hmono.monotone t.2.1
      · rw [← Subtype.coe_le_coe, hd, ht']
        exact hmono.monotone t.2.2
    · rintro ⟨t', ⟨h1, h2⟩, rfl⟩
      have h3 : (t' : ℝ) ∈ φ '' Icc 0 1 :=
        intermediate_value_Icc zero_le_one hφ.continuous.continuousOn
          ⟨by rw [← hc]; exact h1, by rw [← hd]; exact h2⟩
      obtain ⟨s, hs, es⟩ := h3
      obtain ⟨t'', ht'', e⟩ := h ⟨s, hs⟩
      have h4 : t'' = t' := Subtype.ext (ht''.trans es)
      exact ⟨a ⟨s, hs⟩, mem_range_self _, by rw [e, h4]⟩

/-- On the closed annulus, for angles in `[0, 6]`, the identity map sends the arc
`annulusEdgeParam u₀ u₁` into the arc `annulusEdgeParam v₀ v₁` exactly when the interval
`[u₀, u₁]` lies in the interval `[v₀, v₁]`. -/
theorem sendsInto_id_annulusEdgeParam_iff {s s' : Set (ℝ × ℝ)} (hs : IsMarking s)
    (hs' : IsMarking s') {p q : ℝ × ℝ} (hp : p ∈ s) (hq : q ∈ s') :
    SendsInto id (annulusEdgeParam p.1 p.2) (annulusEdgeParam q.1 q.2) ↔
      q.1 ≤ p.1 ∧ p.2 ≤ q.2 :=
  exists_reparam_annulusEdgeParam_iff (hs.2.1 p hp).2.1 (hs'.2.1 q hq).2.1 (hs.mem_Icc hp).1
    (hs.mem_Icc hp).2 (hs'.mem_Icc hq).1 (hs'.mem_Icc hq).2

/-- The embedding of marked annuli whose map is the identity, from the annulus marked by `s` to
the annulus marked by `s'`, where every interval of `s` lies in an interval of `s'`.  The arcs
sent into one boundary arc are ordered by the values of the function `key`, which is injective
on `s`: the arc of the interval `p₁` is below the arc of `p₂` when `key p₁ ≤ key p₂`. -/
noncomputable def annulusHom {s s' : Set (ℝ × ℝ)} (hs : IsMarking s) (hs' : IsMarking s')
    (hsub : ∀ p ∈ s, ∃ q ∈ s', q.1 ≤ p.1 ∧ p.2 ≤ q.2) (key : ℝ × ℝ → ℝ) (hkey : InjOn key s) :
    Embedding (annulus s hs) (annulus s' hs') where
  toFun := id
  contMDiff := contMDiff_id
  isEmbedding := Topology.IsEmbedding.id
  isProperMap := isProperMap_id
  preserves := Manifold.Orientation.Preserves.id _
  exists_sendsInto := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, h⟩ := hsub p hp
    exact ⟨_, ⟨q, hq, rfl⟩, (sendsInto_id_annulusEdgeParam_iff hs hs' hp hq).2 h⟩
  le a₁ a₂ := ∃ p₁ ∈ s, ∃ p₂ ∈ s, a₁ = annulusEdgeParam p₁.1 p₁.2 ∧
    a₂ = annulusEdgeParam p₂.1 p₂.2 ∧
      (∃ q ∈ s', (q.1 ≤ p₁.1 ∧ p₁.2 ≤ q.2) ∧ q.1 ≤ p₂.1 ∧ p₂.2 ≤ q.2) ∧ key p₁ ≤ key p₂
  exists_of_le := by
    rintro _ _ ⟨p₁, hp₁, p₂, hp₂, rfl, rfl, ⟨q, hq, h₁, h₂⟩, -⟩
    exact ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩, _, ⟨q, hq, rfl⟩,
      (sendsInto_id_annulusEdgeParam_iff hs hs' hp₁ hq).2 h₁,
      (sendsInto_id_annulusEdgeParam_iff hs hs' hp₂ hq).2 h₂⟩
  le_refl := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, h⟩ := hsub p hp
    exact ⟨p, hp, p, hp, rfl, rfl, ⟨q, hq, h, h⟩, le_rfl⟩
  le_trans := by
    rintro _ _ _ ⟨p₁, hp₁, p₂, hp₂, rfl, rfl, ⟨q, hq, h₁, h₂⟩, hk⟩
      ⟨p₂', hp₂', p₃, hp₃, e, rfl, ⟨q', hq', h₂', h₃⟩, hk'⟩
    have e₂ := (annulusEdgeParam_eq_iff (hs.mem_Icc hp₂).1 (hs.mem_Icc hp₂).2
      (hs.mem_Icc hp₂').1 (hs.mem_Icc hp₂').2).1 e
    obtain rfl : p₂ = p₂' := Prod.ext e₂.1 e₂.2
    obtain rfl : q = q' := hs'.eq_of_le hq hq' (hs.2.1 p₂ hp₂).2.1 h₂ h₂'
    exact ⟨p₁, hp₁, p₃, hp₃, rfl, rfl, ⟨q, hq, h₁, h₃⟩, hk.trans hk'⟩
  le_antisymm := by
    rintro _ _ ⟨p₁, hp₁, p₂, hp₂, rfl, rfl, -, hk⟩ ⟨p₂', hp₂', p₁', hp₁', e, e', -, hk'⟩
    have e₂ := (annulusEdgeParam_eq_iff (hs.mem_Icc hp₂).1 (hs.mem_Icc hp₂).2
      (hs.mem_Icc hp₂').1 (hs.mem_Icc hp₂').2).1 e
    have e₁ := (annulusEdgeParam_eq_iff (hs.mem_Icc hp₁).1 (hs.mem_Icc hp₁).2
      (hs.mem_Icc hp₁').1 (hs.mem_Icc hp₁').2).1 e'
    obtain rfl : p₂ = p₂' := Prod.ext e₂.1 e₂.2
    obtain rfl : p₁ = p₁' := Prod.ext e₁.1 e₁.2
    rw [hkey hp₁ hp₂ (le_antisymm hk hk')]
  le_total := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ _ ⟨q, hq, rfl⟩ h₁ h₂
    have h₁' := (sendsInto_id_annulusEdgeParam_iff hs hs' hp₁ hq).1 h₁
    have h₂' := (sendsInto_id_annulusEdgeParam_iff hs hs' hp₂ hq).1 h₂
    rcases le_total (key p₁) (key p₂) with h | h
    · exact Or.inl ⟨p₁, hp₁, p₂, hp₂, rfl, rfl, ⟨q, hq, h₁', h₂'⟩, h⟩
    · exact Or.inr ⟨p₂, hp₂, p₁, hp₁, rfl, rfl, ⟨q, hq, h₂', h₁'⟩, h⟩

/-- The order of the embedding `annulusHom` on the arcs of two intervals of the marking. -/
theorem annulusHom_le_iff {s s' : Set (ℝ × ℝ)} (hs : IsMarking s) (hs' : IsMarking s')
    (hsub : ∀ p ∈ s, ∃ q ∈ s', q.1 ≤ p.1 ∧ p.2 ≤ q.2) (key : ℝ × ℝ → ℝ) (hkey : InjOn key s)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ s) (hp₂ : p₂ ∈ s) :
    (annulusHom hs hs' hsub key hkey).le (annulusEdgeParam p₁.1 p₁.2)
        (annulusEdgeParam p₂.1 p₂.2) ↔
      (∃ q ∈ s', (q.1 ≤ p₁.1 ∧ p₁.2 ≤ q.2) ∧ q.1 ≤ p₂.1 ∧ p₂.2 ≤ q.2) ∧ key p₁ ≤ key p₂ := by
  constructor
  · rintro ⟨p₁', hp₁', p₂', hp₂', e₁, e₂, hq, hk⟩
    have h₁ := (annulusEdgeParam_eq_iff (hs.mem_Icc hp₁).1 (hs.mem_Icc hp₁).2
      (hs.mem_Icc hp₁').1 (hs.mem_Icc hp₁').2).1 e₁
    have h₂ := (annulusEdgeParam_eq_iff (hs.mem_Icc hp₂).1 (hs.mem_Icc hp₂).2
      (hs.mem_Icc hp₂').1 (hs.mem_Icc hp₂').2).1 e₂
    obtain rfl : p₁ = p₁' := Prod.ext h₁.1 h₁.2
    obtain rfl : p₂ = p₂' := Prod.ext h₂.1 h₂.2
    exact ⟨hq, hk⟩
  · rintro ⟨hq, hk⟩
    exact ⟨p₁, hp₁, p₂, hp₂, rfl, rfl, hq, hk⟩

/-- An embedding of marked annuli whose map is the identity is the embedding `annulusHom` of a
function `key` as soon as its order agrees with that of `key` on the arcs sent into one
boundary arc. -/
theorem eq_annulusHom {s s' : Set (ℝ × ℝ)} (hs : IsMarking s) (hs' : IsMarking s')
    (hsub : ∀ p ∈ s, ∃ q ∈ s', q.1 ≤ p.1 ∧ p.2 ≤ q.2) (key : ℝ × ℝ → ℝ) (hkey : InjOn key s)
    (f : Embedding (annulus s hs) (annulus s' hs')) (hf : f.toFun = id)
    (h : ∀ p₁ ∈ s, ∀ p₂ ∈ s, (∃ q ∈ s', (q.1 ≤ p₁.1 ∧ p₁.2 ≤ q.2) ∧ q.1 ≤ p₂.1 ∧ p₂.2 ≤ q.2) →
      (f.le (annulusEdgeParam p₁.1 p₁.2) (annulusEdgeParam p₂.1 p₂.2) ↔ key p₁ ≤ key p₂)) :
    f = annulusHom hs hs' hsub key hkey := by
  refine Embedding.ext hf (funext fun a₁ => funext fun a₂ => propext ⟨fun hle => ?_, ?_⟩)
  · obtain ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩, _, ⟨q, hq, rfl⟩, h₁, h₂⟩ := f.exists_of_le _ _ hle
    rw [hf] at h₁ h₂
    have h₁' := (sendsInto_id_annulusEdgeParam_iff hs hs' hp₁ hq).1 h₁
    have h₂' := (sendsInto_id_annulusEdgeParam_iff hs hs' hp₂ hq).1 h₂
    exact ⟨p₁, hp₁, p₂, hp₂, rfl, rfl, ⟨q, hq, h₁', h₂'⟩,
      (h p₁ hp₁ p₂ hp₂ ⟨q, hq, h₁', h₂'⟩).1 hle⟩
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl, rfl, hq, hk⟩
    exact (h p₁ hp₁ p₂ hp₂ hq).2 hk

/-- The two intervals `[0, 1]` and `[2, 3]`. -/
theorem isMarking_two : IsMarking {((0 : ℝ), (1 : ℝ)), (2, 3)} :=
  isMarking_pair le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The interval `[0, 3]`. -/
theorem isMarking_one : IsMarking {((0 : ℝ), (3 : ℝ))} :=
  isMarking_singleton le_rfl (by norm_num) (by norm_num)

/-- The punctured bigon: the annulus with the two boundary arcs of angles `[0, 1]` and `[2, 3]`
on one boundary circle. -/
noncomputable def puncturedBigon : BoundaryArcSurface.{0} :=
  annulus _ isMarking_two

/-- The punctured monogon: the annulus with the boundary arc of angles `[0, 3]`, which contains
the two arcs of the punctured bigon. -/
noncomputable def puncturedMonogon : BoundaryArcSurface.{0} :=
  annulus _ isMarking_one

/-- The arc of angles `[0, 1]` is a boundary arc of the punctured bigon. -/
theorem annulusEdgeParam_zero_one_mem : annulusEdgeParam 0 1 ∈ puncturedBigon.arcs :=
  ⟨(0, 1), Or.inl rfl, rfl⟩

/-- The arc of angles `[2, 3]` is a boundary arc of the punctured bigon. -/
theorem annulusEdgeParam_two_three_mem : annulusEdgeParam 2 3 ∈ puncturedBigon.arcs :=
  ⟨(2, 3), Or.inr rfl, rfl⟩

/-- The two boundary arcs of the punctured bigon are different. -/
theorem annulusEdgeParam_zero_one_ne : annulusEdgeParam 0 1 ≠ annulusEdgeParam 2 3 := fun e => by
  have h := ((annulusEdgeParam_eq_iff ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1 e).1
  norm_num at h

/-- Each of the two intervals of the punctured bigon lies in the interval of the punctured
monogon. -/
theorem two_le_one : ∀ p ∈ ({((0 : ℝ), (1 : ℝ)), (2, 3)} : Set (ℝ × ℝ)),
    ∃ q ∈ ({((0 : ℝ), (3 : ℝ))} : Set (ℝ × ℝ)), q.1 ≤ p.1 ∧ p.2 ≤ q.2 := by
  rintro p (rfl | rfl) <;> exact ⟨(0, 3), rfl, by norm_num, by norm_num⟩

/-- The embedding of the punctured bigon into the punctured monogon whose map is the identity,
with the arc of angles `[0, 1]` below the arc of angles `[2, 3]`. -/
noncomputable def inclusion : Embedding puncturedBigon puncturedMonogon :=
  annulusHom isMarking_two isMarking_one two_le_one Prod.fst (by
    rintro p (rfl | rfl) q (rfl | rfl) h <;> first | rfl | norm_num at h)

/-- The embedding of the punctured bigon into the punctured monogon whose map is the identity,
with the arc of angles `[2, 3]` below the arc of angles `[0, 1]`. -/
noncomputable def inclusionRev : Embedding puncturedBigon puncturedMonogon :=
  annulusHom isMarking_two isMarking_one two_le_one (fun p => -p.1) (by
    rintro p (rfl | rfl) q (rfl | rfl) h <;> first | rfl | norm_num at h)

/-- The identity map of the annulus carries exactly two embeddings of the punctured bigon into
the punctured monogon: the two arcs of the bigon are sent into the arc of the monogon, and an
embedding is the choice of one of the two total orders on them. -/
theorem eq_inclusion_or_eq_inclusionRev (f : Embedding puncturedBigon puncturedMonogon)
    (hf : f.toFun = id) : f = inclusion ∨ f = inclusionRev := by
  have hb : annulusEdgeParam 0 3 ∈ puncturedMonogon.arcs := ⟨(0, 3), rfl, rfl⟩
  have h₁ : SendsInto f.toFun (annulusEdgeParam 0 1) (annulusEdgeParam 0 3) := by
    rw [hf]
    exact (sendsInto_id_annulusEdgeParam_iff isMarking_two isMarking_one (p := (0, 1))
      (q := (0, 3)) (Or.inl rfl) rfl).2 ⟨by norm_num, by norm_num⟩
  have h₂ : SendsInto f.toFun (annulusEdgeParam 2 3) (annulusEdgeParam 0 3) := by
    rw [hf]
    exact (sendsInto_id_annulusEdgeParam_iff isMarking_two isMarking_one (p := (2, 3))
      (q := (0, 3)) (Or.inr rfl) rfl).2 ⟨by norm_num, by norm_num⟩
  rcases f.le_total _ annulusEdgeParam_zero_one_mem _ annulusEdgeParam_two_three_mem _ hb h₁ h₂
    with h | h
  · left
    refine eq_annulusHom _ _ _ _ _ f hf ?_
    rintro p₁ (rfl | rfl) p₂ (rfl | rfl) -
    · exact ⟨fun _ => le_rfl, fun _ => f.le_refl _ annulusEdgeParam_zero_one_mem⟩
    · exact ⟨fun _ => by norm_num, fun _ => h⟩
    · exact ⟨fun h' => absurd (f.le_antisymm _ _ h h') annulusEdgeParam_zero_one_ne,
        fun h' => by norm_num at h'⟩
    · exact ⟨fun _ => le_rfl, fun _ => f.le_refl _ annulusEdgeParam_two_three_mem⟩
  · right
    refine eq_annulusHom _ _ _ _ _ f hf ?_
    rintro p₁ (rfl | rfl) p₂ (rfl | rfl) -
    · exact ⟨fun _ => le_rfl, fun _ => f.le_refl _ annulusEdgeParam_zero_one_mem⟩
    · exact ⟨fun h' => absurd (f.le_antisymm _ _ h' h) annulusEdgeParam_zero_one_ne,
        fun h' => by norm_num at h'⟩
    · exact ⟨fun _ => by norm_num, fun _ => h⟩
    · exact ⟨fun _ => le_rfl, fun _ => f.le_refl _ annulusEdgeParam_two_three_mem⟩

/-- The two embeddings of the punctured bigon into the punctured monogon over the identity map
are different. -/
theorem inclusion_ne_inclusionRev : inclusion ≠ inclusionRev := fun e => by
  have h : inclusion.le (annulusEdgeParam 2 3) (annulusEdgeParam 0 1) := by
    rw [e]
    exact (annulusHom_le_iff _ _ _ _ _ (p₁ := (2, 3)) (p₂ := (0, 1)) (Or.inr rfl)
      (Or.inl rfl)).2 ⟨⟨(0, 3), rfl, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        by norm_num⟩
  have h' := ((annulusHom_le_iff _ _ _ _ _ (p₁ := (2, 3)) (p₂ := (0, 1)) (Or.inr rfl)
    (Or.inl rfl)).1 h).2
  norm_num at h'

/-- The identity map of the annulus carries no embedding of the punctured monogon into the
punctured bigon: the arc of the monogon is not sent into an arc of the bigon. -/
theorem toFun_ne_id (f : Embedding puncturedMonogon puncturedBigon) : f.toFun ≠ id := fun hf => by
  obtain ⟨_, ⟨q, hq, rfl⟩, h⟩ :=
    f.exists_sendsInto (annulusEdgeParam 0 3) ⟨(0, 3), rfl, rfl⟩
  rw [hf] at h
  have h' := (sendsInto_id_annulusEdgeParam_iff isMarking_one isMarking_two (p := (0, 3))
    rfl hq).1 h
  rcases hq with rfl | rfl <;> norm_num at h'

/-- An embedding of marked surfaces may send two different boundary arcs into one boundary arc,
and then its order relates them. -/
theorem exists_le_and_ne : ∃ (M N : BoundaryArcSurface.{0}) (f : Embedding M N)
    (a₁ a₂ : unitInterval → M), a₁ ≠ a₂ ∧ f.le a₁ a₂ :=
  ⟨puncturedBigon, puncturedMonogon, inclusion, annulusEdgeParam 0 1, annulusEdgeParam 2 3,
    annulusEdgeParam_zero_one_ne,
    (annulusHom_le_iff _ _ _ _ _ (p₁ := (0, 1)) (p₂ := (2, 3)) (Or.inl rfl) (Or.inr rfl)).2
      ⟨⟨(0, 3), rfl, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩⟩

/-- The collar map `(z, t) ↦ (z, t / 2)` of the annulus sends an arc of the boundary circle
`circle × {0}`, which it fixes, into a curve exactly when the identity map does. -/
theorem sendsInto_annulusShrink_iff {u₀ u₁ : ℝ} {b : unitInterval → Annulus} :
    SendsInto annulusShrink (annulusEdgeParam u₀ u₁) b ↔
      SendsInto id (annulusEdgeParam u₀ u₁) b := by
  have h : ∀ t, annulusShrink (annulusEdgeParam u₀ u₁ t) = id (annulusEdgeParam u₀ u₁ t) :=
    fun t => annulusShrink_annulusPt _
  constructor
  · rintro ⟨φ, hφ, hφ', hb⟩
    exact ⟨φ, hφ, hφ', fun t => by rw [← h t]; exact hb t⟩
  · rintro ⟨φ, hφ, hφ', hb⟩
    exact ⟨φ, hφ, hφ', fun t => by rw [h t]; exact hb t⟩

/-- The embedding of a marked annulus into itself whose map is the collar map
`(z, t) ↦ (z, t / 2)`.  This map fixes the marked boundary circle `circle × {0}`, so that every
boundary arc is sent onto itself and there is no order to choose. -/
noncomputable def shrinkHom {s : Set (ℝ × ℝ)} (hs : IsMarking s) :
    Embedding (annulus s hs) (annulus s hs) where
  toFun := annulusShrink
  contMDiff := contMDiff_annulusShrink
  isEmbedding := isEmbedding_annulusShrink
  isProperMap := contMDiff_annulusShrink.continuous.isProperMap
  preserves := preserves_annulusShrink
  exists_sendsInto := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, sendsInto_annulusShrink_iff.2 (SendsInto.id _)⟩
  le a₁ a₂ := a₁ ∈ (annulus s hs).arcs ∧ a₁ = a₂
  exists_of_le := by
    rintro _ _ ⟨⟨p, hp, rfl⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩, _, ⟨p, hp, rfl⟩,
      sendsInto_annulusShrink_iff.2 (SendsInto.id _),
      sendsInto_annulusShrink_iff.2 (SendsInto.id _)⟩
  le_refl a ha := ⟨ha, rfl⟩
  le_trans := by
    rintro a _ _ ⟨ha, rfl⟩ ⟨-, rfl⟩
    exact ⟨ha, rfl⟩
  le_antisymm a₁ a₂ h _ := h.2
  le_total := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ b hb h₁ h₂
    have e₁ := (annulus s hs).eq_of_sendsInto ⟨p₁, hp₁, rfl⟩ hb (SendsInto.id _)
      (sendsInto_annulusShrink_iff.1 h₁)
    have e₂ := (annulus s hs).eq_of_sendsInto ⟨p₂, hp₂, rfl⟩ hb (SendsInto.id _)
      (sendsInto_annulusShrink_iff.1 h₂)
    exact Or.inl ⟨⟨p₁, hp₁, rfl⟩, e₁.trans e₂.symm⟩

/-- An embedding of marked surfaces need not be surjective and need not send the boundary into
the boundary: the collar map of a marked annulus misses the boundary circle `circle × {1}` and
sends it into the interior. -/
theorem exists_not_surjective {s : Set (ℝ × ℝ)} (hs : IsMarking s) :
    ∃ f : Embedding (annulus s hs) (annulus s hs), ¬ Function.Surjective f.toFun ∧
      ∃ p ∈ (𝓡∂ 2).boundary (annulus s hs), f.toFun p ∉ (𝓡∂ 2).boundary (annulus s hs) :=
  ⟨shrinkHom hs, not_surjective_annulusShrink, exists_mem_boundary_annulusShrink_notMem⟩

/-- The collar map of a marked annulus carries one embedding only: every boundary arc is sent
into itself and into no other boundary arc, so that no two arcs are to be ordered. -/
theorem eq_shrinkHom {s : Set (ℝ × ℝ)} (hs : IsMarking s)
    (f : Embedding (annulus s hs) (annulus s hs)) (hf : f.toFun = annulusShrink) :
    f = shrinkHom hs := by
  refine Embedding.ext hf (funext fun a₁ => funext fun a₂ => propext ⟨fun h => ?_, ?_⟩)
  · obtain ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩, b, hb, h₁, h₂⟩ := f.exists_of_le _ _ h
    rw [hf] at h₁ h₂
    have e₁ := (annulus s hs).eq_of_sendsInto ⟨p₁, hp₁, rfl⟩ hb (SendsInto.id _)
      (sendsInto_annulusShrink_iff.1 h₁)
    have e₂ := (annulus s hs).eq_of_sendsInto ⟨p₂, hp₂, rfl⟩ hb (SendsInto.id _)
      (sendsInto_annulusShrink_iff.1 h₂)
    exact ⟨⟨p₁, hp₁, rfl⟩, e₁.trans e₂.symm⟩
  · rintro ⟨ha, rfl⟩
    exact f.le_refl _ ha

/-- The identity map of a marked surface carries exactly one embedding of the surface into
itself: every boundary arc is sent into itself and into no other boundary arc, so that the
identity needs no order data. -/
theorem existsUnique_toFun_eq_id (M : BoundaryArcSurface.{u}) :
    ∃! e : Embedding M M, e.toFun = id := by
  refine ⟨
    { toFun := id
      contMDiff := contMDiff_id
      isEmbedding := Topology.IsEmbedding.id
      isProperMap := isProperMap_id
      preserves := Manifold.Orientation.Preserves.id _
      exists_sendsInto := fun a ha => ⟨a, ha, SendsInto.id a⟩
      le := fun a₁ a₂ => a₁ ∈ M.arcs ∧ a₁ = a₂
      exists_of_le := by
        rintro a _ ⟨ha, rfl⟩
        exact ⟨ha, ha, a, ha, SendsInto.id a, SendsInto.id a⟩
      le_refl := fun a ha => ⟨ha, rfl⟩
      le_trans := by
        rintro a _ _ ⟨ha, rfl⟩ ⟨-, rfl⟩
        exact ⟨ha, rfl⟩
      le_antisymm := fun a₁ a₂ h _ => h.2
      le_total := fun a₁ ha₁ a₂ ha₂ b hb h₁ h₂ =>
        Or.inl ⟨ha₁, (M.eq_of_sendsInto ha₁ hb (SendsInto.id a₁) h₁).trans
          (M.eq_of_sendsInto ha₂ hb (SendsInto.id a₂) h₂).symm⟩ }, rfl, fun e he => ?_⟩
  exact Embedding.ext he (funext fun _ => funext fun _ =>
    propext (Embedding.le_iff_of_toFun_eq_id e he))

/-- The unmarked closed annulus with the opposite of its standard orientation. -/
noncomputable def annulusOpp : BoundaryArcSurface.{0} where
  carrier := Annulus
  orientation := -annulusOrientation
  arcs := ∅
  finite_arcs := finite_empty
  isBoundaryArc _ h := absurd h (notMem_empty _)
  disjoint _ h := absurd h (notMem_empty _)

/-- An embedding of marked surfaces preserves orientation: the identity map of the annulus,
a diffeomorphism with no boundary arc to send, is not an embedding of the unmarked annulus with
the opposite orientation into the unmarked annulus. -/
theorem toFun_ne_id_of_opposite (f : Embedding annulusOpp (annulus ∅ isMarking_empty)) :
    f.toFun ≠ id := fun hf => by
  have h := f.preserves (annulusPt 0)
  rw [hf] at h
  have h' := ((-annulusOrientation).preservesAt_id (annulusPt 0)).not_neg
  rw [Manifold.Orientation.neg_neg] at h'
  exact h' h

/-! ### Composites -/

/-- The map of a composite of two embeddings is the composite of the maps, the first embedding
being applied first. -/
theorem toFun_comp {M N P : BoundaryArcSurface.{u}} (f : Embedding M N) (g : Embedding N P) :
    (f.comp g).toFun = g.toFun ∘ f.toFun :=
  rfl

/-- Two arcs that the first embedding sends into one boundary arc keep, in a composite, the
order that the first embedding gives them. -/
theorem comp_le_iff_of_sendsInto {M N P : BoundaryArcSurface.{u}} (f : Embedding M N)
    (g : Embedding N P) {a₁ a₂ : unitInterval → M} {b : unitInterval → N} (ha₁ : a₁ ∈ M.arcs)
    (ha₂ : a₂ ∈ M.arcs) (hb : b ∈ N.arcs) (h₁ : SendsInto f.toFun a₁ b)
    (h₂ : SendsInto f.toFun a₂ b) : (f.comp g).le a₁ a₂ ↔ f.le a₁ a₂ := by
  rw [Embedding.comp_le_iff f g ha₁ ha₂ hb hb h₁ h₂]
  exact ⟨fun h => h.elim (fun h' => absurd rfl h'.2) fun h' => h'.2, fun h => Or.inr ⟨rfl, h⟩⟩

/-- Composing with an embedding of a marked surface into itself whose map is the identity does
nothing, on the left and on the right: such an embedding carries no order data. -/
theorem comp_eq_of_toFun_eq_id {M N : BoundaryArcSurface.{u}} (e : Embedding M M)
    (he : e.toFun = id) (e' : Embedding N N) (he' : e'.toFun = id) (f : Embedding M N) :
    e.comp f = f ∧ f.comp e' = f :=
  ⟨Embedding.comp_eq_right_of_toFun_eq_id e he f, Embedding.comp_eq_left_of_toFun_eq_id f e' he'⟩

/-- The composite of embeddings of marked surfaces is associative. -/
theorem comp_assoc {M N P Q : BoundaryArcSurface.{u}} (f : Embedding M N) (g : Embedding N P)
    (h : Embedding P Q) : (f.comp g).comp h = f.comp (g.comp h) :=
  Embedding.comp_assoc f g h

/-- The three intervals `[0, 1]`, `[2, 3]` and `[4, 5]`. -/
theorem isMarking_three : IsMarking {((0 : ℝ), (1 : ℝ)), (2, 3), (4, 5)} := by
  refine ⟨toFinite _, ?_, ?_⟩
  · rintro p (rfl | rfl | rfl) <;> norm_num
  · rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) hne <;>
      first | exact absurd rfl hne | norm_num

/-- The two intervals `[0, 3]` and `[4, 5]`. -/
theorem isMarking_long : IsMarking {((0 : ℝ), (3 : ℝ)), (4, 5)} :=
  isMarking_pair le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The interval `[0, 5]`. -/
theorem isMarking_whole : IsMarking {((0 : ℝ), (5 : ℝ))} :=
  isMarking_singleton le_rfl (by norm_num) (by norm_num)

/-- Each of the three intervals `[0, 1]`, `[2, 3]`, `[4, 5]` lies in one of the two intervals
`[0, 3]`, `[4, 5]`. -/
theorem three_le_long : ∀ p ∈ ({((0 : ℝ), (1 : ℝ)), (2, 3), (4, 5)} : Set (ℝ × ℝ)),
    ∃ q ∈ ({((0 : ℝ), (3 : ℝ)), (4, 5)} : Set (ℝ × ℝ)), q.1 ≤ p.1 ∧ p.2 ≤ q.2 := by
  rintro p (rfl | rfl | rfl)
  · exact ⟨(0, 3), Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨(0, 3), Or.inl rfl, by norm_num, by norm_num⟩
  · exact ⟨(4, 5), Or.inr rfl, by norm_num, by norm_num⟩

/-- Each of the two intervals `[0, 3]`, `[4, 5]` lies in the interval `[0, 5]`. -/
theorem long_le_whole : ∀ p ∈ ({((0 : ℝ), (3 : ℝ)), (4, 5)} : Set (ℝ × ℝ)),
    ∃ q ∈ ({((0 : ℝ), (5 : ℝ))} : Set (ℝ × ℝ)), q.1 ≤ p.1 ∧ p.2 ≤ q.2 := by
  rintro p (rfl | rfl) <;> exact ⟨(0, 5), rfl, by norm_num, by norm_num⟩

/-- The embedding, over the identity map, of the annulus with the three arcs of angles
`[0, 1]`, `[2, 3]`, `[4, 5]` into the annulus with the two arcs of angles `[0, 3]`, `[4, 5]`:
the first two arcs are sent into `[0, 3]`, the arc `[0, 1]` below the arc `[2, 3]`. -/
noncomputable def threeHom :
    Embedding (annulus _ isMarking_three) (annulus _ isMarking_long) :=
  annulusHom isMarking_three isMarking_long three_le_long Prod.fst (by
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) h <;> first | rfl | norm_num at h)

/-- The embedding, over the identity map, of the annulus with the two arcs of angles `[0, 3]`,
`[4, 5]` into the annulus with the arc of angles `[0, 5]`, with the arc `[4, 5]` below the arc
`[0, 3]`. -/
noncomputable def longHom :
    Embedding (annulus _ isMarking_long) (annulus _ isMarking_whole) :=
  annulusHom isMarking_long isMarking_whole long_le_whole (fun p => -p.1) (by
    rintro p (rfl | rfl) q (rfl | rfl) h <;> first | rfl | norm_num at h)

/-- The order of a composite is lexicographic.  In the composite of `threeHom` and `longHom`
the three arcs are sent into one arc; the arc `[4, 5]` is below the arc `[0, 1]`, as its target
`[4, 5]` is below the target `[0, 3]` in the order of `longHom`, and the arc `[0, 1]` is below
the arc `[2, 3]`, as they have the same target and are in this order for `threeHom`. -/
theorem comp_le_lexicographic :
    (threeHom.comp longHom).le (annulusEdgeParam 4 5) (annulusEdgeParam 0 1) ∧
      (threeHom.comp longHom).le (annulusEdgeParam 0 1) (annulusEdgeParam 2 3) := by
  have h01 : SendsInto threeHom.toFun (annulusEdgeParam 0 1) (annulusEdgeParam 0 3) :=
    (sendsInto_id_annulusEdgeParam_iff isMarking_three isMarking_long (p := (0, 1))
      (q := (0, 3)) (Or.inl rfl) (Or.inl rfl)).2 ⟨by norm_num, by norm_num⟩
  have h23 : SendsInto threeHom.toFun (annulusEdgeParam 2 3) (annulusEdgeParam 0 3) :=
    (sendsInto_id_annulusEdgeParam_iff isMarking_three isMarking_long (p := (2, 3))
      (q := (0, 3)) (Or.inr (Or.inl rfl)) (Or.inl rfl)).2 ⟨by norm_num, by norm_num⟩
  have h45 : SendsInto threeHom.toFun (annulusEdgeParam 4 5) (annulusEdgeParam 4 5) :=
    (sendsInto_id_annulusEdgeParam_iff isMarking_three isMarking_long (p := (4, 5))
      (q := (4, 5)) (Or.inr (Or.inr rfl)) (Or.inr rfl)).2 ⟨le_rfl, le_rfl⟩
  constructor
  · refine (Embedding.comp_le_iff threeHom longHom ⟨(4, 5), Or.inr (Or.inr rfl), rfl⟩
      ⟨(0, 1), Or.inl rfl, rfl⟩ ⟨(4, 5), Or.inr rfl, rfl⟩ ⟨(0, 3), Or.inl rfl, rfl⟩ h45 h01).2
      (Or.inl ⟨?_, fun e => ?_⟩)
    · exact (annulusHom_le_iff _ _ _ _ _ (p₁ := (4, 5)) (p₂ := (0, 3)) (Or.inr rfl)
        (Or.inl rfl)).2 ⟨⟨(0, 5), rfl, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
          by norm_num⟩
    · have h := ((annulusEdgeParam_eq_iff ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1 e).1
      norm_num at h
  · exact (Embedding.comp_le_iff threeHom longHom ⟨(0, 1), Or.inl rfl, rfl⟩
      ⟨(2, 3), Or.inr (Or.inl rfl), rfl⟩ ⟨(0, 3), Or.inl rfl, rfl⟩ ⟨(0, 3), Or.inl rfl, rfl⟩
      h01 h23).2 (Or.inr ⟨rfl, (annulusHom_le_iff _ _ _ _ _ (p₁ := (0, 1)) (p₂ := (2, 3))
        (Or.inl rfl) (Or.inr (Or.inl rfl))).2
        ⟨⟨(0, 3), Or.inl rfl, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
          by norm_num⟩⟩)

/-! ### The monogon, the bigon and the triangle -/

/-- The closed disc with its standard orientation, marked by the arcs `edgeParam p.1 p.2` of
its boundary circle, which runs counterclockwise, for the intervals `p` of a finite set of
intervals with disjoint interiors. -/
noncomputable def disc (s : Set (ℝ × ℝ)) (hs : IsMarking s) : BoundaryArcSurface.{0} where
  carrier := ClosedBall 2
  orientation := ClosedBall.orientation 2
  arcs := (fun p : ℝ × ℝ => edgeParam p.1 p.2) '' s
  finite_arcs := hs.1.image _
  isBoundaryArc := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨ψ, g, hψ, hg, hg', h⟩ := exists_chart_edgeParam p.1 p.2
    exact ⟨fun t₀ => ⟨ψ, g, hψ, hg, fun s => by rw [hg' s]; exact sub_pos.2 (hs.2.1 p hp).2.1,
      Filter.Eventually.of_forall h⟩, isEmbedding_domRestrict_edgeParam (hs.2.1 p hp).2.1.ne⟩
  disjoint := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hpq : p ≠ q := fun e => hne (by rw [e])
    rcases hs.2.2 p hp q hq hpq with h | h
    · exact disjoint_image_Ioo_edgeParam (hs.2.1 p hp).2.1 (hs.2.1 q hq).2.1 h
    · exact (disjoint_image_Ioo_edgeParam (hs.2.1 q hq).2.1 (hs.2.1 p hp).2.1 h).symm

/-- The monogon: the disc with one boundary arc. -/
noncomputable def monogon : BoundaryArcSurface.{0} :=
  disc _ isMarking_one

/-- The bigon: the disc with two boundary arcs. -/
noncomputable def bigon : BoundaryArcSurface.{0} :=
  disc _ isMarking_two

/-- The triangle: the disc with three boundary arcs. -/
noncomputable def triangle : BoundaryArcSurface.{0} :=
  disc _ isMarking_three

/-- The monogon has one boundary arc, the bigon two and the triangle three. -/
theorem ncard_arcs : monogon.arcs.ncard = 1 ∧ bigon.arcs.ncard = 2 ∧ triangle.arcs.ncard = 3 := by
  have hinj : Function.Injective fun p : ℝ × ℝ => edgeParam p.1 p.2 := fun p q e =>
    Prod.ext (edgeParam_eq_iff.1 e).1 (edgeParam_eq_iff.1 e).2
  refine ⟨?_, ?_, ?_⟩
  · change ((fun p : ℝ × ℝ => edgeParam p.1 p.2) '' _).ncard = 1
    rw [ncard_image_of_injective _ hinj, ncard_singleton]
  · change ((fun p : ℝ × ℝ => edgeParam p.1 p.2) '' _).ncard = 2
    rw [ncard_image_of_injective _ hinj, ncard_pair (by norm_num)]
  · change ((fun p : ℝ × ℝ => edgeParam p.1 p.2) '' _).ncard = 3
    rw [ncard_image_of_injective _ hinj, ncard_eq_three]
    exact ⟨(0, 1), (2, 3), (4, 5), by norm_num, by norm_num, by norm_num, rfl⟩

/-- The identity embedding of the bigon: the embedding of the bigon into itself whose map is
the identity relates each of the two boundary arcs to itself only. -/
theorem le_iff_of_toFun_eq_id_bigon (e : Embedding bigon bigon) (he : e.toFun = id)
    (a₁ a₂ : unitInterval → bigon) :
    e.le a₁ a₂ ↔ a₁ = a₂ ∧ (a₁ = edgeParam 0 1 ∨ a₁ = edgeParam 2 3) := by
  rw [Embedding.le_iff_of_toFun_eq_id e he]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, rfl⟩
    rcases hp with rfl | rfl
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨⟨(0, 1), Or.inl rfl, rfl⟩, rfl⟩
    · exact ⟨⟨(2, 3), Or.inr rfl, rfl⟩, rfl⟩

end Skein.BoundaryArcSurfaceSanity
