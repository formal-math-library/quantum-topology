/-
Tests for the empty ribbon graph and for unions of ribbon graphs.
-/
import Canon.Published2.GraphsIn.Union
import Canon.Lemmas.Links2.GraphsIn.MapLaws
import Canon.Lemmas.RibbonGraph.RoundPair
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.Skein.RibbonSkein.Components

/-!
# Tests for `Published2.GraphsIn.empty`, `Published2.GraphsIn.union` and `disjointUnion`

The example of a union is a pair of parallel circles of space: the union of the unknot and of the
unknot lifted by `1/4` is the graph drawn by the diagram of the two circles.  Their disjoint union
lies in two copies of space, which no isotopy connects.
-/

namespace Published2.GraphsIn.UnionSanity

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}

/-! ### The empty graph -/

/-- Value. The empty graph is the only ribbon graph without points. -/
theorem eq_empty_iff (T : InManifold C o) : T = empty o ↔ T.support = ∅ := by
  constructor
  · rintro rfl
    exact InManifold.void_support o
  · exact fun h => InManifold.eq_of_support_eq_empty h (InManifold.void_support o)

/-- Value. The image of the empty graph is the empty graph. -/
theorem map_empty {f : M → M'} (h : EmbedsNear o o' f (empty o : InManifold C o).support) :
    map (empty o : InManifold C o) f h = empty o' :=
  InManifold.ext (image_empty _) (image_empty _) (image_empty _)

/-- Value. The empty graph of space is drawn by the diagram without ribbons and coupons. -/
theorem empty_eq_spaceGraph_void :
    (empty spaceManifoldOrientation : InManifold C spaceManifoldOrientation) =
      spaceGraph (Diagram.void Boundary.empty_pts Boundary.empty_pts) := by
  refine ((eq_empty_iff _).2 ?_).symm
  rw [InManifold.support_eq_carrier]
  exact (image_id _).trans (Diagram.void_support Boundary.empty_pts Boundary.empty_pts)

/-- A failure. The unknot is not the empty graph. -/
theorem unknot_ne_empty (X : C) (d : Bool) :
    spaceGraph (Diagram.roundAnnulus X d) ≠ empty spaceManifoldOrientation := by
  rw [Ne, eq_empty_iff, InManifold.support_eq_carrier]
  refine ((image_id _).trans (Diagram.roundAnnulus_support X d)).trans_ne ?_
  exact (range_nonempty _).ne_empty

/-! ### Unions -/

section Union

variable [T2Space M]

/-- Value. The points of the union are the points of the two graphs. -/
theorem support_union {T T' : InManifold C o} (h : Disjoint T.support T'.support) :
    (union T T' h).support = T.support ∪ T'.support := by
  simp only [InManifold.support_eq_carrier]
  rfl

/-- Value. The union does not depend on the order. -/
theorem union_comm {T T' : InManifold C o} (h : Disjoint T.support T'.support) :
    union T T' h = union T' T h.symm :=
  InManifold.ext (Set.union_comm _ _) (Set.union_comm _ _) (Set.union_comm _ _)

/-- Value. The empty graph changes nothing. -/
theorem union_empty {T : InManifold C o}
    (h : Disjoint T.support (empty o : InManifold C o).support) :
    union T (empty o) h = T :=
  InManifold.ext (Set.union_empty _) (Set.union_empty _) (Set.union_empty _)

omit [T2Space M] in
/-- A failure. A ribbon graph with a point has no union with itself. -/
theorem disjoint_self_iff {T : InManifold C o} : Disjoint T.support T.support ↔ T = empty o := by
  rw [disjoint_self, eq_empty_iff]
  rfl

/-- Value. The image of a union is the union of the images. -/
theorem map_union [T2Space M'] {T T' : InManifold C o} (h : Disjoint T.support T'.support)
    {f : M → M'} (hf : EmbedsNear o o' f (union T T' h).support) (h₁ : EmbedsNear o o' f T.support)
    (h₂ : EmbedsNear o o' f T'.support) (h₃ : Disjoint (map T f h₁).support (map T' f h₂).support) :
    map (union T T' h) f hf = union (map T f h₁) (map T' f h₂) h₃ :=
  InManifold.ext (image_union _ _ _) (image_union _ _ _) (image_union _ _ _)

end Union

/-- The points of the unknot of space have the height `1/2`. -/
private theorem height_unknot (X : C) (d : Bool) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ (spaceGraph (Diagram.roundAnnulus X d)).support) : p.2.2 = 1 / 2 := by
  rw [InManifold.support_eq_carrier] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨s, rfl⟩ := (Diagram.roundAnnulus_support X d).subset hq
  exact roundStrand_snd_snd s

/-- The figure of the two parallel circles is the figure of the unknot together with the lifted
figure. -/
private theorem figure_roundPair (X : C) (d : Bool) :
    (Diagram.roundPair X d).figure = (Diagram.roundAnnulus X d).figure ⊔
      (Diagram.roundAnnulus X d).figure.map fun p => p + (0, 0, 1 / 4) := by
  have hd : ∀ p v : ℝ × ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ × ℝ => p + (0, 0, 1 / 4)) p v = v :=
    fun p v => by rw [fderiv_add_const, fderiv_fun_id]; rfl
  have h1 : ∀ s, pairStrand 1 s = roundStrand s + (0, 0, 1 / 4) := fun s => by simp [pairStrand]
  have hA : ∀ z, z ∈ (Diagram.roundAnnulus X d).figure.1 ↔ ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
      ∃ b > (0 : ℝ), ∃ c : ℝ, z = (roundStrand s, (a * outward d) • deriv roundStrand s,
        b • (0, 0, 1) + c • deriv roundStrand s, X) := fun z =>
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩
  have hP : ∀ z, z ∈ (Diagram.roundPair X d).figure.1 ↔ ∃ r : Fin 2, ∃ s ∈ Icc (0 : ℝ) 1,
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (pairStrand r s, (a * outward d) • deriv (pairStrand r) s,
          b • (0, 0, 1) + c • deriv (pairStrand r) s, X) := fun z => Iff.rfl
  refine Prod.ext ?_ ?_
  · ext z
    change _ ↔ z ∈ _ ∨ z ∈ _ '' _
    rw [hP, Fin.exists_fin_two]
    simp only [deriv_pairStrand, pairStrand_zero, h1]
    refine or_congr (hA z).symm ?_
    simp only [mem_image, hA]
    constructor
    · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, by simp only [hd]⟩
    · rintro ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨s, hs, a, ha, b, hb, c, by simp only [hd]⟩
  · ext w
    constructor
    · rintro ⟨c, -⟩
      exact c.elim0
    · rintro (⟨c, -⟩ | ⟨_, ⟨c, -⟩, -⟩)
      · exact c.elim0
      · exact c.elim0

/-- An example. The unknot of space and the unknot lifted by `1/4` have no common point. -/
theorem disjoint_unknots (X : C) (d : Bool)
    (h : EmbedsNear spaceManifoldOrientation spaceManifoldOrientation
      (fun p : ℝ × ℝ × ℝ => p + (0, 0, 1 / 4)) (spaceGraph (Diagram.roundAnnulus X d)).support) :
    Disjoint (spaceGraph (Diagram.roundAnnulus X d)).support
      (map (spaceGraph (Diagram.roundAnnulus X d)) (fun p => p + (0, 0, 1 / 4)) h).support := by
  rw [support_map, disjoint_left]
  rintro _ hp ⟨q, hq, rfl⟩
  have h1 : q.2.2 + 1 / 4 = 1 / 2 := height_unknot X d hp
  linarith [height_unknot X d hq]

/-- An example. The union of the unknot of space and of the unknot lifted by `1/4` is drawn by the
diagram of two parallel circles. -/
theorem union_unknots (X : C) (d : Bool)
    (h : EmbedsNear spaceManifoldOrientation spaceManifoldOrientation
      (fun p : ℝ × ℝ × ℝ => p + (0, 0, 1 / 4)) (spaceGraph (Diagram.roundAnnulus X d)).support)
    (h' : Disjoint (spaceGraph (Diagram.roundAnnulus X d)).support
      (map (spaceGraph (Diagram.roundAnnulus X d)) (fun p => p + (0, 0, 1 / 4)) h).support) :
    union (spaceGraph (Diagram.roundAnnulus X d))
        (map (spaceGraph (Diagram.roundAnnulus X d)) (fun p => p + (0, 0, 1 / 4)) h) h' =
      spaceGraph (Diagram.roundPair X d) := by
  have hid : ∀ p : ℝ × ℝ × ℝ, DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => p + (0, 0, 1 / 4)) p :=
    fun p => differentiableAt_id.add_const _
  have e : (spaceGraph (Diagram.roundPair X d)).figure =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (Diagram.roundAnnulus X d).figure ⊔
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) ((fun p => p + (0, 0, 1 / 4)) ∘ id)
          (Diagram.roundAnnulus X d).figure := by
    refine (congrArg _ (figure_roundPair X d)).trans ((Figure.image_sup _ _ _).trans ?_)
    exact congrArg₂ (· ⊔ ·) rfl (Figure.image_map (β := id) mdifferentiable_id (fun p => hid p) _)
  refine InManifold.ext_figure (Eq.trans ?_ e.symm)
  rw [Figure.image_comp id (fun p : ℝ × ℝ × ℝ => p + (0, 0, 1 / 4)) _
    (fun z _ => mdifferentiableAt_id) fun z _ => (hid _).mdifferentiableAt]
  rfl

/-! ### Disjoint unions -/

section DisjointUnion

variable [T2Space M] [T2Space M']

/-- Value. The disjoint union has the points of the two graphs, in the two manifolds. -/
theorem support_disjointUnion (T : InManifold C o) (T' : InManifold C o') :
    (disjointUnion T T').support = Sum.inl '' T.support ∪ Sum.inr '' T'.support := by
  rw [disjointUnion, support_union, support_map, support_map]

omit [T2Space M] [T2Space M'] in
/-- An example. The disjoint union of two copies of the unknot of space has one circle in each copy
of space. -/
theorem support_disjointUnion_unknots (X : C) (d : Bool) :
    (disjointUnion (spaceGraph (Diagram.roundAnnulus X d))
      (spaceGraph (Diagram.roundAnnulus X d))).support =
        Sum.inl '' range roundStrand ∪ Sum.inr '' range roundStrand := by
  have h : (spaceGraph (Diagram.roundAnnulus X d)).support = range roundStrand := by
    rw [InManifold.support_eq_carrier]
    exact (image_id _).trans (Diagram.roundAnnulus_support X d)
  rw [support_disjointUnion, h]

/-- Value. The disjoint union with the empty graph of `M'` is the graph `T`, seen in the disjoint
union of the manifolds as the library has it. -/
theorem disjointUnion_empty (T : InManifold C o) :
    disjointUnion T (empty o' : InManifold C o') = T.sumInl o' :=
  InManifold.ext ((congrArg _ (image_empty _)).trans (Set.union_empty _))
    ((congrArg _ (image_empty _)).trans (Set.union_empty _))
    ((congrArg _ (image_empty _)).trans (Set.union_empty _))

/-- Value. The exchange of the two manifolds exchanges the two graphs. -/
theorem map_swap_disjointUnion (T : InManifold C o) (T' : InManifold C o')
    (h : EmbedsNear (o.sum o') (o'.sum o) Sum.swap (disjointUnion T T').support) :
    map (disjointUnion T T') Sum.swap h = disjointUnion T' T := by
  have h' := h
  rw [disjointUnion, support_union] at h'
  have e₁ := map_map (embedsNear_inl o o' T.support) (h'.mono subset_union_left)
    (embedsNear_inr o' o T.support)
  have e₂ := map_map (embedsNear_inr o o' T'.support) (h'.mono subset_union_right)
    (embedsNear_inl o' o T'.support)
  refine (map_union _ h (h'.mono subset_union_left) (h'.mono subset_union_right) ?_).trans ?_
  · rw [e₁, e₂]
    exact (disjoint_support_map T' T).symm
  · refine (union_comm _).trans ?_
    simp only [e₁, e₂]
    rfl

end DisjointUnion

end Published2.GraphsIn.UnionSanity
