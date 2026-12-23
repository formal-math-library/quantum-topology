/-
Tests for the base points of the spaces of flat tangles.
-/
import Canon.Topology.Knot.Khovanov.TemperleyLieb.BasePoints
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat.Sanity
import Canon.Khovanov.CircleRemoval.Sanity
import Canon.Lemmas.FlatTangle.BasePointModels
import Canon.Lemmas.FlatTangle.CatalanCount

/-!
# Tests for the base points of the spaces of flat tangles

* Families with exactly one point in each circle-free component exist, and may contain a given
  circle-free flat tangle, here two strands with a bump.  Two members of such a family in one
  component are equal, every member lies in a component of flat tangles without circles, no
  member has a circle, and the only member without end points is the empty flat tangle.  The
  family of all flat tangles without circles is not such a family, nor is the empty family.
* The family of all flat tangles without circles and the empty family are stable under the flip;
  the family whose only member is a cap is not, nor is the family whose only member is two
  strands with a bump.  In a family stable under the flip a flat tangle is a member exactly when
  it is the flip of a member.
* For a choice of base points: two base points in one component are equal, every circle-free
  component contains a base point, and a flat `(n, m)`-tangle is a base point exactly when it is
  the flip of a base point among the flat `(m, n)`-tangles.  Among these there are as many base
  points as the Catalan number of `m + n`, and the only base point without end points is the empty
  flat tangle.  A base point in the component of a flat tangle that is symmetric under the flip is
  symmetric: the base point in the component of the vertical tangle is, and two strands with a bump
  in the lower half of the strip are never a base point.  The flat tangles without circles are not
  the base points of a choice, and the base points without end points are never empty.
* The components keep track of how the end points are joined: the member of the family in the
  component of a flat tangle joins the same marked points as that tangle.  So a member in the
  component of the vertical tangle joins every bottom end point to the top end point above it.
  With two end points on each line one base point joins each bottom end point to the top, another
  one joins the two bottom end points, and both are symmetric under the flip.  In particular the
  base points are not one point for each pair of indices.
* A family with one point in each circle-free component, holding the cap and its flip, the cup,
  is carried by the flip onto itself for every pair of different indices; what is left to a
  choice of base points is the choice within the components that the flip maps to themselves.
* A family has exactly one point in each circle-free component exactly when its sets are sets of
  base points in the sense of `FlatTangle.IsBasePoints`; the circle-removal map of a choice of
  base points fixes the base points and sends the round circle to the empty flat tangle.
* A choice of base points exists exactly when every circle-free component that the flip maps to
  itself contains a flat tangle symmetric under the flip.  Every such component does, so choices of
  base points exist.
* Two flat tangles without circles lie in one component exactly when they join the same marked
  points, so a base point is determined by the marked points that it joins.
-/

namespace FlatTangle.BasePointsSanity

open Set FlatTangle

variable {m n : ℕ}

/-! ### One point in each circle-free component -/

/-- Example: there is a family with exactly one point in each circle-free component that contains
the two strands pushed to the right by a bump. -/
theorem exists_isCircleFreeTransversal_mem :
    ∃ S, IsCircleFreeTransversal S ∧ pushedTangle 1 ∈ S 1 1 := by
  obtain ⟨S, hfree, hone, hP⟩ :=
    exists_representatives (pushedTangle 1).carrier (isCircleFree_pushedTangle 1)
  exact ⟨S, ⟨hfree, hone⟩, hP 1 1 _ rfl⟩

/-- Two members of the family that lie in one connected component are equal. -/
theorem eq_of_mem_of_mem_connectedComponent {S : ∀ m n : ℕ, Set (FlatTangle m n)}
    (h : IsCircleFreeTransversal S) {b b' : FlatTangle m n} (hb : b ∈ S m n) (hb' : b' ∈ S m n)
    (hc : b' ∈ connectedComponent b) : b = b' :=
  (h.2 m n b (h.1 m n b hb)).unique ⟨hb, mem_connectedComponent⟩ ⟨hb', hc⟩

/-- Every member of the family lies in a connected component made up of flat tangles without
circles. -/
theorem isCircleFree_of_mem_connectedComponent_of_mem {S : ∀ m n : ℕ, Set (FlatTangle m n)}
    (h : IsCircleFreeTransversal S) {b T : FlatTangle m n} (hb : b ∈ S m n)
    (hT : T ∈ connectedComponent b) : HasNoCircles T.carrier :=
  isCircleFree_of_mem_connectedComponent (h.1 m n b hb) hT

/-- Non-example: the round circle is not a member of the family. -/
theorem roundCircle_notMem {S : ∀ m n : ℕ, Set (FlatTangle m n)}
    (h : IsCircleFreeTransversal S) : roundCircle ∉ S 0 0 :=
  fun hc => not_isCircleFree_roundCircle (h.1 0 0 _ hc)

/-- Value: the only member of the family without end points is the empty flat tangle. -/
theorem eq_singleton_emptyTangle {S : ∀ m n : ℕ, Set (FlatTangle m n)}
    (h : IsCircleFreeTransversal S) : S 0 0 = {emptyTangle} := by
  ext T
  constructor
  · intro hT
    exact eq_emptyTangle_of_isCircleFree T (h.1 0 0 T hT)
  · rintro rfl
    obtain ⟨b, ⟨hb, -⟩, -⟩ := h.2 0 0 emptyTangle isCircleFree_emptyTangle
    rwa [← eq_emptyTangle_of_isCircleFree b (h.1 0 0 b hb)]

/-- Non-example: the family of all flat tangles without circles has two members in one
component, the straight strands and the strands with a bump. -/
theorem not_isCircleFreeTransversal_setOf_isCircleFree :
    ¬ IsCircleFreeTransversal fun m n => {T : FlatTangle m n | HasNoCircles T.carrier} :=
  fun h => pushedTangle_zero_ne_one (eq_of_mem_of_mem_connectedComponent h
    (isCircleFree_pushedTangle 0) (isCircleFree_pushedTangle 1)
    (pushedTangle_mem_connectedComponent 0 1))

/-- Non-example: the empty family misses the component of the straight strands. -/
theorem not_isCircleFreeTransversal_empty :
    ¬ IsCircleFreeTransversal fun m n => (∅ : Set (FlatTangle m n)) := fun h => by
  obtain ⟨b, ⟨hb, -⟩, -⟩ := h.2 1 1 (pushedTangle 0) (isCircleFree_pushedTangle 0)
  exact hb

/-! ### Stability under the flip -/

/-- Example: the family of all flat tangles without circles is stable under the flip. -/
theorem isFlipStable_setOf_isCircleFree :
    IsFlipStable fun m n => {T : FlatTangle m n | HasNoCircles T.carrier} := by
  intro m n
  ext X
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    have hF := isFlatTangle_flip_and_isCircleFree_iff T.isFlatTangle
    exact ⟨⟨flip T.carrier, hF.1⟩, hF.2.2 hT, rfl⟩
  · rintro ⟨T', hT', rfl⟩
    have hF := isFlatTangle_flip_and_isCircleFree_iff T'.isFlatTangle
    exact ⟨flip T'.carrier, ⟨⟨flip T'.carrier, hF.1⟩, hF.2.2 hT', rfl⟩,
      FlatTangleFlipSanity.flip_flip _⟩

/-- Degenerate case: the empty family is stable under the flip. -/
theorem isFlipStable_empty : IsFlipStable fun m n => (∅ : Set (FlatTangle m n)) := by
  intro m n
  simp

/-- Non-example: the family whose only member is a cap is not stable under the flip, since the
flip of the cap, a cup, is not a member. -/
theorem not_isFlipStable_cap :
    ¬ IsFlipStable fun m n =>
      {T : FlatTangle m n | T.carrier = FlatTangleEmbeddingSanity.capPicture} := fun h => by
  have h1 : flip FlatTangleEmbeddingSanity.capPicture ∈
      flip '' ((fun b : FlatTangle 0 1 => b.carrier) ''
        {T : FlatTangle 0 1 | T.carrier = FlatTangleEmbeddingSanity.capPicture}) :=
    ⟨_, ⟨⟨_, FlatTangleEmbeddingSanity.isFlatTangle_capPicture⟩, rfl, rfl⟩, rfl⟩
  rw [h 0 1] at h1
  obtain ⟨T, hT, -⟩ := h1
  exact FlatTangleEmbeddingSanity.not_isFlatTangle_one_zero_capPicture (hT ▸ T.isFlatTangle)

/-- Non-example: the family whose only member is the two strands with a bump in the lower half of
the strip is not stable under the flip, since the flip moves the bump to the upper half. -/
theorem not_isFlipStable_pushedTangle :
    ¬ IsFlipStable fun m n =>
      {T : FlatTangle m n | m = 1 ∧ n = 1 ∧ T.carrier = (pushedTangle 1).carrier} := fun h => by
  have h1 : flip (pushedTangle 1).carrier ∈ flip '' ((fun b : FlatTangle 1 1 => b.carrier) ''
      {T : FlatTangle 1 1 | 1 = 1 ∧ 1 = 1 ∧ T.carrier = (pushedTangle 1).carrier}) :=
    ⟨_, ⟨pushedTangle 1, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩
  rw [h 1 1] at h1
  obtain ⟨T, ⟨-, -, hT⟩, hT'⟩ := h1
  exact flip_carrier_pushedTangle_one_ne (hT'.symm.trans hT)

/-- In a family stable under the flip, a flat `(n, m)`-tangle is a member exactly when it is the
flip of a member among the flat `(m, n)`-tangles. -/
theorem mem_iff_exists_flip {S : ∀ m n : ℕ, Set (FlatTangle m n)} (h : IsFlipStable S)
    (T' : FlatTangle n m) : T' ∈ S n m ↔ ∃ T ∈ S m n, T'.carrier = flip T.carrier := by
  constructor
  · intro hT'
    have h1 : T'.carrier ∈ (fun b : FlatTangle n m => b.carrier) '' S n m := ⟨T', hT', rfl⟩
    rw [← h m n] at h1
    obtain ⟨_, ⟨T, hT, rfl⟩, hX⟩ := h1
    exact ⟨T, hT, hX.symm⟩
  · rintro ⟨T, hT, hX⟩
    have h1 : T'.carrier ∈ flip '' ((fun b : FlatTangle m n => b.carrier) '' S m n) :=
      ⟨_, ⟨T, hT, rfl⟩, hX.symm⟩
    rw [h m n] at h1
    obtain ⟨T'', hT'', hX'⟩ := h1
    rwa [← FlatTangle.ext hX']

/-! ### Choices of base points -/

/-- Two base points in one connected component are equal: there is one base point for each
circle-free component. -/
theorem eq_of_mem_connectedComponent (B : BasePoints) {b b' : FlatTangle m n}
    (hb : b ∈ B.points m n) (hb' : b' ∈ B.points m n) (hc : b' ∈ connectedComponent b) :
    b = b' :=
  eq_of_mem_of_mem_connectedComponent B.isCircleFreeTransversal hb hb' hc

/-- The connected component of a flat tangle without circles contains a base point, which has no
circles. -/
theorem exists_mem_points_connectedComponent (B : BasePoints) (T : FlatTangle m n)
    (hT : HasNoCircles T.carrier) :
    ∃ b ∈ B.points m n, b ∈ connectedComponent T ∧ HasNoCircles b.carrier := by
  obtain ⟨b, ⟨hb, hbT⟩, -⟩ := B.isCircleFreeTransversal.2 m n T hT
  exact ⟨b, hb, hbT, B.isCircleFreeTransversal.1 m n b hb⟩

/-- The flip maps the base points onto the base points: a flat `(n, m)`-tangle is a base point
exactly when it is the flip of a base point among the flat `(m, n)`-tangles. -/
theorem mem_points_iff_exists_flip (B : BasePoints) (T' : FlatTangle n m) :
    T' ∈ B.points n m ↔ ∃ T ∈ B.points m n, T'.carrier = flip T.carrier :=
  mem_iff_exists_flip B.isFlipStable T'

/-- Value: the only base point without end points is the empty flat tangle. -/
theorem points_zero_zero (B : BasePoints) : B.points 0 0 = {emptyTangle} :=
  eq_singleton_emptyTangle B.isCircleFreeTransversal

/-- **Value: there are as many base points among the flat `(m, n)`-tangles as the Catalan number of
`m + n`.** -/
theorem ncard_points (B : BasePoints) (m n : ℕ) : (B.points m n).ncard = catalan (m + n) :=
  ncard_eq_catalan (B.isCircleFreeTransversal.1 m n) (B.isCircleFreeTransversal.2 m n)

/-- A base point in the connected component of a flat tangle that is symmetric under the flip is
symmetric under the flip. -/
theorem flip_carrier_eq_of_mem_connectedComponent (B : BasePoints) {b T₀ : FlatTangle n n}
    (hb : b ∈ B.points n n) (hT₀ : T₀ ∈ connectedComponent b)
    (hsym : flip T₀.carrier = T₀.carrier) : flip b.carrier = b.carrier := by
  obtain ⟨W, hWc, hW⟩ := exists_continuous_flip (m := n) (n := n)
  have hWT₀ : W T₀ = T₀ := FlatTangle.ext ((hW T₀).trans hsym)
  have hb₀ : b ∈ connectedComponent T₀ := by
    rw [← connectedComponent_eq hT₀]
    exact mem_connectedComponent
  have h1 : W b ∈ connectedComponent b := by
    rw [connectedComponent_eq hT₀, ← hWT₀]
    exact hWc.image_connectedComponent_subset T₀ ⟨b, hb₀, rfl⟩
  have h2 : W b ∈ B.points n n := (mem_points_iff_exists_flip B (W b)).2 ⟨b, hb, hW b⟩
  rw [← hW b, ← eq_of_mem_connectedComponent B hb h2 h1]

/-- The base point in the connected component of the vertical tangle is symmetric under the
flip. -/
theorem exists_mem_points_flip_carrier_eq (B : BasePoints) (n : ℕ) :
    ∃ b ∈ B.points n n, b ∈ connectedComponent (FlatTangleSpaceSanity.vertTangle n) ∧
      flip b.carrier = b.carrier := by
  obtain ⟨b, hb, hbT, -⟩ := exists_mem_points_connectedComponent B
    (FlatTangleSpaceSanity.vertTangle n) (FlatTangleSanity.isCircleFree_vert n)
  refine ⟨b, hb, hbT, flip_carrier_eq_of_mem_connectedComponent B
    (T₀ := FlatTangleSpaceSanity.vertTangle n) hb ?_ (FlatTangleSanity.flip_vert n)⟩
  rw [← connectedComponent_eq hbT]
  exact mem_connectedComponent

/-- Non-example: the two strands with a bump in the lower half of the strip are not a base point,
for any choice of base points: their component contains the straight strands, which are
symmetric under the flip, and they are not. -/
theorem pushedTangle_one_notMem (B : BasePoints) : pushedTangle 1 ∉ B.points 1 1 := fun h =>
  flip_carrier_pushedTangle_one_ne (flip_carrier_eq_of_mem_connectedComponent B h
    (pushedTangle_mem_connectedComponent 1 0) flip_carrier_pushedTangle_zero)

/-- Non-example: the flat tangles without circles are not the base points of a choice. -/
theorem not_exists_points_eq_setOf_isCircleFree :
    ¬ ∃ B : BasePoints, ∀ m n, B.points m n = {T : FlatTangle m n | HasNoCircles T.carrier} := by
  rintro ⟨B, hB⟩
  have h := B.isCircleFreeTransversal
  rw [show B.points = fun m n => {T : FlatTangle m n | HasNoCircles T.carrier} from
    funext fun m => funext fun n => hB m n] at h
  exact not_isCircleFreeTransversal_setOf_isCircleFree h

/-- Non-example: the set of base points without end points is not empty. -/
theorem points_zero_zero_nonempty (B : BasePoints) : (B.points 0 0).Nonempty := by
  rw [points_zero_zero]
  exact singleton_nonempty _

/-! ### The end points joined by the base points -/

/-- The base point in the component of a flat tangle without circles joins the same marked
points as that tangle: two different marked points lie in one component of the picture of the
base point exactly when they do in the picture of the tangle. -/
theorem exists_mem_points_joins_iff (B : BasePoints) (T : FlatTangle m n)
    (hT : HasNoCircles T.carrier) :
    ∃ b ∈ B.points m n, b ∈ connectedComponent T ∧ ∀ P ∈ markedPoints m n,
      ∀ Q ∈ markedPoints m n, P ≠ Q →
        (Q ∈ connectedComponentIn b.carrier P ↔ Q ∈ connectedComponentIn T.carrier P) := by
  obtain ⟨b, hb, hbT, -⟩ := exists_mem_points_connectedComponent B T hT
  exact ⟨b, hb, hbT, fun P hP Q hQ hPQ =>
    mem_connectedComponentIn_iff_of_mem_connectedComponent hP hQ hPQ hbT⟩

/-- Value: a flat tangle in the component of the vertical tangle, such as the base point chosen
there, joins each bottom end point to
the top end point above it. -/
theorem top_mem_connectedComponentIn_of_mem_connectedComponent_vert
    {b : FlatTangle n n}
    (hc : b ∈ connectedComponent (FlatTangleSpaceSanity.vertTangle n)) {k : ℕ} (hk : k < 2 * n) :
    ((k : ℝ) + 1, (1 : ℝ)) ∈ connectedComponentIn b.carrier ((k : ℝ) + 1, (0 : ℝ)) := by
  rw [mem_connectedComponentIn_iff_of_mem_connectedComponent ⟨k, Or.inl ⟨hk, rfl⟩⟩
    ⟨k, Or.inr ⟨hk, rfl⟩⟩ (FlatTangleCircleRemovalSanity.zero_ne_one_snd _ _) hc]
  exact (isPreconnected_Icc.image (fun s : ℝ => ((k : ℝ) + 1, s))
    (by fun_prop)).subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    (fun x hx => mem_iUnion.2 ⟨⟨k, hk⟩, hx⟩) ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩

/-- Value: with two end points on each line a family with exactly one point in each circle-free
component has a member in which the two bottom end points are joined and a member in which they
are not, so it has at least two members. -/
theorem exists_mem_joined_and_mem_not_joined {S : ∀ m n : ℕ, Set (FlatTangle m n)}
    (h : IsCircleFreeTransversal S) :
    ∃ b ∈ S 1 1, ∃ b' ∈ S 1 1,
      ((2 : ℝ), (0 : ℝ)) ∈ connectedComponentIn b.carrier ((1 : ℝ), (0 : ℝ)) ∧
        ((2 : ℝ), (0 : ℝ)) ∉ connectedComponentIn b'.carrier ((1 : ℝ), (0 : ℝ)) ∧ b ≠ b' := by
  have hfree : HasNoCircles FlatTangleCircleRemovalSanity.turnBack.carrier :=
    (FlatTangleCircleRemovalSanity.withoutCircles_eq_self_iff _).1
      FlatTangleCircleRemovalSanity.withoutCircles_turnBack
  obtain ⟨b, ⟨hb, hbc⟩, -⟩ := h.2 1 1 _ hfree
  obtain ⟨b', ⟨hb', hbc'⟩, -⟩ := h.2 1 1 (bumpedStrands 1 le_rfl)
    (sep_boundary_carrier_bumpedStrands 1 le_rfl)
  have h1 := (mem_connectedComponentIn_iff_of_mem_connectedComponent
    FlatTangleCircleRemovalSanity.one_zero_mem_markedPoints
    FlatTangleCircleRemovalSanity.two_zero_mem_markedPoints
    FlatTangleCircleRemovalSanity.one_zero_ne_two_zero hbc).2
      FlatTangleCircleRemovalSanity.two_zero_mem_connectedComponentIn_turnBack
  have h2 : ((2 : ℝ), (0 : ℝ)) ∉ connectedComponentIn b'.carrier ((1 : ℝ), (0 : ℝ)) := fun h' =>
    FlatTangleCircleRemovalSanity.two_zero_notMem_connectedComponentIn_bumpedStrands 1 le_rfl
      ((mem_connectedComponentIn_iff_of_mem_connectedComponent
        FlatTangleCircleRemovalSanity.one_zero_mem_markedPoints
        FlatTangleCircleRemovalSanity.two_zero_mem_markedPoints
        FlatTangleCircleRemovalSanity.one_zero_ne_two_zero hbc').1 h')
  exact ⟨b, hb, b', hb', h1, h2, fun he => h2 (he ▸ h1)⟩

/-- With two end points on each line a family with exactly one point in each circle-free
component is not a single point: base points are chosen for each component, not for each pair
of indices. -/
theorem nontrivial_one_one {S : ∀ m n : ℕ, Set (FlatTangle m n)}
    (h : IsCircleFreeTransversal S) : (S 1 1).Nontrivial :=
  let ⟨b, hb, b', hb', _, _, hne⟩ := exists_mem_joined_and_mem_not_joined h
  ⟨b, hb, b', hb', hne⟩

/-- The turn-back symmetric under the flip: the cap in the lower half of the strip, the cup in
the upper half. -/
noncomputable def symmetricTurnBack : FlatTangle 1 1 :=
  ⟨comp (flip FlatTangleEmbeddingSanity.capPicture) FlatTangleEmbeddingSanity.capPicture,
    FlatTangleCompSanity.isFlatTangle_comp_of_zero
      FlatTangleEmbeddingSanity.isFlatTangle_capPicture
      FlatTangleEmbeddingSanity.isFlatTangle_flip_capPicture⟩

/-- Value: both kinds of base point with two end points on each line are symmetric under the
flip: one joins the two bottom end points, the other does not. -/
theorem exists_symmetric_points_one_one (B : BasePoints) :
    ∃ b ∈ B.points 1 1, ∃ b' ∈ B.points 1 1, flip b.carrier = b.carrier ∧
      flip b'.carrier = b'.carrier ∧
      ((2 : ℝ), (0 : ℝ)) ∈ connectedComponentIn b.carrier ((1 : ℝ), (0 : ℝ)) ∧
      ((1 : ℝ), (1 : ℝ)) ∈ connectedComponentIn b'.carrier ((1 : ℝ), (0 : ℝ)) := by
  have hfree : HasNoCircles symmetricTurnBack.carrier := by
    show discardCircles (comp (flip FlatTangleEmbeddingSanity.capPicture)
      FlatTangleEmbeddingSanity.capPicture) = _
    rw [FlatTangleRemoveCirclesSanity.removeCircles_comp_of_zero
        FlatTangleEmbeddingSanity.isFlatTangle_capPicture
        FlatTangleEmbeddingSanity.isFlatTangle_flip_capPicture,
      show discardCircles FlatTangleEmbeddingSanity.capPicture = _ from
        FlatTangleEmbeddingSanity.isCircleFree_capPicture,
      show discardCircles (flip FlatTangleEmbeddingSanity.capPicture) = _ from
        (FlatTangleEmbeddingSanity.isCircleFree_flip_iff
          FlatTangleEmbeddingSanity.isFlatTangle_capPicture).2
          FlatTangleEmbeddingSanity.isCircleFree_capPicture]
    rfl
  have hsym : flip symmetricTurnBack.carrier = symmetricTurnBack.carrier := by
    show flip (comp _ _) = comp _ _
    rw [FlatTangleCompSanity.flip_comp, FlatTangleFlipSanity.flip_flip]
  have hjoin : ((2 : ℝ), (0 : ℝ)) ∈
      connectedComponentIn symmetricTurnBack.carrier ((1 : ℝ), (0 : ℝ)) := by
    obtain ⟨-, hends, -⟩ := FlatTangleEmbeddingSanity.toMaps_capEmbedding
    obtain ⟨he0, he1⟩ := hends (0 : Fin 1)
    have h0 : FlatTangleEmbeddingSanity.capArc 0 = ((1 : ℝ), (0 : ℝ)) := he0
    have h1 : FlatTangleEmbeddingSanity.capArc 1 = ((2 : ℝ), (0 : ℝ)) := he1
    have hcap : Continuous FlatTangleEmbeddingSanity.capArc :=
      (FlatTangleEmbeddingSanity.capEmbedding.smooth_arc (0 : Fin 1)).continuous
    refine (isPreconnected_Icc.image
      (fun s => ((FlatTangleEmbeddingSanity.capArc s).1,
        (FlatTangleEmbeddingSanity.capArc s).2 / 2))
      ((continuous_fst.comp hcap).prodMk
        ((continuous_snd.comp hcap).div_const 2)).continuousOn).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, by simp [h0]⟩ ?_
      ⟨1, right_mem_Icc.2 zero_le_one, by simp [h1]⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Or.inl ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨b, hb, hbT, -⟩ := exists_mem_points_connectedComponent B symmetricTurnBack hfree
  obtain ⟨b', hb', hbT', hsym'⟩ := exists_mem_points_flip_carrier_eq B 1
  refine ⟨b, hb, b', hb', flip_carrier_eq_of_mem_connectedComponent B hb
    (by rw [← connectedComponent_eq hbT]; exact mem_connectedComponent) hsym, hsym',
    (mem_connectedComponentIn_iff_of_mem_connectedComponent
      FlatTangleCircleRemovalSanity.one_zero_mem_markedPoints
      FlatTangleCircleRemovalSanity.two_zero_mem_markedPoints
      FlatTangleCircleRemovalSanity.one_zero_ne_two_zero hbT).2 hjoin, ?_⟩
  have h := top_mem_connectedComponentIn_of_mem_connectedComponent_vert hbT'
    (k := 0) (by norm_num)
  simpa using h

/-! ### A choice compatible with the flip for different indices -/

/-- Example: there is a family with exactly one point in each circle-free component which the
flip carries onto itself for every pair of different indices and which holds the cap and its
flip, the cup. -/
theorem exists_isCircleFreeTransversal_flip_of_ne :
    ∃ S, IsCircleFreeTransversal S ∧
      (∀ m n, m ≠ n → flip '' ((fun b : FlatTangle m n => b.carrier) '' S m n) =
        (fun b : FlatTangle n m => b.carrier) '' S n m) ∧
      (∀ T : FlatTangle 0 1, T.carrier = FlatTangleEmbeddingSanity.capPicture → T ∈ S 0 1) ∧
      ∀ T : FlatTangle 1 0,
        T.carrier = flip FlatTangleEmbeddingSanity.capPicture → T ∈ S 1 0 := by
  obtain ⟨R, hfree, hone, hcap⟩ := exists_representatives FlatTangleEmbeddingSanity.capPicture
    FlatTangleEmbeddingSanity.isCircleFree_capPicture
  let S : ∀ m n : ℕ, Set (FlatTangle m n) := fun m n =>
    if m ≤ n then R m n else {T | ∃ U ∈ R n m, T.carrier = flip U.carrier}
  have hS : ∀ {m n}, m ≤ n → S m n = R m n := fun h => if_pos h
  have hS' : ∀ {m n}, ¬ m ≤ n → S m n = {T | ∃ U ∈ R n m, T.carrier = flip U.carrier} :=
    fun h => if_neg h
  have hpic : ∀ {m n}, n < m → (fun b : FlatTangle m n => b.carrier) '' S m n =
      flip '' ((fun b : FlatTangle n m => b.carrier) '' R n m) := by
    intro m n h
    rw [hS' (not_le.2 h)]
    ext X
    constructor
    · rintro ⟨T, ⟨U, hU, he⟩, rfl⟩
      exact ⟨_, ⟨U, hU, rfl⟩, he.symm⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
      exact ⟨⟨flip U.carrier, (isFlatTangle_flip_and_isCircleFree_iff U.isFlatTangle).1⟩,
        ⟨U, hU, rfl⟩, rfl⟩
  refine ⟨S, ⟨fun m n b hb => ?_, fun m n T hT => ?_⟩, fun m n hne => ?_,
    fun T hT => ?_, fun T hT => ?_⟩
  · by_cases h : m ≤ n
    · exact hfree m n b (hS h ▸ hb)
    · rw [hS' h] at hb
      obtain ⟨U, hU, he⟩ := hb
      rw [he]
      exact (isFlatTangle_flip_and_isCircleFree_iff U.isFlatTangle).2.2 (hfree n m U hU)
  · by_cases h : m ≤ n
    · rw [hS h]
      exact hone m n T hT
    · obtain ⟨W, hWc, hW⟩ := exists_continuous_flip (m := n) (n := m)
      obtain ⟨W', hW'c, hW'⟩ := exists_continuous_flip (m := m) (n := n)
      have hWW : ∀ X, W (W' X) = X := fun X =>
        FlatTangle.ext (by rw [hW, hW', FlatTangleFlipSanity.flip_flip])
      have hfreeT : HasNoCircles (W' T).carrier := by
        rw [hW']
        exact (isFlatTangle_flip_and_isCircleFree_iff T.isFlatTangle).2.2 hT
      obtain ⟨s, ⟨hs, hsT⟩, huniq⟩ := hone n m (W' T) hfreeT
      rw [hS' h]
      refine ⟨W s, ⟨⟨s, hs, hW s⟩, ?_⟩, ?_⟩
      · have := hWc.image_connectedComponent_subset (W' T) ⟨s, hsT, rfl⟩
        rwa [hWW] at this
      · rintro y ⟨⟨u, hu, he⟩, hy⟩
        have hy' : W' y = u :=
          FlatTangle.ext (by rw [hW', he, FlatTangleFlipSanity.flip_flip])
        have h1 : u ∈ connectedComponent (W' T) :=
          hy' ▸ hW'c.image_connectedComponent_subset T ⟨y, hy, rfl⟩
        rw [← huniq u ⟨hu, h1⟩, ← hy', hWW]
  · rcases lt_or_gt_of_ne hne with h | h
    · rw [hS h.le, hpic h]
    · rw [hS h.le, hpic h, image_image]
      simp only [FlatTangleFlipSanity.flip_flip, image_id']
  · rw [hS zero_le_one]
    exact hcap 0 1 T hT
  · rw [hS' (by omega)]
    exact ⟨⟨_, FlatTangleEmbeddingSanity.isFlatTangle_capPicture⟩, hcap 0 1 _ rfl, hT⟩

/-! ### Comparison with the sets of base points of the circle-removal map -/

/-- A family has exactly one point in each circle-free component exactly when each of its sets
is a set of base points in the sense of `FlatTangle.IsBasePoints`, the sets to which the
circle-removal map is defined. -/
theorem isCircleFreeTransversal_iff_forall_isBasePoints (S : ∀ m n : ℕ, Set (FlatTangle m n)) :
    IsCircleFreeTransversal S ↔ ∀ m n, IsBasePoints (S m n) := by
  simp only [FlatTangleCircleRemovalSanity.isBasePoints_iff]
  exact ⟨fun h m n => ⟨h.1 m n, h.2 m n⟩, fun h => ⟨fun m n => (h m n).1, fun m n => (h m n).2⟩⟩

/-- The base points among the flat `(m, n)`-tangles are a set of base points in the sense of
`FlatTangle.IsBasePoints`, so a choice of base points has a circle-removal map for all `m`
and `n`. -/
theorem isBasePoints_points (B : BasePoints) (m n : ℕ) : IsBasePoints (B.points m n) :=
  (isCircleFreeTransversal_iff_forall_isBasePoints B.points).1 B.isCircleFreeTransversal m n

/-- The circle-removal map of a choice of base points fixes the base points. -/
theorem circleRemoval_of_mem_points (B : BasePoints) {b : FlatTangle m n}
    (hb : b ∈ B.points m n) :
    (circleRemoval (isBasePoints_points B m n) b : FlatTangle m n) = b :=
  FlatTangleCircleRemovalSanity.circleRemoval_of_mem _ hb

/-- Value: the circle-removal map of a choice of base points sends the round circle to the empty
flat tangle. -/
theorem circleRemoval_roundCircle (B : BasePoints) :
    (circleRemoval (isBasePoints_points B 0 0) roundCircle : FlatTangle 0 0) = emptyTangle := by
  have h := (circleRemoval (isBasePoints_points B 0 0) roundCircle).2
  exact mem_singleton_iff.1 ((points_zero_zero B).subset h)

/-! ### When a choice exists -/

/-- A choice of base points exists exactly when every circle-free component that the flip maps
to itself contains a flat tangle that is symmetric under the flip. -/
theorem nonempty_iff_forall_exists_symmetric :
    Nonempty BasePoints ↔
      ∀ n (T T' : FlatTangle n n), HasNoCircles T.carrier → T' ∈ connectedComponent T →
        T'.carrier = flip T.carrier → ∃ S ∈ connectedComponent T, S.carrier = flip S.carrier := by
  classical
  have hff : ∀ X : Set (ℝ × ℝ), flip (flip X) = X := fun X => by
    simp [flip, image_image]
  have hFF : ∀ A : Set (Set (ℝ × ℝ)), flip '' (flip '' A) = A := fun A => by
    rw [image_image]
    simp [hff]
  have hbot : ∀ a b k : ℕ, ((k : ℝ) + 1, (0 : ℝ)) ∈ markedPoints a b ↔ k < 2 * b := by
    intro a b k
    constructor
    · rintro ⟨k', ⟨hk', he⟩ | ⟨-, he⟩⟩
      · have hk : k = k' := by exact_mod_cast add_right_cancel (Prod.mk.inj he).1
        omega
      · exact absurd (Prod.mk.inj he).2 zero_ne_one
    · intro hk
      exact ⟨k, Or.inl ⟨hk, rfl⟩⟩
  have hmn : ∀ {m n : ℕ} (T T' : FlatTangle m n), T'.carrier = flip T.carrier → m = n := by
    intro m n T T' he
    have h1 := (isFlatTangle_flip_and_isCircleFree_iff T.isFlatTangle).1
    have key : ∀ k : ℕ, k < 2 * n ↔ k < 2 * m := fun k => by
      rw [← hbot m n k, ← hbot n m k,
        ← mem_and_boundary_iff_mem_markedPoints (he ▸ T'.isFlatTangle),
        ← mem_and_boundary_iff_mem_markedPoints h1]
    rcases Nat.lt_trichotomy m n with h | h | h
    · have := key (2 * m)
      omega
    · exact h
    · have := key (2 * n)
      omega
  constructor
  · rintro ⟨B⟩ n T T' hT hT' he
    obtain ⟨b, hb, hbT, -⟩ := exists_mem_points_connectedComponent B T hT
    refine ⟨b, hbT, ?_⟩
    obtain ⟨W, hWc, hW⟩ := exists_continuous_flip (m := n) (n := n)
    have hWT : W T = T' := FlatTangle.ext ((hW T).trans he.symm)
    have h1 : W b ∈ connectedComponent T' := by
      rw [← hWT]
      exact hWc.image_connectedComponent_subset T ⟨b, hbT, rfl⟩
    have h2 : W b ∈ B.points n n := (mem_points_iff_exists_flip B (W b)).2 ⟨b, hb, hW b⟩
    have h3 : W b ∈ connectedComponent b := by
      rw [← connectedComponent_eq hT'] at h1
      rwa [← connectedComponent_eq hbT]
    rw [← hW b, ← eq_of_mem_connectedComponent B hb h2 h3]
  · intro H
    let Ast : Set (Set (ℝ × ℝ)) → Set (Set (ℝ × ℝ)) := fun A =>
      Classical.epsilon fun B => B = A ∨ B = flip '' A
    let xst : Set (Set (ℝ × ℝ)) → Set (ℝ × ℝ) := fun A =>
      Classical.epsilon fun X => X ∈ Ast A ∧ (Ast A = flip '' Ast A → X = flip X)
    let ε : Set (Set (ℝ × ℝ)) → Set (ℝ × ℝ) := fun A =>
      if A = Ast A then xst A else flip (xst A)
    have hA : ∀ A, Ast A = A ∨ Ast A = flip '' A := fun A =>
      Classical.epsilon_spec (p := fun B => B = A ∨ B = flip '' A) ⟨A, Or.inl rfl⟩
    have hAs : ∀ A, Ast (flip '' A) = Ast A := fun A => by
      show Classical.epsilon _ = Classical.epsilon _
      congr 1
      funext B
      rw [hFF]
      exact propext or_comm
    have hx : ∀ A : Set (Set (ℝ × ℝ)), A.Nonempty → (A = flip '' A → ∃ X ∈ A, X = flip X) →
        xst A ∈ Ast A ∧ (Ast A = flip '' Ast A → xst A = flip (xst A)) := by
      intro A ⟨X₀, hX₀⟩ hsym
      apply Classical.epsilon_spec
        (p := fun X => X ∈ Ast A ∧ (Ast A = flip '' Ast A → X = flip X))
      by_cases hinv : A = flip '' A
      · obtain ⟨X, hX, hXs⟩ := hsym hinv
        have hXA : X ∈ Ast A := by
          rcases hA A with h | h
          · rw [h]
            exact hX
          · rw [h, ← hinv]
            exact hX
        exact ⟨X, hXA, fun _ => hXs⟩
      · rcases hA A with h | h
        · refine ⟨X₀, (congrArg (X₀ ∈ ·) h).mpr hX₀, fun h' => absurd ?_ hinv⟩
          rwa [h] at h'
        · refine ⟨flip X₀, by rw [h]; exact mem_image_of_mem _ hX₀, fun h' => absurd ?_ hinv⟩
          rw [h, hFF] at h'
          exact h'.symm
    have hmemε : ∀ A : Set (Set (ℝ × ℝ)), A.Nonempty → (A = flip '' A → ∃ X ∈ A, X = flip X) →
        ε A ∈ A := by
      intro A hne hsym
      have hxA := (hx A hne hsym).1
      by_cases h : A = Ast A
      · simp only [ε, if_pos h]
        exact (congrArg (xst A ∈ ·) h).mpr hxA
      · simp only [ε, if_neg h]
        have h' : Ast A = flip '' A := (hA A).resolve_left (Ne.symm h)
        rw [h'] at hxA
        have := mem_image_of_mem flip hxA
        rwa [hFF] at this
    have hflipε : ∀ A : Set (Set (ℝ × ℝ)), A.Nonempty → (A = flip '' A → ∃ X ∈ A, X = flip X) →
        ε (flip '' A) = flip (ε A) := by
      intro A hne hsym
      have hxs := (hx A hne hsym).2
      have hxf : xst (flip '' A) = xst A := by
        simp only [xst, hAs]
      by_cases h1 : A = Ast A
      · by_cases h2 : flip '' A = Ast (flip '' A)
        · simp only [ε, if_pos h1, if_pos h2, hxf]
          apply hxs
          rw [hAs] at h2
          rw [← h1]
          exact h1.trans h2.symm
        · simp only [ε, if_pos h1, if_neg h2, hxf]
      · have h' : Ast A = flip '' A := (hA A).resolve_left (Ne.symm h1)
        have h2 : flip '' A = Ast (flip '' A) := by rw [hAs, h']
        simp only [ε, if_neg h1, if_pos h2, hxf, hff]
    let K : ∀ {m n : ℕ}, FlatTangle m n → Set (Set (ℝ × ℝ)) := fun T =>
      (fun S => S.carrier) '' connectedComponent T
    have hK : ∀ {m n : ℕ} (T : FlatTangle m n) (T' : FlatTangle n m),
        T'.carrier = flip T.carrier → K T' = flip '' K T := by
      intro m n T T' he
      obtain ⟨W, hWc, hW⟩ := exists_continuous_flip (m := m) (n := n)
      obtain ⟨W', hW'c, hW'⟩ := exists_continuous_flip (m := n) (n := m)
      ext X
      constructor
      · rintro ⟨S, hS, rfl⟩
        have hT : W' T' = T := FlatTangle.ext (by rw [hW', he, hff])
        refine ⟨(W' S).carrier, ⟨W' S, ?_, rfl⟩, ?_⟩
        · rw [← hT]
          exact hW'c.image_connectedComponent_subset T' ⟨S, hS, rfl⟩
        · rw [hW', hff]
      · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
        have hT : W T = T' := FlatTangle.ext (by rw [hW, he])
        refine ⟨W S, ?_, hW S⟩
        rw [← hT]
        exact hWc.image_connectedComponent_subset T ⟨S, hS, rfl⟩
    have hgood : ∀ {m n : ℕ} (T : FlatTangle m n), HasNoCircles T.carrier →
        (K T).Nonempty ∧ (K T = flip '' K T → ∃ X ∈ K T, X = flip X) := by
      intro m n T hT
      refine ⟨⟨T.carrier, T, mem_connectedComponent, rfl⟩, fun hinv => ?_⟩
      have hmem : flip T.carrier ∈ K T := by
        rw [hinv]
        exact mem_image_of_mem _ ⟨T, mem_connectedComponent, rfl⟩
      obtain ⟨T', hT', he⟩ := hmem
      obtain rfl := hmn T T' he
      obtain ⟨S, hS, hSs⟩ := H _ T T' hT hT' he
      exact ⟨S.carrier, ⟨S, hS, rfl⟩, hSs⟩
    have hmem : ∀ {m n : ℕ} (T : FlatTangle m n), HasNoCircles T.carrier →
        ∃ S ∈ connectedComponent T, S.carrier = ε (K T) := fun T hT =>
      hmemε _ (hgood T hT).1 (hgood T hT).2
    have hflat : ∀ {m n : ℕ} (T : FlatTangle m n), HasNoCircles T.carrier →
        IsFlatTangle m n (ε (K T)) := fun T hT => by
      obtain ⟨S, -, hS⟩ := hmem T hT
      exact hS ▸ S.isFlatTangle
    let r : ∀ {m n : ℕ}, FlatTangle m n → FlatTangle m n := fun T =>
      if h : HasNoCircles T.carrier then ⟨ε (K T), hflat T h⟩ else T
    have hr : ∀ {m n : ℕ} (T : FlatTangle m n) (h : HasNoCircles T.carrier),
        (r T).carrier = ε (K T) := fun T h => by
      simp only [r, dif_pos h]
    have hrflip : ∀ {m n : ℕ} (T : FlatTangle m n) (T' : FlatTangle n m),
        HasNoCircles T.carrier → T'.carrier = flip T.carrier →
          HasNoCircles T'.carrier ∧ flip (r T).carrier = (r T').carrier := fun {m n} T T' h he => by
      have h' : HasNoCircles T'.carrier := by
        rw [he]
        exact (isFlatTangle_flip_and_isCircleFree_iff T.isFlatTangle).2.2 h
      refine ⟨h', ?_⟩
      rw [hr T' h', hr T h, hK T T' he]
      exact (hflipε _ (hgood T h).1 (hgood T h).2).symm
    have hrmem : ∀ {m n : ℕ} (T : FlatTangle m n), HasNoCircles T.carrier →
        r T ∈ connectedComponent T := fun T h => by
      obtain ⟨S, hS, hSe⟩ := hmem T h
      exact (FlatTangle.ext (by rw [hr T h, hSe]) : r T = S) ▸ hS
    refine ⟨⟨fun m n => r '' {T : FlatTangle m n | HasNoCircles T.carrier}, ⟨?_, ?_⟩, ?_⟩⟩
    · rintro m n _ ⟨T, hT, rfl⟩
      exact isCircleFree_of_mem_connectedComponent hT (hrmem T hT)
    · intro m n T hT
      refine ⟨r T, ⟨⟨T, hT, rfl⟩, hrmem T hT⟩, ?_⟩
      rintro _ ⟨⟨T', hT', rfl⟩, hc⟩
      refine FlatTangle.ext ?_
      rw [hr T' hT', hr T hT]
      congr 1
      show (fun S => S.carrier) '' connectedComponent T' =
        (fun S => S.carrier) '' connectedComponent T
      rw [connectedComponent_eq (hrmem T' hT'), ← connectedComponent_eq hc]
    · intro m n
      ext X
      constructor
      · rintro ⟨_, ⟨_, ⟨T, hT, rfl⟩, rfl⟩, rfl⟩
        let T' : FlatTangle n m :=
          ⟨flip T.carrier, (isFlatTangle_flip_and_isCircleFree_iff T.isFlatTangle).1⟩
        have h := hrflip T T' hT rfl
        exact ⟨r T', ⟨T', h.1, rfl⟩, h.2.symm⟩
      · rintro ⟨_, ⟨T', hT', rfl⟩, rfl⟩
        let T : FlatTangle m n :=
          ⟨flip T'.carrier, (isFlatTangle_flip_and_isCircleFree_iff T'.isFlatTangle).1⟩
        have h := hrflip T' T hT' rfl
        refine ⟨(r T).carrier, ⟨r T, ⟨T, h.1, rfl⟩, rfl⟩, ?_⟩
        exact (congrArg flip h.2.symm).trans (hff _)

/-- **Choices of base points exist**: in a component that the flip maps to itself, the composition
of a flat tangle with its flip, without the circles, is symmetric under the flip. -/
theorem nonempty_basePoints : Nonempty BasePoints :=
  nonempty_iff_forall_exists_symmetric.2 fun _ _ _ hT h hflip => exists_flip_eq hT h hflip

/-- Two base points that join the same marked points are equal. -/
theorem eq_of_joins (B : BasePoints) {b b' : FlatTangle m n} (hb : b ∈ B.points m n)
    (hb' : b' ∈ B.points m n) (h : ∀ P ∈ markedPoints m n, ∀ Q ∈ markedPoints m n, P ≠ Q →
      (Q ∈ connectedComponentIn b'.carrier P ↔ Q ∈ connectedComponentIn b.carrier P)) : b = b' :=
  eq_of_mem_connectedComponent B hb hb' (mem_connectedComponent_of_joins
    (B.isCircleFreeTransversal.1 m n b hb) (B.isCircleFreeTransversal.1 m n b' hb') h)

end FlatTangle.BasePointsSanity
