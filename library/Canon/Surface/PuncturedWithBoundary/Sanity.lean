/-
Tests for punctured surfaces with boundary in the sense of Bonahon and Wong.
-/
import Canon.Lemmas.Surface.PuncturedBorderedSum
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Surface.PuncturedBordered.Sanity
import Canon.Surface.PuncturedWithBoundary
import Canon.Surface.PuncturedWithBoundary.Witnesses.Models

/-!
# Tests for `Surface.IsPuncturedWithBoundary`

The first part links the notion with the punctured bordered surfaces of Lê, shows that the
numbers `g` and `p` of the definition are determined by the surface, and gives the definition of
Bonahon and Wong back for a surface written as a compact surface minus finitely many points: if
the compact surface has genus `g` and `k` boundary circles and `q` of the punctures lie in its
interior, the condition on the Euler characteristic reads `2 - 2 g - k - q < d / 2`.  The notion
is carried along orientation-preserving diffeomorphisms and by reversing the orientation.

The second part tests the closed disc minus finitely many points.  With three punctures on the
boundary circle it is always a punctured surface with boundary: the ideal triangle is one.  With
two or with one puncture on the circle it is one exactly when there is a puncture in the
interior: the ideal bigon and the ideal monogon are not, because their Euler characteristic `1`
is not less than `2 / 2`, respectively `1 / 2`, and the once-punctured monogon is.  The closed
disc, and the closed disc minus its centre, are not.

The third part tests surfaces without boundary and disconnected surfaces: the once-punctured
torus is a punctured surface with boundary, the torus is not, and no disjoint union of two
non-empty surfaces is.
-/

namespace Surface.PuncturedWithBoundarySanity

open scoped Manifold ContDiff
open Set Manifold

universe u

section General

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- Link with the punctured bordered surfaces of Lê: a punctured surface with boundary is a
compact oriented surface minus finitely many points, at least one of them in all and on each
boundary circle. -/
theorem isPuncturedBordered_of_isPuncturedWithBoundary (h : IsPuncturedWithBoundary o) :
    IsPuncturedBordered o :=
  h.1

/-- The numbers of the definition are determined by the surface: whenever the interior of a
punctured surface with boundary is a closed surface of genus `g` minus `p` points, the
inequality of the definition holds for these `g` and `p`. -/
theorem lt_numBoundaryComponents_of_isPuncturedWithBoundary (h : IsPuncturedWithBoundary o)
    {g p : ℕ} (hgp : IsOfType ↥((𝓡∂ 2).interior S) g 0 p) :
    2 - 2 * (g : ℚ) - p < numBoundaryComponents S / 2 := by
  obtain ⟨-, -, g', p', h', hlt⟩ := h
  obtain ⟨rfl, -, rfl⟩ := h'.type_unique hgp
  exact hlt

/-- For a surface whose interior is a closed surface of genus `g` minus `p` points, the notion
says: a punctured bordered surface with `2 - 2 g - p < d / 2`.  Such a surface is connected. -/
theorem isPuncturedWithBoundary_iff_of_isOfType_interior {g p : ℕ}
    (hgp : IsOfType ↥((𝓡∂ 2).interior S) g 0 p) :
    IsPuncturedWithBoundary o ↔
      IsPuncturedBordered o ∧ 2 - 2 * (g : ℚ) - p < numBoundaryComponents S / 2 :=
  ⟨fun h => ⟨h.1, lt_numBoundaryComponents_of_isPuncturedWithBoundary h hgp⟩,
    fun h => ⟨h.1, connectedSpace_of_isOfType_interior hgp, g, p, hgp, h.2⟩⟩

/-- **The definition of Bonahon and Wong.**  Let `K` be a compact oriented surface of genus `g`
with `k` boundary circles and `P` a finite non-empty set of points of `K`, and let the oriented
surface `S` be the complement of `P` in `K`, through an orientation-preserving diffeomorphism of
`S` onto `K ∖ P`.  Then `S` is a punctured surface with boundary if and only if every connected
component of the boundary of `K` contains a point of `P` and `2 - 2 g - k - q < d / 2`, where
`q` is the number of points of `P` in the interior of `K` and `d` the number of boundary
components of `S`: the Euler characteristic of `S` is `2 - 2 g - k - q`, that of `K` minus the
number of punctures in the interior. -/
theorem isPuncturedWithBoundary_iff_of_diffeomorph {K : Type u} [TopologicalSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K] [CompactSpace K] [T2Space K]
    {oK : Manifold.Orientation (𝓡∂ 2) K} {g k : ℕ} (hK : IsOfType K g k 0) {P : Set K}
    (hP : P.Finite) (hP' : P.Nonempty) {U : TopologicalSpace.Opens K} (hU : (U : Set K) = Pᶜ)
    (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U) (ho : o.Preserves oK fun x => (e x : K)) :
    IsPuncturedWithBoundary o ↔
      (∀ y ∈ (𝓡∂ 2).boundary K,
          (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty) ∧
        2 - 2 * (g : ℚ) - k - (P ∩ (𝓡∂ 2).interior K).ncard < numBoundaryComponents S / 2 := by
  have h1 : IsOfType ↥((𝓡∂ 2).interior S) g 0 (k + (P ∩ (𝓡∂ 2).interior K).ncard) :=
    isOfType_interior_congr e.toHomeomorph.symm
      (PuncturedModels.isOfType_interior_opens hK hP U hU)
  rw [isPuncturedWithBoundary_iff_of_isOfType_interior h1,
    PuncturedBorderedSanity.isPuncturedBordered_iff_of_diffeomorph hP hP' hU e ho]
  have h2 : (2 : ℚ) - 2 * (g : ℚ) - ((k + (P ∩ (𝓡∂ 2).interior K).ncard : ℕ) : ℚ) =
      2 - 2 * (g : ℚ) - k - (P ∩ (𝓡∂ 2).interior K).ncard := by
    push_cast
    ring
  rw [h2]

/-- A punctured surface with boundary is connected. -/
theorem connectedSpace_of_isPuncturedWithBoundary (h : IsPuncturedWithBoundary o) :
    ConnectedSpace S :=
  h.2.1

/-- No compact surface is a punctured surface with boundary: at least one point is removed. -/
theorem not_isPuncturedWithBoundary_of_compactSpace [CompactSpace S] :
    ¬ IsPuncturedWithBoundary o := fun h =>
  PuncturedBorderedSanity.not_isPuncturedBordered_of_compactSpace h.1

/-- A punctured surface with boundary that has no boundary has negative Euler characteristic:
the sphere minus one or two points and the torus are excluded. -/
theorem euler_neg_of_isPuncturedWithBoundary (h : IsPuncturedWithBoundary o)
    (hd : numBoundaryComponents S = 0) {g p : ℕ} (hgp : IsOfType ↥((𝓡∂ 2).interior S) g 0 p) :
    2 - 2 * (g : ℚ) - p < 0 := by
  have h1 := lt_numBoundaryComponents_of_isPuncturedWithBoundary h hgp
  rw [hd] at h1
  simpa using h1

/-- The notion does not depend on which of its orientations the surface carries. -/
theorem isPuncturedWithBoundary_neg (h : IsPuncturedWithBoundary o) :
    IsPuncturedWithBoundary (-o) :=
  ⟨PuncturedBorderedSanity.isPuncturedBordered_neg h.1, h.2⟩

/-- The notion is carried along orientation-preserving diffeomorphisms. -/
theorem isPuncturedWithBoundary_of_diffeomorph {S' : Type u} [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
    {o' : Manifold.Orientation (𝓡∂ 2) S'} (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') (he : o.Preserves o' e)
    (h : IsPuncturedWithBoundary o) : IsPuncturedWithBoundary o' := by
  obtain ⟨h1, h2, g, p, h3, h4⟩ := h
  refine ⟨PuncturedBorderedSanity.isPuncturedBordered_of_diffeomorph e he h1,
    e.toHomeomorph.surjective.connectedSpace e.toHomeomorph.continuous, g, p,
    isOfType_interior_congr e.toHomeomorph h3, ?_⟩
  rw [← numBoundaryComponents_congr e.toHomeomorph]
  exact h4

end General

/-! ### The closed disc minus finitely many points -/

section ClosedBall

variable {P : Set (ClosedBall 2)}

/-- **Ideal triangles.**  The closed disc minus a finite set of points, exactly three of which
lie on the boundary circle, is a punctured surface with boundary, whatever the number `q` of
punctures in the interior: its Euler characteristic is `1 - q` and it has three boundary
edges. -/
theorem isPuncturedWithBoundary_closedBall_compl_of_triangle (hP : P.Finite)
    (hPb : ∀ x : ClosedBall 2, ‖x.val‖ = 1 → (x ∈ P ↔ x.val = EuclideanSpace.single 0 1 ∨
      x.val = EuclideanSpace.single 1 1 ∨ x.val = -EuclideanSpace.single 0 1)) :
    IsPuncturedWithBoundary ((ClosedBall.orientation 2).restrictOpens
      ⟨Pᶜ, hP.isClosed.isOpen_compl⟩) := by
  have hp : ClosedBall.mk (EuclideanSpace.single 0 1) (by simp) ∈ P :=
    (hPb _ (by simp)).2 (Or.inl rfl)
  refine ⟨PuncturedModels.isPuncturedBordered_closedBall_compl hP hp (by simp) _ rfl,
    PuncturedModels.connectedSpace_closedBall_compl hP _ rfl, 0, _,
    PuncturedModels.isOfType_interior_closedBall_compl hP _ rfl, ?_⟩
  rw [PuncturedModels.numBoundaryComponents_triangle _ rfl hPb]
  have hq : (0 : ℚ) ≤ {x ∈ P | ‖x.val‖ < 1}.ncard := Nat.cast_nonneg _
  push_cast
  linarith

/-- **Ideal bigons.**  The closed disc minus a finite set of points, exactly two of which lie on
the boundary circle, is a punctured surface with boundary if and only if one of the punctures
lies in the interior: with `q` punctures in the interior the Euler characteristic is `1 - q`,
and there are two boundary edges. -/
theorem isPuncturedWithBoundary_closedBall_compl_bigon_iff (hP : P.Finite)
    (hPb : ∀ x : ClosedBall 2, ‖x.val‖ = 1 → (x ∈ P ↔ x.val = EuclideanSpace.single 0 1 ∨
      x.val = -EuclideanSpace.single 0 1)) :
    IsPuncturedWithBoundary ((ClosedBall.orientation 2).restrictOpens
      ⟨Pᶜ, hP.isClosed.isOpen_compl⟩) ↔ ∃ p ∈ P, ‖p.val‖ < 1 := by
  have hp : ClosedBall.mk (EuclideanSpace.single 0 1) (by simp) ∈ P :=
    (hPb _ (by simp)).2 (Or.inl rfl)
  have hfin : {x ∈ P | ‖x.val‖ < 1}.Finite := hP.subset (sep_subset _ _)
  rw [isPuncturedWithBoundary_iff_of_isOfType_interior
    (PuncturedModels.isOfType_interior_closedBall_compl hP _ rfl),
    PuncturedModels.numBoundaryComponents_bigon _ rfl hPb]
  constructor
  · rintro ⟨-, h⟩
    have hq : {x ∈ P | ‖x.val‖ < 1}.ncard ≠ 0 := by
      intro h0
      rw [h0] at h
      norm_num at h
    obtain ⟨p, hp1, hp2⟩ := nonempty_of_ncard_ne_zero hq
    exact ⟨p, hp1, hp2⟩
  · rintro ⟨p, hp1, hp2⟩
    have hq : (1 : ℚ) ≤ {x ∈ P | ‖x.val‖ < 1}.ncard :=
      Nat.one_le_cast.2 ((ncard_pos hfin).2 ⟨p, hp1, hp2⟩)
    refine ⟨PuncturedModels.isPuncturedBordered_closedBall_compl hP hp (by simp) _ rfl, ?_⟩
    push_cast
    linarith

/-- **Ideal monogons.**  The closed disc minus a finite set of points, exactly one of which lies
on the boundary circle, is a punctured surface with boundary if and only if one of the punctures
lies in the interior. -/
theorem isPuncturedWithBoundary_closedBall_compl_monogon_iff (hP : P.Finite)
    (hPb : ∀ x : ClosedBall 2, ‖x.val‖ = 1 → (x ∈ P ↔ x.val = EuclideanSpace.single 0 1)) :
    IsPuncturedWithBoundary ((ClosedBall.orientation 2).restrictOpens
      ⟨Pᶜ, hP.isClosed.isOpen_compl⟩) ↔ ∃ p ∈ P, ‖p.val‖ < 1 := by
  have hp : ClosedBall.mk (EuclideanSpace.single 0 1) (by simp) ∈ P := (hPb _ (by simp)).2 rfl
  have hfin : {x ∈ P | ‖x.val‖ < 1}.Finite := hP.subset (sep_subset _ _)
  rw [isPuncturedWithBoundary_iff_of_isOfType_interior
    (PuncturedModels.isOfType_interior_closedBall_compl hP _ rfl),
    PuncturedModels.numBoundaryComponents_monogon _ rfl hPb]
  constructor
  · rintro ⟨-, h⟩
    have hq : {x ∈ P | ‖x.val‖ < 1}.ncard ≠ 0 := by
      intro h0
      rw [h0] at h
      norm_num at h
    obtain ⟨p, hp1, hp2⟩ := nonempty_of_ncard_ne_zero hq
    exact ⟨p, hp1, hp2⟩
  · rintro ⟨p, hp1, hp2⟩
    have hq : (1 : ℚ) ≤ {x ∈ P | ‖x.val‖ < 1}.ncard :=
      Nat.one_le_cast.2 ((ncard_pos hfin).2 ⟨p, hp1, hp2⟩)
    refine ⟨PuncturedModels.isPuncturedBordered_closedBall_compl hP hp (by simp) _ rfl, ?_⟩
    push_cast
    linarith

/-- Example.  The ideal triangle, the closed disc minus the three points `(1, 0)`, `(0, 1)` and
`(-1, 0)` of its boundary circle, is a punctured surface with boundary: its Euler characteristic
is `1` and it has three boundary edges, and `1 < 3 / 2`. -/
theorem isPuncturedWithBoundary_idealTriangle :
    IsPuncturedWithBoundary ((ClosedBall.orientation 2).restrictOpens
      ⟨({ClosedBall.mk (EuclideanSpace.single 0 1) (by simp),
            ClosedBall.mk (EuclideanSpace.single 1 1) (by simp),
            ClosedBall.mk (-EuclideanSpace.single 0 1) (by simp)} :
              Set (ClosedBall 2))ᶜ,
          (Set.toFinite _).isClosed.isOpen_compl⟩) :=
  isPuncturedWithBoundary_closedBall_compl_of_triangle (Set.toFinite _) fun x _ => by
    simp [ClosedBall.ext_iff]

/-- Non-example.  The ideal bigon, the closed disc minus the two points `(1, 0)` and `(-1, 0)`
of its boundary circle, is not a punctured surface with boundary, although it is a punctured
bordered surface: its Euler characteristic is `1` and it has two boundary edges, and `1` is not
less than `2 / 2`.  The inequality of the definition is strict. -/
theorem not_isPuncturedWithBoundary_idealBigon :
    ¬ IsPuncturedWithBoundary ((ClosedBall.orientation 2).restrictOpens
      ⟨({ClosedBall.mk (EuclideanSpace.single 0 1) (by simp),
            ClosedBall.mk (-EuclideanSpace.single 0 1) (by simp)} :
              Set (ClosedBall 2))ᶜ,
          (Set.toFinite _).isClosed.isOpen_compl⟩) := by
  rw [isPuncturedWithBoundary_closedBall_compl_bigon_iff (Set.toFinite _) fun x _ => by
    simp [ClosedBall.ext_iff]]
  rintro ⟨p, hp, hlt⟩
  rcases hp with rfl | rfl
  · simp at hlt
  · simp at hlt

/-- Non-example.  The ideal monogon, the closed disc minus the point `(1, 0)` of its boundary
circle, is not a punctured surface with boundary: its Euler characteristic is `1` and it has one
boundary edge. -/
theorem not_isPuncturedWithBoundary_idealMonogon :
    ¬ IsPuncturedWithBoundary ((ClosedBall.orientation 2).restrictOpens
      ⟨({ClosedBall.mk (EuclideanSpace.single 0 1) (by simp)} : Set (ClosedBall 2))ᶜ,
          (Set.toFinite _).isClosed.isOpen_compl⟩) := by
  rw [isPuncturedWithBoundary_closedBall_compl_monogon_iff (Set.toFinite _) fun x _ => by
    simp [ClosedBall.ext_iff]]
  rintro ⟨p, hp, hlt⟩
  rw [mem_singleton_iff.1 hp] at hlt
  simp at hlt

/-- Example.  The once-punctured monogon, the closed disc minus its centre and the point
`(1, 0)` of its boundary circle, is a punctured surface with boundary: the puncture in the
interior lowers the Euler characteristic to `0`, and `0 < 1 / 2`. -/
theorem isPuncturedWithBoundary_puncturedMonogon :
    IsPuncturedWithBoundary ((ClosedBall.orientation 2).restrictOpens
      ⟨({ClosedBall.mk 0 (by simp),
            ClosedBall.mk (EuclideanSpace.single 0 1) (by simp)} : Set (ClosedBall 2))ᶜ,
          (Set.toFinite _).isClosed.isOpen_compl⟩) := by
  rw [isPuncturedWithBoundary_closedBall_compl_monogon_iff (Set.toFinite _) fun x hx => by
    have h0 : x.val ≠ 0 := fun h => by simp [h] at hx
    simp [ClosedBall.ext_iff, h0]]
  exact ⟨ClosedBall.mk 0 (by simp), Or.inl rfl, by simp⟩

/-- Non-example.  The closed disc minus its centre is not a punctured surface with boundary,
although its Euler characteristic `0` is less than half the number `1` of its boundary
components: its boundary circle carries no puncture. -/
theorem not_isPuncturedWithBoundary_puncturedDisc :
    ¬ IsPuncturedWithBoundary ((ClosedBall.orientation 2).restrictOpens
      ⟨({ClosedBall.mk 0 (by simp)} : Set (ClosedBall 2))ᶜ,
          (Set.finite_singleton _).isClosed.isOpen_compl⟩) := fun h =>
  PuncturedBorderedSanity.not_isPuncturedBordered_puncturedDisc h.1

/-- Non-example.  The closed disc, with no point removed, is not a punctured surface with
boundary. -/
theorem not_isPuncturedWithBoundary_closedBall
    (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) : ¬ IsPuncturedWithBoundary o :=
  not_isPuncturedWithBoundary_of_compactSpace

end ClosedBall

/-! ### Surfaces without boundary, and disconnected surfaces -/

/-- Example.  The once-punctured torus, with either orientation of the torus, is a punctured
surface with boundary: it has no boundary, and its Euler characteristic `-1` is negative. -/
theorem isPuncturedWithBoundary_torus_compl_singleton
    (oK : Manifold.Orientation (𝓡∂ 2) TorusOverHalfSpace) (p : TorusOverHalfSpace) :
    IsPuncturedWithBoundary (oK.restrictOpens ⟨{p}ᶜ, isOpen_compl_singleton⟩) := by
  have h3 := isOfType_interior_torus_compl_singleton p ⟨{p}ᶜ, isOpen_compl_singleton⟩ rfl
  refine ⟨PuncturedBorderedSanity.isPuncturedBordered_torus_compl_singleton oK p,
    connectedSpace_of_isOfType_interior h3, 1, 1, h3, ?_⟩
  rw [numBoundaryComponents_opens_of_boundary_eq_empty _ TorusOverHalfSpace.boundary_eq_empty]
  norm_num

/-- Non-example.  The torus, with no point removed, is not a punctured surface with boundary. -/
theorem not_isPuncturedWithBoundary_torus
    (o : Manifold.Orientation (𝓡∂ 2) TorusOverHalfSpace) : ¬ IsPuncturedWithBoundary o :=
  not_isPuncturedWithBoundary_of_compactSpace

/-- Non-example.  A disjoint union of two non-empty surfaces is not a punctured surface with
boundary, whatever its orientation: the compact surface of Bonahon and Wong is connected. -/
theorem not_isPuncturedWithBoundary_sum {S₁ S₂ : Type u} [TopologicalSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂]
    [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂] [Nonempty S₁]
    [Nonempty S₂] (o : Manifold.Orientation (𝓡∂ 2) (S₁ ⊕ S₂)) :
    ¬ IsPuncturedWithBoundary o := by
  intro h
  have hc : ConnectedSpace (S₁ ⊕ S₂) := h.2.1
  have hclopen : IsClopen (range (Sum.inl : S₁ → S₁ ⊕ S₂)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · exact (range_nonempty (Sum.inl : S₁ → S₁ ⊕ S₂)).ne_empty h0
  · obtain ⟨y⟩ := ‹Nonempty S₂›
    have hy : (Sum.inr y : S₁ ⊕ S₂) ∈ range (Sum.inl : S₁ → S₁ ⊕ S₂) := h1 ▸ mem_univ _
    obtain ⟨x, hx⟩ := hy
    exact Sum.inl_ne_inr hx

/-- Two ideal triangles, or any two punctured surfaces with boundary, form a punctured bordered
surface in the sense of Lê, which need not be connected, and do not form a punctured surface
with boundary in the sense of Bonahon and Wong. -/
theorem isPuncturedBordered_sum_and_not_isPuncturedWithBoundary_sum {S₁ S₂ : Type u}
    [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
    [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
    {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o₂ : Manifold.Orientation (𝓡∂ 2) S₂}
    (h₁ : IsPuncturedWithBoundary o₁) (h₂ : IsPuncturedWithBoundary o₂) :
    IsPuncturedBordered (o₁.sum o₂) ∧ ¬ IsPuncturedWithBoundary (o₁.sum o₂) := by
  have : ConnectedSpace S₁ := h₁.2.1
  have : ConnectedSpace S₂ := h₂.2.1
  exact ⟨isPuncturedBordered_sum h₁.1 h₂.1, not_isPuncturedWithBoundary_sum _⟩

end Surface.PuncturedWithBoundarySanity
