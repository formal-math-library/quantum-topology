/-
The closed disc minus finitely many points, as a surface over the half-plane: its interior and
its boundary edges.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Surface.Basic.Witnesses.AllTypes
import Canon.Surface.PuncturedBordered

/-!
# Models of punctured surfaces

The complement of a finite set `P` in a compact surface `K` with charts in the closed half-plane
is an open subset of `K`, hence a surface of the same kind.  This file computes the type of the
interior of such a complement: if `K` has genus `g` and `k` boundary circles and `q` points of
`P` lie in the interior of `K`, the interior of `K ∖ P` is a closed surface of genus `g` minus
`k + q` points, so that the Euler characteristic of `K ∖ P` is `2 - 2 g - k - q`.  It then counts
the boundary edges of the closed disc minus one, two or three points of its boundary circle: the
ideal monogon, the ideal bigon and the ideal triangle have one, two and three boundary edges.

## Main results

* `Surface.IsOfType.setOf_isPlanarAt_compl`, `Surface.IsOfType.interior_of_homeomorph_compl`,
  `Surface.PuncturedModels.isOfType_interior_opens`: the interior of `K ∖ P` has type
  `(g, 0, k + q)`, for `K` of type `(g, k, 0)` and `q` points of `P` in the interior of `K`.
* `Surface.PuncturedModels.isPuncturedBordered_opens`: `K ∖ P` is a punctured bordered surface if
  every component of the boundary of `K` contains a point of `P`.
* `Surface.PuncturedModels.numBoundaryComponents_closedBall_compl`: the boundary edges of the
  closed disc minus points, from a decomposition of the punctured boundary circle into arcs.
* `Surface.PuncturedModels.numBoundaryComponents_triangle`, `numBoundaryComponents_bigon`,
  `numBoundaryComponents_monogon`, `numBoundaryComponents_of_forall_norm_lt`: three, two, one
  boundary edges, and one boundary circle when no puncture lies on the circle.
-/

open Set Metric Manifold

open scoped Manifold ContDiff

universe u

namespace Surface

/-- **The planar points of a compact surface minus finitely many points.**  Let `K` be a surface
of genus `g` with `k` boundary circles and `P` a finite set of points of `K`.  The points of
`K ∖ P` with a neighbourhood homeomorphic to an open subset of the plane form a surface of genus
`g` without boundary and with `k + q` punctures, where `q` is the number of planar points of `K`
in `P`. -/
theorem IsOfType.setOf_isPlanarAt_compl {K : Type*} [TopologicalSpace K] {g k : ℕ}
    (h : IsOfType K g k 0) {P : Set K} (hP : P.Finite) :
    IsOfType {x : ↥(Pᶜ) // IsPlanarAt x} g 0 (k + {x ∈ P | IsPlanarAt x}.ncard) := by
  classical
  have : T2Space K := h.t2Space
  have hQ : {x ∈ P | IsPlanarAt x}.Finite := hP.subset (sep_subset _ _)
  have hV : ∀ x ∈ hQ.toFinset, IsPlanarAt x := fun x hx => ((Finite.mem_toFinset hQ).1 hx).2
  have h1 := (h.compl_finset_of_isPlanarAt hQ.toFinset hV).setOf_isPlanarAt
  rw [zero_add, ← ncard_eq_toFinset_card _ hQ] at h1
  have hopenV : IsOpen {x : K | x ∉ hQ.toFinset} :=
    (hQ.toFinset.finite_toSet.isClosed).isOpen_compl
  have hopenP : IsOpen (Pᶜ : Set K) := hP.isClosed.isOpen_compl
  have hmem : ∀ x : K, x ∉ hQ.toFinset → IsPlanarAt x → x ∈ (Pᶜ : Set K) := fun x hx hpl hxP =>
    hx ((Finite.mem_toFinset hQ).2 ⟨hxP, hpl⟩)
  have hmem' : ∀ x : K, x ∈ (Pᶜ : Set K) → x ∉ hQ.toFinset := fun x hx hxV =>
    hx ((Finite.mem_toFinset hQ).1 hxV).1
  refine h1.of_homeomorph
    { toFun := fun y => ⟨⟨y.1.1, hmem y.1.1 y.1.2
          ((isPlanarAt_subtype_iff hopenV (x := y.1)).2 y.2)⟩,
        (isPlanarAt_subtype_iff hopenP (x := ⟨y.1.1, _⟩)).1
          ((isPlanarAt_subtype_iff hopenV (x := y.1)).2 y.2)⟩
      invFun := fun z => ⟨⟨z.1.1, hmem' z.1.1 z.1.2⟩,
        (isPlanarAt_subtype_iff hopenV (x := ⟨z.1.1, _⟩)).1
          ((isPlanarAt_subtype_iff hopenP (x := z.1)).2 z.2)⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_subtype_val.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_subtype_val.comp continuous_subtype_val }

/-- **The interior of a compact surface minus finitely many points.**  Let `K` be a surface of
genus `g` with `k` boundary circles, `P` a finite set of points of `K`, and `S` a surface with
charts in the closed half-plane which is homeomorphic to `K ∖ P`.  The interior of `S` is a
surface of genus `g` without boundary and with `k + q` punctures, where `q` is the number of
planar points of `K` in `P`. -/
theorem IsOfType.interior_of_homeomorph_compl {K : Type*} [TopologicalSpace K] {g k : ℕ}
    (h : IsOfType K g k 0) {P : Set K} (hP : P.Finite) {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (e : S ≃ₜ ↥(Pᶜ)) :
    IsOfType ↥((𝓡∂ 2).interior S) g 0 (k + {x ∈ P | IsPlanarAt x}.ncard) := by
  have h1 := h.setOf_isPlanarAt_compl hP
  have e1 : {x : S // IsPlanarAt x} ≃ₜ {x : ↥(Pᶜ) // IsPlanarAt x} :=
    e.subtype fun _ => (isPlanarAt_homeomorph_iff e).symm
  exact (h1.of_homeomorph e1.symm).of_homeomorph
    (Homeomorph.setCongr (interior_eq_setOf_isPlanarAt (𝓡∂ 2) (by simp))).symm

end Surface

namespace Surface.PuncturedModels

/-! ### The complement of finitely many points in a compact surface -/

section General

variable {K : Type u} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]

/-- The interior of a surface of type `(g, k, 0)` minus a finite set `P` has type
`(g, 0, k + q)`, where `q` is the number of points of `P` in the interior of the surface. -/
theorem isOfType_interior_opens {g k : ℕ} (h : IsOfType K g k 0) {P : Set K} (hP : P.Finite)
    (U : TopologicalSpace.Opens K) (hU : (U : Set K) = Pᶜ) :
    IsOfType ↥((𝓡∂ 2).interior ↥U) g 0 (k + (P ∩ (𝓡∂ 2).interior K).ncard) := by
  have h1 := h.interior_of_homeomorph_compl hP (S := ↥U) (Homeomorph.setCongr hU)
  have h2 : {x ∈ P | IsPlanarAt x} = P ∩ (𝓡∂ 2).interior K := by
    rw [interior_eq_setOf_isPlanarAt (𝓡∂ 2) (by simp)]
    rfl
  rwa [h2] at h1

/-- A compact Hausdorff oriented surface minus a finite non-empty set of points that meets
every component of its boundary is a punctured bordered surface, with the orientation of the
compact surface. -/
theorem isPuncturedBordered_opens [IsManifold (𝓡∂ 2) ∞ K] [CompactSpace K] [T2Space K]
    (oK : Manifold.Orientation (𝓡∂ 2) K) {P : Set K} (hP : P.Finite) (hP' : P.Nonempty)
    (hb : ∀ y ∈ (𝓡∂ 2).boundary K, (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty)
    (U : TopologicalSpace.Opens K) (hU : (U : Set K) = Pᶜ) :
    IsPuncturedBordered (oK.restrictOpens U) :=
  ⟨K, inferInstance, inferInstance, inferInstance, oK, P, U, Diffeomorph.refl (𝓡∂ 2) _ ∞,
    inferInstance, inferInstance, hP, hP', hb, hU, Orientation.restrictOpens_preserves oK U⟩

end General

/-! ### The closed disc minus finitely many points -/


/-- The closed disc is a surface of genus zero with one boundary circle. -/
theorem isOfType_closedBall : IsOfType (ClosedBall 2) 0 1 0 :=
  isOfType_closedBall_euclidean

/-- The boundary circle of the closed disc is connected. -/
theorem isPreconnected_boundary_closedBall :
    IsPreconnected ((𝓡∂ 2).boundary (ClosedBall 2)) := by
  rw [ClosedBall.boundary_eq, ← ClosedBall.isEmbedding_val.isInducing.isPreconnected_image]
  have himg : ClosedBall.val '' {x : ClosedBall 2 | ‖x.val‖ = 1} =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hv
      have hv' : ‖v‖ = 1 := by simpa using hv
      exact ⟨ClosedBall.mk v hv'.le, hv', rfl⟩
  rw [himg]
  refine isPreconnected_sphere (Module.lt_rank_of_lt_finrank ?_) _ _
  rw [finrank_euclideanSpace_fin]
  norm_num

variable {P : Set (ClosedBall 2)}

/-- The closed disc minus a finite set of points, one of which lies on the boundary circle, is a
punctured bordered surface. -/
theorem isPuncturedBordered_closedBall_compl (hP : P.Finite) {p : ClosedBall 2} (hp : p ∈ P)
    (hp1 : ‖p.val‖ = 1) (U : TopologicalSpace.Opens (ClosedBall 2))
    (hU : (U : Set (ClosedBall 2)) = Pᶜ) :
    IsPuncturedBordered ((ClosedBall.orientation 2).restrictOpens U) := by
  refine isPuncturedBordered_opens _ hP ⟨p, hp⟩ (fun y hy => ?_) U hU
  rw [isPreconnected_boundary_closedBall.connectedComponentIn hy]
  refine ⟨p, ?_, hp⟩
  rw [ClosedBall.boundary_eq]
  exact hp1

/-- The interior of the closed disc minus a finite set `P` is a sphere minus `1 + q` points,
where `q` is the number of points of `P` off the boundary circle. -/
theorem isOfType_interior_closedBall_compl (hP : P.Finite)
    (U : TopologicalSpace.Opens (ClosedBall 2)) (hU : (U : Set (ClosedBall 2)) = Pᶜ) :
    IsOfType ↥((𝓡∂ 2).interior ↥U) 0 0 (1 + {x ∈ P | ‖x.val‖ < 1}.ncard) := by
  have h := isOfType_interior_opens isOfType_closedBall hP U hU
  rwa [ClosedBall.interior_eq] at h

/-- The closed disc minus a finite set of points is connected. -/
theorem connectedSpace_closedBall_compl (hP : P.Finite)
    (U : TopologicalSpace.Opens (ClosedBall 2)) (hU : (U : Set (ClosedBall 2)) = Pᶜ) :
    ConnectedSpace ↥U :=
  connectedSpace_of_isOfType_interior (isOfType_interior_closedBall_compl hP U hU)

/-- **Counting boundary edges.**  Let the unit circle minus the points of `P` be the union of the
pairwise disjoint sets `A i`, each of which meets the circle in a connected set and is cut out
of the punctured circle by a closed set `B i`.  Then the closed disc minus `P` has as many
boundary components as there are sets `A i`. -/
theorem numBoundaryComponents_closedBall_compl (U : TopologicalSpace.Opens (ClosedBall 2))
    (hU : (U : Set (ClosedBall 2)) = Pᶜ) {ι : Type*} [Finite ι]
    (A B : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hA : ∀ i, IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ A i))
    (hB : ∀ i, IsClosed (B i))
    (hAB : ∀ i, A i ⊆ B i)
    (hAP : ∀ i, ∀ p ∈ P, ‖p.val‖ = 1 → p.val ∉ A i)
    (hBA : ∀ i, ∀ x : ClosedBall 2, x ∉ P → ‖x.val‖ = 1 → x.val ∈ B i → x.val ∈ A i)
    (hd : Pairwise (Function.onFun Disjoint A))
    (hcover : ∀ x : ClosedBall 2, x ∉ P → ‖x.val‖ = 1 → ∃ i, x.val ∈ A i) :
    numBoundaryComponents ↥U = Nat.card ι := by
  let f : ↥U → EuclideanSpace ℝ (Fin 2) := fun y => y.1.val
  have hf : Topology.IsEmbedding f :=
    ClosedBall.isEmbedding_val.comp Topology.IsEmbedding.subtypeVal
  let C : ι → Set ↥U := fun i => f ⁻¹' (sphere 0 1 ∩ A i)
  have hmem : ∀ y : ↥U, y.1 ∉ P := fun y => by
    have h := y.2
    rw [← SetLike.mem_coe, hU] at h
    exact h
  have himg : ∀ i, f '' C i = sphere 0 1 ∩ A i := by
    intro i
    refine (image_preimage_subset _ _).antisymm ?_
    rintro x ⟨hx, hxA⟩
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hxP : ClosedBall.mk x hx1.le ∉ P := fun h => hAP i _ h hx1 hxA
    have hxU : ClosedBall.mk x hx1.le ∈ U := by
      rw [← SetLike.mem_coe, hU]
      exact hxP
    exact ⟨⟨ClosedBall.mk x hx1.le, hxU⟩, ⟨hx, hxA⟩, rfl⟩
  have hC : ∀ i, IsConnected (C i) := fun i => by
    have h1 := hA i
    rw [← himg i] at h1
    exact ⟨h1.nonempty.of_image, hf.isInducing.isPreconnected_image.1 h1.isPreconnected⟩
  have hCcl : ∀ i, IsClosed (C i) := fun i => by
    have h1 : C i = f ⁻¹' (sphere 0 1 ∩ B i) := by
      ext y
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hAB i h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hBA i y.1 (hmem y) (by simpa using h1) h2⟩
    rw [h1]
    exact (isClosed_sphere.inter (hB i)).preimage hf.continuous
  have hCd : Pairwise (Function.onFun Disjoint C) := fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨-, h1⟩ ⟨-, h2⟩
    exact (hd hij).le_bot ⟨h1, h2⟩
  have hbd : TopManifold.boundary 2 ↥U = ⋃ i, C i := by
    rw [boundary_opens, ClosedBall.boundary_eq]
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := hcover y.1 (hmem y) hy
      exact ⟨i, by simpa using hy, hi⟩
    · rintro ⟨i, h1, -⟩
      simpa using h1
  unfold numBoundaryComponents
  rw [hbd]
  exact FinitePieces.card_connectedComponents hC hCcl hCd

/-! ### Arcs of the unit circle -/

/-- A convex cone of the plane that does not contain the origin meets the unit circle in a
connected set, an arc: the arc is the image of the cone under `x ↦ x / ‖x‖`. -/
theorem isConnected_sphere_inter {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : Convex ℝ A)
    (hne : A.Nonempty) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ A)
    (hcone : ∀ x ∈ A, ∀ c : ℝ, 0 < c → c • x ∈ A) :
    IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ A) := by
  have himg : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ A =
      (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖⁻¹ • x) '' A := by
    ext x
    constructor
    · rintro ⟨hx, hxA⟩
      have hx1 : ‖x‖ = 1 := by simpa using hx
      exact ⟨x, hxA, by simp [hx1]⟩
    · rintro ⟨y, hy, rfl⟩
      have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
      refine ⟨?_, hcone y hy _ (inv_pos.2 (norm_pos_iff.2 hy0))⟩
      simp [norm_smul, hy0]
  rw [himg]
  refine (hA.isConnected hne).image _ fun y hy => ?_
  have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
  exact ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hy0)).smul
    continuousAt_id).continuousWithinAt

/-- The open half-plane where the coordinate `i` is positive is convex. -/
theorem convex_setOf_pos (i : Fin 2) : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 < x i} := by
  intro x hx y hy a b ha hb hab
  have hx' : 0 < x i := hx
  have hy' : 0 < y i := hy
  show 0 < (a • x + b • y) i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simp [hb1, hy']
  · have := mul_pos ha' hx'
    have := mul_nonneg hb hy'.le
    linarith

/-- The open half-plane where the coordinate `i` is negative is convex. -/
theorem convex_setOf_neg (i : Fin 2) : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x i < 0} := by
  intro x hx y hy a b ha hb hab
  have hx' : x i < 0 := hx
  have hy' : y i < 0 := hy
  show (a • x + b • y) i < 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simp [hb1, hy']
  · have := mul_neg_of_pos_of_neg ha' hx'
    have := mul_nonpos_of_nonneg_of_nonpos hb hy'.le
    linarith

/-- A vector of the plane has norm one exactly when the squares of its coordinates add up to
one. -/
theorem norm_eq_one_iff (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  simp [sq_abs]

/-- A vector of the plane is determined by its two coordinates. -/
theorem eq_of_apply_eq {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The vector with coordinates `(1, 0)`. -/
theorem eq_single_zero {x : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = 1) (h1 : x 1 = 0) :
    x = EuclideanSpace.single 0 1 :=
  eq_of_apply_eq (by simp [h0]) (by simp [h1])

/-- The vector with coordinates `(0, 1)`. -/
theorem eq_single_one {x : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = 0) (h1 : x 1 = 1) :
    x = EuclideanSpace.single 1 1 :=
  eq_of_apply_eq (by simp [h0]) (by simp [h1])

/-- The vector with coordinates `(-1, 0)`. -/
theorem eq_neg_single_zero {x : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = -1) (h1 : x 1 = 0) :
    x = -EuclideanSpace.single 0 1 :=
  eq_of_apply_eq (by simp [h0]) (by simp [h1])

/-- A coordinate of the plane is a continuous function. -/
theorem continuous_apply (i : Fin 2) : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x i :=
  (EuclideanSpace.proj i).continuous

/-- A unit vector with a vanishing coordinate has the other coordinate equal to `1` or `-1`. -/
theorem eq_one_or_eq_neg_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (ha : a = 0) : b = 1 ∨ b = -1 := by
  have h1 : (b - 1) * (b + 1) = 0 := by
    rw [ha] at h
    nlinarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The upper arc of the unit circle is connected. -/
theorem isConnected_sphere_inter_pos (i : Fin 2) :
    IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | 0 < x i}) :=
  isConnected_sphere_inter (convex_setOf_pos i) ⟨EuclideanSpace.single i 1, by simp⟩
    (by simp) fun x hx c hc => by
      have hx' : 0 < x i := hx
      show 0 < (c • x) i
      simpa using mul_pos hc hx'

/-- The lower arc of the unit circle is connected. -/
theorem isConnected_sphere_inter_neg (i : Fin 2) :
    IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | x i < 0}) :=
  isConnected_sphere_inter (convex_setOf_neg i) ⟨-EuclideanSpace.single i 1, by simp⟩
    (by simp) fun x hx c hc => by
      have hx' : x i < 0 := hx
      show (c • x) i < 0
      simpa using mul_neg_of_pos_of_neg hc hx'

/-! ### The boundary edges of the ideal polygons -/

/-- The three open arcs into which the points `(1, 0)`, `(0, 1)` and `(-1, 0)` cut the unit
circle, as the parts of the circle in two open quadrants and in the lower half-plane. -/
def triangleArc : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | 0 < x 0} ∩ {x | 0 < x 1}
  | 1 => {x | x 0 < 0} ∩ {x | 0 < x 1}
  | 2 => {x | x 1 < 0}

/-- The closed quadrants and the closed half-plane containing the three arcs. -/
def triangleArcClosure : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | 0 ≤ x 0} ∩ {x | 0 ≤ x 1}
  | 1 => {x | x 0 ≤ 0} ∩ {x | 0 ≤ x 1}
  | 2 => {x | x 1 ≤ 0}

/-- **The ideal triangle has three boundary edges.**  The closed disc minus a set of points whose
part on the boundary circle consists of `(1, 0)`, `(0, 1)` and `(-1, 0)` has three boundary
components. -/
theorem numBoundaryComponents_triangle (U : TopologicalSpace.Opens (ClosedBall 2))
    (hU : (U : Set (ClosedBall 2)) = Pᶜ)
    (hP : ∀ x : ClosedBall 2, ‖x.val‖ = 1 → (x ∈ P ↔ x.val = EuclideanSpace.single 0 1 ∨
      x.val = EuclideanSpace.single 1 1 ∨ x.val = -EuclideanSpace.single 0 1)) :
    numBoundaryComponents ↥U = 3 := by
  have key : ∀ x : ClosedBall 2, x ∉ P → ‖x.val‖ = 1 →
      x.val 1 ≠ 0 ∧ (x.val 0 = 0 → x.val 1 < 0) := by
    intro x hxP hx1
    have hn := (norm_eq_one_iff x.val).1 hx1
    refine ⟨fun h1 => ?_, fun h0 => ?_⟩
    · have hn' : x.val 1 ^ 2 + x.val 0 ^ 2 = 1 := by linarith
      rcases eq_one_or_eq_neg_one hn' h1 with h | h
      · exact hxP ((hP x hx1).2 (Or.inl (eq_single_zero h h1)))
      · exact hxP ((hP x hx1).2 (Or.inr (Or.inr (eq_neg_single_zero h h1))))
    · rcases eq_one_or_eq_neg_one hn h0 with h | h
      · exact absurd ((hP x hx1).2 (Or.inr (Or.inl (eq_single_one h0 h)))) hxP
      · rw [h]
        norm_num
  have hPmem : ∀ p ∈ P, ‖p.val‖ = 1 → p.val 1 = 0 ∨ (p.val 0 = 0 ∧ p.val 1 = 1) := by
    intro p hp hp1
    rcases (hP p hp1).1 hp with h | h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨by simp [h], by simp [h]⟩
    · exact Or.inl (by simp [h])
  have h := numBoundaryComponents_closedBall_compl U hU triangleArc triangleArcClosure
    (fun i => by
      fin_cases i
      · exact isConnected_sphere_inter ((convex_setOf_pos 0).inter (convex_setOf_pos 1))
          ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, by simp, by simp⟩
          (fun h => by simpa using h.1) fun x hx c hc =>
            ⟨by simpa using mul_pos hc hx.1, by simpa using mul_pos hc hx.2⟩
      · exact isConnected_sphere_inter ((convex_setOf_neg 0).inter (convex_setOf_pos 1))
          ⟨-EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, by simp, by simp⟩
          (fun h => by simpa using h.1) fun x hx c hc =>
            ⟨by simpa using mul_neg_of_pos_of_neg hc hx.1, by simpa using mul_pos hc hx.2⟩
      · exact isConnected_sphere_inter_neg 1)
    (fun i => by
      fin_cases i
      · exact (isClosed_le continuous_const (continuous_apply 0)).inter
          (isClosed_le continuous_const (continuous_apply 1))
      · exact (isClosed_le (continuous_apply 0) continuous_const).inter
          (isClosed_le continuous_const (continuous_apply 1))
      · exact isClosed_le (continuous_apply 1) continuous_const)
    (fun i => by
      fin_cases i
      · exact fun x hx => by
          have h1 : (0 : ℝ) < x 0 := hx.1
          have h2 : (0 : ℝ) < x 1 := hx.2
          exact ⟨h1.le, h2.le⟩
      · exact fun x hx => by
          have h1 : x 0 < 0 := hx.1
          have h2 : (0 : ℝ) < x 1 := hx.2
          exact ⟨h1.le, h2.le⟩
      · exact fun x hx => by
          have h1 : x 1 < 0 := hx
          exact h1.le)
    (fun i p hp hp1 => by
      rcases hPmem p hp hp1 with h | ⟨h0, h1⟩
      · fin_cases i
        · exact fun hx => by
            have h2 : (0 : ℝ) < p.val 1 := hx.2
            linarith
        · exact fun hx => by
            have h2 : (0 : ℝ) < p.val 1 := hx.2
            linarith
        · exact fun hx => by
            have h2 : p.val 1 < 0 := hx
            linarith
      · fin_cases i
        · exact fun hx => by
            have h2 : (0 : ℝ) < p.val 0 := hx.1
            linarith
        · exact fun hx => by
            have h2 : p.val 0 < 0 := hx.1
            linarith
        · exact fun hx => by
            have h2 : p.val 1 < 0 := hx
            linarith)
    (fun i x hxP hx1 hxB => by
      obtain ⟨k1, k2⟩ := key x hxP hx1
      fin_cases i
      · have h0 : (0 : ℝ) ≤ x.val 0 := hxB.1
        have h1 : (0 : ℝ) ≤ x.val 1 := hxB.2
        refine ⟨lt_of_le_of_ne h0 fun h => ?_, lt_of_le_of_ne h1 (Ne.symm k1)⟩
        exact absurd (k2 h.symm) (not_lt.2 h1)
      · have h0 : x.val 0 ≤ 0 := hxB.1
        have h1 : (0 : ℝ) ≤ x.val 1 := hxB.2
        refine ⟨lt_of_le_of_ne h0 fun h => ?_, lt_of_le_of_ne h1 (Ne.symm k1)⟩
        exact absurd (k2 h) (not_lt.2 h1)
      · have h1 : x.val 1 ≤ 0 := hxB
        exact lt_of_le_of_ne h1 k1)
    (fun i j hij => by
      rw [Function.onFun, Set.disjoint_left]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact fun x hx hx' => by
          have h1 : (0 : ℝ) < x 0 := hx.1
          have h2 : x 0 < 0 := hx'.1
          linarith
      · exact fun x hx hx' => by
          have h1 : (0 : ℝ) < x 1 := hx.2
          have h2 : x 1 < 0 := hx'
          linarith
      · exact fun x hx hx' => by
          have h1 : x 0 < 0 := hx.1
          have h2 : (0 : ℝ) < x 0 := hx'.1
          linarith
      · exact absurd rfl hij
      · exact fun x hx hx' => by
          have h1 : (0 : ℝ) < x 1 := hx.2
          have h2 : x 1 < 0 := hx'
          linarith
      · exact fun x hx hx' => by
          have h1 : x 1 < 0 := hx
          have h2 : (0 : ℝ) < x 1 := hx'.2
          linarith
      · exact fun x hx hx' => by
          have h1 : x 1 < 0 := hx
          have h2 : (0 : ℝ) < x 1 := hx'.2
          linarith
      · exact absurd rfl hij)
    (fun x hxP hx1 => by
      obtain ⟨k1, k2⟩ := key x hxP hx1
      rcases lt_or_gt_of_ne k1 with h1 | h1
      · exact ⟨2, h1⟩
      · rcases lt_trichotomy (x.val 0) 0 with h0 | h0 | h0
        · exact ⟨1, h0, h1⟩
        · exact absurd (k2 h0) (not_lt.2 (le_of_lt h1))
        · exact ⟨0, h0, h1⟩)
  rw [h, Nat.card_fin]

/-- The two open arcs into which the points `(1, 0)` and `(-1, 0)` cut the unit circle. -/
def bigonArc : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | 0 < x 1}
  | 1 => {x | x 1 < 0}

/-- The closed half-planes containing the two arcs. -/
def bigonArcClosure : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | 0 ≤ x 1}
  | 1 => {x | x 1 ≤ 0}

/-- **The ideal bigon has two boundary edges.**  The closed disc minus a set of points whose part
on the boundary circle consists of `(1, 0)` and `(-1, 0)` has two boundary components. -/
theorem numBoundaryComponents_bigon (U : TopologicalSpace.Opens (ClosedBall 2))
    (hU : (U : Set (ClosedBall 2)) = Pᶜ)
    (hP : ∀ x : ClosedBall 2, ‖x.val‖ = 1 → (x ∈ P ↔ x.val = EuclideanSpace.single 0 1 ∨
      x.val = -EuclideanSpace.single 0 1)) :
    numBoundaryComponents ↥U = 2 := by
  have key : ∀ x : ClosedBall 2, x ∉ P → ‖x.val‖ = 1 → x.val 1 ≠ 0 := by
    intro x hxP hx1 h1
    have hn := (norm_eq_one_iff x.val).1 hx1
    have hn' : x.val 1 ^ 2 + x.val 0 ^ 2 = 1 := by linarith
    rcases eq_one_or_eq_neg_one hn' h1 with h | h
    · exact hxP ((hP x hx1).2 (Or.inl (eq_single_zero h h1)))
    · exact hxP ((hP x hx1).2 (Or.inr (eq_neg_single_zero h h1)))
  have hPmem : ∀ p ∈ P, ‖p.val‖ = 1 → p.val 1 = 0 := by
    intro p hp hp1
    rcases (hP p hp1).1 hp with h | h
    · simp [h]
    · simp [h]
  have h := numBoundaryComponents_closedBall_compl U hU bigonArc bigonArcClosure
    (fun i => by
      fin_cases i
      · exact isConnected_sphere_inter_pos 1
      · exact isConnected_sphere_inter_neg 1)
    (fun i => by
      fin_cases i
      · exact isClosed_le continuous_const (continuous_apply 1)
      · exact isClosed_le (continuous_apply 1) continuous_const)
    (fun i => by
      fin_cases i
      · exact fun x hx => by
          have h1 : (0 : ℝ) < x 1 := hx
          exact h1.le
      · exact fun x hx => by
          have h1 : x 1 < 0 := hx
          exact h1.le)
    (fun i p hp hp1 => by
      have h := hPmem p hp hp1
      fin_cases i
      · exact fun hx => by
          have h2 : (0 : ℝ) < p.val 1 := hx
          linarith
      · exact fun hx => by
          have h2 : p.val 1 < 0 := hx
          linarith)
    (fun i x hxP hx1 hxB => by
      have k1 := key x hxP hx1
      fin_cases i
      · have h1 : (0 : ℝ) ≤ x.val 1 := hxB
        exact lt_of_le_of_ne h1 (Ne.symm k1)
      · have h1 : x.val 1 ≤ 0 := hxB
        exact lt_of_le_of_ne h1 k1)
    (fun i j hij => by
      rw [Function.onFun, Set.disjoint_left]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact fun x hx hx' => by
          have h1 : (0 : ℝ) < x 1 := hx
          have h2 : x 1 < 0 := hx'
          linarith
      · exact fun x hx hx' => by
          have h1 : x 1 < 0 := hx
          have h2 : (0 : ℝ) < x 1 := hx'
          linarith
      · exact absurd rfl hij)
    (fun x hxP hx1 => by
      rcases lt_or_gt_of_ne (key x hxP hx1) with h1 | h1
      · exact ⟨1, h1⟩
      · exact ⟨0, h1⟩)
  rw [h, Nat.card_fin]

/-- The unit circle minus the point `(1, 0)` is connected: it is the union of the upper arc, the
left arc and the lower arc, which overlap. -/
theorem isConnected_sphere_inter_monogon :
    IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | x 1 ≠ 0 ∨ x 0 < 0}) := by
  have hset : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | x 1 ≠ 0 ∨ x 0 < 0} =
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | 0 < x 1} ∪
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | x 0 < 0}) ∪
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | x 1 < 0} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨hx, h | h⟩
      · rcases lt_or_gt_of_ne h with h1 | h1
        · exact Or.inr ⟨hx, h1⟩
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
    · rintro ((⟨hx, h⟩ | ⟨hx, h⟩) | ⟨hx, h⟩)
      · exact ⟨hx, Or.inl (ne_of_gt h)⟩
      · exact ⟨hx, Or.inr h⟩
      · exact ⟨hx, Or.inl (ne_of_lt h)⟩
  have hv : ∀ b : ℝ, b ^ 2 = (4 / 5) ^ 2 →
      (!₂[-3 / 5, b] : EuclideanSpace ℝ (Fin 2)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro b hb
    rw [mem_sphere_zero_iff_norm, norm_eq_one_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hb]
    norm_num
  rw [hset]
  refine IsConnected.union ?_ (IsConnected.union ?_ (isConnected_sphere_inter_pos 1)
    (isConnected_sphere_inter_neg 0)) (isConnected_sphere_inter_neg 1)
  · refine ⟨!₂[-3 / 5, -(4 / 5)], Or.inr ⟨hv _ (by norm_num), ?_⟩, hv _ (by norm_num), ?_⟩
    · show (!₂[-3 / 5, -(4 / 5)] : EuclideanSpace ℝ (Fin 2)) 0 < 0
      simp
      norm_num
    · show (!₂[-3 / 5, -(4 / 5)] : EuclideanSpace ℝ (Fin 2)) 1 < 0
      simp
  · refine ⟨!₂[-3 / 5, 4 / 5], ⟨hv _ rfl, ?_⟩, hv _ rfl, ?_⟩
    · show (0 : ℝ) < (!₂[-3 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2)) 1
      simp
    · show (!₂[-3 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2)) 0 < 0
      simp
      norm_num

/-- **The ideal monogon has one boundary edge.**  The closed disc minus a set of points whose
part on the boundary circle consists of `(1, 0)` has one boundary component. -/
theorem numBoundaryComponents_monogon (U : TopologicalSpace.Opens (ClosedBall 2))
    (hU : (U : Set (ClosedBall 2)) = Pᶜ)
    (hP : ∀ x : ClosedBall 2, ‖x.val‖ = 1 → (x ∈ P ↔ x.val = EuclideanSpace.single 0 1)) :
    numBoundaryComponents ↥U = 1 := by
  have key : ∀ x : ClosedBall 2, x ∉ P → ‖x.val‖ = 1 → x.val 1 ≠ 0 ∨ x.val 0 < 0 := by
    intro x hxP hx1
    by_contra hcon
    rw [not_or, not_not, not_lt] at hcon
    have hn := (norm_eq_one_iff x.val).1 hx1
    have hn' : x.val 1 ^ 2 + x.val 0 ^ 2 = 1 := by linarith
    rcases eq_one_or_eq_neg_one hn' hcon.1 with h | h
    · exact hxP ((hP x hx1).2 (eq_single_zero h hcon.1))
    · linarith [hcon.2]
  have h := numBoundaryComponents_closedBall_compl U hU
    (fun _ : Unit => {x : EuclideanSpace ℝ (Fin 2) | x 1 ≠ 0 ∨ x 0 < 0}) (fun _ => univ)
    (fun _ => isConnected_sphere_inter_monogon) (fun _ => isClosed_univ)
    (fun _ => subset_univ _)
    (fun _ p hp hp1 hx => by
      have h := (hP p hp1).1 hp
      have h0 : p.val 0 = 1 := by simp [h]
      have h1 : p.val 1 = 0 := by simp [h]
      rcases hx with hx | hx
      · exact hx h1
      · linarith)
    (fun _ x hxP hx1 _ => key x hxP hx1)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun x hxP hx1 => ⟨(), key x hxP hx1⟩)
  rw [h, Nat.card_unique]

/-- **A boundary circle without punctures.**  The closed disc minus a set of points none of which
lies on the boundary circle has one boundary component, the circle. -/
theorem numBoundaryComponents_of_forall_norm_lt (U : TopologicalSpace.Opens (ClosedBall 2))
    (hU : (U : Set (ClosedBall 2)) = Pᶜ) (hP : ∀ x ∈ P, ‖x.val‖ < 1) :
    numBoundaryComponents ↥U = 1 := by
  have hs : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ univ) := by
    rw [inter_univ]
    refine isConnected_sphere (Module.lt_rank_of_lt_finrank ?_) _ zero_le_one
    rw [finrank_euclideanSpace_fin]
    norm_num
  have h := numBoundaryComponents_closedBall_compl U hU
    (fun _ : Unit => (univ : Set (EuclideanSpace ℝ (Fin 2)))) (fun _ => univ)
    (fun _ => hs) (fun _ => isClosed_univ) (fun _ => subset_univ _)
    (fun _ p hp hp1 _ => absurd hp1 (ne_of_lt (hP p hp)))
    (fun _ x _ _ _ => mem_univ _)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun x _ _ => ⟨(), mem_univ _⟩)
  rw [h, Nat.card_unique]

end Surface.PuncturedModels
