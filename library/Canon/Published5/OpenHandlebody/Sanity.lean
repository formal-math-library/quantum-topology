/-
Tests for embeddings of open handlebodies.
-/
import Canon.Models.Published5.OpenHandlebody.Flatten
import Canon.Models.Published5.OpenHandlebody.OneHandle
import Canon.Models.Published5.OpenHandlebody.ProjectivePlane
import Canon.Models.Published5.OpenHandlebody.Squash
import Canon.Published5.OpenHandlebody

/-!
# Tests for embeddings of open handlebodies

* Diagrams in standard position: the number of 2-handles, the discs and the round solid tori of the
  dotted circles, the framings, the open handlebody without 2-handles.
* Topological embeddings: every handlebody is exhibited in itself, the part of the space that it
  fills is open and homeomorphic to its interior, the maps are injective and agree on the attaching
  regions, and a compact space is not filled.
* Smooth embeddings: the hollow ball in `ℝ⁴`, the unknot with framing `±1` in the complex projective
  plane, every manifold presented by a Kirby diagram; homeomorphisms that are not smooth inside or
  along the attaching regions, a wrong framing and the opposite orientation fail.
-/

namespace Published5.OpenHandlebodySanity

open Metric Set Topology StandardDiagram Kirby.DottedProjectivePlane
open scoped Manifold ContDiff

noncomputable section

/-! ### Diagrams in standard position -/

/-- There are as many 2-handles as components without a dot. -/
theorem numHandles_eq (X : StandardDiagram) : X.numHandles = X.dottedᶜ.ncard := by
  rw [← X.range_component, ← image_univ, ncard_image_of_injective _ X.component.injective,
    ncard_univ, Nat.card_fin]

/-- The discs removed for the dots have a positive radius, different dots have disjoint discs, and
a dotted circle runs close to the boundary of its disc. -/
theorem dotted_discs (X : StandardDiagram) : 0 < X.radius ∧ ∀ i : X.dotted,
    (∀ t, ‖Kirby.secondCoord (X.link.toLink i t) - X.centre i‖ ≤ X.radius) ∧
      ∀ j, i ≠ j → Disjoint (closedBall (X.centre i) X.radius)
        (closedBall (X.centre j) X.radius) := by
  refine ⟨X.isDotConfiguration.2.1, fun i => ⟨X.norm_secondCoord_sub_centre_le i,
    fun j hij => closedBall_disjoint_closedBall ?_⟩⟩
  rw [dist_eq_norm, ← two_mul]
  exact X.two_mul_radius_lt hij

/-- A dotted circle is a core of its round solid torus: some homeomorphism onto `S¹ × D²` takes it
to `S¹ × {0}`. -/
theorem exists_homeomorph_solidTorus (X : StandardDiagram) (i : X.dotted) :
    ∃ e : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ‖Kirby.secondCoord x - X.centre i‖ ≤ X.radius} ≃ₜ Circle × closedBall (0 : ℂ) 1,
      ∀ (t : ℝ) (h), e ⟨X.link.toLink i t, h⟩ = (Circle.exp t, ⟨0, by simp⟩) := by
  have hr : range (Kirby.attachingMap X.tube i) = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ‖Kirby.secondCoord x - X.centre i‖ ≤ X.radius} := by
    rw [← X.tube_dotted i]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨mem_univ _, p.2.2⟩, rfl⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(Circle.exp t, ⟨w, hw⟩), Kirby.attachingMap_exp X.tube i t ⟨w, hw⟩⟩
  have hφ : IsClosedEmbedding (Kirby.attachingMap X.tube i) :=
    (Kirby.continuous_attachingMap X.tube i).isClosedEmbedding fun p q h =>
      (Kirby.attachingMap_injective X.tube i i p q h).2
  refine ⟨(hφ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm, fun t h => ?_⟩
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext ((Kirby.attachingMap_exp X.tube i t ⟨0, by simp⟩).trans (X.tube.core i t)).symm

/-- The 2-handles are attached off the removed neighbourhoods of the discs. -/
theorem radius_lt_attachingMap (X : StandardDiagram) (j : Fin X.numHandles)
    (p : Circle × closedBall (0 : ℂ) 1) (i : X.dotted) :
    X.radius < ‖Kirby.secondCoord (X.attachingMap j p) - X.centre i‖ :=
  X.radius_lt_norm_attachingMap j p (mem_range_self i)

/-- The framing of a component is its linking number with the curve to which the 2-handle attaches
`S¹ × {1}`. -/
theorem exists_sphereLinkingNumber_eq (X : StandardDiagram) (j : Fin X.numHandles) :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, K 0 t = X.link.toLink (X.component j) t) ∧
      (∀ t, K 1 t = X.attachingMap j (Circle.exp t, ⟨1, by simp⟩)) ∧
      K.sphereLinkingNumber 0 1 = X.link.framing (X.component j) :=
  X.exists_sphereLinkingNumber_eq j

/-- Example: without 2-handles the open handlebody is the open ball without the closed neighbourhoods
of the discs; without dots it is the open ball. -/
theorem nonempty_homeomorph_openHandlebody (X : StandardDiagram) (h0 : X.numHandles = 0) :
    Nonempty (X.openHandlebody ≃ₜ {p : EuclideanSpace ℝ (Fin 4) | ‖p‖ < 1 ∧
      ∀ i, X.radius < ‖Kirby.secondCoord p - X.centre i‖}) := by
  obtain ⟨h1, h2⟩ := isHandlebodyEmbedding_id h0 fun _ _ => 0
  have h3 : X.handlebodyImage id (fun _ _ => 0) = {p : EuclideanSpace ℝ (Fin 4) | ‖p‖ < 1 ∧
      ∀ i, X.radius < ‖Kirby.secondCoord p - X.centre i‖} :=
    h2.trans (by simp only [openBall, forall_mem_range])
  exact h3 ▸ h1.isOpenHandlebodyEmbedding.nonempty_homeomorph

/-- A dot creates a 1-handle. -/
theorem not_simplyConnectedSpace (X : StandardDiagram) (h0 : X.numHandles = 0)
    (hd : X.dotted.Nonempty) : ¬ SimplyConnectedSpace X.openHandlebody :=
  not_simplyConnectedSpace_openHandlebody h0 hd

/-! ### Topological embeddings -/

/-- Example: the interior of every handlebody is exhibited in itself. -/
theorem exists_isOpenHandlebodyEmbedding_self (X : StandardDiagram) :
    ∃ (g : EuclideanSpace ℝ (Fin 4) → X.openHandlebody)
      (η : Fin X.numHandles → ℂ × ℂ → X.openHandlebody),
      X.IsOpenHandlebodyEmbedding g η ∧ X.handlebodyImage g η = univ :=
  X.exists_isOpenHandlebodyEmbedding_self

section Space

variable {X : StandardDiagram} {W : Type*} [TopologicalSpace W]
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin X.numHandles → ℂ × ℂ → W}

/-- The interior of the handlebody fills an open set, which is homeomorphic to it. -/
theorem isOpen_handlebodyImage (h : X.IsOpenHandlebodyEmbedding g η) :
    IsOpen (X.handlebodyImage g η) ∧ Nonempty (X.openHandlebody ≃ₜ X.handlebodyImage g η) :=
  ⟨h.isOpen_handlebodyImage, h.nonempty_homeomorph⟩

/-- The map of the ball is injective inside the ball, off the removed discs. -/
theorem injOn_ball (h : X.IsOpenHandlebodyEmbedding g η) :
    InjOn g {p | ‖p‖ < 1 ∧ ∀ i, X.radius < ‖Kirby.secondCoord p - X.centre i‖} := by
  obtain ⟨φ, hφ, hg, -⟩ := h
  have hmem : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 4) | ‖p‖ < 1 ∧
      ∀ i, X.radius < ‖Kirby.secondCoord p - X.centre i‖},
      ∃ hp : p ∈ closedBall 0 1, Kirby.Trace.ball X.attachingMap ⟨p, hp⟩ ∈ X.openHandlebody :=
    fun p hp => ⟨mem_closedBall_zero_iff.2 hp.1.le, (X.ball_mem_openHandlebody_iff _).2
      ⟨forall_mem_range.2 hp.2, Or.inl hp.1⟩⟩
  intro p hp q hq hpq
  obtain ⟨hp', hp⟩ := hmem p hp
  obtain ⟨hq', hq⟩ := hmem q hq
  have := hφ.injective ((hg ⟨_, hp⟩ ⟨p, hp'⟩ rfl).symm.trans (hpq.trans (hg ⟨_, hq⟩ ⟨q, hq'⟩ rfl)))
  exact congrArg Subtype.val (Kirby.Trace.ball_injective _ (congrArg Subtype.val this))

/-- The maps of the ball and of a 2-handle agree on the open attaching region. -/
theorem apply_attachingMap (h : X.IsOpenHandlebodyEmbedding g η) (j : Fin X.numHandles) (a : Circle)
    {b : closedBall (0 : ℂ) 1} (hb : ‖(b : ℂ)‖ < 1) : g (X.attachingMap j (a, b)) = η j (a, b) :=
  h.apply_attachingMap j a hb

/-- Non-example: the interior of a handlebody does not fill a compact space. -/
theorem handlebodyImage_ne_univ [CompactSpace W] (h : X.IsOpenHandlebodyEmbedding g η) :
    X.handlebodyImage g η ≠ univ :=
  h.handlebodyImage_ne_univ

end Space

/-! ### Smooth embeddings -/

/-- Example: without 2-handles the inclusion of the ball into `ℝ⁴` exhibits the interior of the
handlebody, the open ball without the closed neighbourhoods of the discs. -/
theorem isHandlebodyEmbedding_inclusion (X : StandardDiagram) (h0 : X.numHandles = 0)
    (η : Fin X.numHandles → ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    X.IsHandlebodyEmbedding (Manifold.Orientation.euclidean 4) id η ∧ X.handlebodyImage id η =
      {p | ‖p‖ < 1 ∧ ∀ i, X.radius < ‖Kirby.secondCoord p - X.centre i‖} := by
  obtain ⟨h1, h2⟩ := isHandlebodyEmbedding_id h0 η
  refine ⟨h1, h2.trans ?_⟩
  simp only [openBall, forall_mem_range]

/-- Non-example: the map `p ↦ ‖p‖ • p` of the ball is a homeomorphism, but not a diffeomorphism. -/
theorem not_isHandlebodyEmbedding_squash (X : StandardDiagram) (h0 : X.numHandles = 0)
    (hd : X.dotted = ∅) (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (η : Fin X.numHandles → ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    X.IsOpenHandlebodyEmbedding (fun p => ‖p‖ • p) η ∧
      ¬ X.IsHandlebodyEmbedding o (fun p => ‖p‖ • p) η :=
  ⟨isOpenHandlebodyEmbedding_squash h0 hd η,
    StandardDiagram.not_isHandlebodyEmbedding_squash hd o η⟩

/-- Example: in the complex projective plane the maps `(z, w) ↦ [1 : z : w]` of the ball and
`(a, b) ↦ [√(1 + |b|²) ā : 1 : b]` of the 2-handle exhibit the handlebody of the unknot with framing
`1`.  Conjugated in the last coordinate they exhibit that of the unknot with framing `-1`, for the
opposite orientation. -/
theorem isHandlebodyEmbedding_projectivePlane (s : Bool) :
    (framedUnknot (if s then 1 else -1)).IsHandlebodyEmbedding (sideOrientation s) (ballMap s)
      fun _ => handleMap s :=
  StandardDiagram.isHandlebodyEmbedding_projectivePlane s

/-- Non-example: the same maps do not exhibit the handlebody of the unknot with another framing. -/
theorem not_isOpenHandlebodyEmbedding_projectivePlane {k : ℤ} (hk : k ≠ 1) :
    ¬ (framedUnknot k).IsOpenHandlebodyEmbedding (ballMap true) fun _ => handleMap true :=
  StandardDiagram.not_isOpenHandlebodyEmbedding_projectivePlane hk

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {o : Manifold.Orientation I W}

/-- Non-example: maps that exhibit a handlebody do not exhibit it for the opposite orientation. -/
theorem not_isHandlebodyEmbedding_neg {X : StandardDiagram} {g : EuclideanSpace ℝ (Fin 4) → W}
    {η : Fin X.numHandles → ℂ × ℂ → W} (h : X.IsHandlebodyEmbedding o g η) :
    ¬ X.IsHandlebodyEmbedding (-o) g η := by
  intro h'
  obtain ⟨s, -, hs0, hs1, hs⟩ := X.exists_pole (t := 0) one_pos
  have hn : ‖s • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
    simp
  let p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨s • EuclideanSpace.single (2 : Fin 4) (1 : ℝ), mem_closedBall_zero_iff.2 (hn.trans_le hs1.le)⟩
  have hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ < 1 := hn.trans_lt hs1
  have hX := (X.ball_mem_openHandlebody_iff p).2 ⟨hs s ⟨le_rfl, hs1.le⟩, Or.inl hp⟩
  exact (h.preservesAt p hp hX).not_neg (h'.preservesAt p hp hX)

/-- Non-example: the maps of the 2-handles must be smooth up to the boundary.  The map
`a ↦ ((3 - ‖a‖²) / 2) • a` of the disc is a homeomorphism that fixes the circle and is a
diffeomorphism inside, but singular along the circle. -/
theorem not_isHandlebodyEmbedding_flatten_handle {X : StandardDiagram}
    {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin X.numHandles → ℂ × ℂ → W}
    (h : X.IsHandlebodyEmbedding o g η) (j : Fin X.numHandles) :
    X.IsOpenHandlebodyEmbedding g (fun i q => η i (((3 - ‖q.1‖ ^ 2) / 2) • q.1, q.2)) ∧
      ¬ X.IsHandlebodyEmbedding o g fun i q => η i (((3 - ‖q.1‖ ^ 2) / 2) • q.1, q.2) :=
  ⟨h.isOpenHandlebodyEmbedding.flatten_handle, h.not_flatten_handle j⟩

/-- Non-example: in the same way the map of the ball must be smooth along the attaching regions. -/
theorem not_isHandlebodyEmbedding_flatten_ball {X : StandardDiagram}
    {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin X.numHandles → ℂ × ℂ → W}
    (h : X.IsHandlebodyEmbedding o g η) (hd : X.dotted = ∅) (j : Fin X.numHandles) :
    X.IsOpenHandlebodyEmbedding (fun p => g (((3 - ‖p‖ ^ 2) / 2) • p)) η ∧
      ¬ X.IsHandlebodyEmbedding o (fun p => g (((3 - ‖p‖ ^ 2) / 2) • p)) η :=
  ⟨h.isOpenHandlebodyEmbedding.flatten_ball hd, h.not_flatten_ball j⟩

/-- Link: a manifold presented by a Kirby diagram contains the interior of its handlebody, which is
the interior of a manifold with boundary and leaves out a hollow ball of a closed manifold. -/
theorem exists_isHandlebodyEmbedding {D : HandleCalculus.KirbyDiagram} (h : D.Presents W o) :
    ∃ X : StandardDiagram, D.IsIsotopic X.toKirbyDiagram ∧
      ∃ (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin X.numHandles → ℂ × ℂ → W),
        X.IsHandlebodyEmbedding o g η ∧
        (X.handlebodyImage g η = I.interior W ∨
          I.boundary W = ∅ ∧ ∃ (S : Set ℂ) (ε : ℝ) (ψ : Kirby.hollowBall S ε → W),
            Kirby.IsDotConfiguration S ε ∧ IsClosedEmbedding ψ ∧
              range ψ = (X.handlebodyImage g η)ᶜ) :=
  exists_isHandlebodyEmbedding_of_presents h

end Manifold

end

end Published5.OpenHandlebodySanity
