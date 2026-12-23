/-
Tests for the compatible states of a stated tangle of a glued surface.
-/
import Canon.Skein.CompatibleStates
import Canon.QuantumTrace.Trace.Sanity
import Canon.Manifold.Orientation.Sanity
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Skein.BigonHalves
import Canon.Lemmas.Skein.StackLift

/-!
# Tests for `Skein.AreCompatibleStates`

* **The bigon cut along its middle line.**  The bigon `[0, 1] × ℝ` is glued from two bigons, its
  two halves.  For the arc across the bigon the compatible states are computed: the two pieces
  keep the states of the arc at its two ends, and their two new ends carry one common state.
  There are two of them, one for each sign.  Pieces whose new ends carry different states, or
  which change a state of the arc, are not compatible with it, and neither is any piece when one
  of the two bigons carries the opposite orientation.
* **Two triangles glued to a square.**  For surfaces over the half-plane, as in the source: an
  arc of the square that does not meet the diagonal has one compatible state, its own.
* **Two surfaces.**  When the surface before gluing is the disjoint union of two surfaces glued
  along a boundary component of each, the relation is the one between a triple of states: the
  ends of the two pieces that are glued to each other carry the same state, and the other ends
  carry the state of the glued tangle.
* **Properties.**  The glued tangle with its state is determined by the tangle before gluing;
  a tangle has finitely many compatible states; the gluing map is onto and not injective, and
  the identity map glues nothing; reversing the orientation before gluing destroys
  compatibility; the compatible states of the empty tangle and of a stack of two tangles are
  those of the empty tangle and the stacks of those of the two tangles; where the tangle before
  gluing crosses a glued boundary component it ends, with the same state on both sides.
* The relation is the self-gluing relation `Skein.StatedTangle.IsSelfGluing` of the library
  along a smooth map that preserves the orientations.
-/

namespace Skein.CompatibleStatesSanity

open scoped Manifold ContDiff
open Set TangleGluingSanity

universe u

/-! ### General properties -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  {o : Manifold.Orientation I S} {o₁ : Manifold.Orientation I S₁}
  {o₂ : Manifold.Orientation I S₂} {j : S₁ → S} {K K' : StatedSurfaceTangle I S}
  {K₁ : StatedSurfaceTangle I S₁}

/-- **The link with the gluing relation of the library.**  The states are compatible exactly
when the gluing map is smooth and preserves the orientations and the glued tangle is a
self-gluing of the tangle before gluing, in the sense of `Skein.StatedTangle.IsSelfGluing`. -/
theorem areCompatibleStates_iff_isSelfGluing :
    AreCompatibleStates o₁ o j K K₁ ↔
      ContMDiff I I ∞ j ∧ o₁.Preserves o j ∧ StatedTangle.IsSelfGluing j K K₁ :=
  ⟨fun h => ⟨h.contMDiff, h.preserves, h.gluing, h.bands, h.outer, h.glued⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h6, h5⟩⟩

/-- **Two surfaces.**  Let `j₁ : S₁ → S` and `j₂ : S₂ → S` glue two surfaces along a boundary
component of each, and let a stated tangle `K₁₂` of their disjoint union consist of the stated
tangles `K₁` of `S₁` and `K₂` of `S₂`.  Then the states of `K` and of `K₁₂` are compatible
exactly when the two maps are smooth and preserve the orientations, `K₁` and `K₂` are the two
pieces of `K`, the ends of each piece that go to the boundary of `S` carry the state of the
corresponding end of `K`, and an end of `K₁` and an end of `K₂` that are glued to each other
carry the same state: the relation between the states of `K`, `K₁` and `K₂`. -/
theorem areCompatibleStates_sumElim_iff {j₁ : S₁ → S} {j₂ : S₂ → S}
    {K₂ : StatedSurfaceTangle I S₂} {K₁₂ : StatedSurfaceTangle I (S₁ ⊕ S₂)}
    (hj : IsBoundaryGluing I j₁ j₂)
    (hb₁ : ∀ p : S₁ × ℝ, p ∈ K₁.1.1 ↔ (Sum.inl p.1, p.2) ∈ K₁₂.1.1)
    (hb₂ : ∀ p : S₂ × ℝ, p ∈ K₂.1.1 ↔ (Sum.inr p.1, p.2) ∈ K₁₂.1.1)
    (he₁ : ∀ l, ∀ p : S₁ × ℝ, p ∈ K₁.1.2 l ↔ (Sum.inl p.1, p.2) ∈ K₁₂.1.2 l)
    (he₂ : ∀ l, ∀ p : S₂ × ℝ, p ∈ K₂.1.2 l ↔ (Sum.inr p.1, p.2) ∈ K₁₂.1.2 l) :
    AreCompatibleStates (o₁.sum o₂) o (Sum.elim j₁ j₂) K K₁₂ ↔
      (ContMDiff I I ∞ j₁ ∧ ContMDiff I I ∞ j₂) ∧ (o₁.Preserves o j₁ ∧ o₂.Preserves o j₂) ∧
      K₁.1.1 = Prod.map j₁ id ⁻¹' K.1.1 ∧ K₂.1.1 = Prod.map j₂ id ⁻¹' K.1.1 ∧
      (∀ l, ∀ p : S₁ × ℝ, j₁ p.1 ∈ I.boundary S → (p ∈ K₁.1.2 l ↔ (j₁ p.1, p.2) ∈ K.1.2 l)) ∧
      (∀ l, ∀ p : S₂ × ℝ, j₂ p.1 ∈ I.boundary S → (p ∈ K₂.1.2 l ↔ (j₂ p.1, p.2) ∈ K.1.2 l)) ∧
      ∀ l, ∀ p₁ : S₁ × ℝ, ∀ p₂ : S₂ × ℝ, j₁ p₁.1 = j₂ p₂.1 → p₁.2 = p₂.2 →
        (p₁ ∈ K₁.1.2 l ↔ p₂ ∈ K₂.1.2 l) := by
  have hc : ContMDiff I I ∞ (Sum.elim j₁ j₂) ↔ ContMDiff I I ∞ j₁ ∧ ContMDiff I I ∞ j₂ :=
    ⟨fun h => ⟨h.comp ContMDiff.inl, h.comp ContMDiff.inr⟩, fun h => h.1.sumElim h.2⟩
  have hp : (o₁.sum o₂).Preserves o (Sum.elim j₁ j₂) ↔ o₁.Preserves o j₁ ∧ o₂.Preserves o j₂ :=
    Manifold.Orientation.preserves_sum_iff o₁ o₂ o (Sum.elim j₁ j₂)
  rw [areCompatibleStates_iff_isSelfGluing, hc, hp,
    isSelfGluing_sumElim_iff hj hb₁ hb₂ he₁ he₂]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, hj, h3⟩⟩

/-- The glued tangle and its state are determined by the tangle before gluing and its state. -/
theorem eq_of_areCompatibleStates (h : AreCompatibleStates o₁ o j K K₁)
    (h' : AreCompatibleStates o₁ o j K' K₁) : K = K' :=
  eq_of_isSelfGluing (areCompatibleStates_iff_isSelfGluing.1 h).2.2
    (areCompatibleStates_iff_isSelfGluing.1 h').2.2

/-- A stated tangle of the glued surface has finitely many compatible states: the sum of the
State Sum Property is a finite sum. -/
theorem finite_setOf_areCompatibleStates (o₁ : Manifold.Orientation I S₁)
    (o : Manifold.Orientation I S) (j : S₁ → S) (K : StatedSurfaceTangle I S) :
    {K₁ : StatedSurfaceTangle I S₁ | AreCompatibleStates o₁ o j K K₁}.Finite :=
  (finite_setOf_isSelfGluing j K).subset fun _ h => (areCompatibleStates_iff_isSelfGluing.1 h).2.2

/-- The gluing map is onto the glued surface and is not injective. -/
theorem surjective_of_areCompatibleStates (h : AreCompatibleStates o₁ o j K K₁) :
    Function.Surjective j ∧ ¬ Function.Injective j :=
  surjective_of_isSelfGluing (areCompatibleStates_iff_isSelfGluing.1 h).2.2

/-- Only boundary points are glued: two different points of the surface before gluing with the
same image in the glued surface lie on its boundary. -/
theorem mem_boundary_of_areCompatibleStates (h : AreCompatibleStates o₁ o j K K₁) {z z' : S₁}
    (hne : z ≠ z') (e : j z = j z') : z ∈ I.boundary S₁ ∧ z' ∈ I.boundary S₁ := by
  obtain ⟨-, x₁, -, x₂, -, -, -, hf⟩ := h.gluing
  rcases hf z z' e with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h0 hne
  · exact ⟨connectedComponentIn_subset _ _ h1, connectedComponentIn_subset _ _ h2⟩
  · exact ⟨connectedComponentIn_subset _ _ h1, connectedComponentIn_subset _ _ h2⟩

/-- Something that fails: the identity map glues nothing, so along it no states are
compatible. -/
theorem not_areCompatibleStates_id (o o' : Manifold.Orientation I S)
    (K K' : StatedSurfaceTangle I S) : ¬ AreCompatibleStates o o' id K K' :=
  fun h => not_isSelfGluing_id K K' (areCompatibleStates_iff_isSelfGluing.1 h).2.2

/-- The orientations matter: if the states are compatible, they are no longer so when the
surface before gluing carries the opposite orientation. -/
theorem not_areCompatibleStates_neg [Nonempty S₁] (h : AreCompatibleStates o₁ o j K K₁) :
    ¬ AreCompatibleStates (-o₁) o j K K₁ := fun h' =>
  Manifold.Orientation.not_preserves_and_reverses o₁ o j
    ⟨h.preserves, Manifold.Orientation.neg_preserves_iff.1 h'.preserves⟩

/-- Where the tangle before gluing crosses one of the two glued boundary components it ends, and
it also ends at the point glued to it, with the same state. -/
theorem exists_mem_ends_of_areCompatibleStates (h : AreCompatibleStates o₁ o j K K₁) {z z' : S₁}
    (hne : z ≠ z') (e : j z = j z') {x : ℝ} (hx : (z, x) ∈ K₁.1.1) :
    ∃ l, (z, x) ∈ K₁.1.2 l ∧ (z', x) ∈ K₁.1.2 l :=
  exists_mem_ends_of_isSelfGluing (areCompatibleStates_iff_isSelfGluing.1 h).2.2 hne e hx

/-- The compatible states of the empty tangle: along a gluing, the empty tangle alone. -/
theorem areCompatibleStates_empty_iff :
    AreCompatibleStates o₁ o j (StatedTangle.empty I (I.boundary S) ℤˣ) K₁ ↔
      ContMDiff I I ∞ j ∧ o₁.Preserves o j ∧ IsBoundarySelfGluing I j ∧
        K₁ = StatedTangle.empty I (I.boundary S₁) ℤˣ := by
  rw [areCompatibleStates_iff_isSelfGluing, StatedTangle.isSelfGluing_empty_iff]

/-- **Compatible states and superposition.**  The compatible states of a stack of two stated
tangles are the stacks of a compatible state of the one and a compatible state of the other. -/
theorem areCompatibleStates_stack_iff :
    AreCompatibleStates o₁ o j (K.stack K') K₁ ↔
      ∃ P P' : StatedSurfaceTangle I S₁, AreCompatibleStates o₁ o j K P ∧
        AreCompatibleStates o₁ o j K' P' ∧ K₁ = P.stack P' := by
  rw [areCompatibleStates_iff_isSelfGluing, StatedTangle.isSelfGluing_stack_iff]
  constructor
  · rintro ⟨h1, h2, P, P', h3, h4, rfl⟩
    exact ⟨P, P', areCompatibleStates_iff_isSelfGluing.2 ⟨h1, h2, h3⟩,
      areCompatibleStates_iff_isSelfGluing.2 ⟨h1, h2, h4⟩, rfl⟩
  · rintro ⟨P, P', h3, h4, rfl⟩
    exact ⟨h3.contMDiff, h3.preserves, P, P', (areCompatibleStates_iff_isSelfGluing.1 h3).2.2,
      (areCompatibleStates_iff_isSelfGluing.1 h4).2.2, rfl⟩

end General

/-! ### The bigon cut along its middle line -/

section Bigon

variable {h₀ h₁ r : ℝ}

/-- The map of the disjoint union of two bigons onto the bigon, the first onto the left half and
the second onto the right half, is smooth. -/
theorem contMDiff_sumElim_strip :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim stripLeft stripRight) :=
  ContMDiff.sumElim (Bigon.half_zero_eq_stripLeft ▸ Bigon.contMDiff_half 0)
    (Bigon.half_one_eq_stripRight ▸ Bigon.contMDiff_half 1)

/-- The map of the disjoint union of two bigons onto the bigon preserves the orientations. -/
theorem preserves_sumElim_strip :
    (Bigon.orientation.sum Bigon.orientation).Preserves Bigon.orientation
      (Sum.elim stripLeft stripRight) :=
  (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨Bigon.half_zero_eq_stripLeft ▸ Bigon.preserves_half 0,
      Bigon.half_one_eq_stripRight ▸ Bigon.preserves_half 1⟩

/-- **The compatible states of the arc across the bigon.**  The bigon is glued from two bigons,
its left and its right half.  Let `K` be the arc across the bigon from height `h₀` with state
`ε₀` to height `h₁` with state `ε₁`, and let the tangle before gluing consist of the two half
arcs, with states `δ₀` and `μ` on the first, `μ'` and `δ₁` on the second.  The states are
compatible exactly when the states of the arc are kept at its two ends, `δ₀ = ε₀` and
`δ₁ = ε₁`, and the two ends that are glued to each other carry the same state, `μ = μ'`. -/
theorem areCompatibleStates_sumStripTangle_iff (hr : 0 < r) (ε₀ ε₁ δ₀ μ μ' δ₁ : ℤˣ) :
    AreCompatibleStates (Bigon.orientation.sum Bigon.orientation) Bigon.orientation
        (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ r hr ε₀ ε₁)
        (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr δ₀ μ μ' δ₁) ↔
      δ₀ = ε₀ ∧ δ₁ = ε₁ ∧ μ = μ' := by
  rw [areCompatibleStates_iff_isSelfGluing, isSelfGluing_sumStripTangle_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨contMDiff_sumElim_strip, preserves_sumElim_strip, h⟩⟩

/-- Something that fails: two half arcs whose ends at the middle line carry different states
are not compatible with the arc across the bigon, whatever its states. -/
theorem not_areCompatibleStates_sumStripTangle_of_ne (hr : 0 < r) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    ¬ AreCompatibleStates (Bigon.orientation.sum Bigon.orientation) Bigon.orientation
        (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ r hr ε₀ ε₁)
        (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr δ₀ 1 (-1) δ₁) :=
  fun h => absurd ((areCompatibleStates_sumStripTangle_iff hr ε₀ ε₁ δ₀ 1 (-1) δ₁).1 h).2.2
    (by decide)

/-- Something that fails: along the identity map of the bigon, which glues nothing, the arc
across the bigon is not compatible with itself. -/
theorem not_areCompatibleStates_id_stripTangle (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    ¬ AreCompatibleStates Bigon.orientation Bigon.orientation id (stripTangle h₀ h₁ r hr ε₀ ε₁)
      (stripTangle h₀ h₁ r hr ε₀ ε₁) :=
  not_areCompatibleStates_id _ _ _ _

/-- **All the compatible states of the arc across the bigon**: the two half arcs with the
states of the arc at its two ends and one common state `μ` at the middle line, and no other
stated tangle of the two bigons. -/
theorem areCompatibleStates_stripTangle_iff (hr : 0 < r) (ε₀ ε₁ : ℤˣ)
    (K₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) :
    AreCompatibleStates (Bigon.orientation.sum Bigon.orientation) Bigon.orientation
        (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ r hr ε₀ ε₁) K₁ ↔
      ∃ μ : ℤˣ, K₁ = sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ ε₁ := by
  rw [areCompatibleStates_iff_isSelfGluing, isSelfGluing_stripTangle_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨contMDiff_sumElim_strip, preserves_sumElim_strip, h⟩⟩

/-- **The number of compatible states.**  The arc across the bigon crosses the middle line once,
and it has exactly two compatible states, one for each sign at the crossing point. -/
theorem ncard_setOf_areCompatibleStates_stripTangle (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    {K₁ | AreCompatibleStates (Bigon.orientation.sum Bigon.orientation) Bigon.orientation
      (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ r hr ε₀ ε₁) K₁}.ncard = 2 := by
  have hset : {K₁ | AreCompatibleStates (Bigon.orientation.sum Bigon.orientation)
      Bigon.orientation (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ r hr ε₀ ε₁) K₁} =
      (fun μ : ℤˣ => sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr ε₀ μ μ ε₁) ''
        univ := by
    ext K₁
    rw [mem_ofPred_eq, areCompatibleStates_stripTangle_iff, image_univ]
    exact ⟨fun ⟨μ, h⟩ => ⟨μ, h.symm⟩, fun ⟨μ, h⟩ => ⟨μ, h.symm⟩⟩
  rw [hset, ncard_image_of_injective _ (sumStripTangle_injective hr ε₀ ε₁), ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The orientations matter: when the first of the two bigons carries the opposite orientation,
the two half arcs are not compatible with the arc across the bigon, whatever their states. -/
theorem not_areCompatibleStates_neg_sum (hr : 0 < r) (ε₀ ε₁ δ₀ μ μ' δ₁ : ℤˣ) :
    ¬ AreCompatibleStates ((-Bigon.orientation).sum Bigon.orientation) Bigon.orientation
        (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ r hr ε₀ ε₁)
        (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ r hr δ₀ μ μ' δ₁) := by
  intro h
  have h1 := ((Manifold.Orientation.preserves_sum_iff _ _ _ _).1 h.preserves).1
  exact Manifold.Orientation.not_preserves_and_reverses Bigon.orientation Bigon.orientation
    stripLeft ⟨Bigon.half_zero_eq_stripLeft ▸ Bigon.preserves_half 0,
      Manifold.Orientation.neg_preserves_iff.1 h1⟩

end Bigon

/-! ### Two triangles glued to a square -/

section Square

open Surface Surface.IdealTriangulation Surface.IdealRealization QuantumTraceSanity

/-- **Surfaces over the half-plane.**  The square is obtained from the disjoint union of two
triangles, a surface that is not connected, by gluing a side of the first to a side of the
second.  The arc of the square around a corner of its first triangle does not meet the
diagonal, and exactly one stated tangle of the two triangles has states compatible with its
states `ε₁`, `ε₂`: the same arc in the first triangle, with the same states. -/
theorem areCompatibleStates_squareCornerArc_iff (ε₁ ε₂ : ℤˣ)
    (K₁ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization GluingSanity.twoTrianglesSide)) :
    AreCompatibleStates IdealRealization.orientation IdealRealization.orientation
        GluingSanity.twoTrianglesSelfGluing.map (squareCornerArc ε₁ ε₂) K₁ ↔
      K₁ = twoTrianglesCornerArc ε₁ ε₂ := by
  rw [areCompatibleStates_iff_isSelfGluing, isSelfGluing_squareCornerArc_iff]
  exact ⟨fun h => h.2.2, fun h =>
    ⟨contMDiff_map id (by decide) ![0, 1, 2, 0, 3, 4] (by decide) ∞,
      preserves_map id (by decide) ![0, 1, 2, 0, 3, 4] (by decide), h⟩⟩

/-- Something that fails, over the half-plane: the corner arc of the first triangle with another
state at its first end is not compatible with the corner arc of the square. -/
theorem not_areCompatibleStates_squareCornerArc (ε₂ : ℤˣ) :
    ¬ AreCompatibleStates IdealRealization.orientation IdealRealization.orientation
        GluingSanity.twoTrianglesSelfGluing.map (squareCornerArc 1 ε₂)
        (twoTrianglesCornerArc (-1) ε₂) := by
  intro h
  have h' := (areCompatibleStates_squareCornerArc_iff (-1) ε₂ _).2 rfl
  have e : squareCornerArc 1 ε₂ = squareCornerArc (-1) ε₂ := eq_of_areCompatibleStates h h'
  exact absurd (VerticalArcSanity.label_eq (squareCornerArc_isVerticalArc 1 ε₂)
    (e ▸ squareCornerArc_isVerticalArc (-1) ε₂)).1 (by decide)

end Square

end Skein.CompatibleStatesSanity
