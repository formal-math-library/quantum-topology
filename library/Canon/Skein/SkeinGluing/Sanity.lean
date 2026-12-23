/-
Tests for the gluing of skeins of two surfaces that may be equal.
-/
import Canon.Skein.SkeinGluing
import Canon.Skein.GluedSkein.Sanity
import Canon.QuantumTrace.Trace.Sanity

/-!
# Tests for `Skein.IsSkeinGluing`

* The two cases: for two different surfaces the relation is the gluing of two skeins, for one
  surface it is the gluing of a skein to itself; the two skeins play symmetric roles.
* What the gluing maps must be: two different surfaces are glued along embeddings, so nothing
  is glued to a second surface along a map that identifies two points; one surface is glued to
  itself along a map that identifies points, so nothing is glued along an injective map.
* The ends match: the skeins that are glued are represented by framed links which meet the
  glued boundary components at the same heights.
* Values, through linear functionals on the skein modules: at `A⁴ = -1` the skein obtained by
  gluing empty skeins is the empty skein and no other one; at `A + A⁻¹ = 1` the zero skein is
  neither glued nor obtained by gluing.
* The glued skein is unique, for punctured surfaces: if the glued surface has no boundary, it is
  determined by the skeins that are glued, whichever framed links represent them; if the glued
  surface has a boundary, the same holds for the sums of its states with given words over the
  boundary components, in the stated skein module.
* Real examples on the strip `[0, 1] × ℝ`, an oriented surface with two boundary lines: two
  strips are glued into one along a boundary line of each, and the skein of an arc across the
  strip is obtained by gluing the skeins of the arcs across the two halves; the disjoint union
  of two strips is glued to itself into one strip, and the skein of the two half arcs closes up
  into the skein of the arc; the empty skeins are glued in both ways.
* Things that fail on the strip: a piece with the opposite orientation; the identity maps; two
  different surfaces with the map that glues one surface to itself.
* Real examples on ideal triangles, discs with three punctures on the boundary and three
  boundary components: two triangles are glued along a side of each into the ideal square, and
  the skein of the arc across the diagonal is obtained by gluing the skeins of its two pieces,
  which end on the glued sides at the same height; one triangle is glued to itself along two of
  its sides, with the empty skein and with the skein of an arc.
-/

namespace Skein.SkeinGluingSanity

open scoped Manifold ContDiff
open Set

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {A : Rˣ}
  {ι : Type*} {S₀ : ι → Type u} [∀ i, TopologicalSpace (S₀ i)] [∀ i, ChartedSpace H (S₀ i)]
  [∀ i, IsManifold I ∞ (S₀ i)] {o₀ : ∀ i, Manifold.Orientation I (S₀ i)}
  {j : ∀ i, S₀ i → S} {i₁ i₂ : ι}
  {x₀ : ∀ i, TangleSkein (o₀ i) (I.boundary (S₀ i)) Unit R A}
  {x : TangleSkein o (I.boundary S) Unit R A}

/-! ### The two cases -/

/-- **Two different surfaces.**  For two different members of the family the relation is the
gluing of two skeins along a boundary component of each surface. -/
theorem isSkeinGluing_iff_of_ne (h : i₁ ≠ i₂) :
    IsSkeinGluing j i₁ i₂ x₀ x ↔ IsGluedSkein (j i₁) (j i₂) (x₀ i₁) (x₀ i₂) x :=
  ⟨fun h' => h'.elim (fun h'' => h''.2) fun h'' => (h h''.1).elim, fun h' => Or.inl ⟨h, h'⟩⟩

/-- **One surface.**  For one member of the family, taken twice, the relation is the gluing of
its skein to itself along two different boundary components. -/
theorem isSkeinGluing_self_iff (i : ι) :
    IsSkeinGluing j i i x₀ x ↔ IsSelfGluedSkein (j i) (x₀ i) x :=
  ⟨fun h' => h'.elim (fun h'' => (h''.1 rfl).elim) fun h'' => h''.2, fun h' => Or.inr ⟨rfl, h'⟩⟩

/-- The two surfaces, with their skeins, play symmetric roles. -/
theorem isSkeinGluing_comm : IsSkeinGluing j i₁ i₂ x₀ x ↔ IsSkeinGluing j i₂ i₁ x₀ x := by
  by_cases h : i₁ = i₂
  · subst h
    exact Iff.rfl
  · rw [isSkeinGluing_iff_of_ne h, isSkeinGluing_iff_of_ne (Ne.symm h)]
    exact GluedSkeinSanity.isGluedSkein_comm

/-! ### The maps that glue -/

/-- **Something that fails.**  Two different surfaces are glued along embeddings: along a map
of the first surface that identifies two points, such as a map that glues the surface to
itself, nothing is glued to a second surface. -/
theorem not_isSkeinGluing_of_not_injective (h : i₁ ≠ i₂) (hj : ¬ Function.Injective (j i₁)) :
    ¬ IsSkeinGluing j i₁ i₂ x₀ x := by
  rw [isSkeinGluing_iff_of_ne h]
  rintro ⟨-, -, -, -, K, K₁, K₂, hK, -⟩
  exact hj hK.1.1.injective

/-- **Something that fails.**  One surface is glued to itself along a map that identifies two
boundary components: along an injective map, such as the identity, no skein is glued to
itself. -/
theorem not_isSkeinGluing_self_of_injective (i : ι) (hj : Function.Injective (j i)) :
    ¬ IsSkeinGluing j i i x₀ x := by
  rw [isSkeinGluing_self_iff]
  exact GluedSkeinSanity.not_isSelfGluedSkein_of_injective hj _ _

/-! ### The ends match -/

/-- **Equally many points over the two glued components.**  If a skein is obtained by gluing,
the skeins that are glued are represented by framed links which cross the glued boundary
components at the same points: over two different points that are glued to each other the links
have the same heights.  For one surface glued to itself the two links are one link. -/
theorem exists_mem_iff_of_isSkeinGluing (h : IsSkeinGluing j i₁ i₂ x₀ x) :
    ∃ (K₁ : StatedTangle I (I.boundary (S₀ i₁)) Unit)
      (K₂ : StatedTangle I (I.boundary (S₀ i₂)) Unit),
      x₀ i₁ = TangleSkein.mk (o₀ i₁) (I.boundary (S₀ i₁)) Unit R A K₁ ∧
      x₀ i₂ = TangleSkein.mk (o₀ i₂) (I.boundary (S₀ i₂)) Unit R A K₂ ∧
      (i₁ = i₂ → HEq K₁ K₂) ∧
      ∀ (z₁ : S₀ i₁) (z₂ : S₀ i₂), ¬ HEq z₁ z₂ → j i₁ z₁ = j i₂ z₂ → ∀ t : ℝ,
        ((z₁, t) ∈ K₁.1.1 ↔ (z₂, t) ∈ K₂.1.1) := by
  rcases h with ⟨hne, h⟩ | ⟨rfl, h⟩
  · obtain ⟨K₁, K₂, e₁, e₂, hK⟩ := GluedSkeinSanity.exists_mem_iff_of_isGluedSkein h
    exact ⟨K₁, K₂, e₁, e₂, fun e => (hne e).elim, fun z₁ z₂ _ e t => (hK z₁ z₂ e t).1⟩
  · obtain ⟨K₁, e₁, hK⟩ := GluedSkeinSanity.exists_mem_iff_of_isSelfGluedSkein h
    exact ⟨K₁, K₁, e₁, e₁, fun _ => HEq.rfl,
      fun z₁ z₂ hz e t => (hK z₁ z₂ (fun e' => hz (heq_of_eq e')) e t).1⟩

/-! ### Values -/

/-- **A value.**  At `A⁴ = -1`, over a ring that is not trivial, the skein obtained by gluing
empty skeins, of two surfaces or of one, is the empty skein of the glued surface, and no other
one. -/
theorem eq_mk_empty_of_isSkeinGluing [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    (h : IsSkeinGluing j i₁ i₂
      (fun i => TangleSkein.mk (o₀ i) (I.boundary (S₀ i)) Unit R A
        (StatedTangle.empty I (I.boundary (S₀ i)) Unit)) x) :
    x = TangleSkein.mk o (I.boundary S) Unit R A (StatedTangle.empty I (I.boundary S) Unit) := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact GluedSkeinSanity.eq_mk_empty_of_isGluedSkein hA h
  · exact GluedSkeinSanity.eq_mk_empty_of_isSelfGluedSkein hA h

/-- **A value.**  At `A + A⁻¹ = 1`, over a ring that is not trivial, no framed link has the
skein `0`: the zero skein is not obtained by gluing, and it is not glued to anything. -/
theorem ne_zero_of_isSkeinGluing [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h : IsSkeinGluing j i₁ i₂ x₀ x) : x₀ i₁ ≠ 0 ∧ x₀ i₂ ≠ 0 ∧ x ≠ 0 := by
  rcases h with ⟨-, h⟩ | ⟨rfl, h⟩
  · exact GluedSkeinSanity.ne_zero_of_isGluedSkein hA h
  · obtain ⟨h1, h2⟩ := GluedSkeinSanity.ne_zero_of_isSelfGluedSkein hA h
    exact ⟨h1, h1, h2⟩

end General

/-! ### The glued skein is determined by the skeins that are glued -/

section Unique

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R] {A r : Rˣ}
  {ι : Type*} {S₀ : ι → Type u} [∀ i, TopologicalSpace (S₀ i)]
  [∀ i, ChartedSpace (EuclideanHalfSpace 2) (S₀ i)] [∀ i, IsManifold (𝓡∂ 2) ∞ (S₀ i)]
  {o₀ : ∀ i, Manifold.Orientation (𝓡∂ 2) (S₀ i)} {j : ∀ i, S₀ i → S} {i₁ i₂ : ι}

/-- **The glued skein is unique.**  Let punctured bordered surfaces be glued, two different ones or
one to itself, and let the glued surface have no boundary.  The skein which is obtained by gluing is
determined by the skeins that are glued, whichever framed links represent them. -/
theorem eq_of_isSkeinGluing (ho : ∀ i, Surface.IsPuncturedBordered (o₀ i))
    (hS : (𝓡∂ 2).boundary S = ∅)
    {x₀ : ∀ i, TangleSkein (o₀ i) ((𝓡∂ 2).boundary (S₀ i)) Unit R A}
    {x x' : TangleSkein o ((𝓡∂ 2).boundary S) Unit R A} (h : IsSkeinGluing j i₁ i₂ x₀ x)
    (h' : IsSkeinGluing j i₁ i₂ x₀ x') : x = x' := by
  rcases h with ⟨hne, h⟩ | ⟨rfl, h⟩
  · exact GluedSkeinSanity.eq_of_isGluedSkein (ho i₁) (ho i₂) hS h
      ((isSkeinGluing_iff_of_ne hne).1 h')
  · exact GluedSkeinSanity.eq_of_isSelfGluedSkein (ho i₁) hS h ((isSkeinGluing_self_iff i₁).1 h')

/-- **The states of the glued skein are determined.**  Let punctured bordered surfaces be glued; the
glued surface `S` may have a boundary.  Two skeins which are obtained by gluing the same skeins have
the same sums over the states in the stated skein module, for every choice of words over the
boundary components of `S`. -/
theorem sum_states_eq_of_isSkeinGluing (ho : ∀ i, Surface.IsPuncturedBordered (o₀ i))
    {x₀ : ∀ i, TangleSkein (o₀ i) ((𝓡∂ 2).boundary (S₀ i)) Unit R (r ^ 2)}
    {x x' : TangleSkein o ((𝓡∂ 2).boundary S) Unit R (r ^ 2)} (h : IsSkeinGluing j i₁ i₂ x₀ x)
    (h' : IsSkeinGluing j i₁ i₂ x₀ x') {w : Set S → List ℤˣ}
    {F : TangleSkein o ((𝓡∂ 2).boundary S) Unit R (r ^ 2) →ₗ[R] StatedSkein o R r}
    (hF : ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit,
      F (TangleSkein.mk o ((𝓡∂ 2).boundary S) Unit R (r ^ 2) K) =
        ∑ᶠ T ∈ {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords w},
          StatedSkein.mk o R r T) : F x = F x' := by
  rcases h with ⟨hne, h⟩ | ⟨rfl, h⟩
  · exact GluedSkeinSanity.sum_states_eq_of_isGluedSkein (ho i₁) (ho i₂) h
      ((isSkeinGluing_iff_of_ne hne).1 h') hF
  · exact GluedSkeinSanity.sum_states_eq_of_isSelfGluedSkein (ho i₁) h
      ((isSkeinGluing_self_iff i₁).1 h') hF

end Unique

/-! ### Real examples on the strip -/

section Strip

variable {R : Type} [CommRing R] {A : Rˣ}

/-- **Two strips glued into one, with the empty link.**  Let `j false` and `j true` be the maps
of the strip `[0, 1] × ℝ` onto its left and right halves, `(x, y) ↦ (x / 2, y)` and
`(x, y) ↦ ((x + 1) / 2, y)`; they glue two strips, with the orientation of the plane, along the
right boundary line of the first and the left boundary line of the second.  The empty skein of
the strip is obtained by gluing the empty skeins of the two strips. -/
theorem isSkeinGluing_strip_empty {j : Bool → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hj₁ : ∀ z, ((j false z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j false z).2 = z.2)
    (hj₂ : ∀ z, ((j true z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j true z).2 = z.2) :
    IsSkeinGluing j false true
      (fun _ => TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A
        (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit))
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A
        (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit)) := by
  refine Or.inl ⟨Bool.false_ne_true, GluedSkeinSanity.isGluedSkein_mk_empty_iff.2 ?_⟩
  rw [eq_stripLeft hj₁, eq_stripRight hj₂]
  refine ⟨?_, ?_, ?_, ?_, stripHalves_boundaryGluing⟩
  · rw [← Bigon.half_zero_eq_stripLeft]
    exact Bigon.contMDiff_half 0
  · rw [← Bigon.half_zero_eq_stripLeft]
    exact Bigon.preserves_half 0
  · rw [← Bigon.half_one_eq_stripRight]
    exact Bigon.contMDiff_half 1
  · rw [← Bigon.half_one_eq_stripRight]
    exact Bigon.preserves_half 1

/-- **Gluing two arcs.**  With the maps of `isSkeinGluing_strip_empty`, the skein of the arc
across the strip from height `h₀` to height `h₁` is obtained by gluing the skein of the arc
across the first strip from `h₀` to the middle height and the skein of the arc across the
second strip from the middle height to `h₁`. -/
theorem isSkeinGluing_strip {j : Bool → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hj₁ : ∀ z, ((j false z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j false z).2 = z.2)
    (hj₂ : ∀ z, ((j true z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j true z).2 = z.2)
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit}
    {T₀ : Bool → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit}
    {h₀ h₁ r : ℝ} (hr : 0 < r) (hT : T.1.1 = GluedSkeinSanity.stripArc h₀ h₁ r)
    (hT₁ : (T₀ false).1.1 = GluedSkeinSanity.stripArc h₀ ((h₀ + h₁) / 2) r)
    (hT₂ : (T₀ true).1.1 = GluedSkeinSanity.stripArc ((h₀ + h₁) / 2) h₁ r) :
    IsSkeinGluing j false true
      (fun b => TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A (T₀ b))
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A T) :=
  Or.inl ⟨Bool.false_ne_true, GluedSkeinSanity.isGluedSkein_strip hj₁ hj₂ hr hT hT₁ hT₂⟩

/-- **One surface glued to itself, with the empty link.**  Let `j` map the disjoint union of
two strips onto one strip, the first onto the left half and the second onto the right half: the
right boundary line of the first strip is glued to the left boundary line of the second, two
different boundary components of the disjoint union.  The empty skein of the strip is obtained
by gluing the empty skein of the disjoint union to itself. -/
theorem isSkeinGluing_strip_self_empty
    {j : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ}
    (hjl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hjr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2) :
    IsSkeinGluing (fun _ : Unit => j) () ()
      (fun _ => TangleSkein.mk (Bigon.orientation.sum Bigon.orientation)
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) Unit R A
        (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) Unit))
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A
        (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit)) := by
  refine Or.inr ⟨rfl, GluedSkeinSanity.isSelfGluedSkein_mk_empty_iff.2 ?_⟩
  rw [eq_sumElim_strip hjl hjr]
  refine ⟨?_, ?_, sumElim_boundarySelfGluing stripHalves_boundaryGluing⟩
  · rw [← Bigon.half_zero_eq_stripLeft, ← Bigon.half_one_eq_stripRight]
    exact Bigon.contMDiff_sumElim_half
  · rw [← Bigon.half_zero_eq_stripLeft, ← Bigon.half_one_eq_stripRight]
    exact Bigon.preserves_sumElim_half

/-- **A real self-gluing.**  With the map of `isSkeinGluing_strip_self_empty`, let `T₁₂` be
the framed link of the disjoint union which is the arc from height `h₀` to the middle height
across the first strip together with the arc from the middle height to `h₁` across the second.
The skein of the arc across the strip from `h₀` to `h₁` is obtained by gluing the skein of
`T₁₂` to itself. -/
theorem isSkeinGluing_strip_self
    {j : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ}
    (hjl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hjr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2)
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit}
    {T₁₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) Unit}
    {h₀ h₁ r : ℝ} (hr : 0 < r) (hT : T.1.1 = GluedSkeinSanity.stripArc h₀ h₁ r)
    (hT₁₂ : T₁₂.1.1 =
      Prod.map Sum.inl (id : ℝ → ℝ) '' GluedSkeinSanity.stripArc h₀ ((h₀ + h₁) / 2) r ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' GluedSkeinSanity.stripArc ((h₀ + h₁) / 2) h₁ r) :
    IsSkeinGluing (fun _ : Unit => j) () ()
      (fun _ => TangleSkein.mk (Bigon.orientation.sum Bigon.orientation)
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)))
        Unit R A T₁₂)
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A T) :=
  Or.inr ⟨rfl, GluedSkeinSanity.isSelfGluedSkein_strip hjl hjr hr hT hT₁₂⟩

/-- **The orientations must combine.**  If the second strip carries the opposite orientation,
nothing is glued along the maps onto the two halves: the orientations of the two pieces do not
combine into the orientation of the strip. -/
theorem not_isSkeinGluing_strip_neg {j : Bool → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hj₂ : ∀ z, ((j true z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j true z).2 = z.2)
    (x₀ : ∀ b : Bool, TangleSkein (cond b (-Bigon.orientation) Bigon.orientation)
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A)
    (x : TangleSkein Bigon.orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A) :
    ¬ IsSkeinGluing j false true x₀ x := by
  rw [isSkeinGluing_iff_of_ne Bool.false_ne_true]
  exact GluedSkeinSanity.not_isGluedSkein_strip_neg hj₂ (x₀ false) (x₀ true) x

/-- **Something that fails.**  The identity maps glue nothing: along them no skein of the strip
is obtained by gluing the skeins of two copies of the strip, nor by gluing the skein of one
copy to itself. -/
theorem not_isSkeinGluing_strip_id {ι : Type} (i₁ i₂ : ι)
    (x₀ : ι → TangleSkein Bigon.orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A)
    (x : TangleSkein Bigon.orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A) :
    ¬ IsSkeinGluing (fun _ : ι => (id : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ)) i₁ i₂ x₀ x := by
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact GluedSkeinSanity.not_isGluedSkein_strip_id _ _ _ h
  · exact GluedSkeinSanity.not_isSelfGluedSkein_id _ _ h

/-- **Something that fails.**  The map which glues the disjoint union of two strips to itself
does not glue two copies of this disjoint union to each other: for two different surfaces the
gluing of a skein to itself is not a gluing of skeins, whatever the second skein. -/
theorem not_isSkeinGluing_strip_sumElim
    {j : Bool → (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ}
    (hjl : ∀ b z, ((j b (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j b (Sum.inl z)).2 = z.2)
    (hjr : ∀ b z, ((j b (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j b (Sum.inr z)).2 = z.2)
    (x₀ : Bool → TangleSkein (Bigon.orientation.sum Bigon.orientation)
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) Unit R A)
    (x : TangleSkein Bigon.orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A) :
    ¬ IsSkeinGluing j false true x₀ x := by
  refine not_isSkeinGluing_of_not_injective Bool.false_ne_true fun hinj => ?_
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e : j false (Sum.inl (⟨1, z1⟩, 0)) = j false (Sum.inr (⟨0, z0⟩, 0)) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [(hjl false _).1, (hjr false _).1]
      norm_num
    · rw [(hjl false _).2, (hjr false _).2]
  exact Sum.inl_ne_inr (hinj e)

end Strip

/-! ### Real examples on ideal triangles -/

section Triangles

open Surface Surface.IdealTriangulation Surface.IdealRealization QuantumTraceSanity
open GluingSanity (squareSide squareGluing)

variable {R : Type} [CommRing R] {A : Rˣ}

/-- The ideal triangle, a disc with three punctures on its boundary: the glued space of one
triangle.  Its three sides are its boundary components. -/
abbrev Triangle : Type := IdealRealization GluingSanity.triangleSide

/-- The ideal square cut by a diagonal: the glued space of two triangles, the faces `0` and
`1`, glued along the side `0` of each. -/
abbrev Square : Type := IdealRealization squareSide

/-- The middle of the side `k` of the ideal triangle. -/
noncomputable abbrev triangleMid (k : Fin 3) : Triangle :=
  IdealRealization.mk GluingSanity.triangleSide 0
    ⟨sideAt k (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩

/-- The middle of the side `k` of the face `f` of the ideal square. -/
noncomputable abbrev squareMid (f : Fin 2) (k : Fin 3) : Square :=
  IdealRealization.mk squareSide f ⟨sideAt k (1 / 2), sideAt_mem _ (by norm_num) (by norm_num)⟩

/-- **Two ideal triangles glued into the ideal square.**  Two copies of the ideal triangle are
glued, along the side `0` of each, into the ideal square cut by a diagonal
(`GluingSanity.squareGluing`).  There are framed links `K₀ false` and `K₀ true` of the two
triangles, arcs from the middle of the side `1`, at the heights `0` and `1`, to the middle of
the glued side `0`, both at the height `1 / 2`, and a framed link `K` of the square, an arc from
the middle of the side `1` of the first triangle, at the height `0`, across the diagonal to the
middle of the side `1` of the second triangle, at the height `1`, such that the skein of `K` is
obtained by gluing the skeins of the two arcs: each of the two has one point over the glued
side. -/
theorem exists_isSkeinGluing_squareArc (R : Type) [CommRing R] (A : Rˣ) :
    ∃ (K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary Square) Unit)
      (K₀ : Bool → StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary Triangle) Unit),
      IsSkeinGluing (fun b : Bool => cond b squareGluing.map₂ squareGluing.map₁) false true
          (fun b => TangleSkein.mk IdealRealization.orientation ((𝓡∂ 2).boundary Triangle)
            Unit R A (K₀ b))
          (TangleSkein.mk IdealRealization.orientation ((𝓡∂ 2).boundary Square) Unit R A K) ∧
        (K₀ false).IsVerticalArc (triangleMid 1, 0) (triangleMid 0, 1 / 2) () () ∧
        (K₀ true).IsVerticalArc (triangleMid 1, 1) (triangleMid 0, 1 / 2) () () ∧
        K.IsVerticalArc (squareMid 0 1, 0) (squareMid 1 1, 1) () () := by
  have hK := isCrossing_square.isTangleParam (h₀ := 0) (h₁ := 1) (r := 1 / 5) (by norm_num)
    (by norm_num)
  have hL := (isFaceArc_cornerPath (k := 0) (isBoundarySide_triangle _)
    (isBoundarySide_triangle _)).isTangleParam (h₀ := 0) (h₁ := (0 + 1) / 2) (r := 1 / 5)
    (by norm_num) (by norm_num)
  have hU := (isFaceArc_cornerPath (k := 0) (isBoundarySide_triangle _)
    (isBoundarySide_triangle _)).isTangleParam (h₀ := 1) (h₁ := (0 + 1) / 2) (r := 1 / 5)
    (by norm_num) (by norm_num)
  refine ⟨arcTangle hK () (), fun b => cond b (arcTangle hU () ()) (arcTangle hL () ()),
    Or.inl ⟨Bool.false_ne_true,
      contMDiff_map (fun _ => 0) (by decide) ![0, 1, 2] (by decide) ∞,
      preserves_map (fun _ => 0) (by decide) ![0, 1, 2] (by decide),
      contMDiff_map (fun _ => 1) (by decide) ![0, 3, 4] (by decide) ∞,
      preserves_map (fun _ => 1) (by decide) ![0, 3, 4] (by decide),
      arcTangle hK () (), arcTangle hL () (), arcTangle hU () (), ?_, rfl, rfl, rfl⟩,
    ?_, ?_, ?_⟩
  · exact (isGluing_crossArc_iff (side₁ := GluingSanity.triangleSide)
      (side₂ := GluingSanity.triangleSide) (side := squareSide) (φ₁ := fun _ => 0)
      (φ₂ := fun _ => 1) (ψ₁ := ![0, 1, 2]) (ψ₂ := ![0, 3, 4]) (f₁ := 0) (f₂ := 0) (k := 0)
      (l := 0) (by decide) (by decide) (by decide) (by decide) squareGluing.boundaryGluing
      (by decide) isCrossing_square (isBoundarySide_triangle 0) (isBoundarySide_triangle 0)
      (by norm_num) hK hL hU () () (arcTangle hL () ()) (arcTangle hU () ())).2 ⟨(), rfl, rfl⟩
  · have h : (arcTangle hL () ()).IsVerticalArc _ _ () () :=
      isVerticalArc_arcTangle_verticalBand (by norm_num) _
        ((isFaceArc_cornerPath (isBoundarySide_triangle _)
          (isBoundarySide_triangle _)).injOn_faceCurve Fact.out) () ()
    rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
    convert h using 2 <;> norm_num
  · have h : (arcTangle hU () ()).IsVerticalArc _ _ () () :=
      isVerticalArc_arcTangle_verticalBand (by norm_num) _
        ((isFaceArc_cornerPath (isBoundarySide_triangle _)
          (isBoundarySide_triangle _)).injOn_faceCurve Fact.out) () ()
    rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
    convert h using 2 <;> norm_num
  · have h : (arcTangle hK () ()).IsVerticalArc _ _ () () :=
      isVerticalArc_arcTangle_verticalBand (by norm_num) _
        (isCrossing_square.injOn_crossCurve Fact.out) () ()
    rw [crossCurve_zero, crossCurve_one] at h
    convert h using 2 <;> norm_num

/-- **One ideal triangle glued to itself, with the empty link.**  The model ideal triangle is
glued to itself along its sides `0` and `1`, two different boundary components
(`GluedSkeinSanity.foldTriangle`).  The empty skein of the folded triangle is obtained by
gluing the empty skein of the triangle to itself. -/
theorem isSkeinGluing_foldTriangle_empty :
    IsSkeinGluing (fun _ : Unit => GluedSkeinSanity.foldTriangle) () ()
      (fun _ => TangleSkein.mk ModelTriangle.orientation
        ((𝓡∂ 2).boundary ModelTriangle.{0}) Unit R A
        (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{0}) Unit))
      (TangleSkein.mk IdealRealization.orientation
        ((𝓡∂ 2).boundary GluedSkeinSanity.FoldedTriangle) Unit R A
        (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary GluedSkeinSanity.FoldedTriangle) Unit)) :=
  Or.inr ⟨rfl, GluedSkeinSanity.isSelfGluedSkein_foldTriangle_empty.2⟩

/-- **A real self-gluing of an ideal triangle.**  In the model ideal triangle there is a framed
link `K₁`, a vertical arc from the point of the side `2` at the parameter `1 / 3`, at the
height `0`, back to the point of the same side at the parameter `2 / 3`, at the height `1`;
it has no point over the sides `0` and `1`.  Along the fold of these two sides it closes up into
its image `K`, a framed link of the folded triangle which is not empty, and the skein of `K` is
obtained by gluing the skein of `K₁` to itself. -/
theorem exists_isSkeinGluing_foldTriangle (R : Type) [CommRing R] (A : Rˣ) :
    ∃ (K₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{0}) Unit)
      (K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary GluedSkeinSanity.FoldedTriangle) Unit),
      K₁.IsVerticalArc
        (ModelTriangle.triangulation.{0}.faceMap ()
          ⟨sideAt 2 (1 / 3), sideAt_mem _ (by norm_num) (by norm_num)⟩, 0)
        (ModelTriangle.triangulation.{0}.faceMap ()
          ⟨sideAt 2 (2 / 3), sideAt_mem _ (by norm_num) (by norm_num)⟩, 1) () () ∧
      K.1.1 = Prod.map GluedSkeinSanity.foldTriangle (id : ℝ → ℝ) '' K₁.1.1 ∧ K.1.1 ≠ ∅ ∧
      IsSkeinGluing (fun _ : Unit => GluedSkeinSanity.foldTriangle) () ()
        (fun _ => TangleSkein.mk ModelTriangle.orientation
          ((𝓡∂ 2).boundary ModelTriangle.{0}) Unit R A K₁)
        (TangleSkein.mk IdealRealization.orientation
          ((𝓡∂ 2).boundary GluedSkeinSanity.FoldedTriangle) Unit R A K) := by
  obtain ⟨K₁, K, h1, h2, h3, h4⟩ := GluedSkeinSanity.exists_isSelfGluedSkein_foldTriangle R A
  exact ⟨K₁, K, h1, h2, h3, Or.inr ⟨rfl, h4⟩⟩

end Triangles

end Skein.SkeinGluingSanity
