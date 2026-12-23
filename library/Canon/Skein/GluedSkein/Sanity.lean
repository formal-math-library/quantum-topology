/-
Tests for the gluing of skeins.
-/
import Canon.Skein.GluedSkein
import Canon.Skein.TangleGluing.Sanity
import Canon.Skein.TangleRelations.Sanity
import Canon.Lemmas.Skein.BigonHalves
import Canon.Lemmas.Skein.BigonHalvesCut
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.QuantumTrace.TriangleArc
import Canon.Lemmas.QuantumTrace.Unique.MissSide
import Canon.Lemmas.Skein.GluedClassUnique
import Canon.Lemmas.Skein.TangleGluingUnique
import Canon.Lemmas.Skein.TangleLocalImage
import Canon.Lemmas.Surface.IdealRealization.Connected
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide
import Canon.Lemmas.Surface.ModelTriangle
import Canon.Lemmas.Surface.PuncturedBorderedSum

/-!
# Tests for `Skein.IsGluedSkein` and `Skein.IsSelfGluedSkein`

* First properties of the gluing of two skeins: the two skeins play symmetric roles; the empty
  skeins glue to the empty skein exactly when the maps glue the surfaces, smoothly and compatibly
  with the orientations; the glued skeins are represented by framed links which meet the two
  glued boundary components at the same points, which are ends of both, so they have equally
  many points there.
* Values, through linear functionals on the skein modules: at `A⁴ = -1` the skein obtained by
  gluing the empty skeins is the empty skein and no other one, and a framed link that is not
  empty does not glue to the empty skein; at `A + A⁻¹ = 1` the zero skein is neither glued nor
  obtained by gluing.
* The same for the gluing of one skein to itself; moreover nothing is glued along the identity
  map or along an injective map.
* What is chosen when a skein is glued to itself: on framed links nothing, the glued link and
  the link that is glued determine each other; a skein is glued exactly when one of the framed
  links that represent it closes up, and the glued skein is the skein of the one link into which
  that link closes up.
* The two notions agree: for two non-empty surfaces glued along a boundary component of each,
  gluing a skein of the disjoint union to itself is gluing the two skeins of which it is the
  tensor product, under the identification of the skein module of a disjoint union with the
  tensor product of the skein modules.
* The glued skein is unique, for punctured surfaces: if the glued surface has no boundary, it is
  determined by the skeins that are glued, whichever framed links represent them; if the glued
  surface has a boundary, the same holds for the sums of its states with given words over the
  boundary components, in the stated skein module.
* Real examples, given by equations, on surfaces as in the source: the skein of the arc across
  the strip `[0, 1] × ℝ`, an oriented surface with two boundary lines, is obtained by gluing the
  skeins of the arcs across its two halves, and also by gluing to itself the skein of these two
  arcs in the disjoint union of two strips.
* Things that fail on the strip: a piece with the opposite orientation, for a gluing and for a
  self-gluing; the identity maps; an arc and the empty skein.
* The self-gluings of the source, of a triangulated surface along two of its boundary edges: a
  framed link with no point over the two glued edges closes up into its image, and the glued
  skein is the same for two such links joined by an isotopy through such links.
* A real self-gluing of a connected surface: the ideal triangle with two of its sides glued to
  each other, for the empty skein and for the skein of an arc that leaves the third side and
  returns to it.
-/

namespace Skein.GluedSkeinSanity

open scoped Manifold ContDiff TensorProduct
open Set

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {A : Rˣ}
  {j₁ : S₁ → S} {j₂ : S₂ → S} {j : S₁ → S}

/-! ### Gluing two skeins: first properties -/

/-- The two skeins that are glued play symmetric roles. -/
theorem isGluedSkein_comm {x₁ : TangleSkein o₁ (I.boundary S₁) Unit R A}
    {x₂ : TangleSkein o₂ (I.boundary S₂) Unit R A} {x : TangleSkein o (I.boundary S) Unit R A} :
    IsGluedSkein j₁ j₂ x₁ x₂ x ↔ IsGluedSkein j₂ j₁ x₂ x₁ x := by
  constructor
  · rintro ⟨h1, h2, h3, h4, K, K₁, K₂, hK, e₁, e₂, e⟩
    exact ⟨h3, h4, h1, h2, K, K₂, K₁, TangleGluingSanity.isGluing_comm.1 hK, e₂, e₁, e⟩
  · rintro ⟨h1, h2, h3, h4, K, K₁, K₂, hK, e₁, e₂, e⟩
    exact ⟨h3, h4, h1, h2, K, K₂, K₁, TangleGluingSanity.isGluing_comm.1 hK, e₂, e₁, e⟩

/-- The empty skeins of two surfaces glue to the empty skein exactly when the two maps glue the
surfaces: they are smooth, preserve the orientations and glue a boundary component of the first
surface to a boundary component of the second. -/
theorem isGluedSkein_mk_empty_iff :
    IsGluedSkein j₁ j₂
        (TangleSkein.mk o₁ (I.boundary S₁) Unit R A (StatedTangle.empty I (I.boundary S₁) Unit))
        (TangleSkein.mk o₂ (I.boundary S₂) Unit R A (StatedTangle.empty I (I.boundary S₂) Unit))
        (TangleSkein.mk o (I.boundary S) Unit R A (StatedTangle.empty I (I.boundary S) Unit)) ↔
      ContMDiff I I ∞ j₁ ∧ o₁.Preserves o j₁ ∧ ContMDiff I I ∞ j₂ ∧ o₂.Preserves o j₂ ∧
        IsBoundaryGluing I j₁ j₂ := by
  constructor
  · rintro ⟨h1, h2, h3, h4, K, K₁, K₂, hK, -⟩
    exact ⟨h1, h2, h3, h4, hK.1⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, _, _, _, (TangleGluingSanity.isGluing_empty_iff j₁ j₂).2 h5, rfl, rfl,
      rfl⟩

/-- **Equally many points over the two glued components.**  If a skein is obtained by gluing
two skeins, these are represented by framed links which cross the glued boundary components at
the same points: over two points of `S₁` and `S₂` that are glued to each other the two links
have the same heights, and each of these points is an end of both links. -/
theorem exists_mem_iff_of_isGluedSkein {x₁ : TangleSkein o₁ (I.boundary S₁) Unit R A}
    {x₂ : TangleSkein o₂ (I.boundary S₂) Unit R A} {x : TangleSkein o (I.boundary S) Unit R A}
    (h : IsGluedSkein j₁ j₂ x₁ x₂ x) :
    ∃ (K₁ : StatedTangle I (I.boundary S₁) Unit) (K₂ : StatedTangle I (I.boundary S₂) Unit),
      x₁ = TangleSkein.mk o₁ (I.boundary S₁) Unit R A K₁ ∧
      x₂ = TangleSkein.mk o₂ (I.boundary S₂) Unit R A K₂ ∧
      ∀ (z₁ : S₁) (z₂ : S₂), j₁ z₁ = j₂ z₂ → ∀ t : ℝ,
        ((z₁, t) ∈ K₁.1.1 ↔ (z₂, t) ∈ K₂.1.1) ∧
        ((z₁, t) ∈ K₁.1.1 → (z₁, t) ∈ K₁.1.2 () ∧ (z₂, t) ∈ K₂.1.2 ()) := by
  obtain ⟨-, -, -, -, K, K₁, K₂, hK, e₁, e₂, -⟩ := h
  refine ⟨K₁, K₂, e₁, e₂, fun z₁ z₂ e t => ⟨TangleGluingSanity.mem_bands_iff_of_eq hK e t,
    fun ht => ?_⟩⟩
  obtain ⟨l, hl⟩ := TangleGluingSanity.exists_mem_ends_of_isGluing hK e ht
  exact hl

/-- **A value.**  At `A⁴ = -1`, over a ring that is not trivial, the skein obtained by gluing
the empty skeins of two surfaces is the empty skein of the glued surface, and no other one. -/
theorem eq_mk_empty_of_isGluedSkein [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    {x : TangleSkein o (I.boundary S) Unit R A}
    (h : IsGluedSkein j₁ j₂
      (TangleSkein.mk o₁ (I.boundary S₁) Unit R A (StatedTangle.empty I (I.boundary S₁) Unit))
      (TangleSkein.mk o₂ (I.boundary S₂) Unit R A (StatedTangle.empty I (I.boundary S₂) Unit))
      x) :
    x = TangleSkein.mk o (I.boundary S) Unit R A (StatedTangle.empty I (I.boundary S) Unit) := by
  obtain ⟨-, -, -, -, K, K₁, K₂, hK, e₁, e₂, rfl⟩ := h
  obtain ⟨f₁, hf₁, hf₁'⟩ := TangleRelationsSanity.exists_indicator_empty
    (X := I.boundary S₁) (L := Unit) o₁ R A hA
  obtain ⟨f₂, hf₂, hf₂'⟩ := TangleRelationsSanity.exists_indicator_empty
    (X := I.boundary S₂) (L := Unit) o₂ R A hA
  have hK₁ : K₁.1.1 = ∅ := by
    by_contra hne
    have h0 := hf₁' K₁ hne
    rw [← e₁, hf₁ _ rfl] at h0
    exact one_ne_zero h0
  have hK₂ : K₂.1.1 = ∅ := by
    by_contra hne
    have h0 := hf₂' K₂ hne
    rw [← e₂, hf₂ _ rfl] at h0
    exact one_ne_zero h0
  have hKe : K.1.1 = ∅ := by
    rw [TangleGluingSanity.bands_eq_union hK, hK₁, hK₂, image_empty, image_empty, union_empty]
  rw [StatedTangle.eq_empty_of_fst_eq_empty hKe]

/-- **Something that fails.**  At `A⁴ = -1`, over a ring that is not trivial, a framed link that
is not empty does not glue with any skein to the empty skein: the link obtained by gluing
contains its pieces. -/
theorem not_isGluedSkein_mk_empty [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    {K₁ : StatedTangle I (I.boundary S₁) Unit} (hK₁ : K₁.1.1 ≠ ∅)
    (x₂ : TangleSkein o₂ (I.boundary S₂) Unit R A) :
    ¬ IsGluedSkein j₁ j₂ (TangleSkein.mk o₁ (I.boundary S₁) Unit R A K₁) x₂
      (TangleSkein.mk o (I.boundary S) Unit R A (StatedTangle.empty I (I.boundary S) Unit)) := by
  rintro ⟨-, -, -, -, K, K₁', K₂', hK, e₁, -, e⟩
  obtain ⟨f₁, hf₁, hf₁'⟩ := TangleRelationsSanity.exists_indicator_empty
    (X := I.boundary S₁) (L := Unit) o₁ R A hA
  obtain ⟨f, hf, hf'⟩ := TangleRelationsSanity.exists_indicator_empty
    (X := I.boundary S) (L := Unit) o R A hA
  have hne₁ : K₁'.1.1 ≠ ∅ := by
    intro h0
    have h1 := hf₁ K₁' h0
    rw [← e₁, hf₁' K₁ hK₁] at h1
    exact zero_ne_one h1
  have hne : K.1.1 ≠ ∅ := by
    intro h0
    apply hne₁
    rw [hK.2.1, h0, preimage_empty]
  have h1 := hf' K hne
  rw [← e, hf _ rfl] at h1
  exact one_ne_zero h1

/-- At `A + A⁻¹ = 1`, over a ring that is not trivial, no framed link has the skein `0`, so the
zero skein is not obtained by gluing and is not glued to anything. -/
theorem ne_zero_of_isGluedSkein [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    {x₁ : TangleSkein o₁ (I.boundary S₁) Unit R A} {x₂ : TangleSkein o₂ (I.boundary S₂) Unit R A}
    {x : TangleSkein o (I.boundary S) Unit R A} (h : IsGluedSkein j₁ j₂ x₁ x₂ x) :
    x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x ≠ 0 := by
  obtain ⟨-, -, -, -, K, K₁, K₂, -, rfl, rfl, rfl⟩ := h
  exact ⟨TangleRelationsSanity.mk_ne_zero o₁ R A hA K₁,
    TangleRelationsSanity.mk_ne_zero o₂ R A hA K₂, TangleRelationsSanity.mk_ne_zero o R A hA K⟩

/-! ### Gluing a skein to itself: first properties -/

/-- The empty skein glues to itself to the empty skein exactly when the map glues the surface to
itself: it is smooth, preserves the orientations and glues two different boundary components to
each other. -/
theorem isSelfGluedSkein_mk_empty_iff :
    IsSelfGluedSkein j
        (TangleSkein.mk o₁ (I.boundary S₁) Unit R A (StatedTangle.empty I (I.boundary S₁) Unit))
        (TangleSkein.mk o (I.boundary S) Unit R A (StatedTangle.empty I (I.boundary S) Unit)) ↔
      ContMDiff I I ∞ j ∧ o₁.Preserves o j ∧ IsBoundarySelfGluing I j := by
  constructor
  · rintro ⟨h1, h2, K, K₁, hK, -⟩
    exact ⟨h1, h2, hK.1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, _, _, ⟨h3, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩, rfl, rfl⟩

/-- **Something that fails.**  The identity map glues nothing, so no skein is obtained by gluing
a skein to itself along it. -/
theorem not_isSelfGluedSkein_id (x₁ x : TangleSkein o (I.boundary S) Unit R A) :
    ¬ IsSelfGluedSkein (id : S → S) x₁ x := by
  rintro ⟨-, -, K, K₁, hK, -⟩
  exact TangleGluingSanity.not_isSelfGluing_id K K₁ hK

/-- **Something that fails.**  An injective map, such as the inclusion of a subsurface, glues
nothing: a skein is glued to itself only along a map that identifies two boundary components. -/
theorem not_isSelfGluedSkein_of_injective (hj : Function.Injective j)
    (x₁ : TangleSkein o₁ (I.boundary S₁) Unit R A) (x : TangleSkein o (I.boundary S) Unit R A) :
    ¬ IsSelfGluedSkein j x₁ x := by
  rintro ⟨-, -, K, K₁, hK, -⟩
  exact (TangleGluingSanity.surjective_of_isSelfGluing hK).2 hj

/-- **Equally many points over the two glued components.**  If a skein is obtained by gluing a
skein to itself, the latter is represented by a framed link which crosses the two glued boundary
components at matching points: over two different points of `S₁` that are glued to each other
the link has the same heights, and each of these points is an end of the link. -/
theorem exists_mem_iff_of_isSelfGluedSkein {x₁ : TangleSkein o₁ (I.boundary S₁) Unit R A}
    {x : TangleSkein o (I.boundary S) Unit R A} (h : IsSelfGluedSkein j x₁ x) :
    ∃ K₁ : StatedTangle I (I.boundary S₁) Unit,
      x₁ = TangleSkein.mk o₁ (I.boundary S₁) Unit R A K₁ ∧
      ∀ z z' : S₁, z ≠ z' → j z = j z' → ∀ t : ℝ,
        ((z, t) ∈ K₁.1.1 ↔ (z', t) ∈ K₁.1.1) ∧
        ((z, t) ∈ K₁.1.1 → (z, t) ∈ K₁.1.2 () ∧ (z', t) ∈ K₁.1.2 ()) := by
  obtain ⟨-, -, K, K₁, hK, e₁, -⟩ := h
  refine ⟨K₁, e₁, fun z z' hne e t => ⟨?_, fun ht => ?_⟩⟩
  · rw [hK.2.1, mem_preimage, mem_preimage, Prod.map_apply, Prod.map_apply, e]
  · obtain ⟨l, hl⟩ := TangleGluingSanity.exists_mem_ends_of_isSelfGluing hK hne e ht
    exact hl

/-- **A value.**  At `A⁴ = -1`, over a ring that is not trivial, the skein obtained by gluing
the empty skein to itself is the empty skein of the glued surface, and no other one. -/
theorem eq_mk_empty_of_isSelfGluedSkein [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    {x : TangleSkein o (I.boundary S) Unit R A}
    (h : IsSelfGluedSkein j
      (TangleSkein.mk o₁ (I.boundary S₁) Unit R A (StatedTangle.empty I (I.boundary S₁) Unit))
      x) :
    x = TangleSkein.mk o (I.boundary S) Unit R A (StatedTangle.empty I (I.boundary S) Unit) := by
  obtain ⟨-, -, K, K₁, hK, e₁, rfl⟩ := h
  obtain ⟨f₁, hf₁, hf₁'⟩ := TangleRelationsSanity.exists_indicator_empty
    (X := I.boundary S₁) (L := Unit) o₁ R A hA
  have hK₁ : K₁.1.1 = ∅ := by
    by_contra hne
    have h0 := hf₁' K₁ hne
    rw [← e₁, hf₁ _ rfl] at h0
    exact one_ne_zero h0
  have hKe : K.1.1 = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨z, hz⟩ := (TangleGluingSanity.surjective_of_isSelfGluing hK).1 q.1
    have hmem : (z, q.2) ∈ K₁.1.1 := by
      rw [hK.2.1, mem_preimage, Prod.map_apply, hz]
      exact hq
    rw [hK₁] at hmem
    exact hmem
  rw [StatedTangle.eq_empty_of_fst_eq_empty hKe]

/-- **Something that fails.**  At `A⁴ = -1`, over a ring that is not trivial, a framed link that
is not empty does not glue to itself to the empty skein. -/
theorem not_isSelfGluedSkein_mk_empty [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    {K₁ : StatedTangle I (I.boundary S₁) Unit} (hK₁ : K₁.1.1 ≠ ∅) :
    ¬ IsSelfGluedSkein j (TangleSkein.mk o₁ (I.boundary S₁) Unit R A K₁)
      (TangleSkein.mk o (I.boundary S) Unit R A (StatedTangle.empty I (I.boundary S) Unit)) := by
  rintro ⟨-, -, K, K₁', hK, e₁, e⟩
  obtain ⟨f₁, hf₁, hf₁'⟩ := TangleRelationsSanity.exists_indicator_empty
    (X := I.boundary S₁) (L := Unit) o₁ R A hA
  obtain ⟨f, hf, hf'⟩ := TangleRelationsSanity.exists_indicator_empty
    (X := I.boundary S) (L := Unit) o R A hA
  have hne₁ : K₁'.1.1 ≠ ∅ := by
    intro h0
    have h1 := hf₁ K₁' h0
    rw [← e₁, hf₁' K₁ hK₁] at h1
    exact zero_ne_one h1
  have hne : K.1.1 ≠ ∅ := by
    intro h0
    apply hne₁
    rw [hK.2.1, h0, preimage_empty]
  have h1 := hf' K hne
  rw [← e, hf _ rfl] at h1
  exact one_ne_zero h1

/-- At `A + A⁻¹ = 1`, over a ring that is not trivial, no framed link has the skein `0`, so the
zero skein is not obtained by gluing a skein to itself and is not glued to itself. -/
theorem ne_zero_of_isSelfGluedSkein [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    {x₁ : TangleSkein o₁ (I.boundary S₁) Unit R A} {x : TangleSkein o (I.boundary S) Unit R A}
    (h : IsSelfGluedSkein j x₁ x) : x₁ ≠ 0 ∧ x ≠ 0 := by
  obtain ⟨-, -, K, K₁, -, rfl, rfl⟩ := h
  exact ⟨TangleRelationsSanity.mk_ne_zero o₁ R A hA K₁, TangleRelationsSanity.mk_ne_zero o R A hA K⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [IsManifold I ∞ S₁] in
/-- **The framed links determine each other.**  Along a given map, the framed link `K` into
which a framed link `K₁` closes up is the only one, and `K₁` is the only framed link that closes
up into `K`: on framed links, gluing a link to itself is a one-to-one correspondence, in which
nothing is chosen. -/
theorem isSelfGluing_eq_iff {K K' : StatedTangle I (I.boundary S) Unit}
    {K₁ K₁' : StatedTangle I (I.boundary S₁) Unit} (h : K.IsSelfGluing j K₁)
    (h' : K'.IsSelfGluing j K₁') : K = K' ↔ K₁ = K₁' := by
  constructor
  · rintro rfl
    exact StatedTangle.ext_of_fst_eq (h.2.1.trans h'.2.1.symm)
  · rintro rfl
    exact StatedTangle.IsSelfGluing.eq_of_pieces h h'

/-- **What is chosen.**  A skein `x` is obtained by gluing the skein `x₁` to itself exactly when
the map is smooth and preserves the orientations and `x₁` is the skein of a framed link `K₁`
which closes up into a framed link `K`, the only one into which it closes up, whose skein is
`x`: the framed link that represents `x₁` is the only choice, and it determines `x`. -/
theorem isSelfGluedSkein_iff_exists_unique {x₁ : TangleSkein o₁ (I.boundary S₁) Unit R A}
    {x : TangleSkein o (I.boundary S) Unit R A} :
    IsSelfGluedSkein j x₁ x ↔ ContMDiff I I ∞ j ∧ o₁.Preserves o j ∧
      ∃ K₁ : StatedTangle I (I.boundary S₁) Unit,
        x₁ = TangleSkein.mk o₁ (I.boundary S₁) Unit R A K₁ ∧
        ∃ K : StatedTangle I (I.boundary S) Unit, K.IsSelfGluing j K₁ ∧
          (∀ K' : StatedTangle I (I.boundary S) Unit, K'.IsSelfGluing j K₁ → K' = K) ∧
          x = TangleSkein.mk o (I.boundary S) Unit R A K := by
  constructor
  · rintro ⟨h1, h2, K, K₁, hK, e₁, e⟩
    exact ⟨h1, h2, K₁, e₁, K, hK, fun K' hK' => (isSelfGluing_eq_iff hK' hK).2 rfl, e⟩
  · rintro ⟨h1, h2, K₁, e₁, K, hK, -, e⟩
    exact ⟨h1, h2, K, K₁, hK, e₁, e⟩

/-! ### Gluing two skeins is gluing to itself a skein of the disjoint union -/

/-- A point of the first summand lies in the union of two sets over the two summands exactly
when it lies in the first set. -/
theorem mem_union_image_inl_iff {α β : Type*} (B₁ : Set (α × ℝ)) (B₂ : Set (β × ℝ)) (p : α × ℝ) :
    ((Sum.inl p.1 : α ⊕ β), p.2) ∈ Prod.map Sum.inl (id : ℝ → ℝ) '' B₁ ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' B₂ ↔ p ∈ B₁ := by
  constructor
  · rintro (⟨q, hq, e⟩ | ⟨q, -, e⟩)
    · have e1 : q.1 = p.1 := Sum.inl_injective (Prod.ext_iff.1 e).1
      have e2 : q.2 = p.2 := (Prod.ext_iff.1 e).2
      rwa [← Prod.ext e1 e2]
    · exact absurd (Prod.ext_iff.1 e).1 Sum.inr_ne_inl
  · exact fun hp => Or.inl ⟨p, hp, rfl⟩

/-- A point of the second summand lies in the union of two sets over the two summands exactly
when it lies in the second set. -/
theorem mem_union_image_inr_iff {α β : Type*} (B₁ : Set (α × ℝ)) (B₂ : Set (β × ℝ)) (p : β × ℝ) :
    ((Sum.inr p.1 : α ⊕ β), p.2) ∈ Prod.map Sum.inl (id : ℝ → ℝ) '' B₁ ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' B₂ ↔ p ∈ B₂ := by
  constructor
  · rintro (⟨q, -, e⟩ | ⟨q, hq, e⟩)
    · exact absurd (Prod.ext_iff.1 e).1 Sum.inl_ne_inr
    · have e1 : q.1 = p.1 := Sum.inr_injective (Prod.ext_iff.1 e).1
      have e2 : q.2 = p.2 := (Prod.ext_iff.1 e).2
      rwa [← Prod.ext e1 e2]
  · exact fun hp => Or.inr ⟨p, hp, rfl⟩

/-- **The two notions agree.**  Let `j₁` and `j₂` glue two non-empty surfaces `S₁` and `S₂` along
a boundary component of each, and let `e` be the identification of the tensor product of the
skein modules of `S₁` and `S₂` with the skein module of their disjoint union, which sends the
tensor product of the skeins of two framed links to the skein of their union.  Then a skein `x`
is obtained by gluing the skein `y` of the disjoint union to itself, along the map induced by
`j₁` and `j₂`, exactly when `y` is the tensor product `x₁ ⊗ x₂` of two skeins and `x` is
obtained by gluing `x₁` and `x₂`. -/
theorem isSelfGluedSkein_sumElim_iff [Nonempty S₁] [Nonempty S₂] (hj : IsBoundaryGluing I j₁ j₂)
    {e : (TangleSkein o₁ (I.boundary S₁) Unit R A ⊗[R] TangleSkein o₂ (I.boundary S₂) Unit R A)
      ≃ₗ[R] TangleSkein (o₁.sum o₂) (I.boundary (S₁ ⊕ S₂)) Unit R A}
    (he : ∀ (T₁ : StatedTangle I (I.boundary S₁) Unit) (T₂ : StatedTangle I (I.boundary S₂) Unit)
      (T : StatedTangle I (I.boundary (S₁ ⊕ S₂)) Unit),
      T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
      (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
      e (TangleSkein.mk o₁ (I.boundary S₁) Unit R A T₁ ⊗ₜ[R]
          TangleSkein.mk o₂ (I.boundary S₂) Unit R A T₂) =
        TangleSkein.mk (o₁.sum o₂) (I.boundary (S₁ ⊕ S₂)) Unit R A T)
    (y : TangleSkein (o₁.sum o₂) (I.boundary (S₁ ⊕ S₂)) Unit R A)
    (x : TangleSkein o (I.boundary S) Unit R A) :
    IsSelfGluedSkein (Sum.elim j₁ j₂) y x ↔
      ∃ (x₁ : TangleSkein o₁ (I.boundary S₁) Unit R A)
        (x₂ : TangleSkein o₂ (I.boundary S₂) Unit R A),
        y = e (x₁ ⊗ₜ[R] x₂) ∧ IsGluedSkein j₁ j₂ x₁ x₂ x := by
  have hlink : ∀ {K : StatedTangle I (I.boundary S) Unit}
      {K₁ : StatedTangle I (I.boundary S₁) Unit} {K₂ : StatedTangle I (I.boundary S₂) Unit}
      {K₁₂ : StatedTangle I (I.boundary (S₁ ⊕ S₂)) Unit},
      K₁₂.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' K₁.1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' K₂.1.1 →
      (∀ l, K₁₂.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' K₁.1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' K₂.1.2 l) →
      (StatedTangle.IsSelfGluing (Sum.elim j₁ j₂) K K₁₂ ↔
        StatedTangle.IsGluing j₁ j₂ K K₁ K₂) := by
    intro K K₁ K₂ K₁₂ hb hl
    refine TangleGluingSanity.isSelfGluing_sumElim_iff hj (fun p => ?_) (fun p => ?_)
      (fun l p => ?_) (fun l p => ?_)
    · rw [hb]
      exact (mem_union_image_inl_iff _ _ p).symm
    · rw [hb]
      exact (mem_union_image_inr_iff _ _ p).symm
    · rw [hl]
      exact (mem_union_image_inl_iff _ _ p).symm
    · rw [hl]
      exact (mem_union_image_inr_iff _ _ p).symm
  constructor
  · rintro ⟨hs, hp, K, K₁₂, hK, rfl, rfl⟩
    have key : ∀ (X₁ : Set S₁) (X₂ : Set S₂), Sum.inl ⁻¹' I.boundary (S₁ ⊕ S₂) = X₁ →
        Sum.inr ⁻¹' I.boundary (S₁ ⊕ S₂) = X₂ → ∃ (T₁ : StatedTangle I X₁ Unit)
        (T₂ : StatedTangle I X₂ Unit),
        K₁₂.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 ∧
        ∀ l, K₁₂.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l := by
      rintro _ _ rfl rfl
      exact ⟨_, _, StatedTangle.sum_parts o₁ o₂ K₁₂⟩
    obtain ⟨K₁, K₂, hb, hl⟩ := key _ _ preimage_inl_boundary_sum preimage_inr_boundary_sum
    have hp' := (Manifold.Orientation.preserves_sum_iff o₁ o₂ o _).1 hp
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr] at hp'
    refine ⟨_, _, (he K₁ K₂ K₁₂ hb hl).symm, ?_, hp'.1, ?_, hp'.2, K, K₁, K₂,
      (hlink hb hl).1 hK, rfl, rfl, rfl⟩
    · have := hs.comp (ContMDiff.inl (I := I) (M := S₁) (M' := S₂))
      rwa [Sum.elim_comp_inl] at this
    · have := hs.comp (ContMDiff.inr (I := I) (M := S₁) (M' := S₂))
      rwa [Sum.elim_comp_inr] at this
  · rintro ⟨x₁, x₂, rfl, h1, h2, h3, h4, K, K₁, K₂, hK, rfl, rfl, rfl⟩
    have key : ∀ (X₁ : Set S₁) (X₂ : Set S₂), Sum.inl ⁻¹' I.boundary (S₁ ⊕ S₂) = X₁ →
        Sum.inr ⁻¹' I.boundary (S₁ ⊕ S₂) = X₂ → ∀ (T₁ : StatedTangle I X₁ Unit)
        (T₂ : StatedTangle I X₂ Unit), ∃ T : StatedTangle I (I.boundary (S₁ ⊕ S₂)) Unit,
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 ∧
        ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l := by
      rintro _ _ rfl rfl T₁ T₂
      exact StatedTangle.exists_sum_union o₁ o₂ T₁ T₂
    obtain ⟨K₁₂, hb, hl⟩ := key _ _ preimage_inl_boundary_sum preimage_inr_boundary_sum K₁ K₂
    refine ⟨h1.sumElim h3, ?_, K, K₁₂, (hlink hb hl).2 hK, he K₁ K₂ K₁₂ hb hl, rfl⟩
    rw [Manifold.Orientation.preserves_sum_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact ⟨h2, h4⟩

/-- The identification of `isSelfGluedSkein_sumElim_iff` exists: the skein module of the
disjoint union of two non-empty oriented surfaces is the tensor product of the skein modules of
the two surfaces, the skein of the union of two framed links being the tensor product of their
skeins. -/
theorem exists_linearEquiv_sum_unit [Nonempty S₁] [Nonempty S₂] (o₁ : Manifold.Orientation I S₁)
    (o₂ : Manifold.Orientation I S₂) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : (TangleSkein o₁ (I.boundary S₁) Unit R A ⊗[R] TangleSkein o₂ (I.boundary S₂) Unit R A)
        ≃ₗ[R] TangleSkein (o₁.sum o₂) (I.boundary (S₁ ⊕ S₂)) Unit R A,
      ∀ (T₁ : StatedTangle I (I.boundary S₁) Unit) (T₂ : StatedTangle I (I.boundary S₂) Unit)
        (T : StatedTangle I (I.boundary (S₁ ⊕ S₂)) Unit),
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
        (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
        e (TangleSkein.mk o₁ (I.boundary S₁) Unit R A T₁ ⊗ₜ[R]
            TangleSkein.mk o₂ (I.boundary S₂) Unit R A T₂) =
          TangleSkein.mk (o₁.sum o₂) (I.boundary (S₁ ⊕ S₂)) Unit R A T :=
  TangleSkein.exists_linearEquiv_sum o₁ o₂ Unit R A preimage_inl_boundary_sum
    preimage_inr_boundary_sum

/-- If a skein is obtained by gluing the skeins of two framed links, it is obtained by gluing to
itself the skein of their union, a framed link of the disjoint union of the two surfaces. -/
theorem isSelfGluedSkein_of_isGluedSkein_mk [Nonempty S₁] [Nonempty S₂]
    {K₁ : StatedTangle I (I.boundary S₁) Unit} {K₂ : StatedTangle I (I.boundary S₂) Unit}
    {K₁₂ : StatedTangle I (I.boundary (S₁ ⊕ S₂)) Unit}
    (hb : K₁₂.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' K₁.1.1 ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' K₂.1.1)
    {x : TangleSkein o (I.boundary S) Unit R A}
    (h : IsGluedSkein j₁ j₂ (TangleSkein.mk o₁ (I.boundary S₁) Unit R A K₁)
      (TangleSkein.mk o₂ (I.boundary S₂) Unit R A K₂) x) :
    IsSelfGluedSkein (Sum.elim j₁ j₂)
      (TangleSkein.mk (o₁.sum o₂) (I.boundary (S₁ ⊕ S₂)) Unit R A K₁₂) x := by
  obtain ⟨e, he⟩ := exists_linearEquiv_sum_unit o₁ o₂ R A
  have key : ∀ (X₁ : Set S₁) (X₂ : Set S₂), Sum.inl ⁻¹' I.boundary (S₁ ⊕ S₂) = X₁ →
      Sum.inr ⁻¹' I.boundary (S₁ ⊕ S₂) = X₂ → ∀ (T₁ : StatedTangle I X₁ Unit)
      (T₂ : StatedTangle I X₂ Unit), ∃ T : StatedTangle I (I.boundary (S₁ ⊕ S₂)) Unit,
      T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 ∧
      ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l := by
    rintro _ _ rfl rfl T₁ T₂
    exact StatedTangle.exists_sum_union o₁ o₂ T₁ T₂
  obtain ⟨T, hT, hl⟩ := key _ _ preimage_inl_boundary_sum preimage_inr_boundary_sum K₁ K₂
  have hK : K₁₂ = T := StatedTangle.ext_of_fst_eq (hb.trans hT.symm)
  rw [hK]
  exact (isSelfGluedSkein_sumElim_iff h.2.2.2.2.choose_spec.choose_spec.choose_spec.1.1 he _ _).2
    ⟨_, _, (he K₁ K₂ T hT hl).symm, h⟩

end General

/-! ### The glued skein is determined by the skeins that are glued -/

section Unique

variable {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {o : Manifold.Orientation (𝓡∂ 2) S}
  {R : Type*} [CommRing R] {A r : Rˣ} {j₁ : S₁ → S} {j₂ : S₂ → S} {j : S₁ → S}

/-- A punctured bordered surface that is glued to itself is glued along two of its boundary
edges. -/
theorem exists_isEdgeGluing (ho : Surface.IsPuncturedBordered o₁)
    {x₁ : TangleSkein o₁ ((𝓡∂ 2).boundary S₁) Unit R A}
    {x : TangleSkein o ((𝓡∂ 2).boundary S) Unit R A} (h : IsSelfGluedSkein j x₁ x) :
    ∃ a b : Set S₁, Surface.IsEdgeGluing o₁ o a b j := by
  obtain ⟨hs, hp, K, K₁, ⟨⟨hq, y, hy, z, hz, hyz, him, hfib⟩, -⟩, -⟩ := h
  have hne : connectedComponentIn ((𝓡∂ 2).boundary S₁) y ≠
      connectedComponentIn ((𝓡∂ 2).boundary S₁) z := fun e =>
    hyz (e ▸ mem_connectedComponentIn hz)
  have hdis : ∀ v, v ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) y →
      v ∉ connectedComponentIn ((𝓡∂ 2).boundary S₁) z := fun v h1 h2 =>
    hne ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
  refine ⟨_, _, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩, hne, hs, hp, hq, him, fun v hv w hw e => ?_,
    fun v hv w hw e => ?_, hfib, S₁, _, _, inferInstance, o₁, Diffeomorph.refl (𝓡∂ 2) S₁ ∞, ho, ?_⟩
  · rcases hfib v w e with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 (hdis w hw)
    · exact absurd h1 (hdis v hv)
  · rcases hfib v w e with h1 | ⟨h1, -⟩ | ⟨-, h1⟩
    · exact h1
    · exact absurd hv (hdis v h1)
    · exact absurd hw (hdis w h1)
  · exact Manifold.Orientation.Preserves.id o₁

/-- **The glued skein is unique.**  Let a punctured bordered surface `S₁` be glued to itself and
let the glued surface have no boundary.  The skein which is obtained by gluing a skein `x₁` of
`S₁` to itself is determined by `x₁`, whichever framed link represents `x₁`. -/
theorem eq_of_isSelfGluedSkein (ho : Surface.IsPuncturedBordered o₁)
    (hS : (𝓡∂ 2).boundary S = ∅) {x₁ : TangleSkein o₁ ((𝓡∂ 2).boundary S₁) Unit R A}
    {x x' : TangleSkein o ((𝓡∂ 2).boundary S) Unit R A} (h : IsSelfGluedSkein j x₁ x)
    (h' : IsSelfGluedSkein j x₁ x') : x = x' := by
  obtain ⟨a, b, hj⟩ := exists_isEdgeGluing ho h
  obtain ⟨-, -, K, K₁, hK, e₁, rfl⟩ := h
  obtain ⟨-, -, K', K₁', hK', e₁', rfl⟩ := h'
  exact hj.mk_eq_of_boundary_eq_empty ho hS hK.2.1 hK'.2.1 (e₁.symm.trans e₁')

/-- Two skeins which are obtained by gluing the same two skeins are obtained by gluing one skein of
the disjoint union of the two surfaces to itself. -/
theorem exists_isSelfGluedSkein_of_isGluedSkein
    {x₁ : TangleSkein o₁ ((𝓡∂ 2).boundary S₁) Unit R A}
    {x₂ : TangleSkein o₂ ((𝓡∂ 2).boundary S₂) Unit R A}
    {x x' : TangleSkein o ((𝓡∂ 2).boundary S) Unit R A} (h : IsGluedSkein j₁ j₂ x₁ x₂ x)
    (h' : IsGluedSkein j₁ j₂ x₁ x₂ x') :
    ∃ y : TangleSkein (o₁.sum o₂) ((𝓡∂ 2).boundary (S₁ ⊕ S₂)) Unit R A,
      IsSelfGluedSkein (Sum.elim j₁ j₂) y x ∧ IsSelfGluedSkein (Sum.elim j₁ j₂) y x' := by
  have hj : IsBoundaryGluing (𝓡∂ 2) j₁ j₂ :=
    h.2.2.2.2.choose_spec.choose_spec.choose_spec.1.1
  have : Nonempty S₁ := ⟨hj.2.2.2.choose⟩
  have : Nonempty S₂ := ⟨hj.2.2.2.choose_spec.2.choose⟩
  obtain ⟨e, he⟩ := exists_linearEquiv_sum_unit o₁ o₂ R A
  exact ⟨e (x₁ ⊗ₜ[R] x₂), (isSelfGluedSkein_sumElim_iff hj he _ x).2 ⟨x₁, x₂, rfl, h⟩,
    (isSelfGluedSkein_sumElim_iff hj he _ x').2 ⟨x₁, x₂, rfl, h'⟩⟩

/-- **The glued skein is unique, for two surfaces.**  Let two punctured bordered surfaces be glued
along a boundary edge of each and let the glued surface have no boundary.  The skein which is
obtained by gluing two skeins `x₁` and `x₂` is determined by them, whichever framed links represent
them. -/
theorem eq_of_isGluedSkein (ho₁ : Surface.IsPuncturedBordered o₁)
    (ho₂ : Surface.IsPuncturedBordered o₂) (hS : (𝓡∂ 2).boundary S = ∅)
    {x₁ : TangleSkein o₁ ((𝓡∂ 2).boundary S₁) Unit R A}
    {x₂ : TangleSkein o₂ ((𝓡∂ 2).boundary S₂) Unit R A}
    {x x' : TangleSkein o ((𝓡∂ 2).boundary S) Unit R A} (h : IsGluedSkein j₁ j₂ x₁ x₂ x)
    (h' : IsGluedSkein j₁ j₂ x₁ x₂ x') : x = x' := by
  obtain ⟨y, hy⟩ := exists_isSelfGluedSkein_of_isGluedSkein h h'
  exact eq_of_isSelfGluedSkein (Surface.isPuncturedBordered_sum ho₁ ho₂) hS hy.1 hy.2

/-- The *sum over the states* with the words `w`: there is a linear map from the skein module of
framed links without states to the stated skein module which sends the skein of a framed link to
the sum of the skeins of its states that form, read upwards over each boundary component `C` of
the surface, the word `w C`. -/
theorem exists_linearMap_states (o : Manifold.Orientation (𝓡∂ 2) S) [T2Space S] (r : Rˣ)
    (w : Set S → List ℤˣ) :
    ∃ F : TangleSkein o ((𝓡∂ 2).boundary S) Unit R (r ^ 2) →ₗ[R] StatedSkein o R r,
      ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit,
        F (TangleSkein.mk o ((𝓡∂ 2).boundary S) Unit R (r ^ 2) K) =
          ∑ᶠ T ∈ {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords w},
            StatedSkein.mk o R r T := by
  have hC : ∀ x, ∀ y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x, y ∈ (𝓡∂ 2).boundary S ∧
      connectedComponentIn ((𝓡∂ 2).boundary S) y = connectedComponentIn ((𝓡∂ 2).boundary S) x :=
    fun x y hy => ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy).symm⟩
  obtain ⟨F, hF⟩ := TangleSkein.exists_linearMap_sum_states (L' := Unit) (L := ℤˣ) o R (r ^ 2)
    (P := StatedTangle.HasWords w)
    (fun T T' h => forall₂_congr fun x _ => by rw [h.edgeWord_eq (hC x)])
    fun T T' h => forall₂_congr fun x _ => by rw [StatedTangle.edgeWord_congr (hC x) h]
  refine ⟨StatedSkein.ofTangleSkein o R r ∘ₗ F, fun K => ?_⟩
  rw [LinearMap.comp_apply, hF]
  exact (StatedSkein.ofTangleSkein o R r).toAddMonoidHom.map_finsum_mem _
    ((StatedTangle.finite_setOf_fst_eq K.1.1).subset fun T hT => hT.1)

/-- **The states of the glued skein are determined.**  Let a punctured bordered surface `S₁` be
glued to itself; the glued surface `S` may have a boundary.  Two skeins which are obtained by
gluing the same skein `x₁` to itself have the same sums over the states, for every choice of words
over the boundary components of `S`: the framed link that represents `x₁` makes no difference to
the stated skeins. -/
theorem sum_states_eq_of_isSelfGluedSkein (ho : Surface.IsPuncturedBordered o₁)
    {x₁ : TangleSkein o₁ ((𝓡∂ 2).boundary S₁) Unit R (r ^ 2)}
    {x x' : TangleSkein o ((𝓡∂ 2).boundary S) Unit R (r ^ 2)} (h : IsSelfGluedSkein j x₁ x)
    (h' : IsSelfGluedSkein j x₁ x') {w : Set S → List ℤˣ}
    {F : TangleSkein o ((𝓡∂ 2).boundary S) Unit R (r ^ 2) →ₗ[R] StatedSkein o R r}
    (hF : ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit,
      F (TangleSkein.mk o ((𝓡∂ 2).boundary S) Unit R (r ^ 2) K) =
        ∑ᶠ T ∈ {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords w},
          StatedSkein.mk o R r T) : F x = F x' := by
  obtain ⟨a, b, hj⟩ := exists_isEdgeGluing ho h
  obtain ⟨-, -, K, K₁, hK, e₁, rfl⟩ := h
  obtain ⟨-, -, K', K₁', hK', e₁', rfl⟩ := h'
  rw [hF, hF]
  exact hj.finsum_states_eq ho hK.2.1 hK'.2.1 (e₁.symm.trans e₁') w

/-- **The states of the glued skein are determined, for two surfaces.**  Let two punctured bordered
surfaces be glued along a boundary edge of each; the glued surface may have a boundary.  Two skeins
which are obtained by gluing the same two skeins have the same sums over the states, for every
choice of words over the boundary components of the glued surface. -/
theorem sum_states_eq_of_isGluedSkein (ho₁ : Surface.IsPuncturedBordered o₁)
    (ho₂ : Surface.IsPuncturedBordered o₂)
    {x₁ : TangleSkein o₁ ((𝓡∂ 2).boundary S₁) Unit R (r ^ 2)}
    {x₂ : TangleSkein o₂ ((𝓡∂ 2).boundary S₂) Unit R (r ^ 2)}
    {x x' : TangleSkein o ((𝓡∂ 2).boundary S) Unit R (r ^ 2)} (h : IsGluedSkein j₁ j₂ x₁ x₂ x)
    (h' : IsGluedSkein j₁ j₂ x₁ x₂ x') {w : Set S → List ℤˣ}
    {F : TangleSkein o ((𝓡∂ 2).boundary S) Unit R (r ^ 2) →ₗ[R] StatedSkein o R r}
    (hF : ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit,
      F (TangleSkein.mk o ((𝓡∂ 2).boundary S) Unit R (r ^ 2) K) =
        ∑ᶠ T ∈ {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords w},
          StatedSkein.mk o R r T) : F x = F x' := by
  obtain ⟨y, hy⟩ := exists_isSelfGluedSkein_of_isGluedSkein h h'
  exact sum_states_eq_of_isSelfGluedSkein (Surface.isPuncturedBordered_sum ho₁ ho₂) hy.1 hy.2 hF

end Unique

/-! ### Real examples on the strip, by equations -/

section Strip

/-- The set of points of the *arc across the strip* `[0, 1] × ℝ` from height `a` to height `b`,
of half-width `r`: the points over `(x, 0)` within `r` of the height `a + (b - a) x`. -/
def stripArc (a b r : ℝ) : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
  {q | q.1.2 = 0 ∧ |q.2 - (a + (b - a) * (q.1.1 : ℝ))| ≤ r}

/-- A framed link of the strip whose points are those of the arc across the strip is the strip
tangle of the lemma file. -/
theorem eq_stripTangle_of_bands {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit} {a b r : ℝ} (hr : 0 < r)
    (hT : T.1.1 = stripArc a b r) : T = stripTangle a b r hr () () :=
  StatedTangle.ext_of_fst_eq
    (hT.trans (Set.ext fun q => (mem_stripTangle_bands hr () () q).symm))

/-- The arc across the strip is not empty. -/
theorem stripArc_ne_empty (a b : ℝ) {r : ℝ} (hr : 0 < r) : stripArc a b r ≠ ∅ := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem : (((⟨0, z0⟩, 0), a) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ stripArc a b r := by
    refine ⟨rfl, ?_⟩
    have e : a - (a + (b - a) * (0 : ℝ)) = 0 := by ring
    simp only [e, abs_zero]
    exact hr.le
  exact fun h => by rw [h] at hmem; exact hmem

variable {R : Type} [CommRing R] {A : Rˣ} {j₁ j₂ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
  {j : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ}

/-- **Gluing two arcs.**  Let `j₁` and `j₂` be the maps of the strip `[0, 1] × ℝ` onto its left
and right halves, `(x, y) ↦ (x / 2, y)` and `(x, y) ↦ ((x + 1) / 2, y)`; they glue two strips,
with the orientation of the plane, along the right boundary line of the first and the left
boundary line of the second.  The skein of the arc across the strip from height `h₀` to height
`h₁` is obtained by gluing the skein of the arc from `h₀` to the middle height and the skein of
the arc from the middle height to `h₁`. -/
theorem isGluedSkein_strip
    (hj₁ : ∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2)
    (hj₂ : ∀ z, ((j₂ z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j₂ z).2 = z.2)
    {T T₁ T₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit}
    {h₀ h₁ r : ℝ} (hr : 0 < r) (hT : T.1.1 = stripArc h₀ h₁ r)
    (hT₁ : T₁.1.1 = stripArc h₀ ((h₀ + h₁) / 2) r)
    (hT₂ : T₂.1.1 = stripArc ((h₀ + h₁) / 2) h₁ r) :
    IsGluedSkein j₁ j₂
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A T₁)
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A T₂)
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A T) := by
  rw [eq_stripLeft hj₁, eq_stripRight hj₂, eq_stripTangle_of_bands hr hT,
    eq_stripTangle_of_bands hr hT₁, eq_stripTangle_of_bands hr hT₂]
  refine ⟨?_, ?_, ?_, ?_, _, _, _, TangleGluingSanity.isGluing_stripTangle hr () () (), rfl, rfl,
    rfl⟩
  · rw [← Bigon.half_zero_eq_stripLeft]
    exact Bigon.contMDiff_half 0
  · rw [← Bigon.half_zero_eq_stripLeft]
    exact Bigon.preserves_half 0
  · rw [← Bigon.half_one_eq_stripRight]
    exact Bigon.contMDiff_half 1
  · rw [← Bigon.half_one_eq_stripRight]
    exact Bigon.preserves_half 1

/-- The example exists: there are maps onto the two halves of the strip and three arcs across the
strip as in `isGluedSkein_strip`, and the skein of the first arc is obtained by gluing the
skeins of the two others. -/
theorem exists_isGluedSkein_strip (R : Type) [CommRing R] (A : Rˣ) (h₀ h₁ r : ℝ) (hr : 0 < r) :
    ∃ (j₁ j₂ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ)
      (T T₁ T₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit),
      (∀ z, ((j₁ z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j₁ z).2 = z.2) ∧
      (∀ z, ((j₂ z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j₂ z).2 = z.2) ∧
      T.1.1 = stripArc h₀ h₁ r ∧ T₁.1.1 = stripArc h₀ ((h₀ + h₁) / 2) r ∧
      T₂.1.1 = stripArc ((h₀ + h₁) / 2) h₁ r ∧
      IsGluedSkein j₁ j₂
        (TangleSkein.mk Bigon.orientation
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A T₁)
        (TangleSkein.mk Bigon.orientation
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A T₂)
        (TangleSkein.mk Bigon.orientation
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A T) := by
  have hb : ∀ a b : ℝ, (stripTangle a b r hr () ()).1.1 = stripArc a b r := fun a b =>
    Set.ext (mem_stripTangle_bands hr () ())
  exact ⟨stripLeft, stripRight, _, _, _, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, hb _ _, hb _ _,
    hb _ _, isGluedSkein_strip (j₁ := stripLeft) (j₂ := stripRight) (fun _ => ⟨rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl⟩) hr (hb _ _) (hb _ _) (hb _ _)⟩

/-- **The orientations must combine.**  If the second strip carries the opposite orientation,
nothing is glued along the map onto the right half: the orientations of the two pieces do not
combine into the orientation of the strip. -/
theorem not_isGluedSkein_strip_neg
    (hj₂ : ∀ z, ((j₂ z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j₂ z).2 = z.2)
    (x₁ : TangleSkein Bigon.orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A)
    (x₂ : TangleSkein (-Bigon.orientation)
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A)
    (x : TangleSkein Bigon.orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A) :
    ¬ IsGluedSkein j₁ j₂ x₁ x₂ x := by
  rintro ⟨-, -, -, h4, -⟩
  rw [eq_stripRight hj₂, ← Bigon.half_one_eq_stripRight,
    Manifold.Orientation.neg_preserves_iff] at h4
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  exact (Bigon.preserves_half 1 (⟨0, z0⟩, 0)).not_neg (h4 (⟨0, z0⟩, 0))

/-- **Something that fails.**  The identity maps do not glue two copies of the strip, so no skein
is obtained by gluing along them. -/
theorem not_isGluedSkein_strip_id
    (x₁ x₂ x : TangleSkein Bigon.orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A) :
    ¬ IsGluedSkein id id x₁ x₂ x := by
  rintro ⟨-, -, -, -, K, K₁, K₂, hK, -⟩
  exact TangleGluingSanity.not_isGluing_strip_id K K₁ K₂ hK

/-- **Something that fails.**  At `A⁴ = -1`, over a ring that is not trivial, the skein of an arc
across the strip does not glue with any skein to the empty skein, along any maps. -/
theorem not_isGluedSkein_strip_empty [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    {T₁ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit}
    {a b r : ℝ} (hr : 0 < r) (hT₁ : T₁.1.1 = stripArc a b r)
    (x₂ : TangleSkein Bigon.orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A) :
    ¬ IsGluedSkein j₁ j₂
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A T₁) x₂
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A
        (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit)) :=
  not_isGluedSkein_mk_empty hA (by rw [hT₁]; exact stripArc_ne_empty a b hr) x₂

/-- **A real self-gluing.**  Let `j` map the disjoint union of two strips onto one strip, the
first onto the left half and the second onto the right half: the right boundary line of the
first strip is glued to the left boundary line of the second.  Let `T₁₂` be the framed link of
the disjoint union which is the arc from height `h₀` to the middle height across the first
strip together with the arc from the middle height to `h₁` across the second.  The skein of the
arc across the strip from `h₀` to `h₁` is obtained by gluing the skein of `T₁₂` to itself. -/
theorem isSelfGluedSkein_strip
    (hjl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hjr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2)
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit}
    {T₁₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) Unit}
    {h₀ h₁ r : ℝ} (hr : 0 < r) (hT : T.1.1 = stripArc h₀ h₁ r)
    (hT₁₂ : T₁₂.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' stripArc h₀ ((h₀ + h₁) / 2) r ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' stripArc ((h₀ + h₁) / 2) h₁ r) :
    IsSelfGluedSkein j
      (TangleSkein.mk (Bigon.orientation.sum Bigon.orientation)
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)))
        Unit R A T₁₂)
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A T) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have : Nonempty (Icc (0 : ℝ) 1 × ℝ) := ⟨(⟨0, z0⟩, 0)⟩
  have hb : ∀ a b : ℝ, (stripTangle a b r hr () ()).1.1 = stripArc a b r := fun a b =>
    Set.ext (mem_stripTangle_bands hr () ())
  rw [eq_sumElim_strip hjl hjr]
  refine isSelfGluedSkein_of_isGluedSkein_mk
    (K₁ := stripTangle h₀ ((h₀ + h₁) / 2) r hr () ())
    (K₂ := stripTangle ((h₀ + h₁) / 2) h₁ r hr () ()) (by rw [hb, hb]; exact hT₁₂) ?_
  exact isGluedSkein_strip (j₁ := stripLeft) (j₂ := stripRight) (fun _ => ⟨rfl, rfl⟩)
    (fun _ => ⟨rfl, rfl⟩) hr hT (hb _ _) (hb _ _)

/-- **The orientations must combine.**  If the two strips carry the opposite orientation,
nothing is glued to itself along the map onto the two halves of the strip. -/
theorem not_isSelfGluedSkein_strip_neg
    (hjl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hjr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2)
    (x₁ : TangleSkein (-(Bigon.orientation.sum Bigon.orientation))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) Unit R A)
    (x : TangleSkein Bigon.orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A) :
    ¬ IsSelfGluedSkein j x₁ x := by
  rintro ⟨-, h2, -⟩
  rw [eq_sumElim_strip hjl hjr, ← Bigon.half_zero_eq_stripLeft, ← Bigon.half_one_eq_stripRight,
    Manifold.Orientation.neg_preserves_iff] at h2
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  exact (Bigon.preserves_sumElim_half (Sum.inl (⟨0, z0⟩, 0))).not_neg (h2 (Sum.inl (⟨0, z0⟩, 0)))

/-- **Something that fails.**  At `A⁴ = -1`, over a ring that is not trivial, the skein of the
two half arcs in the disjoint union of two strips does not glue to itself to the empty skein,
along any map. -/
theorem not_isSelfGluedSkein_strip_empty [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    {T₁₂ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) Unit}
    {a b c d r : ℝ} (hr : 0 < r)
    (hT₁₂ : T₁₂.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' stripArc a b r ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' stripArc c d r) :
    ¬ IsSelfGluedSkein j
      (TangleSkein.mk (Bigon.orientation.sum Bigon.orientation)
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)))
        Unit R A T₁₂)
      (TangleSkein.mk Bigon.orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit R A
        (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit)) := by
  refine not_isSelfGluedSkein_mk_empty hA ?_
  rw [hT₁₂]
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 (stripArc_ne_empty a b hr)
  exact nonempty_iff_ne_empty.1 ⟨_, Or.inl ⟨q, hq, rfl⟩⟩

end Strip

/-! ### Self-gluings of triangulated surfaces -/

section Triangulation

universe v w

open Surface Surface.IdealTriangulation

variable {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] {F F₁ : Type v} {E E₁ : Type w}
  {lam : IdealTriangulation S F E} {lam₁ : IdealTriangulation S₁ F₁ E₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {R : Type*} [CommRing R] {A : Rˣ}

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S₁] in
/-- Away from the two glued edges, the map of a self-gluing of triangulated surfaces identifies
no point with another one, sends boundary points to boundary points and does not join two
components of the boundary. -/
theorem selfGluing_off_edges (G : SelfGluing lam₁ lam) :
    (∀ x ∈ (lam₁.edgeSet G.edge₁ ∪ lam₁.edgeSet G.edge₂)ᶜ, ∀ y,
      G.map y = G.map x → y = x) ∧
    (∀ x ∈ (lam₁.edgeSet G.edge₁ ∪ lam₁.edgeSet G.edge₂)ᶜ,
      x ∈ (𝓡∂ 2).boundary S₁ → G.map x ∈ (𝓡∂ 2).boundary S) ∧
    ∀ x ∈ (lam₁.edgeSet G.edge₁ ∪ lam₁.edgeSet G.edge₂)ᶜ,
      ∀ y ∈ (lam₁.edgeSet G.edge₁ ∪ lam₁.edgeSet G.edge₂)ᶜ, x ∈ (𝓡∂ 2).boundary S₁ →
      y ∈ (𝓡∂ 2).boundary S₁ →
      connectedComponentIn ((𝓡∂ 2).boundary S) (G.map x) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (G.map y) →
      connectedComponentIn ((𝓡∂ 2).boundary S₁) x =
        connectedComponentIn ((𝓡∂ 2).boundary S₁) y := by
  have hVne : ∀ x ∈ (lam₁.edgeSet G.edge₁ ∪ lam₁.edgeSet G.edge₂)ᶜ, ∀ e : E₁,
      x ∈ lam₁.edgeSet e → e ≠ G.edge₁ ∧ e ≠ G.edge₂ :=
    fun x hx e hxe => ⟨fun he => hx (Or.inl (he ▸ hxe)), fun he => hx (Or.inr (he ▸ hxe))⟩
  refine ⟨fun x hx y hyx => ?_, fun x hx hxb => ?_, fun x hx y hy hxb hyb hc => ?_⟩
  · rcases G.eq_or_mem_of_map_eq hyx with e | ⟨-, hx₂⟩ | ⟨-, hx₁⟩
    · exact e
    · exact absurd (Or.inr hx₂) hx
    · exact absurd (Or.inl hx₁) hx
  · obtain ⟨e, he, hxe⟩ := mem_boundary_iff.1 hxb
    exact G.map_mem_boundary he (hVne x hx e hxe).1 (hVne x hx e hxe).2 hxe
  · obtain ⟨a, ha, hxa⟩ := mem_boundary_iff.1 hxb
    obtain ⟨b, hb, hyb'⟩ := mem_boundary_iff.1 hyb
    refine connectedComponentIn_boundary_eq_of_edgeSet ha hb hxa hyb'
      ((G.isBoundaryEdge_edgeMap_iff a).2 ⟨ha, hVne x hx a hxa⟩)
      ((G.isBoundaryEdge_edgeMap_iff b).2 ⟨hb, hVne y hy b hyb'⟩)
      (G.image_edgeSet a ▸ mem_image_of_mem _ hxa)
      (G.image_edgeSet b ▸ mem_image_of_mem _ hyb') (fun hab => ?_) hc
    rcases (G.edgeMap_eq_iff a b).1 hab with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e (hVne x hx a hxa).1
    · exact absurd e (hVne x hx a hxa).2

/-- **The gluings of the source.**  Let the triangulated surface `(S, lam)` be obtained from
`(S₁, lam₁)` by gluing two of its boundary edges to each other
(`Surface.IdealTriangulation.SelfGluing`), by a map that is smooth and preserves the
orientations; `S₁` may be connected.  A framed link of `S₁ × ℝ` which has no point over the two
glued edges closes up into its image: the image is a framed link of `S × ℝ`, and its skein is
obtained by gluing the skein of the link to itself. -/
theorem exists_isSelfGluedSkein_of_selfGluing (G : SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hGo : o₁.Preserves o G.map)
    (K₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) Unit)
    (hK₁ : ∀ p ∈ K₁.1.1, p.1 ∉ lam₁.edgeSet G.edge₁ ∪ lam₁.edgeSet G.edge₂) :
    ∃ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit,
      K.1.1 = Prod.map G.map (id : ℝ → ℝ) '' K₁.1.1 ∧
      IsSelfGluedSkein G.map (TangleSkein.mk o₁ ((𝓡∂ 2).boundary S₁) Unit R A K₁)
        (TangleSkein.mk o ((𝓡∂ 2).boundary S) Unit R A K) := by
  obtain ⟨hVuniq, hVbd, hVcomp⟩ := selfGluing_off_edges G
  obtain ⟨K, hK1, hK2⟩ := StatedTangle.exists_image_of_injOn hG hGo
    (fun x hx y hy hxy => (hVuniq y hy x hxy)) hVbd hVcomp K₁ hK₁
  exact ⟨K, hK1, hG, hGo, K, K₁,
    StatedTangle.isSelfGluing_of_image G.boundarySelfGluing hVuniq hK₁ hK1 hK2, rfl, rfl⟩

/-- **The representative may move away from the glued edges.**  In the situation of
`exists_isSelfGluedSkein_of_selfGluing`, let two framed links `K₁` and `K₁'` of `S₁ × ℝ` be
joined by an isotopy through framed links which have no point over the two glued edges.  Then
the framed links `K` and `K'` into which they close up are isotopic, so that they have the same
skein: the skein obtained by gluing is the same for the two representatives. -/
theorem mk_eq_of_selfGluing_of_isotopy (G : SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hGo : o₁.Preserves o G.map)
    {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → S₁ × ℝ} {a : ℝ → Fin m → ℝ × ℝ → S₁ × ℝ}
    (hca : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) (c u) (a u))
    (hV : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet (c u) (a u),
      p.1 ∉ lam₁.edgeSet G.edge₁ ∪ lam₁.edgeSet G.edge₂)
    {K₁ K₁' : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) Unit}
    (h0 : K₁.1.1 = bandSystemSet (c 0) (a 0)) (h1 : K₁'.1.1 = bandSystemSet (c 1) (a 1))
    {K K' : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit}
    (hK : K.IsSelfGluing G.map K₁) (hK' : K'.IsSelfGluing G.map K₁') :
    TangleSkein.mk o ((𝓡∂ 2).boundary S) Unit R A K =
      TangleSkein.mk o ((𝓡∂ 2).boundary S) Unit R A K' := by
  obtain ⟨hVuniq, hVbd, hVcomp⟩ := selfGluing_off_edges G
  have hΦ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map G.map (id : ℝ → ℝ)) := hG.prodMap contMDiff_id
  have hsurj : Function.Surjective (Prod.map G.map (id : ℝ → ℝ)) :=
    G.boundarySelfGluing.1.surjective.prodMap Function.surjective_id
  have hparam : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S)
      (fun i => Prod.map G.map (id : ℝ → ℝ) ∘ c u i)
      (fun k => Prod.map G.map (id : ℝ → ℝ) ∘ a u k) := fun u hu =>
    IsTangleParam.comp_of_injOn hG hGo (fun x hx y hy hxy => hVuniq y hy x hxy) hVbd hVcomp
      (hT u hu) (hV u hu)
  have key : ∀ {T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit}
      {T₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) Unit}, ∀ u ∈ Icc (0 : ℝ) 1,
      T₁.1.1 = bandSystemSet (c u) (a u) → T.IsSelfGluing G.map T₁ →
      T.1 = (bandSystemSet (fun i => Prod.map G.map (id : ℝ → ℝ) ∘ c u i)
          (fun k => Prod.map G.map (id : ℝ → ℝ) ∘ a u k),
        bandEnds (fun k => Prod.map G.map (id : ℝ → ℝ) ∘ a u k) fun _ _ => ()) := by
    intro T T₁ u hu hT₁ hgl
    have hB : T.1.1 = bandSystemSet (fun i => Prod.map G.map (id : ℝ → ℝ) ∘ c u i)
        (fun k => Prod.map G.map (id : ℝ → ℝ) ∘ a u k) := by
      rw [TangleStack.bandSystemSet_comp, ← hT₁, hgl.2.1, image_preimage_eq _ hsurj]
    exact congrArg Subtype.val (StatedTangle.ext_of_fst_eq (T := T)
      (T' := ⟨_, n, m, _, _, fun _ _ => (), hparam u hu, rfl, rfl⟩) hB)
  exact TangleSkein.mk_eq_of_isotopicB o _ Unit R A
    ⟨n, m, fun u i => Prod.map G.map (id : ℝ → ℝ) ∘ c u i,
      fun u k => Prod.map G.map (id : ℝ → ℝ) ∘ a u k, fun _ _ => (),
      ⟨fun i => hΦ.comp (hca.1 i), fun k => hΦ.comp_contMDiffOn (hca.2 k)⟩, hparam,
      key 0 (left_mem_Icc.2 zero_le_one) h0 hK, key 1 (right_mem_Icc.2 zero_le_one) h1 hK'⟩

end Triangulation

/-! ### A real self-gluing of a connected surface: two sides of a triangle -/

section Triangle

open Surface Surface.IdealTriangulation

/-- No two sides of the model ideal triangle are the same edge. -/
theorem modelTriangle_side_injective :
    Function.Injective fun p : Unit × Fin 3 => ModelTriangle.triangulation.{0}.side p.1 p.2 :=
  fun _ _ h => Prod.ext rfl h

instance : Fact (SideLeTwo
    (ModelTriangle.triangulation.{0}.shrinkGluedSide (zero_ne_one (α := Fin 3)))) :=
  ⟨sideLeTwo_shrinkGluedSide _ _ (isBoundaryEdge_of_injective modelTriangle_side_injective 0)
    (isBoundaryEdge_of_injective modelTriangle_side_injective 1)⟩

/-- The *folded triangle*: the model ideal triangle with its sides `0` and `1` glued to each
other, an oriented surface whose boundary is the image of the side `2`. -/
abbrev FoldedTriangle : Type :=
  IdealRealization (ModelTriangle.triangulation.{0}.shrinkGluedSide (zero_ne_one (α := Fin 3)))

/-- The map of the model ideal triangle onto the folded triangle, which glues the side `1` to
the side `0`. -/
noncomputable abbrev foldTriangle : ModelTriangle.{0} → FoldedTriangle :=
  ModelTriangle.triangulation.{0}.shrinkGluedMap (zero_ne_one (α := Fin 3))

variable {R : Type} [CommRing R] {A : Rˣ}

/-- The model ideal triangle is a connected surface, and the map onto the folded triangle glues
it to itself: it is smooth, preserves the orientations and glues two different boundary
components to each other, so the empty skein of the triangle glues to itself to the empty skein
of the folded triangle. -/
theorem isSelfGluedSkein_foldTriangle_empty :
    ConnectedSpace ModelTriangle.{0} ∧
      IsSelfGluedSkein foldTriangle
        (TangleSkein.mk ModelTriangle.orientation ((𝓡∂ 2).boundary ModelTriangle.{0}) Unit R A
          (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{0}) Unit))
        (TangleSkein.mk IdealRealization.orientation ((𝓡∂ 2).boundary FoldedTriangle) Unit R A
          (StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary FoldedTriangle) Unit)) :=
  ⟨inferInstance, isSelfGluedSkein_mk_empty_iff.2
    ⟨ModelTriangle.isSmooth_triangulation.contMDiff_shrinkGluedMap _
        modelTriangle_side_injective,
      ModelTriangle.isSmooth_triangulation.preserves_shrinkGluedMap _
        modelTriangle_side_injective,
      (ModelTriangle.triangulation.{0}.shrinkGluedSelfGluing _
        (isBoundaryEdge_of_injective modelTriangle_side_injective 0)
        (isBoundaryEdge_of_injective modelTriangle_side_injective 1)).boundarySelfGluing⟩⟩

/-- **A real self-gluing of a connected surface.**  In the model ideal triangle, a connected
surface, there is a framed link `K₁` which is a vertical arc from the point of the side `2` at
the parameter `1 / 3`, at the height `0`, back to the point of the same side at the parameter
`2 / 3`, at the height `1`.  Along the fold of the sides `0` and `1` it closes up into its
image `K`, a framed link of the folded triangle which is not empty, and the skein of `K` is
obtained by gluing the skein of `K₁` to itself. -/
theorem exists_isSelfGluedSkein_foldTriangle (R : Type) [CommRing R] (A : Rˣ) :
    ∃ (K₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{0}) Unit)
      (K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary FoldedTriangle) Unit),
      K₁.IsVerticalArc
        (ModelTriangle.triangulation.{0}.faceMap ()
          ⟨sideAt 2 (1 / 3), sideAt_mem _ (by norm_num) (by norm_num)⟩, 0)
        (ModelTriangle.triangulation.{0}.faceMap ()
          ⟨sideAt 2 (2 / 3), sideAt_mem _ (by norm_num) (by norm_num)⟩, 1) () () ∧
      K.1.1 = Prod.map foldTriangle (id : ℝ → ℝ) '' K₁.1.1 ∧ K.1.1 ≠ ∅ ∧
      IsSelfGluedSkein foldTriangle
        (TangleSkein.mk ModelTriangle.orientation ((𝓡∂ 2).boundary ModelTriangle.{0}) Unit R A K₁)
        (TangleSkein.mk IdealRealization.orientation ((𝓡∂ 2).boundary FoldedTriangle) Unit R A
          K) := by
  obtain ⟨K₁, hK₁⟩ := Skein.exists_isVerticalArc_return (side := modelTriangleSide.{0})
    (L := Unit) (fun _ _ _ h => h) PUnit.unit 2 (zero_ne_one (α := ℝ)) () ()
  have hb : ∀ e : Fin 3, ModelTriangle.triangulation.{0}.IsBoundaryEdge e :=
    isBoundaryEdge_of_injective modelTriangle_side_injective
  have hmiss : ∀ p ∈ K₁.1.1, p.1 ∉ ModelTriangle.triangulation.{0}.edgeSet 0 ∪
      ModelTriangle.triangulation.{0}.edgeSet 1 := by
    intro p hp hpe
    have hends : ∀ t : ℝ, ∀ ht : sideAt 2 t ∈ idealTriangle,
        ModelTriangle.triangulation.{0}.faceMap () ⟨sideAt 2 t, ht⟩ ∈
          ModelTriangle.triangulation.{0}.edgeSet 2 :=
      fun t ht => ModelTriangle.triangulation.{0}.faceMap_mem_edgeSet (f := ()) (k := 2)
        (sideAt_add_two 2 t)
    have hpb : p.1 ∈ (𝓡∂ 2).boundary ModelTriangle.{0} := by
      rcases hpe with h | h
      · exact edgeSet_subset_boundary (hb 0) h
      · exact edgeSet_subset_boundary (hb 1) h
    have hmem : p ∈ {p | ∃ l, p ∈ K₁.1.2 l} := by
      rw [K₁.iUnion_ends_eq_inter_boundary]
      exact ⟨hp, TangleStack.mem_boundary_prod_real_iff.2 hpb⟩
    obtain ⟨l, hl⟩ := hmem
    have h2 : p.1 ∈ ModelTriangle.triangulation.{0}.edgeSet 2 := by
      rcases ((StatedTangle.IsVerticalArc.mem_ends_iff hK₁ l p).1 hl).2 with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e]
        exact hends _ _
      · rw [e]
        exact hends _ _
    rcases hpe with h | h
    · exact Set.disjoint_left.1
        (ModelTriangle.triangulation.{0}.edgeSet_disjoint (by decide : (2 : Fin 3) ≠ 0)) h2 h
    · exact Set.disjoint_left.1
        (ModelTriangle.triangulation.{0}.edgeSet_disjoint (by decide : (2 : Fin 3) ≠ 1)) h2 h
  obtain ⟨K, hK, hglue⟩ := exists_isSelfGluedSkein_of_selfGluing (R := R) (A := A)
    (ModelTriangle.triangulation.{0}.shrinkGluedSelfGluing (zero_ne_one (α := Fin 3)) (hb 0)
      (hb 1))
    (ModelTriangle.isSmooth_triangulation.contMDiff_shrinkGluedMap _
      modelTriangle_side_injective)
    (ModelTriangle.isSmooth_triangulation.preserves_shrinkGluedMap _
      modelTriangle_side_injective) K₁ hmiss
  refine ⟨K₁, K, hK₁, hK, ?_, hglue⟩
  rw [hK]
  exact nonempty_iff_ne_empty.1 ⟨_, mem_image_of_mem _ hK₁.left_mem⟩

end Triangle

end Skein.GluedSkeinSanity
