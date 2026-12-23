/-
Tests for the characteristic maps of the faces of an ideal triangulation, read on one triangle.
-/
import Canon.Surface.IdealTriangulation.FaceMapFamily
import Canon.Lemmas.Surface.IdealRealization.PuncturedBorderedBoundary
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.Witnesses.Triangle
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for the characteristic maps of the faces

* A space with an ideal triangulation that has one face and three edges is one ideal triangle:
  the characteristic map of the face is a homeomorphism, and nothing is glued.
* Examples: over the ideal triangle itself the family consists of the face maps; a triangle over
  itself gives the identity; the two faces of the square, with values.
* The family exists and is unique; its maps are continuous, each one maps the triangle onto its
  face and every side to the side with the same number, at the same parameter; together they
  cover the surface and identify exactly the glued points.
* Maps are such a family exactly when they are the natural projection of disjoint triangles onto
  the surface glued out of them along disjoint pairs of their edges, which is a punctured bordered
  surface.
* A folded triangle, one face with two of its sides glued to each other: the characteristic map
  of the face identifies the points of these two sides in pairs, and is not injective.
* Non-examples: a constant family, and the identity precomposed with a rotation of the triangle.
-/

namespace Surface

namespace FaceMapFamilySanity

open Topology IdealTriangulation

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {D : Type*} [TopologicalSpace D]

/-! ### One face with three edges is one ideal triangle -/

/-- In a triangulation with one face and three edges, the three sides of the face lie on three
different edges. -/
theorem side_unit_injective (τ : IdealTriangulation D Unit (Fin 3)) :
    Function.Injective (τ.side ()) :=
  Finite.injective_iff_surjective.2 fun e => by
    obtain ⟨_, k, h⟩ := τ.side_surjective e
    exact ⟨k, h⟩

/-- In a triangulation with one face and three edges no two points of the face are glued. -/
theorem not_sideGlued_unit (τ : IdealTriangulation D Unit (Fin 3)) (x x' : idealTriangle) :
    ¬ SideGlued τ.side ⟨(), x⟩ ⟨(), x'⟩ := by
  rintro ⟨k, l, hne, hs, -⟩
  exact hne (Prod.ext rfl (side_unit_injective τ hs))

/-- In a triangulation with one face and three edges the characteristic map of the face is a
homeomorphism from the ideal triangle onto the space: the space is one ideal triangle. -/
theorem isHomeomorph_faceMap_unit (τ : IdealTriangulation D Unit (Fin 3)) :
    IsHomeomorph (τ.faceMap ()) := by
  rw [isHomeomorph_iff_isQuotientMap_injective]
  refine ⟨?_, fun x x' h => ?_⟩
  · have h1 : IsQuotientMap fun x : idealTriangle => (⟨(), x⟩ : (_ : Unit) × idealTriangle) :=
      IsQuotientMap.of_inverse (f := fun p : (_ : Unit) × idealTriangle => p.2)
        (continuous_sigma fun _ => continuous_id)
        (continuous_sigmaMk (σ := fun _ : Unit => idealTriangle) (i := ())) fun _ => rfl
    exact τ.toHomeomorph.isQuotientMap.comp (IdealRealization.isQuotientMap_mk.comp h1)
  · rcases τ.faceMap_eq_faceMap_iff.1 h with h | h
    · exact h.2
    · exact absurd h (not_sideGlued_unit τ x x')

/-! ### Examples -/

/-- Read on the ideal triangle itself, the characteristic maps of the faces are the face maps of
the triangulation, and nothing else is. -/
theorem isFaceMapFamily_triangle_iff (T : IdealTriangulation S F E) (χ : F → idealTriangle → S) :
    T.IsFaceMapFamily triangle χ ↔ χ = T.faceMap :=
  ⟨fun h => funext fun f => funext fun x => h f x, fun h f x => by rw [h, triangle_faceMap]⟩

/-- A triangle read on itself: the characteristic map of the single face is the identity. -/
theorem isFaceMapFamily_self (τ : IdealTriangulation D Unit (Fin 3)) :
    τ.IsFaceMapFamily τ fun _ => id :=
  fun _ _ => rfl

/-- The barycentre of the ideal triangle. -/
theorem barycentre_mem : (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, by simp; norm_num, fun i => ?_⟩ <;> fin_cases i <;> simp

/-- The square cut along a diagonal: the characteristic map of the face `0` sends the barycentre
of the triangle to the point `(2/3, 1/3)` below the diagonal, and that of the face `1` sends it
to the point `(1/3, 2/3)` above the diagonal. -/
theorem square_barycentre
    {χ : Fin 2 → idealTriangle → (squareCornersᶜ : Set (unitInterval × unitInterval))}
    (h : square.IsFaceMapFamily triangle χ) :
    (((χ 0 ⟨_, barycentre_mem⟩).1.1 : ℝ) = 2 / 3 ∧ ((χ 0 ⟨_, barycentre_mem⟩).1.2 : ℝ) = 1 / 3) ∧
      ((χ 1 ⟨_, barycentre_mem⟩).1.1 : ℝ) = 1 / 3 ∧ ((χ 1 ⟨_, barycentre_mem⟩).1.2 : ℝ) = 2 / 3 := by
  rw [(isFaceMapFamily_triangle_iff square χ).1 h]
  have h0 := squareMap_zero (toSimplex ⟨_, barycentre_mem⟩)
  have h1 := squareMap_one (toSimplex ⟨_, barycentre_mem⟩)
  simp only [toSimplex_apply] at h0 h1
  refine ⟨⟨h0.1.trans ?_, h0.2.trans ?_⟩, h1.1.trans ?_, h1.2.trans ?_⟩ <;> simp <;> norm_num

/-! ### Existence, uniqueness and properties -/

/-- The characteristic maps of the faces are determined by the two triangulations. -/
theorem eq_of_isFaceMapFamily {T : IdealTriangulation S F E}
    {τ : IdealTriangulation D Unit (Fin 3)} {χ χ' : F → D → S} (h : T.IsFaceMapFamily τ χ)
    (h' : T.IsFaceMapFamily τ χ') : χ = χ' := by
  funext f d
  obtain ⟨x, rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective d
  rw [h f x, h' f x]

/-- For every ideal triangulation `T` and every copy `D` of the ideal triangle there is exactly
one family of characteristic maps of the faces of `T` read on `D`. -/
theorem existsUnique_isFaceMapFamily (T : IdealTriangulation S F E)
    (τ : IdealTriangulation D Unit (Fin 3)) : ∃! χ : F → D → S, T.IsFaceMapFamily τ χ := by
  have hτ := isHomeomorph_faceMap_unit τ
  refine ⟨fun f d => T.faceMap f (Function.surjInv hτ.surjective d), fun f x => ?_,
    fun χ h => eq_of_isFaceMapFamily h ?_⟩
  · exact congrArg (T.faceMap f) (hτ.injective (Function.surjInv_eq hτ.surjective _))
  · intro f x
    exact congrArg (T.faceMap f) (hτ.injective (Function.surjInv_eq hτ.surjective _))

/-- The characteristic map of a face is continuous. -/
theorem continuous_of_isFaceMapFamily {T : IdealTriangulation S F E}
    {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S} (h : T.IsFaceMapFamily τ χ) (f : F) :
    Continuous (χ f) :=
  (isHomeomorph_faceMap_unit τ).isQuotientMap.continuous_iff.2
    ((T.continuous_faceMap f).congr fun x => (h f x).symm)

/-- The characteristic map of the face `f` maps the triangle onto the face `f`. -/
theorem range_eq_faceSet {T : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
    {χ : F → D → S} (h : T.IsFaceMapFamily τ χ) (f : F) : Set.range (χ f) = T.faceSet f := by
  ext s
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨x, rfl⟩ := (isHomeomorph_faceMap_unit τ).surjective d
    exact ⟨x, (h f x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨τ.faceMap () x, h f x⟩

/-- The characteristic map of the face `f` sends the point of the side `k` of the triangle at the
parameter `t` to the point of the side `k` of the face `f` at the same parameter. -/
theorem isSidePoint_of_isFaceMapFamily {T : IdealTriangulation S F E}
    {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S} (h : T.IsFaceMapFamily τ χ) (f : F)
    {k : Fin 3} {t : ℝ} {d : D} (hd : τ.IsSidePoint () k t d) : T.IsSidePoint f k t (χ f d) := by
  obtain ⟨x, h0, h1, rfl⟩ := hd
  exact ⟨x, h0, h1, (h f x).symm⟩

/-- The characteristic map of the face `f` sends the side `k` of the triangle into the edge of
the surface on which the side `k` of the face `f` lies. -/
theorem image_edgeSet_subset {T : IdealTriangulation S F E}
    {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S} (h : T.IsFaceMapFamily τ χ) (f : F)
    (k : Fin 3) : χ f '' τ.edgeSet (τ.side () k) ⊆ T.edgeSet (T.side f k) := by
  rintro _ ⟨d, ⟨_, l, x, hl, h0, rfl⟩, rfl⟩
  obtain rfl := side_unit_injective τ hl
  exact ⟨f, l, x, rfl, h0, (h f x).symm⟩

/-- Together the characteristic maps of the faces cover the surface. -/
theorem exists_eq_of_isFaceMapFamily {T : IdealTriangulation S F E}
    {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S} (h : T.IsFaceMapFamily τ χ) (s : S) :
    ∃ f d, χ f d = s := by
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
  exact ⟨f, τ.faceMap () x, h f x⟩

/-- Two points of the triangles have the same image in the surface exactly when they are the
same point of the same face or lie on two sides that the triangulation glues: the surface is the
disjoint union of the faces with the sides glued in pairs. -/
theorem eq_iff_of_isFaceMapFamily {T : IdealTriangulation S F E}
    {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S} (h : T.IsFaceMapFamily τ χ)
    (f f' : F) (x x' : idealTriangle) :
    χ f (τ.faceMap () x) = χ f' (τ.faceMap () x') ↔
      (f = f' ∧ x = x') ∨ SideGlued T.side ⟨f, x⟩ ⟨f', x'⟩ := by
  rw [h f x, h f' x', T.faceMap_eq_faceMap_iff]

/-- The surface is glued out of disjoint triangles: the projection `(f, d) ↦ χ f d` of the disjoint
union of one copy of `D` for each face onto `S` is a quotient map, and it identifies exactly the
pairs of points on glued sides (`eq_iff_of_isFaceMapFamily`). -/
theorem isQuotientMap_of_isFaceMapFamily {T : IdealTriangulation S F E}
    {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S} (h : T.IsFaceMapFamily τ χ) :
    IsQuotientMap fun p : (_ : F) × D => χ p.1 p.2 := by
  refine IsQuotientMap.of_comp
    (f := fun p : (_ : F) × idealTriangle => (⟨p.1, τ.faceMap () p.2⟩ : (_ : F) × D))
    (continuous_sigma fun f => continuous_sigmaMk.comp (τ.continuous_faceMap ()))
    (continuous_sigma fun f => continuous_of_isFaceMapFamily h f) ?_
  have he : ((fun p : (_ : F) × D => χ p.1 p.2) ∘
      fun p : (_ : F) × idealTriangle => (⟨p.1, τ.faceMap () p.2⟩ : (_ : F) × D)) =
      T.toHomeomorph ∘ fun p : (_ : F) × idealTriangle => IdealRealization.mk T.side p.1 p.2 :=
    funext fun p => h p.1 p.2
  rw [he]
  exact T.toHomeomorph.isQuotientMap.comp IdealRealization.isQuotientMap_mk

/-! ### Disjoint triangles and pairs of their edges -/

section Pairs

universe u

/-- `S` is obtained from disjoint copies of the triangle `D`, one for every element of `F`, by
gluing the two edges in each of the pairs in `P`, with the natural projection `(f, d) ↦ χ f d`.  An
edge is given by its triangle and its number there; no edge is paired with itself, and the pairs are
disjoint.  The point at the parameter `t` of one edge is glued to the point at the parameter `1 - t`
of the other. -/
structure IsGluing {F : Type*} (τ : IdealTriangulation D Unit (Fin 3)) (χ : F → D → S)
    (P : Set (Sym2 (F × Fin 3))) : Prop where
  not_isDiag : ∀ z ∈ P, ¬ z.IsDiag
  disjoint : ∀ z ∈ P, ∀ w ∈ P, ∀ e ∈ z, e ∈ w → z = w
  isQuotientMap : IsQuotientMap fun p : (_ : F) × D => χ p.1 p.2
  eq_iff : ∀ (f f' : F) (d d' : D), χ f d = χ f' d' ↔ (f = f' ∧ d = d') ∨
    ∃ k k' t, s((f, k), (f', k')) ∈ P ∧ τ.IsSidePoint () k t d ∧ τ.IsSidePoint () k' (1 - t) d'

/-- The vertices of the side `k` are `k` and `k + 1`. -/
theorem apply_eq_one_sub {x : idealTriangle} {k : Fin 3} (h : (x : Fin 3 → ℝ) (k + 2) = 0) :
    (x : Fin 3 → ℝ) k = 1 - (x : Fin 3 → ℝ) (k + 1) := by
  conv_lhs => rw [eq_sideAt x.2 h]
  exact sideAt_self _ _

/-- The points of the sides of a triangle. -/
theorem isSidePoint_unit_iff {τ : IdealTriangulation D Unit (Fin 3)} {x : idealTriangle}
    {k : Fin 3} {t : ℝ} : τ.IsSidePoint () k t (τ.faceMap () x) ↔
      (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (x : Fin 3 → ℝ) (k + 1) = t :=
  ⟨fun ⟨_, h0, h1, hy⟩ => (isHomeomorph_faceMap_unit τ).injective hy ▸ ⟨h0, h1⟩,
    fun h => ⟨x, h.1, h.2, rfl⟩⟩

/-- The pairs of sides that an ideal triangulation glues: one pair for every interior edge. -/
def gluedPairs (T : IdealTriangulation S F E) : Set (Sym2 (F × Fin 3)) :=
  {z | ∃ p q : F × Fin 3, p ≠ q ∧ T.side p.1 p.2 = T.side q.1 q.2 ∧ z = s(p, q)}

/-- **The natural projection**: with the characteristic maps of its faces a triangulated surface is
obtained from disjoint triangles by gluing the pairs of sides that lie on one edge. -/
theorem isGluing_of_isFaceMapFamily {T : IdealTriangulation S F E}
    {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S} (h : T.IsFaceMapFamily τ χ) :
    IsGluing τ χ (gluedPairs T) := by
  have hτ := isHomeomorph_faceMap_unit τ
  refine ⟨?_, ?_, isQuotientMap_of_isFaceMapFamily h, fun f f' d d' => ?_⟩
  · rintro _ ⟨p, q, hne, -, rfl⟩
    exact hne
  · rintro _ ⟨p, q, hne, hs, rfl⟩ _ ⟨p', q', hne', hs', rfl⟩ e he he'
    have e1 : T.side p.1 p.2 = T.side p'.1 p'.2 := by
      rcases Sym2.mem_iff.1 he with rfl | rfl <;> rcases Sym2.mem_iff.1 he' with rfl | rfl <;>
        simp [hs, hs']
    have h1 := T.side_le_two p q p' hs (hs.symm.trans e1)
    have h2 := T.side_le_two p q q' hs (hs.symm.trans (e1.trans hs'))
    rw [Sym2.eq_iff]
    grind
  · obtain ⟨x, rfl⟩ := hτ.surjective d
    obtain ⟨x', rfl⟩ := hτ.surjective d'
    rw [eq_iff_of_isFaceMapFamily h, hτ.injective.eq_iff]
    simp only [isSidePoint_unit_iff]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨k, l, hne, hs, h0, h0', h1, h1'⟩
      exact ⟨k, l, _, ⟨_, _, hne, hs, rfl⟩, ⟨h0, rfl⟩, h0', h1'.trans (apply_eq_one_sub h0)⟩
    · rintro ⟨k, k', t, ⟨p, q, hne, hs, he⟩, ⟨h0, h1⟩, h0', h1'⟩
      have h2 : (f, k) ≠ (f', k') ∧ T.side f k = T.side f' k' := by
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hne, hs⟩, ⟨hne.symm, hs.symm⟩]
      exact ⟨k, k', h2.1, h2.2, h0, h0', by rw [apply_eq_one_sub h0', h1', h1]; ring,
        by rw [h1', apply_eq_one_sub h0, h1]⟩

/-- **Every surface glued out of disjoint triangles**: maps `χ f : D → S` are the characteristic
maps of the faces of an ideal triangulation of `S` exactly when `S` is obtained from disjoint copies
of `D` by gluing the edges in disjoint pairs and the maps together are the natural projection. -/
theorem exists_isFaceMapFamily_iff {F : Type u} [Finite F] (τ : IdealTriangulation D Unit (Fin 3))
    (χ : F → D → S) :
    (∃ (E : Type u) (T : IdealTriangulation S F E), T.IsFaceMapFamily τ χ) ↔
      ∃ P, IsGluing τ χ P := by
  refine ⟨fun ⟨_, T, h⟩ => ⟨_, isGluing_of_isFaceMapFamily h⟩, fun ⟨P, h⟩ => ?_⟩
  have hτ := isHomeomorph_faceMap_unit τ
  -- the edge of a side: the side itself and the side paired with it
  let c (p : F × Fin 3) : Set (F × Fin 3) := {q | q = p ∨ s(p, q) ∈ P}
  have hc (p q) : c p = c q ↔ p = q ∨ s(p, q) ∈ P := by
    refine ⟨fun he => ?_, ?_⟩
    · have : q ∈ c p := he ▸ Or.inl rfl
      exact this.imp Eq.symm id
    · rintro (rfl | hpq)
      · rfl
      have h1 {r} (hr : s(p, r) ∈ P) : r = q :=
        (Sym2.congr_right.1 (h.disjoint _ hpq _ hr p (Sym2.mem_mk_left p q)
          (Sym2.mem_mk_left p r))).symm
      have h2 {r} (hr : s(q, r) ∈ P) : r = p := by
        have := h.disjoint _ hpq _ hr q (Sym2.mem_mk_right p q) (Sym2.mem_mk_left q r)
        rw [Sym2.eq_swap] at this
        exact (Sym2.congr_right.1 this).symm
      ext r
      refine ⟨?_, ?_⟩
      · rintro (rfl | hr)
        exacts [Or.inr (Sym2.eq_swap ▸ hpq), Or.inl (h1 hr)]
      · rintro (rfl | hr)
        exacts [Or.inr hpq, Or.inl (h2 hr)]
  have hq : IsQuotientMap fun p : (_ : F) × idealTriangle => χ p.1 (τ.faceMap () p.2) :=
    h.isQuotientMap.comp (IsHomeomorph.sigmaMap Function.bijective_id fun _ => hτ).isQuotientMap
  let side (f : F) (k : Fin 3) : Set.range c := ⟨c (f, k), (f, k), rfl⟩
  have hs (p q : F × Fin 3) : side p.1 p.2 = side q.1 q.2 ↔ p = q ∨ s(p, q) ∈ P :=
    Subtype.ext_iff.trans (hc p q)
  refine ⟨_, ⟨side, inferInstance, ?_, fun p q r hpq hqr => ?_,
    IdealRealization.homeomorphOfIsQuotientMap _ hq ?_⟩, fun _ _ => rfl⟩
  · rintro ⟨_, ⟨f, k⟩, rfl⟩
    exact ⟨f, k, rfl⟩
  · rcases (hs p q).1 hpq with h1 | h1
    · exact Or.inl h1
    rcases (hs q r).1 hqr with h2 | h2
    · exact Or.inr (Or.inl h2)
    have := h.disjoint _ h1 _ h2 q (Sym2.mem_mk_right p q) (Sym2.mem_mk_left q r)
    rw [Sym2.eq_swap] at this
    exact Or.inr (Or.inr (Sym2.congr_right.1 this))
  · rintro ⟨f, x⟩ ⟨f', x'⟩
    simp only [h.eq_iff, isSidePoint_unit_iff, hτ.injective.eq_iff, Sigma.mk.injEq, heq_eq_eq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨k, k', t, hP, ⟨h0, h1⟩, h0', h1'⟩
      exact ⟨k, k', h.not_isDiag _ hP, (hs (f, k) (f', k')).2 (Or.inr hP), h0, h0',
        by rw [apply_eq_one_sub h0', h1', h1]; ring, by rw [h1', apply_eq_one_sub h0, h1]⟩
    · rintro ⟨k, l, hne, hkl, h0, h0', h1, h1'⟩
      exact ⟨k, l, _, ((hs (f, k) (f', l)).1 hkl).resolve_left hne, ⟨h0, rfl⟩, h0',
        h1'.trans (apply_eq_one_sub h0)⟩

/-- **The surfaces are punctured bordered surfaces**: a surface with an ideal triangulation that has
a face is homeomorphic to a compact oriented surface without finitely many points, at least one of
them on every component of the boundary. -/
theorem exists_isPuncturedBordered {F : Type u} [Nonempty F] (T : IdealTriangulation S F E) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (o : Manifold.Orientation (𝓡∂ 2) K),
      IsPuncturedBordered o ∧ Nonempty (K ≃ₜ S) := by
  have := T.finite_faces
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  exact ⟨_, _, _, inferInstance, _, IdealRealization.isPuncturedBordered_of_sideLeTwo,
    ⟨T.toHomeomorph⟩⟩

end Pairs

/-! ### A folded triangle -/

/-- The side labelling of the folded triangle: the sides `0` and `1` of the single face lie on
the edge `0`, and the side `2` lies on the edge `1`. -/
def foldSide : Unit → Fin 3 → Fin 2 := fun _ k => if k = 2 then 1 else 0

/-- The folded triangle: one ideal triangle whose sides `0` and `1` are glued to each other, with
its ideal triangulation by this single face.  The glued space is a disc with one puncture inside
and one on its boundary; the side `2` is its boundary edge. -/
def folded : IdealTriangulation (IdealRealization foldSide) Unit (Fin 2) :=
  ofSide foldSide (fun e => ⟨(), if e = 0 then 0 else 2, by fin_cases e <;> rfl⟩) (by
    intro p q r
    obtain ⟨⟨⟩, i⟩ := p
    obtain ⟨⟨⟩, j⟩ := q
    obtain ⟨⟨⟩, k⟩ := r
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [foldSide])

/-- In the folded triangle the edge `0` is an interior edge, the side `0` and the side `1` of the
face, and the edge `1` is the boundary edge. -/
theorem folded_isBoundaryEdge (e : Fin 2) : folded.IsBoundaryEdge e ↔ e = 1 := by
  constructor
  · rintro ⟨p, -, hp⟩
    by_contra he
    have he0 : e = 0 := by fin_cases e <;> simp_all
    subst he0
    have h0 := hp ((), 0) rfl
    have h1 := hp ((), 1) rfl
    exact absurd (h0.trans h1.symm) (by decide)
  · rintro rfl
    refine ⟨((), 2), rfl, ?_⟩
    rintro ⟨⟨⟩, k⟩ hk
    fin_cases k
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · rfl

/-- The characteristic map of the face of the folded triangle, read on a triangle `D`, folds `D`:
it sends the point of the side `0` at the parameter `t` and the point of the side `1` at the
parameter `1 - t`, two different points of `D`, to one point of the surface. -/
theorem folded_sideAt_zero_eq_sideAt_one {τ : IdealTriangulation D Unit (Fin 3)}
    {χ : Unit → D → IdealRealization foldSide} (h : folded.IsFaceMapFamily τ χ) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) :
    χ () (τ.faceMap () ⟨sideAt 0 t, sideAt_mem 0 h0 h1⟩) =
        χ () (τ.faceMap () ⟨sideAt 1 (1 - t), sideAt_mem 1 (sub_pos.2 h1) (sub_lt_self 1 h0)⟩) ∧
      τ.faceMap () ⟨sideAt 0 t, sideAt_mem 0 h0 h1⟩ ≠
        τ.faceMap () ⟨sideAt 1 (1 - t), sideAt_mem 1 (sub_pos.2 h1) (sub_lt_self 1 h0)⟩ := by
  constructor
  · refine (eq_iff_of_isFaceMapFamily h () () _ _).2 (Or.inr ⟨0, 1, by simp, rfl, ?_, ?_, ?_, ?_⟩)
    · exact sideAt_add_two 0 t
    · exact sideAt_add_two 1 (1 - t)
    · show sideAt 1 (1 - t) 1 = sideAt 0 t (0 + 1)
      rw [sideAt_self, sideAt_add_one]; ring
    · show sideAt 1 (1 - t) (1 + 1) = sideAt 0 t 0
      rw [sideAt_self, sideAt_add_one]
  · intro he
    have h3 := (isHomeomorph_faceMap_unit τ).injective he
    have h4 := congrArg (fun x : idealTriangle => (x : Fin 3 → ℝ) 2) h3
    simp [sideAt] at h4
    linarith

/-- The characteristic map of the face of the folded triangle is not injective, while that of a
triangle read on itself is the identity. -/
theorem not_injective_of_isFaceMapFamily_folded {τ : IdealTriangulation D Unit (Fin 3)}
    {χ : Unit → D → IdealRealization foldSide} (h : folded.IsFaceMapFamily τ χ) :
    ¬ Function.Injective (χ ()) := fun hinj =>
  (folded_sideAt_zero_eq_sideAt_one h (t := 1 / 2) (by norm_num) (by norm_num)).2
    (hinj (folded_sideAt_zero_eq_sideAt_one h (t := 1 / 2) (by norm_num) (by norm_num)).1)

/-! ### Non-examples -/

/-- A constant family is not the family of characteristic maps of a triangle read on itself. -/
theorem not_isFaceMapFamily_const (τ : IdealTriangulation D Unit (Fin 3)) (c : D) :
    ¬ τ.IsFaceMapFamily τ fun _ _ => c := by
  intro h
  have h1 := h () ⟨_, barycentre_mem⟩
  have h2 := h () ⟨_, sideAt_mem 0 (t := 1 / 2) (by norm_num) (by norm_num)⟩
  have h3 := (isHomeomorph_faceMap_unit τ).injective (h1.symm.trans h2)
  have h4 := congrArg (fun x : idealTriangle => (x : Fin 3 → ℝ) 2) h3
  simp [sideAt] at h4

/-- The rotation of the ideal triangle that moves every vertex to the next one. -/
def rotate (x : idealTriangle) : idealTriangle :=
  ⟨fun i => (x : Fin 3 → ℝ) (i + 1), by
    obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> simpa
    · simp only [zero_add, Fin.isValue]
      have h12 : (1 : Fin 3) + 1 = 2 := rfl
      have h21 : (2 : Fin 3) + 1 = 0 := rfl
      rw [h12, h21]
      linarith
    · fin_cases i <;> simp <;> linarith⟩

/-- The rotation of the triangle is a homeomorphism onto the face, but it is not the
characteristic map of the face of the ideal triangle read on itself: a characteristic map keeps
the barycentric coordinates, so it maps the side `k` to the side `k`. -/
theorem not_isFaceMapFamily_rotate : ¬ triangle.IsFaceMapFamily triangle fun _ => rotate := by
  intro h
  have h1 : rotate ⟨_, sideAt_mem 0 (t := 1 / 2) (by norm_num) (by norm_num)⟩ = ⟨_, _⟩ := h () _
  have h4 := congrArg (fun x : idealTriangle => (x : Fin 3 → ℝ) 2) h1
  simp [rotate, sideAt] at h4
  norm_num at h4

end FaceMapFamilySanity

end Surface
