/-
Tests for half-translation surfaces glued from polygons.
-/
import Canon.Lemmas.Links2.HalfTranslation.NaturalCharts
import Canon.Lemmas.Links2.PlanePolygon.Square
import Canon.Published2.HalfTranslation.Basic
import Canon.Published2.HalfTranslation.PolygonPresentation
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for half-translation surfaces from polygons

* The polygons lie to the left of their sides, and paired sides are parallel of the same length.
* The surface is compact and Hausdorff, and away from the corners of the polygons it has a
  half-translation structure in which the polygons are natural.
* The unit square with opposite sides glued by translations is the torus.
* In the pillowcase two sides of the square are folded by half turns.
-/

namespace Published2.HalfTranslation.PolygonPresentationSanity

open Set Filter Complex PolygonPresentation
open scoped Topology
open Topology

/-! ### Polygons and sides -/

/-- No polygon lies to the right of one of its sides. -/
theorem not_region_subset (P : PolygonPresentation) (f : P.Face) (i : Fin (P.numSides f)) :
    ¬ P.region f ⊆ {z : ℂ | ((z - P.polygon f i) /
      (P.polygon f (finRotate _ i) - P.polygon f i)).im ≤ 0} := fun h => by
  obtain ⟨ε, h1, hε⟩ := ((P.left_mem_inside f i).and self_mem_nhdsWithin).exists
  have h2 := h (.inl h1)
  have h3 := sub_ne_zero.2 ((P.isSimple f).ne_finRotate i).symm
  rw [mem_ofPred_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ h3] at h2
  simp at h2
  exact hε.not_ge h2

/-- A side ends where the next one begins. -/
theorem sidePoint_one_eq (P : PolygonPresentation) (f : P.Face) (i : Fin (P.numSides f)) :
    P.sidePoint ⟨f, i⟩ 1 = P.sidePoint ⟨f, finRotate _ i⟩ 0 :=
  sidePoint_one ⟨f, i⟩

/-- Paired sides are parallel and have the same length. -/
theorem parallel (P : PolygonPresentation) (s : Σ f, Fin (P.numSides f)) : ∃ σ : ℤˣ,
    P.polygon (P.pair s).1 (finRotate _ (P.pair s).2) - P.polygon (P.pair s).1 (P.pair s).2 =
      ((σ : ℤ) : ℂ) * (P.polygon s.1 (finRotate _ s.2) - P.polygon s.1 s.2) := by
  obtain ⟨σ, c, h⟩ := P.exists_gluing s
  have h0 := h 0
  have h1 := h 1
  simp only [Polygon.edgePath, sub_zero, sub_self, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at h0 h1
  refine ⟨-σ, ?_⟩
  rw [h0, h1]
  push_cast
  ring

/-- If the translation by `c` takes a side to the one with which it is paired, and reverses it, then
the two are glued by this translation. -/
theorem mk_eq_of_translation (P : PolygonPresentation) (s : Σ f, Fin (P.numSides f)) (c : ℂ)
    (h₀ : P.polygon (P.pair s).1 (finRotate _ (P.pair s).2) = P.polygon s.1 s.2 + c)
    (h₁ : P.polygon (P.pair s).1 (P.pair s).2 = P.polygon s.1 (finRotate _ s.2) + c)
    (z : P.region s.1) (hz : (z : ℂ) ∈ (P.polygon s.1).edgeSet ℝ s.2)
    (w : P.region (P.pair s).1) (hw : (w : ℂ) = z + c) :
    P.toSurface ⟨s.1, z⟩ = P.toSurface ⟨(P.pair s).1, w⟩ := by
  obtain ⟨t, ht, hz⟩ := hz
  refine Quot.sound ⟨s, ⟨t, ht⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext hz.symm)),
    Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
  rw [hw, ← hz]
  simp only [sidePoint, Polygon.edgePath, unitInterval.coe_symm_eq, h₀, h₁,
    AffineMap.lineMap_apply_module]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The surface of a polygonal presentation is a compact Hausdorff space. -/
theorem compactSpace_and_t2Space (P : PolygonPresentation) :
    CompactSpace P.Surface ∧ T2Space P.Surface :=
  ⟨inferInstance, inferInstance⟩

/-- An inner point of a polygon is glued to no other point. -/
theorem mk_injective_of_mem_inside (P : PolygonPresentation) (f : P.Face) (z : P.region f)
    (hz : (z : ℂ) ∈ Jordan.inside ((P.polygon f).boundary ℝ)) (b : Σ f, P.region f)
    (h : P.toSurface ⟨f, z⟩ = P.toSurface b) : b = ⟨f, z⟩ :=
  eq_of_toSurface_eq_of_mem_inside hz h

/-! ### The half-translation structure -/

/-- If no side is folded, the surface without the corners of the polygons has a half-translation
structure without cone points, in which each polygon is natural: on it the natural charts are
`z ↦ ± z + c` locally. -/
theorem exists_flatStructure (P : PolygonPresentation) (hP : ∀ s, P.pair s ≠ s)
    (U : TopologicalSpace.Opens P.Surface)
    (hU : ∀ x, x ∈ U ↔ ∀ s, x ≠ P.toSurface (P.sidePoint s 0)) :
    ∃ F : FlatStructure U, F.singular = ∅ ∧ ∀ (b : Σ f, P.region f) (_ : P.toSurface b ∈ U),
      ∃ e ∈ F.charts, ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ b' in 𝓝 b, ∃ h : P.toSurface b' ∈ U,
        ⟨P.toSurface b', h⟩ ∈ e.source ∧
          e ⟨P.toSurface b', h⟩ = ((σ : ℤ) : ℂ) * (b'.2 : ℂ) + c := by
  have hchart (x : U) : ∃ e : OpenPartialHomeomorph P.Surface ℂ, (x : P.Surface) ∈ e.source ∧
      IsNatural e := exists_isNatural hP ((hU x).1 x.2)
  let F : FlatStructure U :=
    { t2Space := inferInstance
      singular := ∅
      charts := {e' | ∃ (e : OpenPartialHomeomorph P.Surface ℂ) (h : Nonempty U),
        IsNatural e ∧ e' = e.subtypeRestr h}
      eventually_notMem_singular := fun x => Eventually.of_forall fun _ => notMem_empty _
      exists_chart := fun x _ => by
        obtain ⟨e, hx, he⟩ := hchart x
        exact ⟨_, ⟨e, ⟨x⟩, he, rfl⟩, by rwa [OpenPartialHomeomorph.subtypeRestr_source]⟩
      compatible := by
        rintro _ ⟨e, h, he, rfl⟩ _ ⟨e', h', he', rfl⟩ x ⟨hx, hx'⟩
        rw [OpenPartialHomeomorph.subtypeRestr_source] at hx hx'
        obtain ⟨σ, c, hσ⟩ := he.compatible he' ⟨hx, hx'⟩
        exact ⟨σ, c, continuous_subtype_val.continuousAt.eventually hσ⟩
      prongs := fun q hq => absurd hq (notMem_empty q) }
  refine ⟨F, rfl, fun b hb => ?_⟩
  obtain ⟨e, hx, he⟩ := hchart ⟨_, hb⟩
  obtain ⟨σ, c, hσ⟩ := he b hx
  refine ⟨_, ⟨e, ⟨⟨_, hb⟩⟩, he, rfl⟩, σ, c, ?_⟩
  have hc := P.isQuotientMap_toSurface.continuous.continuousAt (x := b)
  filter_upwards [hσ, hc.eventually (U.isOpen.mem_nhds hb),
    hc.eventually (e.open_source.mem_nhds hx)] with b' h1 h2 h3
  exact ⟨h2, by rwa [OpenPartialHomeomorph.subtypeRestr_source], h1⟩

/-! ### The square torus -/

/-- The unit square with opposite sides glued by translations. -/
noncomputable abbrev squareTorus : PolygonPresentation where
  Face := Unit
  finite_face := inferInstance
  numSides _ := 4
  polygon _ := PlanePolygon.square
  isSimple _ := PlanePolygon.isSimple_square
  left_mem_inside _ := PlanePolygon.left_mem_inside_square
  pair s := ⟨(), (s.2 : Fin 4) + 2⟩
  pair_pair := by
    rintro ⟨⟨⟩, i⟩
    change (⟨(), (i : Fin 4) + 2 + 2⟩ : Σ _ : Unit, Fin 4) = ⟨(), i⟩
    have h : ∀ i : Fin 4, i + 2 + 2 = i := by decide
    rw [h]
  exists_gluing := by
    rintro ⟨⟨⟩, i⟩
    refine ⟨1, ![I, -1, -I, 1] i, fun t => ?_⟩
    change Fin 4 at i
    fin_cases i <;> simp [PlanePolygon.square, finRotate_apply, Polygon.edgePath,
      AffineMap.lineMap_apply] <;> ring

theorem region_squareTorus (f : squareTorus.Face) :
    squareTorus.region f = {z : ℂ | (0 ≤ z.re ∧ z.re ≤ 1) ∧ 0 ≤ z.im ∧ z.im ≤ 1} :=
  PlanePolygon.inside_union_boundary_square

/-- The position of a point of the square modulo the lattice of Gaussian integers. -/
def position (a : Σ f, squareTorus.region f) : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  (((a.2 : ℂ).re : ℝ), ((a.2 : ℂ).im : ℝ))

theorem coe_eq_of_mem_Icc {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : (x : AddCircle (1 : ℝ)) = y) : x = y ∨ x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 (sub_eq_zero.2 h)
  simp only [zsmul_eq_mul, mul_one] at hn
  have h1 : (n : ℝ) ≤ 1 := by linarith [hx.2, hy.1]
  have h2 : (-1 : ℝ) ≤ n := by linarith [hx.1, hy.2]
  have h1' : n ≤ 1 := by exact_mod_cast h1
  have h2' : -1 ≤ n := by exact_mod_cast h2
  interval_cases n
  · exact .inr (.inl ⟨by push_cast at hn; linarith [hx.1, hy.2], by
      push_cast at hn; linarith [hx.1, hy.2]⟩)
  · exact .inl (by push_cast at hn; linarith)
  · exact .inr (.inr ⟨by push_cast at hn; linarith [hx.2, hy.1], by
      push_cast at hn; linarith [hx.2, hy.1]⟩)

theorem position_sidePoint (i : Fin 4) (t : unitInterval) :
    position (squareTorus.sidePoint ⟨(), i⟩ t) =
      (![(((t : ℝ) : AddCircle (1 : ℝ)), 0), (0, ((t : ℝ) : AddCircle (1 : ℝ))),
        (-((t : ℝ) : AddCircle (1 : ℝ)), 0), (0, -((t : ℝ) : AddCircle (1 : ℝ)))] i) := by
  have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period 1
  change (((PlanePolygon.square.edgePath ℝ i t).re : AddCircle (1 : ℝ)),
    ((PlanePolygon.square.edgePath ℝ i t).im : AddCircle (1 : ℝ))) = _
  fin_cases i <;>
    simp [PlanePolygon.square, finRotate_apply, Polygon.edgePath, h1, AffineMap.lineMap_apply]

/-- The point `x + y i` of the square. -/
def point (x y : unitInterval) : Σ f, squareTorus.region f :=
  ⟨(), x + y * I, by
    rw [region_squareTorus]
    simpa using ⟨⟨x.2.1, x.2.2⟩, y.2.1, y.2.2⟩⟩

theorem exists_point_eq (a : Σ f, squareTorus.region f) : ∃ x y, point x y = a := by
  obtain ⟨⟨⟩, z, hz⟩ := a
  have h := hz
  rw [region_squareTorus] at h
  exact ⟨⟨z.re, h.1⟩, ⟨z.im, h.2⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext (re_add_im z)))⟩

/-- The left and the right side of the square are glued by a translation. -/
theorem toSurface_zero_right (y : unitInterval) :
    squareTorus.toSurface (point 0 y) = squareTorus.toSurface (point 1 y) := by
  have h1 : squareTorus.sidePoint ⟨(), 1⟩ y = point 1 y := Sigma.ext rfl (heq_of_eq (Subtype.ext
    (by simp [point, sidePoint, PlanePolygon.square, finRotate_apply, Polygon.edgePath,
      AffineMap.lineMap_apply]; ring)))
  have h2 : squareTorus.sidePoint ⟨(), 3⟩ (unitInterval.symm y) = point 0 y :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (by
      simp [point, sidePoint, PlanePolygon.square, finRotate_apply, Polygon.edgePath,
        AffineMap.lineMap_apply]; ring)))
  rw [← h1, ← h2]
  exact toSurface_pair (P := squareTorus) ⟨(), 1⟩ y

/-- The lower and the upper side of the square are glued by a translation. -/
theorem toSurface_zero_left (x : unitInterval) :
    squareTorus.toSurface (point x 0) = squareTorus.toSurface (point x 1) := by
  have h1 : squareTorus.sidePoint ⟨(), 0⟩ x = point x 0 := Sigma.ext rfl (heq_of_eq (Subtype.ext
    (by simp [point, sidePoint, PlanePolygon.square, finRotate_apply, Polygon.edgePath,
      AffineMap.lineMap_apply])))
  have h2 : squareTorus.sidePoint ⟨(), 2⟩ (unitInterval.symm x) = point x 1 :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (by
      simp [point, sidePoint, PlanePolygon.square, finRotate_apply, Polygon.edgePath,
        AffineMap.lineMap_apply]; ring)))
  rw [← h1, ← h2]
  exact (toSurface_pair (P := squareTorus) ⟨(), 0⟩ x).symm

/-- Two points of the square are glued together if they differ by a Gaussian integer. -/
theorem toSurface_eq_iff (a b : Σ f, squareTorus.region f) :
    squareTorus.toSurface a = squareTorus.toSurface b ↔ position a = position b := by
  constructor
  · refine fun h => congrArg (Quot.lift position ?_) h
    rintro _ _ ⟨⟨⟨⟩, i⟩, t, rfl, rfl⟩
    have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period 1
    refine (position_sidePoint i t).trans
      (.trans ?_ (position_sidePoint ((i : Fin 4) + 2) (unitInterval.symm t)).symm)
    change Fin 4 at i
    fin_cases i <;> simp [unitInterval.coe_symm_eq, h1]
  · obtain ⟨x, y, rfl⟩ := exists_point_eq a
    obtain ⟨x', y', rfl⟩ := exists_point_eq b
    intro h
    have hx : ((x : ℝ) : AddCircle (1 : ℝ)) = (x' : ℝ) := by
      simpa [position, point] using congrArg Prod.fst h
    have hy : ((y : ℝ) : AddCircle (1 : ℝ)) = (y' : ℝ) := by
      simpa [position, point] using congrArg Prod.snd h
    have h1 : squareTorus.toSurface (point x y) = squareTorus.toSurface (point x' y) := by
      rcases coe_eq_of_mem_Icc x.2 x'.2 hx with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [Subtype.ext h]
      · rw [show x = 0 from Subtype.ext h, show x' = 1 from Subtype.ext h', toSurface_zero_right]
      · rw [show x = 1 from Subtype.ext h, show x' = 0 from Subtype.ext h', toSurface_zero_right]
    rw [h1]
    rcases coe_eq_of_mem_Icc y.2 y'.2 hy with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [Subtype.ext h]
    · rw [show y = 0 from Subtype.ext h, show y' = 1 from Subtype.ext h', toSurface_zero_left]
    · rw [show y = 1 from Subtype.ext h, show y' = 0 from Subtype.ext h', toSurface_zero_left]

theorem isQuotientMap_position : IsQuotientMap position := by
  refine IsQuotientMap.of_compact_t2 ?_ ?_
  · refine continuous_sigma fun f => ?_
    exact ((AddCircle.continuous_mk' _).comp (continuous_re.comp continuous_subtype_val)).prodMk
      ((AddCircle.continuous_mk' _).comp (continuous_im.comp continuous_subtype_val))
  · rintro ⟨x, y⟩
    obtain ⟨x, hx, rfl⟩ := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).ge (mem_univ x)
    obtain ⟨y, hy, rfl⟩ := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).ge (mem_univ y)
    rw [zero_add] at hx hy
    exact ⟨point ⟨x, hx⟩ ⟨y, hy⟩, by simp [position, point]⟩

/-- A square with opposite sides glued by translations is the torus, the quotient of the plane by
the Gaussian integers. -/
theorem exists_torus : ∃ (P : PolygonPresentation) (f : P.Face)
    (e : P.Surface ≃ₜ AddCircle (1 : ℝ) × AddCircle (1 : ℝ)),
      P.region f = {z : ℂ | (0 ≤ z.re ∧ z.re ≤ 1) ∧ 0 ≤ z.im ∧ z.im ≤ 1} ∧
        ∀ z : P.region f, e (P.toSurface ⟨f, z⟩) =
          (((z : ℂ).re : AddCircle (1 : ℝ)), ((z : ℂ).im : AddCircle (1 : ℝ))) :=
  ⟨squareTorus, (), squareTorus.isQuotientMap_toSurface.homeomorphOfKerEq isQuotientMap_position
    toSurface_eq_iff, region_squareTorus (), fun _ =>
      IsQuotientMap.homeomorphOfKerEq_apply _ isQuotientMap_position toSurface_eq_iff _⟩

/-! ### The pillowcase -/

/-- The unit square whose left and right sides are glued by a translation, while the lower and the
upper side are folded by half turns. -/
noncomputable def pillowcase : PolygonPresentation where
  Face := Unit
  finite_face := inferInstance
  numSides _ := 4
  polygon _ := PlanePolygon.square
  isSimple _ := PlanePolygon.isSimple_square
  left_mem_inside _ := PlanePolygon.left_mem_inside_square
  pair s := ⟨(), ![0, 3, 2, 1] s.2⟩
  pair_pair := by
    rintro ⟨⟨⟩, i⟩
    have h : ∀ i : Fin 4, (![0, 3, 2, 1] (![0, 3, 2, 1] i) : Fin 4) = i := by decide
    rw [h]
  exists_gluing := by
    rintro ⟨⟨⟩, i⟩
    refine ⟨![-1, 1, -1, 1] i, ![1, -1, 1 + 2 * I, 1] i, fun t => ?_⟩
    fin_cases i <;> simp [PlanePolygon.square, finRotate_apply, Polygon.edgePath,
      AffineMap.lineMap_apply] <;> ring

/-- There are half-translation surfaces with a side that is folded by a half turn. -/
theorem exists_pair_eq_self : ∃ (P : PolygonPresentation) (s : Σ f, Fin (P.numSides f)),
    P.pair s = s :=
  ⟨pillowcase, ⟨(), (0 : Fin 4)⟩, rfl⟩

end Published2.HalfTranslation.PolygonPresentationSanity
