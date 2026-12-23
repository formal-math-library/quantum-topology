import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Knot.FramedLinkCore
import Canon.Lemmas.QuantumRep.InfiniteImage.SheetChart
import Canon.Lemmas.QuantumRep.InfiniteImage.StraightAnnuli
import Canon.Lemmas.Skein.BandFraming
import Canon.Lemmas.Skein.IsotopyExtension.Links
import Canon.Models.LinkingNumber.KinkFraming
import Canon.Models.UnknotCable
import Canon.Models.UnknotColoredJones
import Canon.Models.UnknotFraming
import Canon.Skein.IsFramedLink
import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant

/-!
# Tests for framed links, their ribbons and cores, tame balls and the local tangles

A framed link is here a finite family of disjoint solid tori `S¹ × [0,1] × [0,1]` in a space; its
ribbon is the union of the bands `S¹ × [1/4, 3/4] × {1/2}` and its cores are the circles
`S¹ × {1/2} × {1/2}`.  The tests compute these for the core of the solid torus `S¹ × ℝ²`, whose
ribbon is `S¹ × [0, 1/2] × {0}` and whose core is `S¹ × {(1/4, 0)}`, and for the empty link; they
check that isotopy is reflexive and transitive, that it keeps the ribbon empty or nonempty (so
the core is not isotopic to the empty link), and that a translate of the core is isotopic to it.

The laws of a framed link are tested on its tubes: each tube is injective and no tube is constant,
the tubes of different components are disjoint, in a Hausdorff space the tubes and the annuli are
closed embeddings, the tube of a component collars its annulus on both sides, and in a manifold
of dimension three, with or without boundary, the annuli lie in the interior (invariance of
domain).  A space with one point carries only the empty framed link, and the core of the solid
torus with its translate by `5` is a framed link with two components.

The cable of a framed link by colours `i` has `∑ k, i k` components, parallel strands whose
annuli lie in the annuli of the link; the colour `1` gives the link back, the colour `0` deletes
a component, and the two strands of a component coloured `2` have the cores at `3/10` and `7/10`
across its tube.

In space the planar unknot and the band with one full turn about the same circle are not
isotopic: an isotopy class remembers the framing.

In a Hausdorff space the annuli of a framed link are the connected pieces of its ribbon, so
isotopic framed links have the same number of components: the core of the solid torus is not
isotopic to the pair.  An isotopy starts at the identity: in the disjoint union of two copies of
the solid torus the cores of the two copies are exchanged by a homeomorphism and are not
isotopic.  In a locally compact, locally connected Hausdorff space, such as a Hausdorff manifold
without boundary or the solid torus, the inverses of the homeomorphisms of an isotopy form an
isotopy, and isotopy is an equivalence relation.  The classes of framed links up to isotopy are
tested likewise: the core and its translates have one class, the empty link another, the pair a
third, a space with one point has only the class of the empty link, and in such a space two
framed links have the same class exactly when they are isotopic.

Framed links are also given in this library as sets of points, the unions of smoothly embedded
annuli (`Skein.FramedLink`, `Skein.IsFramedLink`).  The two are tied together: when the annuli of
a framed link given by tubes are swept out by a family of bands, its ribbon is a framed link in
that sense; this holds for the empty link and for the tube around the flat annulus
`5/4 ≤ |z| ≤ 7/4` in `ℂ × ℝ`.

A tame ball is the middle half of an embedded cube.  The half cube is tame in the cube, the whole
cube and constant maps are not, and a tame ball shrinks to a smaller one through tame balls.  The
balls in which skein relations are read are tame, and an unknot in such a ball is the factor
`-A² - A⁻²` in the skein module.

The crossing in the cube `[-1, 1]³` has one strand over and one under the centre; its two
smoothings lie flat, one avoiding the plane `x = 0` and the other the plane `y = 0`, and all
three have the same four ends `(±1, ±1/2, 0)`.  The strand of slope `1/2` is the upper one, and the
A-smoothing joins the two regions swept when that strand turns counterclockwise, each of its
pieces being one arc.  The solid torus is `S¹` times the open disc, its core ribbon going to a
radial segment times `S¹`.  The chart of the solid torus is an embedded cube
around `(1, 0, 0)`, the map of the solid torus to `ℝ³` is a bijection to the points off the axis,
it preserves orientation, and the unknot is the flat annulus between the circles of radii `1`
and `√e` in the plane `z = 0`, with one component, framing number `0` and the bracket value
`-A² - A⁻²` of a round circle; with the colour `e_i` its value is `(-1)^i [i + 1]`.

In a thickened surface a simple closed curve with a collar has its vertical framing.  On the torus
with one puncture the curves `X₁`, `X₂`, `X₃` and the loop around the puncture are framed knots in
this way, and no two of them are isotopic: isotopic framed knots have homotopic cores, up to
reversal.  The parallel strands of a cable depend on the annuli alone, not on the direction in which
a circle is run through or the side from which a band is seen.

The framing number of a framed knot in space is an isotopy invariant.  It is `0` for the planar
unknot, `1` and `-1` for the bands with one full turn about the unit circle, and the sign of the
crossing for the blackboard framing of the unknot with one curl.
-/

namespace KauffmanBracketSanity

open Set unitInterval Topology

/-- The middle point `1/2` of the unit interval. -/
noncomputable abbrev half : I := ⟨1 / 2, by norm_num, by norm_num⟩

section Band

/-- The band map is `s ↦ 1/4 + s/2`. -/
theorem band_apply (s : I) : (FramedLink.band s : ℝ) = 1 / 4 + (s : ℝ) / 2 := by
  show (1 + 2 * (s : ℝ)) / 4 = 1 / 4 + (s : ℝ) / 2
  ring

/-- The band starts at `1/4`. -/
theorem band_zero : (FramedLink.band 0 : ℝ) = 1 / 4 := by
  rw [band_apply, Icc.coe_zero]
  norm_num

/-- The band ends at `3/4`. -/
theorem band_one : (FramedLink.band 1 : ℝ) = 3 / 4 := by
  rw [band_apply, Icc.coe_one]
  norm_num

/-- The band keeps the middle point. -/
theorem band_half : FramedLink.band half = half :=
  Subtype.ext (by rw [band_apply]; norm_num)

/-- The band map is injective. -/
theorem band_injective : Function.Injective FramedLink.band := fun s t h =>
  Subtype.ext (by
    have h' := congrArg (Subtype.val : I → ℝ) h
    rw [band_apply, band_apply] at h'
    linarith)

/-- The band is the middle half `[1/4, 3/4]` of the unit interval. -/
theorem range_band : range FramedLink.band = {u : I | 1 / 4 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 3 / 4} := by
  ext u
  constructor
  · rintro ⟨s, rfl⟩
    show 1 / 4 ≤ (FramedLink.band s : ℝ) ∧ (FramedLink.band s : ℝ) ≤ 3 / 4
    rw [band_apply]
    constructor <;> linarith [s.2.1, s.2.2]
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨2 * (u : ℝ) - 1 / 2, by linarith, by linarith⟩,
      Subtype.ext (by rw [band_apply]; ring)⟩

end Band

section Ribbon

variable {M : Type*} [TopologicalSpace M]

/-- The band of every component, at the middle height, lies on the ribbon. -/
theorem mem_ribbon (L : FramedLink M) (k : L.ι) (θ : Circle) (s : I) :
    L.toFun k (θ, FramedLink.band s, half) ∈ L.ribbon :=
  ⟨k, θ, s, rfl⟩

/-- The ribbon is the union over the components of the images of the middle band at the middle
height. -/
theorem ribbon_eq_iUnion (L : FramedLink M) :
    L.ribbon = ⋃ k, L.toFun k ''
      {x | 1 / 4 ≤ (x.2.1 : ℝ) ∧ (x.2.1 : ℝ) ≤ 3 / 4 ∧ (x.2.2 : ℝ) = 1 / 2} := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    have h := (range_band ▸ mem_range_self s : FramedLink.band s ∈ {u : I | _})
    exact ⟨k, _, ⟨h.1, h.2, rfl⟩, rfl⟩
  · rintro ⟨k, ⟨θ, b, u⟩, ⟨h₁, h₂, h₃⟩, rfl⟩
    obtain ⟨s, rfl⟩ : b ∈ range FramedLink.band := by rw [range_band]; exact ⟨h₁, h₂⟩
    obtain rfl : u = half := Subtype.ext h₃
    exact ⟨k, θ, s, rfl⟩

/-- The empty link has empty ribbon. -/
theorem ribbon_empty : (FramedLink.empty M).ribbon = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => k.elim

/-- The ribbon is nonempty exactly when the link has a component. -/
theorem ribbon_nonempty_iff (L : FramedLink M) : L.ribbon.Nonempty ↔ Nonempty L.ι :=
  ⟨fun ⟨_, k, _⟩ => ⟨k⟩, fun ⟨k⟩ => ⟨_, mem_ribbon L k 1 0⟩⟩

/-- The ribbon of the core of the solid torus `S¹ × ℝ²` is the annulus `S¹ × [0, 1/2] × {0}`. -/
theorem ribbon_core :
    SolidTorus.core.ribbon = {p : SolidTorus | 0 ≤ p.2.1 ∧ p.2.1 ≤ 1 / 2 ∧ p.2.2 = 0} := by
  ext ⟨z, x, y⟩
  constructor
  · rintro ⟨⟨⟩, θ, s, h⟩
    simp only [SolidTorus.core, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hb := band_apply s
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ (FramedLink.band s : ℝ) - 1 / 4
      linarith [s.2.1]
    · show (FramedLink.band s : ℝ) - 1 / 4 ≤ 1 / 2
      linarith [s.2.2]
    · show ((1 / 2 : ℝ) - 1 / 2) / 4 = 0
      norm_num
  · rintro ⟨h₁, h₂, h₃⟩
    have h₁' : 0 ≤ x := h₁
    have h₂' : x ≤ 1 / 2 := h₂
    have h₃' : y = 0 := h₃
    let s : I := ⟨2 * x, by linarith, by linarith⟩
    refine ⟨(), z, s, Prod.ext rfl (Prod.ext ?_ ?_)⟩
    · show (FramedLink.band s : ℝ) - 1 / 4 = x
      rw [band_apply]
      show 1 / 4 + 2 * x / 2 - 1 / 4 = x
      ring
    · show ((1 / 2 : ℝ) - 1 / 2) / 4 = y
      rw [h₃']
      norm_num

/-- The point `(1, 0, 0)` is on the ribbon of the core of the solid torus. -/
theorem one_mem_ribbon_core : ((1 : Circle), (0 : ℝ), (0 : ℝ)) ∈ SolidTorus.core.ribbon := by
  rw [ribbon_core]
  exact ⟨le_rfl, by norm_num, rfl⟩

/-- The point `(1, -1/4, 0)`, which is in the solid torus of the core at the middle height, on
its edge, is not on the ribbon: the ribbon is narrower than the solid torus. -/
theorem edge_notMem_ribbon_core :
    ((1 : Circle), (-1 / 4 : ℝ), (0 : ℝ)) ∉ SolidTorus.core.ribbon := by
  rw [ribbon_core]
  rintro ⟨h, -⟩
  norm_num at h

end Ribbon

section Core

variable {M : Type*} [TopologicalSpace M]

/-- The core of a component is the circle at the middle of its solid torus. -/
theorem core_apply (L : FramedLink M) (k : L.ι) (θ : Circle) :
    L.core k θ = L.toFun k (θ, half, half) :=
  rfl

/-- The cores are embedded circles: the core map of a component is injective. -/
theorem core_injective (L : FramedLink M) (k : L.ι) : Function.Injective (L.core k) :=
  fun θ θ' h => by
    have h' := @L.injective (k, θ, half, half) (k, θ', half, half) h
    exact (Prod.mk.inj (Prod.mk.inj h').2).1

/-- The cores lie on the ribbon. -/
theorem core_mem_ribbon (L : FramedLink M) (k : L.ι) (θ : Circle) : L.core k θ ∈ L.ribbon := by
  have h := mem_ribbon L k θ half
  rwa [band_half] at h

/-- The union of the cores is part of the ribbon. -/
theorem coreSet_subset_ribbon (L : FramedLink M) : L.coreSet ⊆ L.ribbon := by
  rintro _ ⟨k, θ, rfl⟩
  exact core_mem_ribbon L k θ

/-- The empty link has no core. -/
theorem coreSet_empty : (FramedLink.empty M).coreSet = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => k.elim

/-- The core of the core of the solid torus is the circle `θ ↦ (θ, 1/4, 0)`. -/
theorem core_core (θ : Circle) : SolidTorus.core.core () θ = (θ, (1 / 4 : ℝ), (0 : ℝ)) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show (1 / 2 : ℝ) - 1 / 4 = 1 / 4
    norm_num
  · show ((1 / 2 : ℝ) - 1 / 2) / 4 = 0
    norm_num

/-- The union of the cores of the core of the solid torus is the circle `S¹ × {(1/4, 0)}`. -/
theorem coreSet_core :
    SolidTorus.core.coreSet = {p : SolidTorus | p.2.1 = 1 / 4 ∧ p.2.2 = 0} := by
  ext ⟨z, x, y⟩
  constructor
  · rintro ⟨⟨⟩, θ, h⟩
    rw [core_core] at h
    obtain ⟨-, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨(), z, by rw [core_core, show x = 1 / 4 from h₁, show y = 0 from h₂]⟩

/-- The point `(1, 0, 0)` of the ribbon of the core of the solid torus is not on its core: the
ribbon is wider than the core. -/
theorem one_notMem_coreSet_core :
    ((1 : Circle), (0 : ℝ), (0 : ℝ)) ∉ SolidTorus.core.coreSet := by
  rw [coreSet_core]
  rintro ⟨h, -⟩
  norm_num at h

end Core

section Empty

variable (M : Type*) [TopologicalSpace M]

/-- The empty link has no component. -/
theorem isEmpty_empty : IsEmpty (FramedLink.empty M).ι :=
  inferInstanceAs (IsEmpty Empty)

/-- The empty link has zero components. -/
theorem card_empty : Fintype.card (FramedLink.empty M).ι = 0 :=
  Fintype.card_eq_zero_iff.2 (isEmpty_empty M)

/-- A link with empty ribbon has no component. -/
theorem isEmpty_of_ribbon_eq_empty {M : Type*} [TopologicalSpace M] (L : FramedLink M)
    (h : L.ribbon = ∅) : IsEmpty L.ι :=
  not_nonempty_iff.1 fun hn => ((ribbon_nonempty_iff L).2 hn).ne_empty h

end Empty

section Isotopic

variable {M : Type*} [TopologicalSpace M]

/-- Links with the same ribbon are isotopic, through the identity. -/
theorem isotopic_of_ribbon_eq {L L' : FramedLink M} (h : L.ribbon = L'.ribbon) :
    L.Isotopic L' :=
  ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩, by
    rw [ContinuousMap.coe_id, image_id, h]⟩

/-- Every link is isotopic to itself. -/
theorem isotopic_refl (L : FramedLink M) : L.Isotopic L :=
  isotopic_of_ribbon_eq rfl

/-- An isotopy ends in a homeomorphism of the space that carries the ribbon onto the ribbon. -/
theorem exists_homeomorph_of_isotopic {L L' : FramedLink M} (h : L.Isotopic L') :
    ∃ e : M ≃ₜ M, e '' L.ribbon = L'.ribbon := by
  obtain ⟨φ, ⟨F⟩, hφ⟩ := h
  obtain ⟨e, he⟩ := F.prop 1
  refine ⟨e, ?_⟩
  rw [← hφ]
  congr 1
  funext x
  rw [he]
  exact F.apply_one x

/-- Isotopic links have empty ribbons together. -/
theorem ribbon_eq_empty_iff_of_isotopic {L L' : FramedLink M} (h : L.Isotopic L') :
    L.ribbon = ∅ ↔ L'.ribbon = ∅ := by
  obtain ⟨φ, -, hφ⟩ := h
  rw [← hφ, image_eq_empty]

/-- The core of the solid torus is not isotopic to the empty link. -/
theorem not_isotopic_core_empty :
    ¬ SolidTorus.core.Isotopic (FramedLink.empty SolidTorus) := fun h =>
  (nonempty_iff_ne_empty.1 ⟨_, one_mem_ribbon_core⟩)
    ((ribbon_eq_empty_iff_of_isotopic h).2 ribbon_empty)

/-- The empty link is not isotopic to the core of the solid torus. -/
theorem not_isotopic_empty_core :
    ¬ (FramedLink.empty SolidTorus).Isotopic SolidTorus.core := fun h =>
  (nonempty_iff_ne_empty.1 ⟨_, one_mem_ribbon_core⟩)
    ((ribbon_eq_empty_iff_of_isotopic h).1 ribbon_empty)

/-- Isotopy of framed links is transitive. -/
theorem isotopic_trans {L₁ L₂ L₃ : FramedLink M} (h₁ : L₁.Isotopic L₂) (h₂ : L₂.Isotopic L₃) :
    L₁.Isotopic L₃ := by
  obtain ⟨φ₁, ⟨F₁⟩, e₁⟩ := h₁
  obtain ⟨φ₂, ⟨F₂⟩, e₂⟩ := h₂
  refine ⟨φ₂.comp φ₁, ⟨{
    toFun := fun p => F₂ (p.1, F₁ p)
    continuous_toFun := F₂.continuous.comp (continuous_fst.prodMk F₁.continuous)
    map_zero_left := fun x => by
      show F₂ (0, F₁ (0, x)) = x
      rw [F₁.apply_zero, F₂.apply_zero]
      rfl
    map_one_left := fun x => by
      show F₂ (1, F₁ (1, x)) = φ₂ (φ₁ x)
      rw [F₁.apply_one, F₂.apply_one]
    prop' := fun t => by
      obtain ⟨a, ha⟩ := F₁.prop t
      obtain ⟨b, hb⟩ := F₂.prop t
      exact ⟨a.trans b, funext fun x => by
        show b (a x) = F₂ (t, F₁ (t, x))
        rw [ha, hb]
        rfl⟩ }⟩, ?_⟩
  rw [ContinuousMap.coe_comp, image_comp, e₁, e₂]

/-- The translation of the solid torus `S¹ × ℝ²` by `c` in the first real coordinate. -/
noncomputable def shift (c : ℝ) : SolidTorus ≃ₜ SolidTorus :=
  (Homeomorph.refl Circle).prodCongr ((Homeomorph.addRight c).prodCongr (Homeomorph.refl ℝ))

/-- The core of the solid torus translated by `c`, a framed link. -/
noncomputable def shiftedCore (c : ℝ) : FramedLink SolidTorus where
  ι := Unit
  toFun _ := (⟨shift c, (shift c).continuous⟩ : C(SolidTorus, SolidTorus)).comp
    (SolidTorus.core.toFun ())
  injective := fun _ _ h => SolidTorus.core.injective ((shift c).injective h)

/-- The ribbon of the translated core is the translate of the ribbon of the core. -/
theorem ribbon_shiftedCore (c : ℝ) :
    (shiftedCore c).ribbon = shift c '' SolidTorus.core.ribbon := by
  ext x
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨(), θ, s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨(), θ, s, rfl⟩

/-- The point `(1, 5, 0)` is on the ribbon of the core translated by `5`, and not on the ribbon
of the core: the two links differ. -/
theorem shiftedCore_five :
    ((1 : Circle), (5 : ℝ), (0 : ℝ)) ∈ (shiftedCore 5).ribbon ∧
      ((1 : Circle), (5 : ℝ), (0 : ℝ)) ∉ SolidTorus.core.ribbon := by
  constructor
  · rw [ribbon_shiftedCore]
    exact ⟨_, one_mem_ribbon_core, Prod.ext rfl (Prod.ext (zero_add _) rfl)⟩
  · rw [ribbon_core]
    rintro ⟨-, h, -⟩
    norm_num at h

/-- The core of the solid torus is isotopic to each of its translates, by sliding. -/
theorem isotopic_core_shiftedCore (c : ℝ) : SolidTorus.core.Isotopic (shiftedCore c) := by
  refine ⟨⟨shift c, (shift c).continuous⟩, ⟨{
    toFun := fun p => (p.2.1, p.2.2.1 + (p.1 : ℝ) * c, p.2.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by
      show (x.1, x.2.1 + ((0 : I) : ℝ) * c, x.2.2) = x
      rw [Icc.coe_zero, zero_mul, add_zero]
    map_one_left := fun x => by
      show (x.1, x.2.1 + ((1 : I) : ℝ) * c, x.2.2) = shift c x
      rw [Icc.coe_one, one_mul]
      rfl
    prop' := fun t => ⟨shift ((t : ℝ) * c), rfl⟩ }⟩, ?_⟩
  rw [ribbon_shiftedCore]
  rfl

end Isotopic

section TameBall

variable {M : Type*} [TopologicalSpace M]

/-- The half cube is a tame ball of the cube: it is the middle half of the identity. -/
theorem isTameBall_halfBall : IsTameBall SkeinCube SkeinCube.halfBall :=
  ⟨ContinuousMap.id _, IsEmbedding.id, rfl⟩

/-- The middle half of the cube in `ℝ³` is a tame ball. -/
theorem isTameBall_euclideanChart :
    IsTameBall (ℝ × ℝ × ℝ) (euclideanChart.comp SkeinCube.halfBall) :=
  ⟨euclideanChart, IsEmbedding.subtypeVal, rfl⟩

/-- The half cube map is injective. -/
theorem halfBall_injective : Function.Injective SkeinCube.halfBall := fun p q h => by
  have h' := congrArg (fun r : SkeinCube => (2 : ℝ) • r.1) h
  simp only [SkeinCube.halfBall, ContinuousMap.coe_mk, smul_smul] at h'
  norm_num at h'
  exact Subtype.ext h'

/-- The half cube map carries the model ball onto the middle cube of half the side. -/
theorem mem_range_halfBall_iff (q : SkeinCube) :
    q ∈ Set.range SkeinCube.halfBall ↔
      |q.1.1| ≤ 1 / 2 ∧ |q.1.2.1| ≤ 1 / 2 ∧ |q.1.2.2| ≤ 1 / 2 := by
  constructor
  · rintro ⟨⟨⟨x, y, z⟩, hp⟩, rfl⟩
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hp
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    simp only [SkeinCube.halfBall, ContinuousMap.coe_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    rw [abs_le] at h1 h2 h3
    refine ⟨⟨(2 : ℝ) • q.1, ?_⟩, Subtype.ext ?_⟩
    · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg,
          Prod.fst_one, Prod.snd_one] <;> linarith
    · simp [SkeinCube.halfBall, smul_smul]

/-- The reflection fixes the square `x = 0` pointwise and moves every other point. -/
theorem reflect_eq_self_iff (p : SkeinCube) : SkeinCube.reflect p = p ↔ p.1.1 = 0 := by
  refine ⟨fun h => ?_, fun h => Subtype.ext (Prod.ext ?_ rfl)⟩
  · have h' : -p.1.1 = p.1.1 := congrArg (fun q : SkeinCube => q.1.1) h
    linarith
  · show -p.1.1 = p.1.1
    rw [h, neg_zero]

/-- The reflection is an involution, and it carries the point `(1, 1/2, 1/3)` to
`(-1, 1/2, 1/3)`. -/
theorem reflect_reflect_and_value :
    (∀ p, SkeinCube.reflect (SkeinCube.reflect p) = p) ∧
      (SkeinCube.reflect ⟨(1, 1 / 2, 1 / 3),
        ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩⟩).1 =
        ((-1 : ℝ), (1 / 2 : ℝ), (1 / 3 : ℝ)) :=
  ⟨fun p => Subtype.ext (Prod.ext (neg_neg p.1.1) rfl), rfl⟩

/-- A tame ball is injective. -/
theorem injective_of_isTameBall {β : C(SkeinCube, M)} (h : IsTameBall M β) :
    Function.Injective β := by
  obtain ⟨T, hT, rfl⟩ := h
  exact hT.injective.comp halfBall_injective

/-- A constant map is not a tame ball. -/
theorem not_isTameBall_const (x : M) : ¬ IsTameBall M (ContinuousMap.const SkeinCube x) :=
  fun h => by
    have h' := @injective_of_isTameBall M _ _ h SkeinCube.center (SkeinCube.halfBall
      ⟨1, ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨le_rfl, le_rfl, le_rfl⟩⟩⟩) rfl
    have h'' := congrArg (fun r : SkeinCube => r.1.1) h'
    simp [SkeinCube.center, SkeinCube.halfBall] at h''

/-- An embedding carries tame balls to tame balls. -/
theorem isTameBall_comp {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : C(M, N)}
    (hf : IsEmbedding f) {β : C(SkeinCube, M)} (h : IsTameBall M β) : IsTameBall N (f.comp β) := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨f.comp T, hf.comp hT, rfl⟩

/-- The whole cube is not a tame ball of itself: there is no room around it. -/
theorem not_isTameBall_id : ¬ IsTameBall SkeinCube (ContinuousMap.id SkeinCube) := by
  rintro ⟨T, hT, h⟩
  let q : SkeinCube := ⟨1, ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨le_rfl, le_rfl, le_rfl⟩⟩⟩
  have h₁ : T (SkeinCube.halfBall (T q)) = T q := (congrArg (fun f => f (T q)) h).symm
  have h₂ := congrArg (fun r : SkeinCube => r.1.1) (hT.injective h₁)
  have h₃ := (T q).2.2.1
  simp only [SkeinCube.halfBall, ContinuousMap.coe_mk, Prod.smul_fst, smul_eq_mul, q,
    Prod.fst_one] at h₂ h₃
  linarith

/-- A ball isotopic to a ball, and the ball it is isotopic to, are tame. -/
theorem isTameBall_of_mem_isotopicBalls {β₀ β : C(SkeinCube, M)} (h : β ∈ isotopicBalls M β₀) :
    IsTameBall M β₀ ∧ IsTameBall M β := by
  obtain ⟨H, hH, h₀, h₁⟩ := h
  constructor
  · have h := hH 0
    rwa [show H.curry 0 = β₀ from ContinuousMap.ext h₀] at h
  · have h := hH 1
    rwa [show H.curry 1 = β from ContinuousMap.ext h₁] at h

/-- Nothing is isotopic to a constant map through tame balls. -/
theorem isotopicBalls_const (x : M) : isotopicBalls M (ContinuousMap.const SkeinCube x) = ∅ :=
  eq_empty_of_forall_notMem fun _ h =>
    not_isTameBall_const x (isTameBall_of_mem_isotopicBalls h).1

/-- Isotopy of tame balls is symmetric: the isotopy can be run backwards. -/
theorem mem_isotopicBalls_symm {β₀ β : C(SkeinCube, M)} (h : β ∈ isotopicBalls M β₀) :
    β₀ ∈ isotopicBalls M β := by
  obtain ⟨H, hH, h₀, h₁⟩ := h
  refine ⟨H.comp ⟨fun p => (σ p.1, p.2), by fun_prop⟩, fun t => ?_, fun x => ?_, fun x => ?_⟩
  · exact hH (σ t)
  · show H (σ 0, x) = β x
    rw [unitInterval.symm_zero, h₁]
  · show H (σ 1, x) = β₀ x
    rw [unitInterval.symm_one, h₀]

/-- Multiplication by `c ∈ [0, 1]` on the cube `[-1, 1]³`. -/
noncomputable def scale (c : ℝ) (h₀ : 0 ≤ c) (h₁ : c ≤ 1) : C(SkeinCube, SkeinCube) :=
  ⟨fun p => ⟨c • p.1, by
    obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := p.2
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at a₁ a₂ a₃ b₁ b₂ b₃
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg,
        Prod.fst_one, Prod.snd_one] <;> nlinarith⟩, by fun_prop⟩

/-- Multiplication by a positive `c ≤ 1` embeds the cube in itself. -/
theorem isEmbedding_scale (c : ℝ) (h₀ : 0 < c) (h₁ : c ≤ 1) :
    IsEmbedding (scale c h₀.le h₁) :=
  ((scale c h₀.le h₁).continuous.isClosedEmbedding fun p q h => Subtype.ext (by
    have h' := congrArg (fun r : SkeinCube => c⁻¹ • r.1) h
    simpa only [scale, ContinuousMap.coe_mk, smul_smul, inv_mul_cancel₀ h₀.ne', one_smul]
      using h')).isEmbedding

/-- A tame ball shrinks: the quarter cube is isotopic to the half cube through tame balls of the
cube. -/
theorem halfBall_halfBall_mem_isotopicBalls :
    SkeinCube.halfBall.comp SkeinCube.halfBall ∈ isotopicBalls SkeinCube SkeinCube.halfBall := by
  have hc (t : I) : 0 < 1 - (t : ℝ) / 2 ∧ 1 - (t : ℝ) / 2 ≤ 1 :=
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  let H : C(I × SkeinCube, SkeinCube) :=
    ⟨fun p => scale (1 - (p.1 : ℝ) / 2) (hc p.1).1.le (hc p.1).2 (SkeinCube.halfBall p.2),
      Continuous.subtype_mk (by
        simp only [SkeinCube.halfBall, ContinuousMap.coe_mk]
        fun_prop) _⟩
  refine ⟨H, fun t => ⟨scale _ (hc t).1.le (hc t).2, isEmbedding_scale _ (hc t).1 (hc t).2, rfl⟩,
    fun x => ?_, fun x => ?_⟩
  · refine Subtype.ext ?_
    show (1 - ((0 : I) : ℝ) / 2) • (SkeinCube.halfBall x).1 = (SkeinCube.halfBall x).1
    rw [Icc.coe_zero, zero_div, sub_zero, one_smul]
  · refine Subtype.ext ?_
    show (1 - ((1 : I) : ℝ) / 2) • (SkeinCube.halfBall x).1 =
      (1 / 2 : ℝ) • (SkeinCube.halfBall x).1
    rw [Icc.coe_one]
    norm_num

/-- The quarter cube is not the half cube: the isotopy above moves the ball. -/
theorem halfBall_halfBall_ne : SkeinCube.halfBall.comp SkeinCube.halfBall ≠ SkeinCube.halfBall :=
  fun h => by
    have h' := congrArg (fun f : C(SkeinCube, SkeinCube) => (f
      ⟨1, ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨le_rfl, le_rfl, le_rfl⟩⟩⟩).1.1) h
    simp [SkeinCube.halfBall] at h'

/-- Tame balls in different components of a space are not isotopic: the half cubes of the two
summands of a disjoint union of two cubes. -/
theorem inl_notMem_isotopicBalls_inr :
    (⟨Sum.inl, continuous_inl⟩ : C(SkeinCube, SkeinCube ⊕ SkeinCube)).comp SkeinCube.halfBall ∉
      isotopicBalls (SkeinCube ⊕ SkeinCube)
        ((⟨Sum.inr, continuous_inr⟩ : C(SkeinCube, SkeinCube ⊕ SkeinCube)).comp
          SkeinCube.halfBall) := by
  rintro ⟨H, -, h₀, h₁⟩
  have hcont : Continuous fun t : I => H (t, SkeinCube.center) := by fun_prop
  have hclopen : IsClopen ((fun t : I => H (t, SkeinCube.center)) ⁻¹' range Sum.inl) :=
    isClopen_range_inl.preimage hcont
  have huniv := hclopen.eq_univ ⟨1, by
    show H (1, SkeinCube.center) ∈ range Sum.inl
    rw [h₁]
    exact ⟨_, rfl⟩⟩
  have h0 : (0 : I) ∈ (fun t : I => H (t, SkeinCube.center)) ⁻¹' range Sum.inl := by
    rw [huniv]
    exact mem_univ _
  obtain ⟨y, hy⟩ : H (0, SkeinCube.center) ∈ range Sum.inl := h0
  rw [h₀] at hy
  exact Sum.inl_ne_inr hy

end TameBall

section Crossing

open Kauffman

/-- A point of `ℝ × ℝ × ℝ` is in the cube exactly when each of its three coordinates lies in
`[-1, 1]`. -/
theorem mem_skeinCube (p : ℝ × ℝ × ℝ) : (∃ q : SkeinCube, (q : ℝ × ℝ × ℝ) = p) ↔
    |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1 := by
  obtain ⟨x, y, z⟩ := p
  constructor
  · rintro ⟨⟨q, h⟩, rfl⟩
    simp only [Set.mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one]
      at h
    exact ⟨abs_le.2 ⟨h.1.1, h.2.1⟩, abs_le.2 ⟨h.1.2.1, h.2.2.1⟩, abs_le.2 ⟨h.1.2.2, h.2.2.2⟩⟩
  · rintro ⟨hx, hy, hz⟩
    refine ⟨⟨(x, y, z), ?_⟩, rfl⟩
    simp only [Set.mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one]
    exact ⟨⟨(abs_le.1 hx).1, (abs_le.1 hy).1, (abs_le.1 hz).1⟩,
      ⟨(abs_le.1 hx).2, (abs_le.1 hy).2, (abs_le.1 hz).2⟩⟩

/-- The upper strand of the crossing passes over the centre of the cube, at `(0, 0, 1/2)`. -/
theorem over_mem_crossingCore :
    ((0 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∈ Subtype.val '' crossingCore := by
  refine ⟨⟨(0, 0, 1 / 2), ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩⟩, Or.inl ⟨?_, ?_⟩, rfl⟩
  · show (0 : ℝ) = 0 / 2
    norm_num
  · show (1 / 2 : ℝ) = (1 - |(0 : ℝ)|) / 2
    norm_num

/-- The lower strand of the crossing passes under the centre of the cube, at `(0, 0, -1/2)`. -/
theorem under_mem_crossingCore :
    ((0 : ℝ), (0 : ℝ), (-1 / 2 : ℝ)) ∈ Subtype.val '' crossingCore := by
  refine ⟨⟨(0, 0, -1 / 2), ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩⟩, Or.inr ⟨?_, ?_⟩, rfl⟩
  · show (0 : ℝ) = -(0 / 2)
    norm_num
  · show (-1 / 2 : ℝ) = -((1 - |(0 : ℝ)|) / 2)
    norm_num

/-- The two strands of the crossing do not meet: the centre of the cube is on neither. -/
theorem center_notMem_crossingCore : SkeinCube.center ∉ crossingCore := by
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · have h' : (0 : ℝ) = (1 - |(0 : ℝ)|) / 2 := h
    norm_num at h'
  · have h' : (0 : ℝ) = -((1 - |(0 : ℝ)|) / 2) := h
    norm_num at h'

/-- The ends of the strands lie on the outermost faces `x = ±1`: there is nothing beyond them. -/
theorem endSeg_eq_empty {s : ℝ} (hs : 1 < |s|) (y : ℝ) : endSeg s y = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨⟨h, -⟩, h', -⟩ := p.2
  exact hs.not_ge (hp.1 ▸ abs_le.2 ⟨h, h'⟩)

/-- The crossing stays in the middle of the cube in the last two coordinates: it leaves the cube
only through the faces `x = ±1`. -/
theorem crossingCore_subset :
    crossingCore ⊆ {p | |p.1.2.1| ≤ 1 / 2 ∧ |p.1.2.2| ≤ 1 / 2} := by
  intro p hp
  have hx : |p.1.1| ≤ 1 := abs_le.2 ⟨p.2.1.1, p.2.2.1⟩
  have hx0 := abs_nonneg p.1.1
  rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨?_, ?_⟩
    · show |p.1.2.1| ≤ 1 / 2
      rw [h₁, abs_div, abs_two]
      linarith
    · show |p.1.2.2| ≤ 1 / 2
      rw [h₂, abs_div, abs_two, abs_of_nonneg (by linarith)]
      linarith
  · refine ⟨?_, ?_⟩
    · show |p.1.2.1| ≤ 1 / 2
      rw [h₁, abs_neg, abs_div, abs_two]
      linarith
    · show |p.1.2.2| ≤ 1 / 2
      rw [h₂, abs_neg, abs_div, abs_two, abs_of_nonneg (by linarith)]
      linarith

/-- The crossing and its horizontal smoothing have the same points on the faces `x = ±1` of the
cube: they are tangles with the same ends. -/
theorem crossingCore_inter_face :
    crossingCore ∩ {p | |p.1.1| = 1} = bSmoothingCore ∩ {p | |p.1.1| = 1} := by
  ext p
  constructor
  · rintro ⟨hp, hx⟩
    have hx' : |p.1.1| = 1 := hx
    refine ⟨?_, hx⟩
    rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨?_, ?_⟩
      · show p.1.2.2 = 0
        rw [h₂, hx']
        norm_num
      · show |p.1.2.1| = 1 / 2
        rw [h₁, abs_div, abs_two, hx']
    · refine ⟨?_, ?_⟩
      · show p.1.2.2 = 0
        rw [h₂, hx']
        norm_num
      · show |p.1.2.1| = 1 / 2
        rw [h₁, abs_neg, abs_div, abs_two, hx']
  · rintro ⟨⟨hz, hy⟩, hx⟩
    have hx' : |p.1.1| = 1 := hx
    have hz' : p.1.2.2 = 0 := hz
    have hy' : |p.1.2.1| = 1 / 2 := hy
    refine ⟨?_, hx⟩
    have hz₁ : p.1.2.2 = (1 - |p.1.1|) / 2 := by rw [hz', hx']; norm_num
    have hz₂ : p.1.2.2 = -((1 - |p.1.1|) / 2) := by rw [hz', hx']; norm_num
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hx' with h | h <;>
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hy' with h' | h'
    · exact Or.inl ⟨by rw [h', h], hz₁⟩
    · exact Or.inr ⟨by rw [h', h], hz₂⟩
    · exact Or.inr ⟨by rw [h', h]; norm_num, hz₂⟩
    · exact Or.inl ⟨by rw [h', h]; norm_num, hz₁⟩

/-- The two smoothings have the same points on the faces `x = ±1` of the cube. -/
theorem aSmoothingCore_inter_face :
    aSmoothingCore ∩ {p | |p.1.1| = 1} = bSmoothingCore ∩ {p | |p.1.1| = 1} := by
  ext p
  constructor
  · rintro ⟨⟨hz, hp⟩, hx⟩
    have hx' : |p.1.1| = 1 := hx
    refine ⟨⟨hz, ?_⟩, hx⟩
    rcases hp with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · rw [hx'] at h₁
      norm_num at h₁
    · exact h₂
  · rintro ⟨⟨hz, hy⟩, hx⟩
    have hx' : |p.1.1| = 1 := hx
    exact ⟨⟨hz, Or.inr ⟨by rw [hx']; norm_num, hy⟩⟩, hx⟩

/-- The common ends of the three tangles are the four points `(±1, ±1/2, 0)`. -/
theorem bSmoothingCore_inter_face :
    Subtype.val '' (bSmoothingCore ∩ {p | |p.1.1| = 1}) =
      {((1 : ℝ), (1 / 2 : ℝ), (0 : ℝ)), (1, -(1 / 2), 0), (-1, 1 / 2, 0), (-1, -(1 / 2), 0)} := by
  ext v
  constructor
  · rintro ⟨p, ⟨⟨hz, hy⟩, hx⟩, rfl⟩
    have hx' : |p.1.1| = 1 := hx
    have hz' : p.1.2.2 = 0 := hz
    have hy' : |p.1.2.1| = 1 / 2 := hy
    have e : ∀ a b : ℝ, p.1.1 = a → p.1.2.1 = b → p.1 = (a, b, 0) := fun a b ha hb =>
      Prod.ext ha (Prod.ext hb hz')
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hx' with h | h <;>
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hy' with h' | h'
    · exact Or.inl (e _ _ h h')
    · exact Or.inr (Or.inl (e _ _ h h'))
    · exact Or.inr (Or.inr (Or.inl (e _ _ h h')))
    · exact Or.inr (Or.inr (Or.inr (e _ _ h h')))
  · have key : ∀ a b : ℝ, |a| = 1 → |b| = 1 / 2 →
        (a, b, (0 : ℝ)) ∈ Subtype.val '' (bSmoothingCore ∩ {p | |p.1.1| = 1}) := fun a b ha hb =>
      ⟨⟨(a, b, 0), ⟨⟨(abs_le.1 ha.le).1, (by norm_num : (-1 : ℝ) ≤ -(1 / 2)).trans
          (abs_le.1 hb.le).1, by norm_num⟩,
        ⟨(abs_le.1 ha.le).2, (abs_le.1 hb.le).2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1),
          by norm_num⟩⟩⟩, ⟨⟨rfl, hb⟩, ha⟩, rfl⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact key _ _ (by norm_num) (by norm_num)
    · exact key _ _ (by norm_num) (by norm_num [abs_of_pos])
    · exact key _ _ (by norm_num) (by norm_num)
    · exact key _ _ (by norm_num) (by norm_num [abs_of_pos])

/-- The two smoothings lie flat, at the middle height of the cube. -/
theorem smoothingCore_subset :
    aSmoothingCore ⊆ {p | p.1.2.2 = 0} ∧ bSmoothingCore ⊆ {p | p.1.2.2 = 0} :=
  ⟨fun _ h => h.1, fun _ h => h.1⟩

/-- The vertical smoothing passes through `(-1/2, 0, 0)`, on the left of the centre. -/
theorem left_mem_aSmoothingCore :
    ((-1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ Subtype.val '' aSmoothingCore := by
  refine ⟨⟨(-1 / 2, 0, 0), ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩⟩, ⟨rfl, Or.inl ⟨?_, ?_⟩⟩, rfl⟩
  · show |(-1 / 2 : ℝ)| = 1 / 2
    rw [abs_of_neg (by norm_num)]
    norm_num
  · show |(0 : ℝ)| ≤ 1 / 2
    norm_num

/-- The vertical smoothing passes through `(1/2, 0, 0)`, on the right of the centre. -/
theorem right_mem_aSmoothingCore :
    ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ Subtype.val '' aSmoothingCore := by
  refine ⟨⟨(1 / 2, 0, 0), ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩⟩, ⟨rfl, Or.inl ⟨?_, ?_⟩⟩, rfl⟩
  · show |(1 / 2 : ℝ)| = 1 / 2
    rw [abs_of_pos (by norm_num)]
  · show |(0 : ℝ)| ≤ 1 / 2
    norm_num

/-- The vertical smoothing does not cross the plane `x = 0`: its two arcs stay on the left and on
the right. -/
theorem aSmoothingCore_inter_middle : aSmoothingCore ∩ {p | p.1.1 = 0} = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro p ⟨⟨-, hp⟩, hx⟩
  have hx' : p.1.1 = 0 := hx
  rcases hp with ⟨h, -⟩ | ⟨h, -⟩
  · rw [hx'] at h
    norm_num at h
  · rw [hx'] at h
    norm_num at h

/-- The horizontal smoothing passes through `(0, 1/2, 0)`, above the centre. -/
theorem top_mem_bSmoothingCore :
    ((0 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ Subtype.val '' bSmoothingCore := by
  refine ⟨⟨(0, 1 / 2, 0), ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩⟩, ⟨rfl, ?_⟩, rfl⟩
  show |(1 / 2 : ℝ)| = 1 / 2
  rw [abs_of_pos (by norm_num)]

/-- The horizontal smoothing does not cross the plane `y = 0`: its two arcs stay above and
below. -/
theorem bSmoothingCore_inter_middle : bSmoothingCore ∩ {p | p.1.2.1 = 0} = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro p ⟨⟨-, hp⟩, hy⟩
  have hy' : p.1.2.1 = 0 := hy
  have hp' : |p.1.2.1| = 1 / 2 := hp
  rw [hy'] at hp'
  norm_num at hp'

/-- The two smoothings differ: the point `(0, 1/2, 0)` of the horizontal one is not on the
vertical one. -/
theorem top_notMem_aSmoothingCore :
    ((0 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∉ Subtype.val '' aSmoothingCore := by
  rintro ⟨p, hp, h⟩
  have h' : p ∈ aSmoothingCore ∩ {p | p.1.1 = 0} := ⟨hp, congrArg Prod.fst h⟩
  rw [aSmoothingCore_inter_middle] at h'
  exact h'

/-- The point `(1/2, 1/4, 1/4)` is on the upper strand and its mirror `(1/2, -1/4, 1/4)` in the
plane `y = 0` is not on the crossing: the strand of slope `1/2` is the one that passes over. -/
theorem over_slope_mem_crossingCore :
    ((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ Subtype.val '' crossingCore ∧
      ((1 / 2 : ℝ), (-1 / 4 : ℝ), (1 / 4 : ℝ)) ∉ Subtype.val '' crossingCore := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq⟩ := (mem_skeinCube ((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 4 : ℝ))).2
      ⟨by norm_num [abs_of_pos], by norm_num [abs_of_pos], by norm_num [abs_of_pos]⟩
    exact ⟨q, Or.inl ⟨by rw [hq]; norm_num, by rw [hq]; norm_num [abs_of_pos]⟩, hq⟩
  · rintro ⟨p, ⟨h₁, -⟩ | ⟨-, h₂⟩, h⟩
    · rw [h] at h₁
      norm_num at h₁
    · rw [h] at h₂
      norm_num [abs_of_pos] at h₂

/-- A point of the crossing above the middle height is on the strand of slope `1/2`. -/
theorem slope_of_mem_crossingCore_of_pos {p : SkeinCube} (hp : p ∈ crossingCore)
    (hz : 0 < p.1.2.2) : p.1.2.1 = p.1.1 / 2 := by
  rcases hp with ⟨h, -⟩ | ⟨-, h⟩
  · exact h
  · have hx : |p.1.1| ≤ 1 := abs_le.2 ⟨p.2.1.1, p.2.2.1⟩
    rw [h] at hz
    linarith

/-- The weight `A` goes with the right handedness: turn the direction of the upper strand at the
crossing counterclockwise by an eighth of a turn, seen from above; the line in that direction
avoids the A-smoothing, which thus joins the two regions swept by the turn, while turned clockwise
it avoids the B-smoothing. -/
theorem turned_overStrand_notMem {p q : SkeinCube} (hp : p ∈ crossingCore) (hz : 0 < p.1.2.2)
    (t : ℝ) :
    (q.1.1 = t * (p.1.1 - p.1.2.1) → q.1.2.1 = t * (p.1.1 + p.1.2.1) → q ∉ aSmoothingCore) ∧
      (q.1.1 = t * (p.1.1 + p.1.2.1) → q.1.2.1 = t * (p.1.2.1 - p.1.1) →
        q ∉ bSmoothingCore) := by
  have hs := slope_of_mem_crossingCore_of_pos hp hz
  refine ⟨fun hx hy hq => ?_, fun hx hy hq => ?_⟩
  · have e : q.1.2.1 = 3 * q.1.1 := by rw [hx, hy, hs]; ring
    rcases hq.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h₂ <;> linarith
  · have e : q.1.1 = -3 * q.1.2.1 := by rw [hx, hy, hs]; ring
    have hq' : |q.1.2.1| = 1 / 2 := hq.2
    have h1 : |q.1.1| ≤ 1 := abs_le.2 ⟨q.2.1.1, q.2.2.1⟩
    rw [e, abs_mul, hq'] at h1
    norm_num at h1

/-- The counterclockwise line of the previous test meets the B-smoothing, at `(1/6, 1/2, 0)`, and
the clockwise one the A-smoothing, at `(1/2, -1/6, 0)`. -/
theorem turned_overStrand_mem :
    ((1 / 6 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ Subtype.val '' bSmoothingCore ∧
      ((1 / 2 : ℝ), (-1 / 6 : ℝ), (0 : ℝ)) ∈ Subtype.val '' aSmoothingCore := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq⟩ := (mem_skeinCube ((1 / 6 : ℝ), (1 / 2 : ℝ), (0 : ℝ))).2
      ⟨by norm_num [abs_of_pos], by norm_num [abs_of_pos], by norm_num⟩
    exact ⟨q, ⟨by rw [hq], by rw [hq]; norm_num [abs_of_pos]⟩, hq⟩
  · obtain ⟨q, hq⟩ := (mem_skeinCube ((1 / 2 : ℝ), (-1 / 6 : ℝ), (0 : ℝ))).2
      ⟨by norm_num [abs_of_pos], by norm_num [abs_of_neg], by norm_num⟩
    refine ⟨q, ⟨by rw [hq], Or.inl ⟨?_, ?_⟩⟩, hq⟩ <;> rw [hq] <;>
      norm_num [abs_of_pos, abs_of_neg]

/-- The part `x ≤ 0` of the A-smoothing is one arc: three segments joined at the corners
`(-1/2, ±1/2, 0)`, from the end `(-1, 1/2, 0)` to the end `(-1, -1/2, 0)`. -/
theorem isPreconnected_aSmoothingCore_left :
    IsPreconnected (Subtype.val '' (aSmoothingCore ∩ {p | p.1.1 ≤ 0})) := by
  have e : Subtype.val '' (aSmoothingCore ∩ {p : SkeinCube | p.1.1 ≤ 0}) =
      (fun x : ℝ => (x, (1 / 2 : ℝ), (0 : ℝ))) '' Icc (-1) (-1 / 2) ∪
        (fun y : ℝ => ((-1 / 2 : ℝ), y, (0 : ℝ))) '' Icc (-1 / 2) (1 / 2) ∪
        (fun x : ℝ => (x, (-1 / 2 : ℝ), (0 : ℝ))) '' Icc (-1) (-1 / 2) := by
    ext v
    constructor
    · rintro ⟨⟨⟨x, y, z⟩, hm⟩, ⟨⟨hz, hxy⟩, hx⟩, rfl⟩
      have hz' : z = 0 := hz
      have hx' : x ≤ 0 := hx
      have h1 : -1 ≤ x := hm.1.1
      subst hz'
      rcases hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' : |x| = 1 / 2 := ha
        rw [abs_of_nonpos hx'] at ha'
        exact Or.inl (Or.inr ⟨y, ⟨by linarith [(abs_le.1 hb).1], (abs_le.1 hb).2⟩,
          Prod.ext (by show (-1 / 2 : ℝ) = x; linarith) rfl⟩)
      · have ha' : 1 / 2 ≤ |x| := ha
        rw [abs_of_nonpos hx'] at ha'
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hb with hy | hy
        · exact Or.inl (Or.inl ⟨x, ⟨h1, by linarith⟩,
            Prod.ext rfl (Prod.ext (by show (1 / 2 : ℝ) = y; linarith [hy]) rfl)⟩)
        · exact Or.inr ⟨x, ⟨h1, by linarith⟩,
            Prod.ext rfl (Prod.ext (by show (-1 / 2 : ℝ) = y; linarith [hy]) rfl)⟩
    · have key : ∀ x y : ℝ, -1 ≤ x → x ≤ 0 → |y| ≤ 1 / 2 →
          (x = -1 / 2 ∨ x ≤ -1 / 2 ∧ |y| = 1 / 2) →
          (x, y, (0 : ℝ)) ∈ Subtype.val '' (aSmoothingCore ∩ {p : SkeinCube | p.1.1 ≤ 0}) := by
        intro x y h1 h0 hy hc
        obtain ⟨q, hq⟩ := (mem_skeinCube (x, y, 0)).2
          ⟨abs_le.2 ⟨h1, h0.trans zero_le_one⟩, hy.trans (by norm_num), by norm_num⟩
        refine ⟨q, ⟨⟨by rw [hq], ?_⟩, by show q.1.1 ≤ 0; rw [hq]; exact h0⟩, hq⟩
        rw [hq]
        rcases hc with rfl | ⟨hx, hy'⟩
        · exact Or.inl ⟨by norm_num [abs_of_neg], hy⟩
        · exact Or.inr ⟨by show 1 / 2 ≤ |x|; rw [abs_of_nonpos h0]; linarith, hy'⟩
      rintro ((⟨x, ⟨h1, h2⟩, rfl⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) | ⟨x, ⟨h1, h2⟩, rfl⟩)
      · exact key x _ h1 (by linarith) (by norm_num [abs_of_pos])
          (Or.inr ⟨h2, by norm_num [abs_of_pos]⟩)
      · exact key _ y (by norm_num) (by norm_num) (abs_le.2 ⟨by linarith, h2⟩) (Or.inl rfl)
      · exact key x _ h1 (by linarith) (by norm_num [abs_of_neg])
          (Or.inr ⟨h2, by norm_num [abs_of_neg]⟩)
  rw [e]
  have hs : ∀ {f : ℝ → ℝ × ℝ × ℝ} (a b : ℝ), Continuous f → IsPreconnected (f '' Icc a b) :=
    fun a b hf => isPreconnected_Icc.image _ hf.continuousOn
  refine IsPreconnected.union ((-1 / 2 : ℝ), (-1 / 2 : ℝ), (0 : ℝ))
    (Or.inr ⟨-1 / 2, by norm_num, rfl⟩) ⟨-1 / 2, by norm_num, rfl⟩
    (IsPreconnected.union ((-1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ⟨-1 / 2, by norm_num, rfl⟩
      ⟨1 / 2, by norm_num, rfl⟩ (hs _ _ (by fun_prop)) (hs _ _ (by fun_prop))) (hs _ _ (by fun_prop))

/-- The part `y ≥ 0` of the B-smoothing is one arc, the segment from `(-1, 1/2, 0)` to
`(1, 1/2, 0)`. -/
theorem bSmoothingCore_upper :
    Subtype.val '' (bSmoothingCore ∩ {p | 0 ≤ p.1.2.1}) =
      (fun x : ℝ => (x, (1 / 2 : ℝ), (0 : ℝ))) '' Icc (-1) 1 := by
  ext v
  constructor
  · rintro ⟨⟨⟨x, y, z⟩, hm⟩, ⟨⟨hz, hy⟩, h0⟩, rfl⟩
    have hz' : z = 0 := hz
    have hy' : |y| = 1 / 2 := hy
    rw [abs_of_nonneg (show 0 ≤ y from h0)] at hy'
    exact ⟨x, ⟨hm.1.1, hm.2.1⟩, by subst hz' hy'; rfl⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    obtain ⟨q, hq⟩ := (mem_skeinCube (x, 1 / 2, 0)).2
      ⟨abs_le.2 ⟨h1, h2⟩, by norm_num [abs_of_pos], by norm_num⟩
    refine ⟨q, ⟨⟨by rw [hq], ?_⟩, ?_⟩, hq⟩
    · show |q.1.2.1| = 1 / 2
      rw [hq]; norm_num [abs_of_pos]
    · show (0 : ℝ) ≤ q.1.2.1
      rw [hq]; norm_num

end Crossing

section Chart

open scoped Manifold ContDiff

/-- The chart of the solid torus sends the centre of the cube to `(1, 0, 0)`. -/
theorem chart_center : SolidTorus.chart SkeinCube.center = ((1 : Circle), (0 : ℝ), (0 : ℝ)) := by
  refine Prod.ext ?_ rfl
  show Circle.exp ((0 : ℝ) / 4) = 1
  rw [zero_div, Circle.exp_zero]

/-- The centre of the chart of the solid torus lies on the ribbon of the core. -/
theorem chart_center_mem_ribbon_core :
    SolidTorus.chart SkeinCube.center ∈ SolidTorus.core.ribbon := by
  rw [chart_center]
  exact one_mem_ribbon_core

/-- The chart of the solid torus keeps the last two coordinates. -/
theorem chart_snd (p : SkeinCube) : (SolidTorus.chart p).2 = p.1.2 :=
  rfl

/-- The chart of the solid torus is injective: it wraps the cube less than once around. -/
theorem chart_injective : Function.Injective SolidTorus.chart := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hp₁ : -1 ≤ p.1.1 := p.2.1.1
  have hp₂ : p.1.1 ≤ 1 := p.2.2.1
  have hq₁ : -1 ≤ q.1.1 := q.2.1.1
  have hq₂ : q.1.1 ≤ 1 := q.2.2.1
  have hx : p.1.1 / 4 = q.1.1 / 4 :=
    Circle.exp_injOn_Icc (a := -1 / 4) (b := 1 / 4) (by linarith [Real.two_le_pi])
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h₁
  exact Subtype.ext (Prod.ext (by linarith) h₂)

/-- The middle half of the chart of the solid torus is a tame ball. -/
theorem isTameBall_chart :
    IsTameBall SolidTorus (SolidTorus.chart.comp SkeinCube.halfBall) :=
  ⟨SolidTorus.chart,
    (SolidTorus.chart.continuous.isClosedEmbedding chart_injective).isEmbedding, rfl⟩

/-- The solid torus `S¹ × ℝ²` is a smooth manifold without boundary on its model. -/
theorem isManifold_solidTorus :
    IsManifold SolidTorus.model ∞ SolidTorus ∧ SolidTorus.model.Boundaryless :=
  ⟨inferInstance, inferInstance⟩

/-- The open solid torus is `S¹` times the open disc: a homeomorphism that keeps the circle
coordinate, puts the axis at the centre of the disc and carries the ribbon of the core onto
`S¹ × [0, ε]`, `ε = 1 / √5`, on the real axis. -/
theorem exists_homeomorph_circle_disc :
    ∃ h : SolidTorus ≃ₜ Circle × Metric.ball (0 : ℂ) 1, (∀ p, (h p).1 = p.1) ∧
      (∀ θ : Circle, ((h (θ, 0, 0)).2 : ℂ) = 0) ∧
      h '' SolidTorus.core.ribbon =
        {x | (x.2 : ℂ).im = 0 ∧ 0 ≤ (x.2 : ℂ).re ∧ (x.2 : ℂ).re ≤ 1 / Real.sqrt 5} := by
  let c : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  refine ⟨(Homeomorph.refl Circle).prodCongr (c.trans Homeomorph.unitBall), fun p => rfl,
    fun θ => ?_, ?_⟩
  · show ((Homeomorph.unitBall (c (0, 0))) : ℂ) = 0
    rw [show c (0, 0) = 0 from map_zero Complex.equivRealProdCLM.symm]
    exact Homeomorph.coe_unitBall_apply_zero
  have hv : ∀ a : ℝ, ((Homeomorph.unitBall (c (a, 0))) : ℂ) = ((a / Real.sqrt (1 + a ^ 2) : ℝ) : ℂ) := by
    intro a
    have hc : c (a, 0) = (a : ℂ) := Complex.ext (by simp [c]) (by simp [c])
    rw [hc, Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.real_smul]
    push_cast
    ring
  rw [ribbon_core]
  ext ⟨θ, w⟩
  constructor
  · rintro ⟨⟨φ, a, b⟩, ⟨h1, h2, h3⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hb : b = 0 := h3
    have h2' : a ≤ 1 / 2 := h2
    have h1' : 0 ≤ a := h1
    subst hb
    show ((Homeomorph.unitBall (c (a, 0))) : ℂ).im = 0 ∧
      0 ≤ ((Homeomorph.unitBall (c (a, 0))) : ℂ).re ∧
      ((Homeomorph.unitBall (c (a, 0))) : ℂ).re ≤ 1 / Real.sqrt 5
    rw [hv, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  · rintro ⟨h0, h1, h2⟩
    set r := (w : ℂ).re with hr
    have hr1 : r ^ 2 ≤ 1 / 5 := by
      refine (pow_le_pow_left₀ h1 h2 2).trans (le_of_eq ?_)
      rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
    have hpos : 0 < 1 - r ^ 2 := by linarith
    refine ⟨(θ, r / Real.sqrt (1 - r ^ 2), 0), ⟨?_, ?_, rfl⟩, ?_⟩
    · show 0 ≤ r / Real.sqrt (1 - r ^ 2)
      positivity
    · show r / Real.sqrt (1 - r ^ 2) ≤ 1 / 2
      rw [div_le_iff₀ (by positivity)]
      have h4 : 2 * r ≤ Real.sqrt (1 - r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
    · refine Prod.ext rfl (Subtype.ext ?_)
      show ((Homeomorph.unitBall (c (r / Real.sqrt (1 - r ^ 2), 0))) : ℂ) = (w : ℂ)
      rw [hv]
      refine Complex.ext ?_ (by rw [Complex.ofReal_im]; exact h0.symm)
      rw [Complex.ofReal_re, ← hr, div_pow, Real.sq_sqrt hpos.le]
      rw [show 1 + r ^ 2 / (1 - r ^ 2) = 1 / (1 - r ^ 2) by field_simp; ring,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp

/-- The chart of the cube in `ℝ³` is the inclusion: it sends the centre to the origin. -/
theorem euclideanChart_center : euclideanChart SkeinCube.center = 0 :=
  rfl

/-- The chart of the cube in `ℝ³` has image the cube `[-1, 1]³`. -/
theorem range_euclideanChart : range euclideanChart = Icc (-1 : ℝ × ℝ × ℝ) 1 :=
  Subtype.range_val

/-- The chart of the cube in `ℝ³` is an embedding. -/
theorem isEmbedding_euclideanChart : IsEmbedding euclideanChart :=
  IsEmbedding.subtypeVal

/-- The map of the solid torus to `ℝ³` sends `(1, 0, 0)` to `(1, 0, 0)`. -/
theorem toEuclidean_one :
    SolidTorus.toEuclidean ((1 : Circle), (0 : ℝ), (0 : ℝ)) = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show Real.exp 0 * ((1 : Circle) : ℂ).re = 1
    simp
  · show Real.exp 0 * ((1 : Circle) : ℂ).im = 0
    simp
  · show -(0 : ℝ) = 0
    simp

/-- The map of the solid torus to `ℝ³` sends `(θ, a, b)` to distance `e^a` from the third
axis. -/
theorem toEuclidean_sq (p : SolidTorus) :
    (SolidTorus.toEuclidean p).1 ^ 2 + (SolidTorus.toEuclidean p).2.1 ^ 2 =
      Real.exp p.2.1 ^ 2 := by
  have h : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1 := by
    have h' := Circle.normSq_coe p.1
    rw [Complex.normSq_apply] at h'
    rw [sq, sq]
    exact h'
  show (Real.exp p.2.1 * (p.1 : ℂ).re) ^ 2 + (Real.exp p.2.1 * (p.1 : ℂ).im) ^ 2 =
    Real.exp p.2.1 ^ 2
  rw [mul_pow, mul_pow, ← mul_add, h, mul_one]

/-- The map of the solid torus to `ℝ³` reverses the last coordinate. -/
theorem toEuclidean_height (p : SolidTorus) : (SolidTorus.toEuclidean p).2.2 = -p.2.2 :=
  rfl

/-- The image of the solid torus in `ℝ³` misses the third axis. -/
theorem axis_notMem_range_toEuclidean (z : ℝ) :
    ((0 : ℝ), (0 : ℝ), z) ∉ range SolidTorus.toEuclidean := by
  rintro ⟨p, hp⟩
  have h := toEuclidean_sq p
  rw [hp] at h
  have h' : (0 : ℝ) ^ 2 + 0 ^ 2 = Real.exp p.2.1 ^ 2 := h
  have := Real.exp_pos p.2.1
  nlinarith

/-- The image of the solid torus in `ℝ³` is the complement of the third axis. -/
theorem range_toEuclidean : range SolidTorus.toEuclidean = {x | x.1 ≠ 0 ∨ x.2.1 ≠ 0} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, rfl⟩
    by_contra! h
    have h' := toEuclidean_sq p
    simp only [mem_ofPred_eq, not_or, not_not] at h
    rw [h.1, h.2] at h'
    have := Real.exp_pos p.2.1
    nlinarith
  · let w : ℂ := ⟨x.1, x.2.1⟩
    have hw : w ≠ 0 := fun h => hx.elim (· (congrArg Complex.re h)) (· (congrArg Complex.im h))
    have h : (‖w‖ : ℂ) * Circle.exp w.arg = w := by
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    refine ⟨(Circle.exp w.arg, Real.log ‖w‖, -x.2.2), Prod.ext ?_ (Prod.ext ?_ (neg_neg _))⟩
    · change Real.exp (Real.log ‖w‖) * _ = _
      rw [Real.exp_log (norm_pos_iff.2 hw), ← Complex.re_ofReal_mul, h]
    · change Real.exp (Real.log ‖w‖) * _ = _
      rw [Real.exp_log (norm_pos_iff.2 hw), ← Complex.im_ofReal_mul, h]

/-- The map of the solid torus to `ℝ³` is injective. -/
theorem toEuclidean_injective : Function.Injective SolidTorus.toEuclidean := by
  rintro ⟨θ, a, b⟩ ⟨θ', a', b'⟩ h
  have hsq := toEuclidean_sq (θ, a, b)
  rw [h, toEuclidean_sq] at hsq
  have ha : Real.exp a = Real.exp a' :=
    ((pow_left_inj₀ (Real.exp_pos a').le (Real.exp_pos a).le (by norm_num)).1 hsq).symm
  obtain rfl : a = a' := Real.exp_injective ha
  have h₁ : Real.exp a * (θ : ℂ).re = Real.exp a * (θ' : ℂ).re := congrArg Prod.fst h
  have h₂ : Real.exp a * (θ : ℂ).im = Real.exp a * (θ' : ℂ).im :=
    congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h
  have h₃ : -b = -b' := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
  obtain rfl : θ = θ' := Circle.ext (Complex.ext (mul_left_cancel₀ (Real.exp_pos a).ne' h₁)
    (mul_left_cancel₀ (Real.exp_pos a).ne' h₂))
  obtain rfl : b = b' := neg_inj.1 h₃
  rfl

/-- The coordinates of `ℝ × ℝ × ℝ`, as a linear equivalence with `Fin 3 → ℝ`. -/
def coordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun v := (v 0, v 1, v 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- The map of the solid torus to `ℝ³` preserves orientation: in the angle and the two transverse
coordinates its derivative at the origin has positive determinant. -/
theorem toEuclidean_orientationPreserving :
    ∃ A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ,
      HasFDerivAt (fun v : ℝ × ℝ × ℝ => SolidTorus.toEuclidean (Circle.exp v.1, v.2.1, v.2.2))
        A 0 ∧ 0 < LinearMap.det A.toLinearMap := by
  let A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  refine ⟨A, ?_, ?_⟩
  · have hx : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) 0 := hasFDerivAt_fst
    have hy : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 :=
      hasFDerivAt_snd.fst
    have hz : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 :=
      hasFDerivAt_snd.snd
    have h := (hy.exp.mul hx.cos).prodMk ((hy.exp.mul hx.sin).prodMk hz.neg)
    simp [SolidTorus.toEuclidean, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] at h ⊢
    exact h
  · have hA : A.toLinearMap = (coordEquiv : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ∘ₗ
        Matrix.toLin' !![0, 1, 0; 1, 0, 0; 0, 0, -1] ∘ₗ
          (coordEquiv.symm : ℝ × ℝ × ℝ →ₗ[ℝ] Fin 3 → ℝ) :=
      LinearMap.ext fun p => by
        obtain ⟨x, y, z⟩ := p
        simp [A, coordEquiv, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
        exact ⟨rfl, rfl, rfl⟩
    rw [hA, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_fin_three]
    simp

end Chart

section Unknot

/-- The unknot has one component. -/
theorem card_unknot : Fintype.card FramedLink.unknot.ι = 1 :=
  Fintype.card_unit

/-- The core of the unknot is the circle of radius `e^{1/4}` around the origin of the plane
`z = 0`. -/
theorem core_unknot (θ : Circle) :
    FramedLink.unknot.core () θ =
      (Real.exp (1 / 4) * (θ : ℂ).re, Real.exp (1 / 4) * (θ : ℂ).im, 0) := by
  have h : FramedLink.unknot.core () θ = SolidTorus.toEuclidean (SolidTorus.core.core () θ) :=
    rfl
  rw [h, core_core]
  exact Prod.ext rfl (Prod.ext rfl neg_zero)

/-- The ribbon of the unknot is the image in `ℝ³` of the ribbon of the core of the solid
torus. -/
theorem ribbon_unknot :
    FramedLink.unknot.ribbon = SolidTorus.toEuclidean '' SolidTorus.core.ribbon := by
  ext x
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨(), θ, s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨(), θ, s, rfl⟩

/-- The ribbon of the unknot lies flat in the plane `z = 0`, in the annulus between the circles
of radii `1` and `√e`: the unknot has the framing of the plane. -/
theorem ribbon_unknot_subset :
    FramedLink.unknot.ribbon ⊆
      {p | p.2.2 = 0 ∧ 1 ≤ p.1 ^ 2 + p.2.1 ^ 2 ∧ p.1 ^ 2 + p.2.1 ^ 2 ≤ Real.exp 1} := by
  rw [ribbon_unknot, ribbon_core]
  rintro _ ⟨p, ⟨h₁, h₂, h₃⟩, rfl⟩
  have h₁' : 0 ≤ p.2.1 := h₁
  have h₂' : p.2.1 ≤ 1 / 2 := h₂
  have h₃' : p.2.2 = 0 := h₃
  refine ⟨?_, ?_, ?_⟩
  · show (SolidTorus.toEuclidean p).2.2 = 0
    rw [toEuclidean_height, h₃', neg_zero]
  · show 1 ≤ (SolidTorus.toEuclidean p).1 ^ 2 + (SolidTorus.toEuclidean p).2.1 ^ 2
    rw [toEuclidean_sq]
    exact one_le_pow₀ (Real.one_le_exp h₁')
  · show (SolidTorus.toEuclidean p).1 ^ 2 + (SolidTorus.toEuclidean p).2.1 ^ 2 ≤ Real.exp 1
    rw [toEuclidean_sq, sq, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

/-- The point `(1, 0, 0)` is on the ribbon of the unknot. -/
theorem one_mem_ribbon_unknot : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ FramedLink.unknot.ribbon := by
  rw [ribbon_unknot]
  exact ⟨_, one_mem_ribbon_core, toEuclidean_one⟩

/-- The origin, which the unknot goes around, is not on its ribbon. -/
theorem zero_notMem_ribbon_unknot : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ FramedLink.unknot.ribbon := by
  intro h
  have h' := (ribbon_unknot_subset h).2.1
  norm_num at h'

/-- The unknot is not isotopic to the empty link. -/
theorem not_isotopic_unknot_empty :
    ¬ FramedLink.unknot.Isotopic (FramedLink.empty (ℝ × ℝ × ℝ)) := fun h =>
  (nonempty_iff_ne_empty.1 ⟨_, one_mem_ribbon_unknot⟩)
    ((ribbon_eq_empty_iff_of_isotopic h).2 ribbon_empty)

/-- The framing number of the unknot is `0`. -/
theorem isFramingNumber_unknot : FramedLink.unknot.IsFramingNumber () 0 :=
  UnknotFramingModel.isFramingNumber_unknot ()

/-- The unknot has the bracket value `-A² - A⁻²` of a round circle without crossings. -/
theorem isBracketValue_unknot : FramedLink.unknot.IsBracketValue (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) :=
  ⟨_, UnknotCableModel.unknot_isBlackboardLinkOf_circle,
    RoundUnknotModel.circleDiagram_kauffmanBracket _ _⟩

end Unknot

section Structure

variable {M : Type*} [TopologicalSpace M]

/-- Each tube of a framed link is injective. -/
theorem toFun_injective (L : FramedLink M) (k : L.ι) : Function.Injective (L.toFun k) :=
  fun a b h => (Prod.mk.inj (@FramedLink.injective _ _ L (k, a) (k, b) h)).2

/-- The tubes of different components of a framed link are disjoint. -/
theorem disjoint_range_toFun (L : FramedLink M) {k k' : L.ι} (h : k ≠ k') :
    Disjoint (range (L.toFun k)) (range (L.toFun k')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact h (Prod.mk.inj (@FramedLink.injective _ _ L (k, a) (k', b) hb.symm)).1

/-- Different components of a framed link have different tubes. -/
theorem toFun_ne_toFun (L : FramedLink M) {k k' : L.ι} (h : k ≠ k') : L.toFun k ≠ L.toFun k' :=
  fun e => h (Prod.mk.inj (@FramedLink.injective _ _ L (k, (1, 0, 0)) (k', (1, 0, 0))
    (congrArg (fun f : C(Circle × I × I, M) => f (1, 0, 0)) e))).1

/-- No tube of a framed link is a constant map. -/
theorem toFun_ne_const (L : FramedLink M) (k : L.ι) (x : M) :
    L.toFun k ≠ ContinuousMap.const (Circle × I × I) x := fun e => by
  have h : L.toFun k (1, 0, 0) = L.toFun k (1, 1, 0) := by rw [e]; rfl
  have h' := congrArg (fun p : Circle × I × I => (p.2.1 : ℝ)) (toFun_injective L k h)
  simp at h'

/-- A space with at most one point carries only the empty framed link. -/
theorem isEmpty_of_subsingleton [Subsingleton M] (L : FramedLink M) : IsEmpty L.ι :=
  ⟨fun k => toFun_ne_const L k (L.toFun k (1, 0, 0))
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- In a Hausdorff space each tube of a framed link is a closed embedding of the solid torus
`S¹ × [0,1] × [0,1]`. -/
theorem isClosedEmbedding_toFun [T2Space M] (L : FramedLink M) (k : L.ι) :
    IsClosedEmbedding (L.toFun k) :=
  (L.toFun k).continuous.isClosedEmbedding (toFun_injective L k)

/-- In a Hausdorff space each annulus of a framed link is a closed embedding of `S¹ × [0,1]`. -/
theorem isClosedEmbedding_ribbonMap [T2Space M] (L : FramedLink M) (k : L.ι) :
    IsClosedEmbedding fun p : Circle × I => L.ribbonMap (k, p) := by
  have hc : Continuous fun p : Circle × I => L.ribbonMap (k, p) := by
    unfold FramedLink.ribbonMap FramedLink.band
    fun_prop
  refine hc.isClosedEmbedding fun p q h => ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj (toFun_injective L k h)
  exact Prod.ext h1 (band_injective (Prod.mk.inj h2).1)

/-- The annuli of a framed link are the images of the maps `(θ, s) ↦ (θ, band s, 1/2)` into the
tubes: their union is the ribbon. -/
theorem range_ribbonMap (L : FramedLink M) : range L.ribbonMap = L.ribbon := by
  ext x
  constructor
  · rintro ⟨⟨k, θ, s⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨(k, θ, s), rfl⟩

/-- The annuli of a framed link are injectively parametrised and pairwise disjoint: the map of
`ι × (S¹ × [0,1])` onto the ribbon is injective. -/
theorem ribbonMap_injective (L : FramedLink M) : Function.Injective L.ribbonMap := by
  rintro ⟨k, θ, s⟩ ⟨k', θ', s'⟩ h
  obtain ⟨h0, h1⟩ := Prod.mk.inj (@FramedLink.injective _ _ L (k, _) (k', _) h)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h1
  have h0' : k = k' := h0
  have h1' : θ = θ' := h1
  have h2' : s = s' := band_injective (Prod.mk.inj h2).1
  rw [h0', h1', h2']

/-- The annulus of each component of a framed link is collared on both sides by its tube: it is
the middle level of an injective continuous map of `(S¹ × [0,1]) × [0,1]`. -/
theorem exists_collar_ribbonMap (L : FramedLink M) (k : L.ι) :
    ∃ T : C((Circle × I) × I, M), Function.Injective T ∧
      ∀ p, T (p, half) = L.ribbonMap (k, p) := by
  refine ⟨⟨fun q => L.toFun k (q.1.1, FramedLink.band q.1.2, q.2), ?_⟩, ?_, fun p => rfl⟩
  · unfold FramedLink.band
    fun_prop
  · rintro ⟨⟨θ, s⟩, u⟩ ⟨⟨θ', s'⟩, u'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (toFun_injective L k h)
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    have h1' : θ = θ' := h1
    have h2' : s = s' := band_injective h2
    have h3' : u = u' := h3
    rw [h1', h2', h3']

/-- The tube of the core of the solid torus `S¹ × ℝ²` is `S¹ × [-1/4, 3/4] × [-1/8, 1/8]`. -/
theorem range_toFun_core :
    range (SolidTorus.core.toFun ()) =
      {p : SolidTorus | -1 / 4 ≤ p.2.1 ∧ p.2.1 ≤ 3 / 4 ∧ -1 / 8 ≤ p.2.2 ∧ p.2.2 ≤ 1 / 8} := by
  ext ⟨z, x, y⟩
  constructor
  · rintro ⟨⟨θ, s, u⟩, h⟩
    simp only [SolidTorus.core, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hs₀ : (0 : ℝ) ≤ s := s.2.1
    have hs₁ : (s : ℝ) ≤ 1 := s.2.2
    have hu₀ : (0 : ℝ) ≤ u := u.2.1
    have hu₁ : (u : ℝ) ≤ 1 := u.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · show -1 / 4 ≤ (s : ℝ) - 1 / 4
      linarith
    · show (s : ℝ) - 1 / 4 ≤ 3 / 4
      linarith
    · show -1 / 8 ≤ ((u : ℝ) - 1 / 2) / 4
      linarith
    · show ((u : ℝ) - 1 / 2) / 4 ≤ 1 / 8
      linarith
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have h₁' : -1 / 4 ≤ x := h₁
    have h₂' : x ≤ 3 / 4 := h₂
    have h₃' : -1 / 8 ≤ y := h₃
    have h₄' : y ≤ 1 / 8 := h₄
    refine ⟨(z, ⟨x + 1 / 4, by linarith, by linarith⟩, ⟨4 * y + 1 / 2, by linarith, by linarith⟩),
      ?_⟩
    simp only [SolidTorus.core, ContinuousMap.coe_mk, Prod.mk.injEq, true_and]
    constructor <;> ring

/-- The core of the solid torus together with its translate by `5`: a framed link with two
components. -/
noncomputable def corePair : FramedLink SolidTorus where
  ι := Bool
  toFun b := bif b then (shiftedCore 5).toFun () else SolidTorus.core.toFun ()
  injective := by
    have key : ∀ p q : Circle × I × I,
        SolidTorus.core.toFun () p ≠ (shiftedCore 5).toFun () q := by
      rintro ⟨θ, s, u⟩ ⟨θ', s', u'⟩ h
      have h2 : (s : ℝ) - 1 / 4 = (s' : ℝ) - 1 / 4 + 5 := congrArg (fun p : SolidTorus => p.2.1) h
      linarith [s.2.2, s'.2.1]
    rintro ⟨b, p⟩ ⟨b', q⟩ h
    cases b <;> cases b'
    · have hpq : p = q := toFun_injective SolidTorus.core () h
      rw [hpq]
    · exact absurd h (key p q)
    · exact absurd h.symm (key q p)
    · have hpq : p = q := toFun_injective (shiftedCore 5) () h
      rw [hpq]

/-- The pair has two components. -/
theorem card_corePair : Fintype.card corePair.ι = 2 :=
  rfl

/-- The ribbon of the pair is the union of the ribbons of the core and of its translate. -/
theorem ribbon_corePair :
    corePair.ribbon = SolidTorus.core.ribbon ∪ (shiftedCore 5).ribbon := by
  ext x
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    cases k
    · exact Or.inl ⟨(), θ, s, rfl⟩
    · exact Or.inr ⟨(), θ, s, rfl⟩
  · rintro (⟨-, θ, s, rfl⟩ | ⟨-, θ, s, rfl⟩)
    · exact ⟨false, θ, s, rfl⟩
    · exact ⟨true, θ, s, rfl⟩

/-- The two tubes of the pair are disjoint. -/
theorem disjoint_range_toFun_corePair :
    Disjoint (range (corePair.toFun false)) (range (corePair.toFun true)) :=
  disjoint_range_toFun corePair Bool.false_ne_true

end Structure

section Interior

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [ChartedSpace H M]

/-- In a manifold of dimension three, with or without boundary, every point of a tube of a framed
link that is off the faces `s ∈ {0, 1}` and `u ∈ {0, 1}` of the tube is an interior point of the
manifold: invariance of domain. -/
theorem toFun_mem_interior (J : ModelWithCorners ℝ E H) (h3 : Module.finrank ℝ E = 3)
    (L : FramedLink M) (k : L.ι) (θ : Circle) {a b : I} (ha₀ : 0 < (a : ℝ)) (ha₁ : (a : ℝ) < 1)
    (hb₀ : 0 < (b : ℝ)) (hb₁ : (b : ℝ) < 1) : L.toFun k (θ, a, b) ∈ J.interior M := by
  set x : M := L.toFun k (θ, a, b) with hx
  let g : ℝ × ℝ × ℝ → M := fun p =>
    L.toFun k (Circle.exp p.1, projIcc 0 1 zero_le_one p.2.1, projIcc 0 1 zero_le_one p.2.2)
  have hg : Continuous g :=
    (L.toFun k).continuous.comp ((Circle.exp.continuous.comp continuous_fst).prodMk
      ((continuous_projIcc.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_projIcc.comp (continuous_snd.comp continuous_snd))))
  set t₀ : ℝ := Complex.arg (θ : ℂ) with ht₀def
  have ht₀ : Circle.exp t₀ = θ := Circle.exp_arg θ
  let V : Set (ℝ × ℝ × ℝ) := Ioo (t₀ - 1) (t₀ + 1) ×ˢ Ioo 0 1 ×ˢ Ioo 0 1
  have hV : IsOpen V := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hginj : InjOn g V := by
    rintro ⟨t, u, v⟩ ⟨ht, hu, hv⟩ ⟨t', u', v'⟩ ⟨ht', hu', hv'⟩ h
    simp only [mem_Ioo] at ht hu hv ht' hu' hv'
    obtain ⟨h1, h2⟩ := Prod.mk.inj (toFun_injective L k h)
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    have hu2 : u = u' := by
      have := congrArg (Subtype.val : I → ℝ) h2
      rwa [projIcc_of_mem _ ⟨hu.1.le, hu.2.le⟩, projIcc_of_mem _ ⟨hu'.1.le, hu'.2.le⟩] at this
    have hv2 : v = v' := by
      have := congrArg (Subtype.val : I → ℝ) h3
      rwa [projIcc_of_mem _ ⟨hv.1.le, hv.2.le⟩, projIcc_of_mem _ ⟨hv'.1.le, hv'.2.le⟩] at this
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hm' : t = t' + (m : ℝ) * (2 * Real.pi) := hm
    have hπ := Real.pi_gt_three
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with hneg | h0 | hpos
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith
      · exact h0
      · have : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hpos
        nlinarith
    have ht2 : t = t' := by
      rw [hm', hm0]
      simp
    rw [ht2, hu2, hv2]
  let W : Set (ℝ × ℝ × ℝ) := V ∩ g ⁻¹' (chartAt H x).source
  have hW : IsOpen W := hV.inter ((chartAt H x).open_source.preimage hg)
  let F : ℝ × ℝ × ℝ → E := fun p => extChartAt J x (g p)
  have hFc : ContinuousOn F W := by
    have hce : ContinuousOn (extChartAt J x) (extChartAt J x).source := continuousOn_extChartAt x
    refine hce.comp hg.continuousOn fun p hp => ?_
    rw [extChartAt_source]
    exact hp.2
  have hFi : InjOn F W := fun p hp q hq h =>
    hginj hp.1 hq.1 ((extChartAt J x).injOn (by rw [extChartAt_source]; exact hp.2)
      (by rw [extChartAt_source]; exact hq.2) h)
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E := by
    rw [h3]
    simp [Module.finrank_prod]
  have hopen : IsOpen (F '' W) := Brouwer.isOpen_image_of_injOn_of_finrank_eq hdim hW hFc hFi
  have hgp : g (t₀, (a : ℝ), (b : ℝ)) = x := by
    show L.toFun k (Circle.exp t₀, projIcc 0 1 zero_le_one (a : ℝ),
      projIcc 0 1 zero_le_one (b : ℝ)) = x
    rw [ht₀, projIcc_val zero_le_one a, projIcc_val zero_le_one b]
  have hp₀ : (t₀, (a : ℝ), (b : ℝ)) ∈ W := by
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨ha₀, ha₁⟩, ⟨hb₀, hb₁⟩⟩, ?_⟩
    show g (t₀, (a : ℝ), (b : ℝ)) ∈ (chartAt H x).source
    rw [hgp]
    exact mem_chart_source H x
  have hsub : F '' W ⊆ range J := by
    rintro _ ⟨p, -, rfl⟩
    exact mem_range_self _
  have hmem : F (t₀, (a : ℝ), (b : ℝ)) ∈ interior (range J) :=
    interior_maximal hsub hopen ⟨_, hp₀, rfl⟩
  have hF : F (t₀, (a : ℝ), (b : ℝ)) = extChartAt J x x := by
    show extChartAt J x (g (t₀, (a : ℝ), (b : ℝ))) = extChartAt J x x
    rw [hgp]
  rw [hF] at hmem
  exact hmem

/-- In a manifold of dimension three, with or without boundary, the annuli of a framed link lie
in the interior of the manifold. -/
theorem ribbon_subset_interior (J : ModelWithCorners ℝ E H) (h3 : Module.finrank ℝ E = 3)
    (L : FramedLink M) : L.ribbon ⊆ J.interior M := by
  rintro _ ⟨k, θ, s, rfl⟩
  have h₀ : (0 : ℝ) ≤ s := s.2.1
  have h₁ : (s : ℝ) ≤ 1 := s.2.2
  refine toFun_mem_interior J h3 L k θ ?_ ?_ ?_ ?_
  · show (0 : ℝ) < (1 + 2 * (s : ℝ)) / 4
    linarith
  · show (1 + 2 * (s : ℝ)) / 4 < 1
    linarith
  · show (0 : ℝ) < 1 / 2
    norm_num
  · show (1 / 2 : ℝ) < 1
    norm_num

end Interior

section Namesake

open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H M]

/-- The dictionary between framed links given by tubes and framed links given as sets of
points.  When the annuli of a framed link `L` are swept out by a family of bands `b`, the
annulus of the component `k` being parametrised by the band `b (e k)` with the angle
`2π s` and the width `u = (t + 1) / 2`, the ribbon of `L` is a framed link in the sense of
`Skein.IsFramedLink`: it is the set of points of a `Skein.FramedLink`. -/
theorem isFramedLink_ribbon (J : ModelWithCorners ℝ E H) [T2Space M] [IsManifold J ∞ M] {n : ℕ}
    (L : FramedLink M)
    (e : L.ι ≃ Fin n) {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily J b)
    (h : ∀ k s (u : I),
      L.ribbonMap (k, Circle.exp (2 * Real.pi * s), u) = b (e k) (s, 2 * (u : ℝ) - 1)) :
    Skein.IsFramedLink J L.ribbon := by
  refine ⟨⟨Skein.bandSet b, n, b, hb, rfl⟩, ?_⟩
  show Skein.bandSet b = L.ribbon
  rw [← range_ribbonMap]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
    refine ⟨(e.symm i, Circle.exp (2 * Real.pi * s),
      ⟨(t + 1) / 2, by linarith, by linarith⟩), ?_⟩
    rw [h, Equiv.apply_symm_apply]
    have : 2 * ((t + 1) / 2) - 1 = t := by ring
    show b i (s, 2 * ((t + 1) / 2) - 1) = b i (s, t)
    rw [this]
  · rintro ⟨⟨k, θ, u⟩, rfl⟩
    have hθ : Circle.exp (2 * Real.pi * (Complex.arg θ / (2 * Real.pi))) = θ := by
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), Circle.exp_arg]
    refine ⟨e k, Complex.arg θ / (2 * Real.pi), 2 * (u : ℝ) - 1,
      abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩, ?_⟩
    rw [← h, hθ]

/-- The ribbon of the empty framed link is the empty framed link of `Skein.FramedLink`. -/
theorem isFramedLink_ribbon_empty (J : ModelWithCorners ℝ E H) [T2Space M] [IsManifold J ∞ M] :
    Skein.IsFramedLink J (FramedLink.empty M).ribbon :=
  ⟨∅, by rw [ribbon_empty]; rfl⟩

/-- The tube `(θ, s, u) ↦ ((1 + s) θ, u - 1/2)` in `ℂ × ℝ` around the flat annulus
`5/4 ≤ |z| ≤ 7/4` at height `0`: a framed link with one component. -/
noncomputable def ringTube : FramedLink (ℂ × ℝ) where
  ι := Unit
  toFun _ := ⟨fun x => (((1 + (x.2.1 : ℝ) : ℝ) : ℂ) * (x.1 : ℂ), (x.2.2 : ℝ) - 1 / 2), by
    fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hs₀ : (0 : ℝ) ≤ s := s.2.1
    have hs₀' : (0 : ℝ) ≤ s' := s'.2.1
    have hn := congrArg norm h1
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
      abs_of_pos (show (0 : ℝ) < 1 + s by linarith),
      abs_of_pos (show (0 : ℝ) < 1 + s' by linarith)] at hn
    obtain rfl : s = s' := Subtype.ext (by linarith)
    have hne : ((1 + (s : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (0 : ℝ) < 1 + s by linarith).ne'
    obtain rfl : θ = θ' := Circle.ext (mul_left_cancel₀ hne h1)
    obtain rfl : u = u' := Subtype.ext (by linarith)
    rfl

/-- The ribbon of the tube `ringTube` is a framed link in the sense of `Skein.IsFramedLink`: its
annulus is swept out by the band `(s, t) ↦ ((3/2 + t/4) e^{2πis}, 0)`. -/
theorem isFramedLink_ribbon_ringTube : Skein.IsFramedLink 𝓘(ℝ, ℂ × ℝ) ringTube.ribbon := by
  have hring := Surface.StandardModel.isBandFamily_ringBand (0 : ℂ)
    (r₁ := fun _ => 5 / 4) (r₂ := fun _ => 7 / 4) contDiff_const contDiff_const
    (fun _ => rfl) (fun _ => rfl) (fun _ => by norm_num) (fun _ => by norm_num)
  have hb := Surface.StandardModel.isBandFamily_levelBand_const (n := 1)
    (b := fun _ => Surface.StandardModel.ringBand 0 (fun _ => 5 / 4) (fun _ => 7 / 4))
    (ℓ := fun _ => 0) (fun _ => hring) (fun i j _ _ _ _ _ _ _ _ => Subsingleton.elim i j)
  refine isFramedLink_ribbon _ ringTube (Equiv.ofUnique Unit (Fin 1)) hb fun k s u => ?_
  have hu₀ : (0 : ℝ) ≤ u := u.2.1
  have hu₁ : (u : ℝ) ≤ 1 := u.2.2
  have hr : Surface.StandardModel.ringRadius (fun _ => 5 / 4) (fun _ => 7 / 4)
      (s, 2 * (u : ℝ) - 1) = 1 + (FramedLink.band u : ℝ) := by
    rw [Surface.StandardModel.ringRadius_of_abs_le _ _ _
      (abs_le.2 ⟨by linarith, by linarith⟩), band_apply]
    ring
  refine Prod.ext ?_ ?_
  · show ((1 + (FramedLink.band u : ℝ) : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ) =
      0 + (Surface.StandardModel.ringRadius (fun _ => 5 / 4) (fun _ => 7 / 4)
        (s, 2 * (u : ℝ) - 1) : ℂ) * Skein.CircleBand.curve s
    rw [hr, zero_add, Circle.coe_exp]
    unfold Skein.CircleBand.curve
    push_cast
    ring_nf
  · show ((1 / 2 : ℝ) - 1 / 2) = 0
    norm_num

end Namesake

section Cable

variable {M : Type*} [TopologicalSpace M]

/-- The cable of a framed link has as many components as the colours say: `∑ k, i k`. -/
theorem card_cable (L : FramedLink M) (i : L.ι → ℕ) :
    Fintype.card (L.cable i).ι = ∑ k, i k := by
  show Fintype.card (Σ k, Fin (i k)) = ∑ k, i k
  simp

/-- The strands of a cable are parallel: the strand `j` of the component `k` keeps the angle and
the height of a point of the tube and moves it across, to `(i k - 1 + 2 j + s) / (4 i k - 3)`. -/
theorem cable_toFun_apply (L : FramedLink M) (i : L.ι → ℕ) (k : L.ι) (j : Fin (i k))
    (θ : Circle) (s u : I) :
    ∃ s' : I, (s' : ℝ) = ((i k : ℝ) - 1 + 2 * (j : ℕ) + s) / (4 * i k - 3) ∧
      (L.cable i).toFun ⟨k, j⟩ (θ, s, u) = L.toFun k (θ, s', u) :=
  ⟨_, rfl, rfl⟩

/-- The annuli of a cable lie in the annuli of the framed link. -/
theorem ribbon_cable_subset (L : FramedLink M) (i : L.ι → ℕ) :
    (L.cable i).ribbon ⊆ L.ribbon := by
  rintro x ⟨⟨k, j⟩, θ, s, rfl⟩
  have hj : ((j : ℕ) : ℝ) + 1 ≤ i k := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) < 4 * i k - 3 := by linarith
  have hb := band_apply s
  refine ⟨k, θ, ⟨(4 * (j : ℕ) + s) / (4 * i k - 3), div_nonneg (by linarith [s.2.1]) hd.le,
    (div_le_one hd).2 (by linarith [s.2.2])⟩, ?_⟩
  show L.toFun k (θ, _, _) = L.toFun k (θ, _, _)
  congr 2
  refine Prod.ext (Subtype.ext ?_) rfl
  show (1 + 2 * ((4 * ((j : ℕ) : ℝ) + s) / (4 * i k - 3))) / 4 =
    ((i k : ℝ) - 1 + 2 * (j : ℕ) + (FramedLink.band s : ℝ)) / (4 * i k - 3)
  rw [hb]
  field_simp
  ring

/-- Cabling every component by one strand gives the framed link back. -/
theorem ribbon_cable_one (L : FramedLink M) : (L.cable fun _ => 1).ribbon = L.ribbon := by
  refine (ribbon_cable_subset L _).antisymm ?_
  rintro x ⟨k, θ, s, rfl⟩
  refine ⟨⟨k, 0⟩, θ, s, ?_⟩
  show L.toFun k (θ, _, _) = L.toFun k (θ, _, _)
  congr 2
  refine Prod.ext (Subtype.ext ?_) rfl
  show ((1 : ℕ) - 1 + 2 * ((0 : Fin 1) : ℕ) + (FramedLink.band s : ℝ)) / (4 * (1 : ℕ) - 3) =
    (FramedLink.band s : ℝ)
  norm_num

/-- Cabling every component by one strand gives an isotopic framed link. -/
theorem isotopic_cable_one (L : FramedLink M) : (L.cable fun _ => 1).Isotopic L :=
  ⟨ContinuousMap.id M, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl M, rfl⟩, by
    rw [ContinuousMap.coe_id, image_id, ribbon_cable_one]⟩

/-- The colour `0` deletes a component: cabling every component by no strand gives the empty
framed link. -/
theorem ribbon_cable_zero (L : FramedLink M) : (L.cable fun _ => 0).ribbon = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨⟨k, j⟩, -⟩
  exact j.elim0

/-- A cable of the empty framed link is empty. -/
theorem ribbon_cable_empty (i : (FramedLink.empty M).ι → ℕ) :
    ((FramedLink.empty M).cable i).ribbon = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨⟨k, j⟩, -⟩
  exact k.elim

/-- The two strands of a component coloured `2` have the cores `S¹ × {3/10} × {1/2}` and
`S¹ × {7/10} × {1/2}` of its tube. -/
theorem core_cable_two (L : FramedLink M) (k : L.ι) (θ : Circle) :
    (L.cable fun _ => 2).core ⟨k, 0⟩ θ = L.toFun k (θ, ⟨3 / 10, by norm_num, by norm_num⟩, half) ∧
    (L.cable fun _ => 2).core ⟨k, 1⟩ θ =
      L.toFun k (θ, ⟨7 / 10, by norm_num, by norm_num⟩, half) := by
  constructor
  · show L.toFun k (θ, _, _) = L.toFun k (θ, _, _)
    congr 2
    refine Prod.ext (Subtype.ext ?_) rfl
    show ((2 : ℕ) - 1 + 2 * ((0 : Fin 2) : ℕ) + (1 / 2 : ℝ)) / (4 * (2 : ℕ) - 3) = 3 / 10
    norm_num
  · show L.toFun k (θ, _, _) = L.toFun k (θ, _, _)
    congr 2
    refine Prod.ext (Subtype.ext ?_) rfl
    show ((2 : ℕ) - 1 + 2 * ((1 : Fin 2) : ℕ) + (1 / 2 : ℝ)) / (4 * (2 : ℕ) - 3) = 7 / 10
    norm_num

end Cable

section Components

variable {M : Type*} [TopologicalSpace M]

/-- The annulus of a component of a framed link is connected. -/
theorem isConnected_range_ribbonMap (L : FramedLink M) (k : L.ι) :
    IsConnected (range fun p : Circle × I => L.ribbonMap (k, p)) := by
  have hc : Continuous fun p : Circle × I => L.ribbonMap (k, p) := by
    unfold FramedLink.ribbonMap FramedLink.band
    fun_prop
  exact isConnected_range hc

/-- A connected set of points of the ribbon of a framed link in a Hausdorff space lies in the
annulus of one component. -/
theorem exists_subset_range_ribbonMap [T2Space M] (L : FramedLink M) {S : Set M}
    (hS : IsConnected S) (hSL : S ⊆ L.ribbon) :
    ∃ k : L.ι, S ⊆ range fun p : Circle × I => L.ribbonMap (k, p) := by
  classical
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨⟨k, p⟩, hkp⟩ : x ∈ range L.ribbonMap := by
    rw [range_ribbonMap]
    exact hSL hx
  refine ⟨k, ?_⟩
  have hcl : ∀ j : L.ι, IsClosed (range fun p : Circle × I => L.ribbonMap (j, p)) := fun j =>
    (isClosedEmbedding_ribbonMap L j).isClosed_range
  have hv : IsClosed (⋃ j ∈ (Finset.univ.erase k : Finset L.ι),
      range fun p : Circle × I => L.ribbonMap (j, p)) :=
    isClosed_biUnion_finset fun j _ => hcl j
  have hcov : S ⊆ (range fun p : Circle × I => L.ribbonMap (k, p)) ∪
      ⋃ j ∈ (Finset.univ.erase k : Finset L.ι), range fun p : Circle × I => L.ribbonMap (j, p) := by
    intro y hy
    obtain ⟨⟨j, q⟩, rfl⟩ : y ∈ range L.ribbonMap := by
      rw [range_ribbonMap]
      exact hSL hy
    by_cases hj : j = k
    · subst hj
      exact Or.inl ⟨q, rfl⟩
    · exact Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩) ⟨q, rfl⟩)
  have hdis : S ∩ ((range fun p : Circle × I => L.ribbonMap (k, p)) ∩
      ⋃ j ∈ (Finset.univ.erase k : Finset L.ι),
        range fun p : Circle × I => L.ribbonMap (j, p)) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro y ⟨-, ⟨q, rfl⟩, hy⟩
    obtain ⟨j, hj, q', hq'⟩ := mem_iUnion₂.1 hy
    exact (Finset.mem_erase.1 hj).1 (congrArg Prod.fst (ribbonMap_injective L hq'))
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS.isPreconnected _ _ (hcl k) hv hcov hdis
    with h | h
  · exact h
  · obtain ⟨j, hj, q', hq'⟩ := mem_iUnion₂.1 (h hx)
    exact absurd (congrArg Prod.fst (ribbonMap_injective L (hq'.trans hkp.symm)))
      (Finset.mem_erase.1 hj).1

/-- A homeomorphism of a Hausdorff space that carries the ribbon of a framed link into the ribbon
of another one, and back, matches their components: the first link has at most as many. -/
theorem card_le_of_image_ribbon_eq [T2Space M] {L L' : FramedLink M} (e : M ≃ₜ M)
    (h : e '' L.ribbon = L'.ribbon) : Fintype.card L.ι ≤ Fintype.card L'.ι := by
  have h' : e.symm '' L'.ribbon = L.ribbon := by
    rw [← h, ← image_comp]
    simp
  have hf₀ : ∀ k : L.ι, ∃ j : L'.ι, e '' (range fun p : Circle × I => L.ribbonMap (k, p)) ⊆
      range fun p : Circle × I => L'.ribbonMap (j, p) := fun k =>
    exists_subset_range_ribbonMap L' ((isConnected_range_ribbonMap L k).image _
      e.continuous.continuousOn) (by
        rw [← h]
        refine image_mono ?_
        rw [← range_ribbonMap]
        rintro _ ⟨p, rfl⟩
        exact ⟨(k, p), rfl⟩)
  have hg₀ : ∀ j : L'.ι, ∃ k : L.ι, e.symm '' (range fun p : Circle × I => L'.ribbonMap (j, p)) ⊆
      range fun p : Circle × I => L.ribbonMap (k, p) := fun j =>
    exists_subset_range_ribbonMap L ((isConnected_range_ribbonMap L' j).image _
      e.symm.continuous.continuousOn) (by
        rw [← h']
        refine image_mono ?_
        rw [← range_ribbonMap]
        rintro _ ⟨p, rfl⟩
        exact ⟨(j, p), rfl⟩)
  choose f hf using hf₀
  choose g hg using hg₀
  refine Fintype.card_le_of_injective f (Function.LeftInverse.injective (g := g) fun k => ?_)
  obtain ⟨q, hq⟩ := hg (f k) ⟨e (L.ribbonMap (k, ((1 : Circle), (0 : I)))),
    hf k ⟨_, ⟨((1 : Circle), (0 : I)), rfl⟩, rfl⟩, rfl⟩
  rw [e.symm_apply_apply] at hq
  exact congrArg Prod.fst (ribbonMap_injective L hq)

/-- Isotopic framed links in a Hausdorff space have the same number of components. -/
theorem card_eq_of_isotopic [T2Space M] {L L' : FramedLink M} (h : L.Isotopic L') :
    Fintype.card L.ι = Fintype.card L'.ι := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_isotopic h
  refine le_antisymm (card_le_of_image_ribbon_eq e he) (card_le_of_image_ribbon_eq e.symm ?_)
  rw [← he, ← image_comp]
  simp

/-- The core of the solid torus is not isotopic to the pair of the core and its translate. -/
theorem not_isotopic_core_corePair : ¬ SolidTorus.core.Isotopic corePair := fun h => by
  have h' := card_eq_of_isotopic h
  rw [card_corePair] at h'
  exact absurd h' (by decide)

end Components

section Pieces

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An isotopy of a disjoint union of two spaces keeps a framed link of the first piece in the
first piece. -/
theorem ribbon_subset_range_inl_of_isotopic {L L' : FramedLink (X ⊕ Y)} (h : L.Isotopic L')
    (hL : L.ribbon ⊆ range Sum.inl) : L'.ribbon ⊆ range Sum.inl := by
  obtain ⟨φ, ⟨F⟩, hφ⟩ := h
  rw [← hφ]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, rfl⟩ := hL hx
  have hc : Continuous fun t : I => F (t, Sum.inl a) := F.continuous.comp (by fun_prop)
  have hclopen : IsClopen (range (Sum.inl : X → X ⊕ Y)) := ⟨isClosed_range_inl, isOpen_range_inl⟩
  have huniv : (fun t : I => F (t, Sum.inl a)) ⁻¹' range Sum.inl = univ :=
    IsClopen.eq_univ (hclopen.preimage hc) ⟨0, by
      show F (0, Sum.inl a) ∈ range Sum.inl
      rw [F.apply_zero]
      exact ⟨a, rfl⟩⟩
  have h1 : (1 : I) ∈ (fun t : I => F (t, Sum.inl a)) ⁻¹' range Sum.inl := huniv ▸ mem_univ _
  have h1' : F (1, Sum.inl a) ∈ range Sum.inl := h1
  rwa [F.apply_one] at h1'

/-- The image of a framed link under an injective continuous map, a framed link. -/
noncomputable def mapLink {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (f : C(M, N))
    (hf : Function.Injective f) (L : FramedLink M) : FramedLink N where
  ι := L.ι
  toFun k := f.comp (L.toFun k)
  injective := fun _ _ h => L.injective (hf h)

/-- The ribbon of the image of a framed link is the image of its ribbon. -/
theorem ribbon_mapLink {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (f : C(M, N))
    (hf : Function.Injective f) (L : FramedLink M) : (mapLink f hf L).ribbon = f '' L.ribbon := by
  ext x
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩

/-- The core of the first of two copies of the solid torus. -/
noncomputable def leftCore : FramedLink (SolidTorus ⊕ SolidTorus) :=
  mapLink ⟨Sum.inl, continuous_inl⟩ Sum.inl_injective SolidTorus.core

/-- The core of the second of two copies of the solid torus. -/
noncomputable def rightCore : FramedLink (SolidTorus ⊕ SolidTorus) :=
  mapLink ⟨Sum.inr, continuous_inr⟩ Sum.inr_injective SolidTorus.core

/-- The homeomorphism that exchanges the two copies of the solid torus carries the annulus of the
first core onto that of the second. -/
theorem sumComm_image_ribbon_leftCore :
    Homeomorph.sumComm SolidTorus SolidTorus '' leftCore.ribbon = rightCore.ribbon := by
  rw [leftCore, rightCore, ribbon_mapLink, ribbon_mapLink, ← image_comp]
  rfl

/-- The cores of two copies of the solid torus are not isotopic in their disjoint union, although
a homeomorphism exchanges them: an isotopy starts at the identity and cannot leave a piece. -/
theorem not_isotopic_leftCore_rightCore : ¬ leftCore.Isotopic rightCore := fun h => by
  have hl : leftCore.ribbon ⊆ range Sum.inl := by
    rw [leftCore, ribbon_mapLink]
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  have hr : (Sum.inr ((1 : Circle), (0 : ℝ), (0 : ℝ)) : SolidTorus ⊕ SolidTorus) ∈
      rightCore.ribbon := by
    rw [rightCore, ribbon_mapLink]
    exact ⟨_, one_mem_ribbon_core, rfl⟩
  obtain ⟨x, hx⟩ := ribbon_subset_range_inl_of_isotopic h hl hr
  exact Sum.inl_ne_inr hx

end Pieces

section Symmetry

variable {M : Type*} [TopologicalSpace M]

/-- The inverses of a continuous family of homeomorphisms of a locally compact, locally connected
Hausdorff space form a continuous family. -/
theorem continuous_symm_of_continuous [T2Space M] [LocallyCompactSpace M]
    [LocallyConnectedSpace M] {F : I × M → M} (hF : Continuous F) {e : I → M ≃ₜ M}
    (he : ∀ t x, e t x = F (t, x)) : Continuous fun p : I × M => (e p.1).symm p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩
  have hFx₀ : F (t₀, (e t₀).symm y₀) = y₀ := by rw [← he, Homeomorph.apply_symm_apply]
  intro U hU
  obtain ⟨U', hU'U, hU'o, hx₀U'⟩ := mem_nhds_iff.1 hU
  obtain ⟨K, hK, hx₀K, hKU⟩ := exists_compact_subset hU'o hx₀U'
  obtain ⟨C, hCo, hx₀C, hCK⟩ : ∃ C : Set M, IsOpen C ∧ (e t₀).symm y₀ ∈ C ∧ C ⊆ K :=
    ⟨_, isOpen_interior.connectedComponentIn, mem_connectedComponentIn hx₀K,
      (connectedComponentIn_subset _ _).trans interior_subset⟩
  have hSc : IsCompact ((fun p : I × M => (p.1, F p)) '' (univ ×ˢ frontier C)) :=
    (isCompact_univ.prod (hK.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hCK hK.isClosed)))).image
        (continuous_fst.prodMk hF)
  have hnot : (t₀, y₀) ∉ (fun p : I × M => (p.1, F p)) '' (univ ×ˢ frontier C) := by
    rintro ⟨⟨t, x⟩, ⟨-, hx⟩, hp⟩
    obtain ⟨rfl, hy⟩ := Prod.mk.inj hp
    have hxx : x = (e t).symm y₀ := (e t).injective (by rw [he, he, hFx₀]; exact hy)
    rw [hxx, hCo.frontier_eq] at hx
    exact hx.2 hx₀C
  obtain ⟨W₀, hW₀, V₀, hV₀, hWV⟩ := mem_nhds_prod_iff.1 (hSc.isClosed.isOpen_compl.mem_nhds hnot)
  obtain ⟨V₁, hV₁V₀, hV₁o, hy₀V₁⟩ := mem_nhds_iff.1 hV₀
  obtain ⟨V, hVo, hy₀V, hVV₀, hVc⟩ :
      ∃ V : Set M, IsOpen V ∧ y₀ ∈ V ∧ V ⊆ V₀ ∧ IsPreconnected V :=
    ⟨_, hV₁o.connectedComponentIn, mem_connectedComponentIn hy₀V₁,
      (connectedComponentIn_subset _ _).trans hV₁V₀, isPreconnected_connectedComponentIn⟩
  have hW : {t : I | F (t, (e t₀).symm y₀) ∈ V} ∈ 𝓝 t₀ := by
    have hc : Continuous fun t : I => F (t, (e t₀).symm y₀) := hF.comp (by fun_prop)
    refine hc.continuousAt.preimage_mem_nhds (hVo.mem_nhds ?_)
    show F (t₀, (e t₀).symm y₀) ∈ V
    rw [hFx₀]
    exact hy₀V
  show (fun p : I × M => (e p.1).symm p.2) ⁻¹' U ∈ 𝓝 (t₀, y₀)
  refine Filter.mem_of_superset (prod_mem_nhds (Filter.inter_mem hW₀ hW) (hVo.mem_nhds hy₀V)) ?_
  rintro ⟨t, y⟩ ⟨⟨htW, htx⟩, hy⟩
  have hsub : V ⊆ e t '' C := by
    refine IsPreconnected.subset_left_of_subset_union (v := e t '' (closure C)ᶜ)
      ((e t).isOpenMap _ hCo) ((e t).isOpenMap _ isClosed_closure.isOpen_compl) ?_ ?_ ?_ hVc
    · refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      rw [(e t).injective hab] at hb
      exact hb (subset_closure ha)
    · intro z hz
      by_cases h1 : (e t).symm z ∈ C
      · exact Or.inl ⟨_, h1, (e t).apply_symm_apply z⟩
      · by_cases h2 : (e t).symm z ∈ closure C
        · refine absurd ?_ (hWV (mk_mem_prod htW (hVV₀ hz)))
          refine ⟨(t, (e t).symm z), ⟨mem_univ _, ?_⟩, ?_⟩
          · rw [hCo.frontier_eq]
            exact ⟨h2, h1⟩
          · show (t, F (t, (e t).symm z)) = (t, z)
            rw [← he, (e t).apply_symm_apply]
        · exact Or.inr ⟨_, h2, (e t).apply_symm_apply z⟩
    · exact ⟨F (t, (e t₀).symm y₀), htx, _, hx₀C, he t _⟩
  obtain ⟨c, hc, rfl⟩ := hsub hy
  show (e t).symm (e t c) ∈ U
  rw [(e t).symm_apply_apply]
  exact hU'U (hKU (hCK hc))

/-- Isotopy of framed links is symmetric in a locally compact, locally connected Hausdorff space:
the inverses of the homeomorphisms of an isotopy form an isotopy. -/
theorem isotopic_symm [T2Space M] [LocallyCompactSpace M] [LocallyConnectedSpace M]
    {L L' : FramedLink M} (h : L.Isotopic L') : L'.Isotopic L := by
  obtain ⟨φ, ⟨F⟩, hφ⟩ := h
  choose e he using F.prop
  have he' : ∀ t x, e t x = F (t, x) := fun t x => congrFun (he t) x
  refine ⟨⟨(e 1).symm, (e 1).symm.continuous⟩, ⟨{
    toFun := fun p => (e p.1).symm p.2
    continuous_toFun := continuous_symm_of_continuous F.continuous he'
    map_zero_left := fun y => by
      show (e 0).symm y = y
      rw [Homeomorph.symm_apply_eq, he', F.apply_zero]
      rfl
    map_one_left := fun y => rfl
    prop' := fun t => ⟨(e t).symm, rfl⟩ }⟩, ?_⟩
  rw [← hφ]
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : (e 1).symm (φ z) = z := by
      rw [Homeomorph.symm_apply_eq, he', F.apply_one]
    exact hz'.symm ▸ hz
  · intro hx
    refine ⟨φ x, ⟨x, hx, rfl⟩, ?_⟩
    show (e 1).symm (φ x) = x
    rw [Homeomorph.symm_apply_eq, he', F.apply_one]

/-- Isotopy of framed links is symmetric in a Hausdorff manifold without boundary, modelled on a
real vector space of finite dimension. -/
theorem isotopic_symm_of_chartedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [T2Space M] {L L' : FramedLink M}
    (h : L.Isotopic L') : L'.Isotopic L :=
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  haveI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  isotopic_symm h

/-- The solid torus `S¹ × ℝ²` is locally connected. -/
theorem locallyConnectedSpace_solidTorus : LocallyConnectedSpace SolidTorus :=
  haveI : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  inferInstance

/-- The translates of the core of the solid torus are isotopic to the core, by sliding back. -/
theorem isotopic_shiftedCore_core (c : ℝ) : (shiftedCore c).Isotopic SolidTorus.core :=
  haveI := locallyConnectedSpace_solidTorus
  isotopic_symm (isotopic_core_shiftedCore c)

end Symmetry

section Class

variable {M : Type*} [TopologicalSpace M]

/-- Isotopic framed links have the same class. -/
theorem class_eq_of_isotopic {L L' : FramedLink M} (h : L.Isotopic L') :
    (Quot.mk _ L : FramedLinkClass M) = Quot.mk _ L' :=
  Quot.sound h

/-- Every class of framed links is the class of a framed link. -/
theorem exists_class_eq (c : FramedLinkClass M) : ∃ L : FramedLink M, Quot.mk _ L = c :=
  Quot.exists_rep c

/-- Whether the ribbon is empty depends only on the class of a framed link. -/
theorem ribbon_eq_empty_iff_of_class_eq {L L' : FramedLink M}
    (h : (Quot.mk _ L : FramedLinkClass M) = Quot.mk _ L') : L.ribbon = ∅ ↔ L'.ribbon = ∅ :=
  Iff.of_eq (congrArg (Quot.lift (fun L : FramedLink M => L.ribbon = ∅)
    fun _ _ h => propext (ribbon_eq_empty_iff_of_isotopic h)) h)

/-- The core of the solid torus and its translates have the same class. -/
theorem class_core_eq_class_shiftedCore (c : ℝ) :
    (Quot.mk _ SolidTorus.core : FramedLinkClass SolidTorus) = Quot.mk _ (shiftedCore c) :=
  class_eq_of_isotopic (isotopic_core_shiftedCore c)

/-- The class of the empty link is not the class of the core of the solid torus. -/
theorem class_empty_ne_class_core :
    (Quot.mk _ (FramedLink.empty SolidTorus) : FramedLinkClass SolidTorus) ≠
      Quot.mk _ SolidTorus.core := fun h =>
  (nonempty_iff_ne_empty.1 ⟨_, one_mem_ribbon_core⟩)
    ((ribbon_eq_empty_iff_of_class_eq h).1 ribbon_empty)

/-- A space with at most one point has one class of framed links, that of the empty link. -/
theorem class_eq_class_empty_of_subsingleton [Subsingleton M] (c : FramedLinkClass M) :
    c = Quot.mk _ (FramedLink.empty M) := by
  obtain ⟨L, rfl⟩ := exists_class_eq c
  refine class_eq_of_isotopic (isotopic_of_ribbon_eq ?_)
  rw [ribbon_empty]
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨k, -⟩
  exact (isEmpty_of_subsingleton L).false k

/-- The number of components depends only on the class of a framed link in a Hausdorff space. -/
theorem card_eq_of_class_eq [T2Space M] {L L' : FramedLink M}
    (h : (Quot.mk _ L : FramedLinkClass M) = Quot.mk _ L') :
    Fintype.card L.ι = Fintype.card L'.ι :=
  congrArg (Quot.lift (fun L : FramedLink M => Fintype.card L.ι)
    fun _ _ h => card_eq_of_isotopic h) h

/-- The core of the solid torus and the pair of the core and its translate have different
classes. -/
theorem class_core_ne_class_corePair :
    (Quot.mk _ SolidTorus.core : FramedLinkClass SolidTorus) ≠ Quot.mk _ corePair := fun h => by
  have h' := card_eq_of_class_eq h
  rw [card_corePair] at h'
  exact absurd h' (by decide)

/-- In a locally compact, locally connected Hausdorff space two framed links have the same class
exactly when they are isotopic. -/
theorem class_eq_iff_isotopic [T2Space M] [LocallyCompactSpace M] [LocallyConnectedSpace M]
    {L L' : FramedLink M} :
    (Quot.mk _ L : FramedLinkClass M) = Quot.mk _ L' ↔ L.Isotopic L' :=
  Equivalence.quot_mk_eq_iff ⟨isotopic_refl, isotopic_symm, isotopic_trans⟩ L L'

/-- The twisted band has the core of the unknot. -/
theorem core_twistedUnknot :
    BandFraming.twistedUnknot.core () = FramedLink.unknot.core () := by
  ext θ : 1
  refine congrArg SolidTorus.toEuclidean ?_
  simp [BandFraming.twistTube, SolidTorus.core]
  norm_num

/-- Two framings of one circle in space: the planar band and the band with one full turn are
not isotopic, although their cores are equal. -/
theorem not_isotopic_unknot_twistedUnknot :
    ¬ FramedLink.unknot.Isotopic BandFraming.twistedUnknot := fun h =>
  BandFraming.not_exists_homeomorph_image_ribbon (exists_homeomorph_of_isotopic h)

/-- Isotopy sees more than the core circles. -/
theorem exists_coreSet_eq_not_isotopic :
    ∃ L L' : FramedLink (ℝ × ℝ × ℝ), L.coreSet = L'.coreSet ∧ ¬ L.Isotopic L' := by
  refine ⟨_, _, ?_, not_isotopic_unknot_twistedUnknot⟩
  ext x
  exact ⟨fun ⟨_, θ, h⟩ => ⟨(), θ, by rw [core_twistedUnknot]; exact h⟩,
    fun ⟨_, θ, h⟩ => ⟨(), θ, by rw [← core_twistedUnknot]; exact h⟩⟩

/-- The two framings of the circle give different classes. -/
theorem class_unknot_ne_class_twistedUnknot :
    (Quot.mk _ FramedLink.unknot : FramedLinkClass (ℝ × ℝ × ℝ)) ≠
      Quot.mk _ BandFraming.twistedUnknot := fun h =>
  not_isotopic_unknot_twistedUnknot (class_eq_iff_isotopic.1 h)

open scoped Manifold ContDiff in
/-- The classes of framed links given by tubes refine to those of `Skein.LinkClass`: in a Hausdorff
three-manifold, framed links whose ribbons have one class there, as smooth framed links, have one
class. -/
theorem class_eq_of_skeinClass_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
    [T2Space M] (hE : Module.finrank ℝ E = 3) {L L' : FramedLink M} {S S' : Skein.FramedLink J M}
    (hS : (S : Set M) = L.ribbon) (hS' : (S' : Set M) = L'.ribbon)
    (h : (Quotient.mk _ S : Skein.LinkClass J M) = Quotient.mk _ S') :
    (Quot.mk _ L : FramedLinkClass M) = Quot.mk _ L' := by
  have hiso : S.IsotopicB S' := Quotient.exact h
  obtain ⟨Φ, h1, h0, -, himg⟩ := hiso.ambientIsotopic hE
  have key : ∀ t x, Φ (t, x) = (t, (Φ (t, x)).2) := fun t x => Prod.ext (h1 (t, x)) rfl
  have key' : ∀ t x, Φ.symm (t, x) = (t, (Φ.symm (t, x)).2) := fun t x => Prod.ext (by
    have := h1 (Φ.symm (t, x))
    rw [Φ.apply_symm_apply] at this
    exact this.symm) rfl
  let F : C(I × M, M) :=
    ⟨fun p => (Φ ((p.1 : ℝ), p.2)).2, continuous_snd.comp (Φ.continuous.comp (by fun_prop))⟩
  let e : I → M ≃ₜ M := fun t =>
    { toFun := fun x => (Φ ((t : ℝ), x)).2
      invFun := fun x => (Φ.symm ((t : ℝ), x)).2
      left_inv := fun x => by
        show (Φ.symm ((t : ℝ), (Φ ((t : ℝ), x)).2)).2 = x
        rw [← key, Φ.symm_apply_apply]
      right_inv := fun x => by
        show (Φ ((t : ℝ), (Φ.symm ((t : ℝ), x)).2)).2 = x
        rw [← key', Φ.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (Φ.continuous.comp (by fun_prop))
      continuous_invFun := continuous_snd.comp (Φ.symm.continuous.comp (by fun_prop)) }
  refine class_eq_of_isotopic ⟨F.comp ⟨fun x => (1, x), by fun_prop⟩,
    ⟨⟨⟨F, fun x => ?_, fun x => rfl⟩, fun t => ⟨e t, rfl⟩⟩⟩, ?_⟩
  · show (Φ (((0 : I) : ℝ), x)).2 = x
    rw [Set.Icc.coe_zero, h0]
  · rw [← hS, ← hS', ← himg]
    rfl

/-- Classes see more than the core circles: two framed links with the same cores can have different
classes. -/
theorem exists_coreSet_eq_class_ne : ∃ L L' : FramedLink (ℝ × ℝ × ℝ),
    L.coreSet = L'.coreSet ∧ (Quot.mk _ L : FramedLinkClass (ℝ × ℝ × ℝ)) ≠ Quot.mk _ L' :=
  let ⟨L, L', h, hn⟩ := exists_coreSet_eq_not_isotopic
  ⟨L, L', h, fun he => hn (class_eq_iff_isotopic.1 he)⟩

/-- The solid torus has more than one class of framed links. -/
theorem nontrivial_class_solidTorus : Nontrivial (FramedLinkClass SolidTorus) :=
  ⟨⟨_, _, class_empty_ne_class_core⟩⟩

/-- In a Hausdorff, locally compact, locally connected space a framed link has the class of
the empty one exactly when it has no component. -/
theorem class_eq_class_empty_iff [T2Space M] [LocallyCompactSpace M] [LocallyConnectedSpace M]
    (L : FramedLink M) :
    (Quot.mk _ L : FramedLinkClass M) = Quot.mk _ (FramedLink.empty M) ↔ IsEmpty L.ι := by
  refine ⟨fun h => isEmpty_of_ribbon_eq_empty L
    ((ribbon_eq_empty_iff_of_class_eq h).2 ribbon_empty), fun hL => ?_⟩
  refine class_eq_of_isotopic (isotopic_of_ribbon_eq ?_)
  rw [ribbon_empty]
  exact eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => hL.false k

end Class

/-- The cube is compact. -/
theorem compactSpace_skeinCube : CompactSpace SkeinCube :=
  isCompact_iff_compactSpace.1 isCompact_Icc

/-- The model ball is a three-ball: the cube is homeomorphic to the Euclidean closed unit ball,
its boundary going to the sphere. -/
theorem exists_homeomorph_closedBall : ∃ f : SkeinCube ≃ₜ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ∀ x : SkeinCube, ‖x.1‖ = 1 ↔ ‖(f x).1‖ = 1 := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hIcc : Icc (-1 : ℝ × ℝ × ℝ) 1 = Metric.closedBall 0 1 := by
    ext ⟨x, y, z⟩
    simp only [mem_Icc, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      abs_le, Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one]
    tauto
  have hcl : closure (e ⁻¹' Metric.closedBall 0 1) = e ⁻¹' Metric.closedBall 0 1 :=
    (Metric.isClosed_closedBall.preimage e.continuous).closure_eq
  have hfr : frontier (e ⁻¹' Metric.closedBall 0 1) = e ⁻¹' Metric.sphere 0 1 := by
    rw [← frontier_closedBall (0 : ℝ × ℝ × ℝ) one_ne_zero]
    exact (e.toHomeomorph.preimage_frontier _).symm
  obtain ⟨h, -, h₂, h₃⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := e ⁻¹' Metric.closedBall 0 1) ((convex_closedBall _ _).linear_preimage e.toLinearMap)
    ⟨0, interior_maximal (preimage_mono Metric.ball_subset_closedBall)
      (Metric.isOpen_ball.preimage e.continuous) (by simp)⟩
    ((e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)).isBounded)
  rw [hcl] at h₂
  rw [hfr] at h₃
  let g : ℝ × ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) := e.symm.toHomeomorph.trans h
  have hgi : g '' Icc (-1) 1 = Metric.closedBall 0 1 := by
    rw [hIcc, ← h₂]
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨e.symm x, by simpa using hx, hxy⟩,
      fun ⟨x, hx, hxy⟩ => ⟨e x, hx, by simpa [g] using hxy⟩⟩
  refine ⟨(g.image _).trans (Homeomorph.setCongr hgi), fun x => ?_⟩
  have hx : ((g.image (Icc (-1) 1)).trans (Homeomorph.setCongr hgi) x).1 = h (e.symm x.1) := rfl
  rw [hx, ← mem_sphere_zero_iff_norm, ← mem_sphere_zero_iff_norm, ← h₃, h.injective.mem_set_image]
  simp

section Framings

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]

/-- The ribbon of a framed knot is connected. -/
theorem isConnected_ribbon (L : FramedLink M) [Unique L.ι] : IsConnected L.ribbon := by
  rw [FramedLink.ribbon_eq_range]
  refine isConnected_range ?_
  unfold FramedLink.ribbonMap FramedLink.band
  fun_prop

/-- The ribbon of the planar unknot is a band with self-linking number `0`. -/
theorem ribbon_unknot_isSelfLinkingNumber : ∃ b : KnottedBand, b.IsSelfLinkingNumber 0 ∧
    (fun p : Circle × ℝ => (b.toFun p 0, b.toFun p 1, b.toFun p 2)) '' (univ ×ˢ Icc 0 1) =
      FramedLink.unknot.ribbon := by
  have : Unique FramedLink.unknot.ι := inferInstanceAs (Unique Unit)
  obtain ⟨b, hb, h⟩ := UnknotFramingModel.isFramingNumber_unknot default
  exact ⟨b, hb, h.trans (FramedLink.ribbon_eq_range FramedLink.unknot).symm⟩

/-- The vertical framing of a simple closed curve with a collar `a` on a surface `S`: the framed
knot in `S × ℝ` whose annulus stands upright over the curve. -/
noncomputable def verticalLink (a : C(Circle × I, S)) (ha : Function.Injective a) :
    FramedLink (S × ℝ) where
  ι := Unit
  toFun _ := ⟨fun x => (a (x.1, x.2.2), (x.2.1 : ℝ)), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, z, s, u⟩ ⟨⟨⟩, w, t, v⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ha h1)
    obtain rfl : s = t := Subtype.ext h2
    rfl

/-- The annulus of the vertical framing is the curve times an interval. -/
theorem ribbon_verticalLink (a : C(Circle × I, S)) (ha : Function.Injective a) :
    (verticalLink a ha).ribbon = (range fun z => a (z, half)) ×ˢ Icc (1 / 4) (3 / 4) := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨k, z, s, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨⟨z, rfl⟩, ?_⟩
    simp only [FramedLink.band]
    constructor <;> linarith [s.2.1, s.2.2]
  · rintro ⟨⟨z, rfl⟩, h0, h1⟩
    dsimp only at h0 h1
    refine ⟨(), z, ⟨2 * t - 1 / 2, by linarith, by linarith⟩, Prod.ext rfl ?_⟩
    show (1 + 2 * (2 * t - 1 / 2)) / 4 = t
    ring

/-- The torus with one puncture. -/
abbrev PuncturedTorus : Type := {x : Circle × Circle // x ≠ (1, 1)}

/-- Turning `-1` by at most half a radian does not give `1`. -/
theorem neg_exp_ne_one (u : I) : -Circle.exp ((u : ℝ) - 1 / 2) ≠ 1 := by
  intro h
  have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
  have h2 : 0 < Real.cos ((u : ℝ) - 1 / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [u.2.1, Real.pi_gt_three], by linarith [u.2.2, Real.pi_gt_three]⟩
  simp only [Circle.coe_neg, Circle.coe_exp, Complex.neg_re, Complex.exp_ofReal_mul_I_re,
    Circle.coe_one, Complex.one_re] at h1
  linarith

/-- A turn of at most one radian is determined by its end. -/
theorem eq_of_exp_eq {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (h : Circle.exp s = Circle.exp t) :
    s = t := by
  rw [abs_le] at hs ht
  have h1 := congrArg (fun z : Circle => Complex.arg z) h
  rwa [Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]),
    Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h1

/-- A turn of at most half a radian is determined by its end. -/
theorem eq_of_exp_sub_half_eq {u v : I}
    (h : Circle.exp ((u : ℝ) - 1 / 2) = Circle.exp ((v : ℝ) - 1 / 2)) : u = v := by
  have hb : ∀ u : I, |(u : ℝ) - 1 / 2| ≤ 1 := fun u =>
    abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  exact Subtype.ext (by linarith [eq_of_exp_eq (hb u) (hb v) h])

/-- The curve `X₁` on the torus with one puncture, with its vertical framing. -/
noncomputable def firstCurve : FramedLink (PuncturedTorus × ℝ) :=
  verticalLink ⟨fun p => ⟨(p.1, -Circle.exp ((p.2 : ℝ) - 1 / 2)), fun h =>
    neg_exp_ne_one p.2 (congrArg Prod.snd h)⟩, by fun_prop⟩ fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Subtype.mk.inj h)
      exact Prod.ext h1 (eq_of_exp_sub_half_eq (neg_injective h2))

/-- The curve `X₂` on the torus with one puncture, with its vertical framing. -/
noncomputable def secondCurve : FramedLink (PuncturedTorus × ℝ) :=
  verticalLink ⟨fun p => ⟨(-Circle.exp ((p.2 : ℝ) - 1 / 2), p.1), fun h =>
    neg_exp_ne_one p.2 (congrArg Prod.fst h)⟩, by fun_prop⟩ fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Subtype.mk.inj h)
      exact Prod.ext h2 (eq_of_exp_sub_half_eq (neg_injective h1))

/-- The curve `X₃` on the torus with one puncture, with its vertical framing. -/
noncomputable def thirdCurve : FramedLink (PuncturedTorus × ℝ) :=
  verticalLink ⟨fun p => ⟨(p.1, p.1 * -Circle.exp ((p.2 : ℝ) - 1 / 2)), fun h =>
    neg_exp_ne_one p.2 (by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rwa [h1, one_mul] at h2)⟩, by fun_prop⟩ fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Subtype.mk.inj h)
      rw [h1] at h2
      exact Prod.ext h1 (eq_of_exp_sub_half_eq (neg_injective (mul_left_cancel h2)))

/-- The annulus of `X₁` stands upright over the curve `w = -1`. -/
theorem ribbon_firstCurve :
    firstCurve.ribbon = {x | x.1.1.2 = -1 ∧ x.2 ∈ Icc (1 / 4 : ℝ) (3 / 4)} := by
  refine (ribbon_verticalLink _ _).trans ?_
  ext ⟨⟨⟨z, w⟩, hx⟩, t⟩
  simp [eq_comm]

/-- The annulus of `X₂` stands upright over the curve `z = -1`. -/
theorem ribbon_secondCurve :
    secondCurve.ribbon = {x | x.1.1.1 = -1 ∧ x.2 ∈ Icc (1 / 4 : ℝ) (3 / 4)} := by
  refine (ribbon_verticalLink _ _).trans ?_
  ext ⟨⟨⟨z, w⟩, hx⟩, t⟩
  simp [eq_comm]

/-- The annulus of `X₃` stands upright over the curve `w = -z`. -/
theorem ribbon_thirdCurve :
    thirdCurve.ribbon = {x | x.1.1.2 = -x.1.1.1 ∧ x.2 ∈ Icc (1 / 4 : ℝ) (3 / 4)} := by
  refine (ribbon_verticalLink _ _).trans ?_
  ext ⟨⟨⟨z, w⟩, hx⟩, t⟩
  simp [eq_comm]

/-- The coordinates of a point of the annulus `1/2 ≤ |w| ≤ 1` lie in `[-1, 1]`. -/
theorem abs_mul_le_one (z : Circle) (u : I) : |(1 + (u : ℝ)) / 2 * (z : ℂ).re| ≤ 1 ∧
    |(1 + (u : ℝ)) / 2 * (z : ℂ).im| ≤ 1 := by
  have hu : |(1 + (u : ℝ)) / 2| ≤ 1 := abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  have hz := Circle.norm_coe z
  rw [abs_mul, abs_mul]
  exact ⟨mul_le_one₀ hu (abs_nonneg _) (hz ▸ Complex.abs_re_le_norm _),
    mul_le_one₀ hu (abs_nonneg _) (hz ▸ Complex.abs_im_le_norm _)⟩

/-- The loop around the puncture with its vertical framing. -/
noncomputable def peripheralLoop : FramedLink (PuncturedTorus × ℝ) :=
  verticalLink ⟨fun p => ⟨(Circle.exp ((1 + (p.2 : ℝ)) / 2 * (p.1 : ℂ).re),
      Circle.exp ((1 + (p.2 : ℝ)) / 2 * (p.1 : ℂ).im)), fun h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← Circle.exp_zero] at h1 h2
    have hr : (1 + (p.2 : ℝ)) / 2 ≠ 0 := by linarith [p.2.2.1]
    have e1 := eq_of_exp_eq (abs_mul_le_one p.1 p.2).1 (by simp) h1
    have e2 := eq_of_exp_eq (abs_mul_le_one p.1 p.2).2 (by simp) h2
    exact Circle.coe_ne_zero p.1 (Complex.ext ((mul_eq_zero.1 e1).resolve_left hr)
      ((mul_eq_zero.1 e2).resolve_left hr))⟩, by fun_prop⟩ fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Subtype.mk.inj h)
    have e1 := eq_of_exp_eq (abs_mul_le_one p.1 p.2).1 (abs_mul_le_one q.1 q.2).1 h1
    have e2 := eq_of_exp_eq (abs_mul_le_one p.1 p.2).2 (abs_mul_le_one q.1 q.2).2 h2
    have e3 : (((1 + (p.2 : ℝ)) / 2 : ℝ) : ℂ) * p.1 = (((1 + (q.2 : ℝ)) / 2 : ℝ) : ℂ) * q.1 :=
      Complex.ext (by simpa using e1) (by simpa using e2)
    have hp : 0 < (1 + (p.2 : ℝ)) / 2 := by linarith [p.2.2.1]
    have hq : 0 < (1 + (q.2 : ℝ)) / 2 := by linarith [q.2.2.1]
    have e4 := congrArg norm e3
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, mul_one, mul_one] at e4
    rw [e4] at e3
    exact Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hq.ne') e3))
      (Subtype.ext (by linarith))

/-- The annulus of the loop around the puncture stands upright over a circle around it. -/
theorem ribbon_peripheralLoop : peripheralLoop.ribbon = {x | (∃ z : Circle,
    x.1.1 = (Circle.exp (3 / 4 * (z : ℂ).re), Circle.exp (3 / 4 * (z : ℂ).im))) ∧
      x.2 ∈ Icc (1 / 4 : ℝ) (3 / 4)} := by
  refine (ribbon_verticalLink _ _).trans ?_
  have h : (1 + ((half : I) : ℝ)) / 2 = 3 / 4 := by norm_num
  ext ⟨⟨⟨z, w⟩, hx⟩, t⟩
  simp only [ContinuousMap.coe_mk, h, mem_prod, mem_range, Subtype.mk.injEq, mem_ofPred_eq, eq_comm]

/-- How often a framed knot in the thickened torus with one puncture runs round the two circles, up
to the sign. -/
noncomputable def turns (L : FramedLink (PuncturedTorus × ℝ)) (k : L.ι) : ℤ × ℤ :=
  (|Circle.degree (⟨fun z => (L.core k z).1.1.1, by fun_prop⟩ : C(Circle, Circle))|,
    |Circle.degree (⟨fun z => (L.core k z).1.1.2, by fun_prop⟩ : C(Circle, Circle))|)

theorem turns_eq_of_isotopic {L L' : FramedLink (PuncturedTorus × ℝ)} [Unique L.ι] [Unique L'.ι]
    (h : L.Isotopic L') : turns L default = turns L' default :=
  Prod.ext (FramedLink.abs_degree_core_eq_of_isotopic h ⟨fun x => x.1.1.1, by fun_prop⟩)
    (FramedLink.abs_degree_core_eq_of_isotopic h ⟨fun x => x.1.1.2, by fun_prop⟩)

theorem turns_firstCurve : turns firstCurve () = (1, 0) :=
  Prod.ext ((congrArg abs Circle.degree_id).trans abs_one)
    ((congrArg abs (Circle.degree_const (-Circle.exp (((half : I) : ℝ) - 1 / 2)))).trans abs_zero)

theorem turns_secondCurve : turns secondCurve () = (0, 1) :=
  Prod.ext
    ((congrArg abs (Circle.degree_const (-Circle.exp (((half : I) : ℝ) - 1 / 2)))).trans abs_zero)
    ((congrArg abs Circle.degree_id).trans abs_one)

theorem turns_thirdCurve : turns thirdCurve () = (1, 1) := by
  refine Prod.ext ((congrArg abs Circle.degree_id).trans abs_one) ?_
  have h : Circle.degree (⟨fun z => z * -Circle.exp (((half : I) : ℝ) - 1 / 2), by fun_prop⟩ :
      C(Circle, Circle)) = 1 := by
    obtain ⟨s, hs⟩ := Circle.exp_surjective (-Circle.exp (((half : I) : ℝ) - 1 / 2))
    refine Circle.degree_eq_of_lift (F := fun t => t + s) (by fun_prop) (fun t => ?_) (t := 0) ?_
    · exact (Circle.exp_add t s).trans (congrArg (Circle.exp t * ·) hs)
    · ring
  exact (congrArg abs h).trans abs_one

theorem turns_peripheralLoop : turns peripheralLoop () = (0, 0) := by
  have h1 : Circle.degree (⟨fun z => Circle.exp ((1 + ((half : I) : ℝ)) / 2 * (z : ℂ).re),
      by fun_prop⟩ : C(Circle, Circle)) = 0 := by
    refine Circle.degree_eq_of_lift (F := fun t => (1 + ((half : I) : ℝ)) / 2 * Real.cos t)
      (by fun_prop) (fun t => ?_) (t := 0) ?_
    · exact congrArg (fun x : ℝ => Circle.exp ((1 + ((half : I) : ℝ)) / 2 * x))
        (by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re])
    · simp
  have h2 : Circle.degree (⟨fun z => Circle.exp ((1 + ((half : I) : ℝ)) / 2 * (z : ℂ).im),
      by fun_prop⟩ : C(Circle, Circle)) = 0 := by
    refine Circle.degree_eq_of_lift (F := fun t => (1 + ((half : I) : ℝ)) / 2 * Real.sin t)
      (by fun_prop) (fun t => ?_) (t := 0) ?_
    · exact congrArg (fun x : ℝ => Circle.exp ((1 + ((half : I) : ℝ)) / 2 * x))
        (by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im])
    · simp
  exact Prod.ext ((congrArg abs h1).trans abs_zero) ((congrArg abs h2).trans abs_zero)

/-- The curves `X₁`, `X₂`, `X₃` and the loop around the puncture are pairwise not isotopic. -/
theorem not_isotopic_curves : ¬ firstCurve.Isotopic secondCurve ∧
    ¬ firstCurve.Isotopic thirdCurve ∧ ¬ secondCurve.Isotopic thirdCurve ∧
      ¬ firstCurve.Isotopic peripheralLoop ∧ ¬ secondCurve.Isotopic peripheralLoop ∧
        ¬ thirdCurve.Isotopic peripheralLoop := by
  have : Unique firstCurve.ι := inferInstanceAs (Unique Unit)
  have : Unique secondCurve.ι := inferInstanceAs (Unique Unit)
  have : Unique thirdCurve.ι := inferInstanceAs (Unique Unit)
  have : Unique peripheralLoop.ι := inferInstanceAs (Unique Unit)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have e := turns_eq_of_isotopic h
  · exact absurd (turns_firstCurve.symm.trans (e.trans turns_secondCurve)) (by decide)
  · exact absurd (turns_firstCurve.symm.trans (e.trans turns_thirdCurve)) (by decide)
  · exact absurd (turns_secondCurve.symm.trans (e.trans turns_thirdCurve)) (by decide)
  · exact absurd (turns_firstCurve.symm.trans (e.trans turns_peripheralLoop)) (by decide)
  · exact absurd (turns_secondCurve.symm.trans (e.trans turns_peripheralLoop)) (by decide)
  · exact absurd (turns_thirdCurve.symm.trans (e.trans turns_peripheralLoop)) (by decide)

end Framings

section Circles

variable {M : Type*} [TopologicalSpace M]

/-- Isotopic framed knots in a Hausdorff space have homotopic cores, up to reversal. -/
theorem homotopic_core_of_isotopic [T2Space M] {L L' : FramedLink M} [Unique L.ι] [Unique L'.ι]
    (h : L.Isotopic L') : (L.core default).Homotopic (L'.core default) ∨
      (L.core default).Homotopic ((L'.core default).comp Circle.invMap) :=
  FramedLink.homotopic_core_of_isotopic h

/-- The core of the solid torus runs once round it. -/
theorem core_core_homotopic : ((ContinuousMap.fst : C(SolidTorus, Circle)).comp
    (SolidTorus.core.core ())).Homotopic (ContinuousMap.id Circle) :=
  ContinuousMap.Homotopic.refl _

/-- The cores of a framed link in a Hausdorff space are disjoint circles, as many as it has
components. -/
theorem nonempty_homeomorph_coreSet [T2Space M] (L : FramedLink M) :
    Nonempty ((Σ _ : L.ι, Circle) ≃ₜ L.coreSet) := by
  let f : C(Σ _ : L.ι, Circle, M) := ⟨fun p => L.core p.1 p.2,
    continuous_sigma fun k => (L.core k).continuous⟩
  have hf : Function.Injective f := by
    rintro ⟨k, θ⟩ ⟨k', θ'⟩ h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj (@L.injective (k, θ, half, half) (k', θ', half, half) h)
    rw [(Prod.mk.inj h').1]
  have hr : range f = L.coreSet := by
    ext x
    exact ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩, fun ⟨k, θ, h⟩ => ⟨⟨k, θ⟩, h⟩⟩
  exact ⟨(f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)⟩

end Circles

section Strands

variable {M : Type*} [TopologicalSpace M]

/-- The strand `j` of a component of colour `n` is the part `4 j ≤ (4 n - 3) s ≤ 4 j + 1` of its
annulus `S¹ × [0, 1]`. -/
theorem ribbonMap_cable (L : FramedLink M) (i : L.ι → ℕ) (k : L.ι) (j : Fin (i k)) (θ : Circle)
    (s : I) : ∃ s' : I, (s' : ℝ) = (4 * (j : ℕ) + s) / (4 * i k - 3) ∧
      (L.cable i).ribbonMap (⟨k, j⟩, θ, s) = L.ribbonMap (k, θ, s') := by
  have hj : ((j : ℕ) : ℝ) + 1 ≤ i k := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) < 4 * i k - 3 := by linarith
  refine ⟨⟨(4 * (j : ℕ) + s) / (4 * i k - 3), div_nonneg (by linarith [s.2.1]) hd.le,
    (div_le_one hd).2 (by linarith [s.2.2])⟩, rfl, ?_⟩
  show L.toFun k (θ, _, _) = L.toFun k (θ, _, _)
  congr 2
  refine Prod.ext (Subtype.ext ?_) rfl
  show ((i k : ℝ) - 1 + 2 * (j : ℕ) + (FramedLink.band s : ℝ)) / (4 * i k - 3) =
    (1 + 2 * ((4 * ((j : ℕ) : ℝ) + s) / (4 * i k - 3))) / 4
  have hq := div_mul_cancel₀ (4 * ((j : ℕ) : ℝ) + s) hd.ne'
  rw [band_apply, div_eq_iff hd.ne']
  linear_combination -(1 / 2) * hq

/-- The ribbon of a cable is read off the annuli of the framed link. -/
theorem mem_ribbon_cable (L : FramedLink M) (i : L.ι → ℕ) (x : M) : x ∈ (L.cable i).ribbon ↔
    ∃ (k : L.ι) (j : Fin (i k)) (θ : Circle) (s s' : I),
      (s' : ℝ) = (4 * (j : ℕ) + s) / (4 * i k - 3) ∧ L.ribbonMap (k, θ, s') = x := by
  constructor
  · rintro ⟨⟨k, j⟩, θ, s, rfl⟩
    obtain ⟨s', hs, h⟩ := ribbonMap_cable L i k j θ s
    exact ⟨k, j, θ, s, s', hs, h.symm⟩
  · rintro ⟨k, j, θ, s, s', hs, rfl⟩
    obtain ⟨s'', hs', h⟩ := ribbonMap_cable L i k j θ s
    obtain rfl : s' = s'' := Subtype.ext (hs.trans hs'.symm)
    exact ⟨⟨k, j⟩, θ, s, h⟩

/-- A cable does not depend on how the circle is run through: reversing or turning it leaves the
parallel strands where they are. -/
theorem ribbon_cable_eq_of_circle {L L' : FramedLink M} (e : L.ι ≃ L'.ι) (f : L.ι → Circle ≃ Circle)
    (h : ∀ k z s, L'.ribbonMap (e k, f k z, s) = L.ribbonMap (k, z, s)) (i : L'.ι → ℕ) :
    (L'.cable i).ribbon = (L.cable fun k => i (e k)).ribbon := by
  ext x
  rw [mem_ribbon_cable, mem_ribbon_cable]
  constructor
  · rintro ⟨k', j, θ, s, s', hs, rfl⟩
    obtain ⟨k, rfl⟩ := e.surjective k'
    exact ⟨k, j, (f k).symm θ, s, s', hs, by rw [← h, Equiv.apply_symm_apply]⟩
  · rintro ⟨k, j, θ, s, s', hs, rfl⟩
    exact ⟨e k, j, f k θ, s, s', hs, h k θ s'⟩

/-- A cable does not depend on the side from which the band is seen: turning the band over
exchanges the strands, from the last to the first. -/
theorem ribbon_cable_eq_of_side {L L' : FramedLink M} (e : L.ι ≃ L'.ι)
    (h : ∀ k z s, L'.ribbonMap (e k, z, σ s) = L.ribbonMap (k, z, s)) (i : L'.ι → ℕ) :
    (L'.cable i).ribbon = (L.cable fun k => i (e k)).ribbon := by
  have key : ∀ (n : ℕ) (j : Fin n) (s s' : I), (s' : ℝ) = (4 * (j : ℕ) + s) / (4 * n - 3) →
      ((σ s' : I) : ℝ) = (4 * (j.rev : ℕ) + (σ s : I)) / (4 * n - 3) := by
    intro n j s s' hs
    have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have hd : (4 * (n : ℝ) - 3) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    have hr : ((j.rev : ℕ) : ℝ) = n - (j + 1) := by
      rw [Fin.val_rev, Nat.cast_sub j.2]
      push_cast
      ring
    rw [coe_symm_eq, coe_symm_eq, hs, hr, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  ext x
  rw [mem_ribbon_cable, mem_ribbon_cable]
  constructor
  · rintro ⟨k', j, θ, s, s', hs, rfl⟩
    obtain ⟨k, rfl⟩ := e.surjective k'
    exact ⟨k, j.rev, θ, σ s, σ s', key _ j s s' hs, by rw [← h, symm_symm]⟩
  · rintro ⟨k, j, θ, s, s', hs, rfl⟩
    exact ⟨e k, j.rev, θ, σ s, σ s', key _ j s s' hs, h k θ s'⟩

/-- The unknot with the colour `zⁿ` has the bracket `(-A² - A⁻²)ⁿ` of `n` concentric circles. -/
theorem isBracketValue_cable_unknot (n : ℕ) : (FramedLink.unknot.cable fun _ => n).IsBracketValue
    ((-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) ^ n) :=
  UnknotColoredJonesModel.unknot_cable_isBracketValue n

open LaurentPolynomial in
/-- The unknot with the colour `e_i`, the `i`-th Chebyshev polynomial, has the bracket
`(-1)^i (A^{2i} + A^{2i-4} + ⋯ + A^{-2i})`. -/
theorem isUnknotBracketValue_chebyshev (i : ℕ) : Kauffman.IsUnknotBracketValue
    (Polynomial.Chebyshev.S ℤ[T;T⁻¹] i)
    ((-1) ^ i * ∑ j ∈ Finset.range (i + 1), T (2 * i - 4 * j)) := by
  let g (n : ℕ) : ℤ[T;T⁻¹] := ∑ j ∈ Finset.range (n + 1), T (2 * n - 4 * j)
  have hg (n : ℕ) : g (n + 1) = T 2 ^ (n + 1) + T (-2) * g n := by
    simp only [g]
    rw [Finset.sum_range_succ', add_comm, Finset.mul_sum, T_pow]
    refine congrArg₂ _ (congrArg _ (by push_cast; ring)) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← T_add]
    exact congrArg _ (by push_cast; ring)
  have h : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have key : (Polynomial.Chebyshev.S ℤ[T;T⁻¹] i).eval (-T 2 - T (-2)) = (-1) ^ i * g i := by
    induction i using Nat.twoStepInduction with
    | zero => simp [g]
    | one => simp [g, Finset.sum_range_succ, add_comm, sub_eq_add_neg]
    | more n h₀ h₁ =>
      push_cast at h₁ ⊢
      rw [Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, h₀, h₁]
      linear_combination (-1) ^ n * (T 2 * hg n - hg (n + 1) + g n * h)
  exact key ▸ UnknotColoredJonesModel.isUnknotBracketValue_eval _

end Strands

section SkeinRelations

open LaurentPolynomial
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] {o : ManifoldOrientation IM M}

/-- The trivial loop relation: an unknot in a tame ball that misses the framed link `L` is the
factor `-A² - A⁻²` in the skein module. -/
theorem skeinClass_eq_of_unknot {β : C(SkeinCube, M)} (hβ : β ∈ SkeinCube.orientedCharts o)
    {L L' : FramedLink M} (hL : Disjoint (range β) L.ribbon)
    (h : L'.ribbon = L.ribbon ∪ β '' Kauffman.unknotRibbon) :
    IsTameBall M β ∧ Kauffman.skeinClass M o L' =
      (-T 2 - T (-2) : ℤ[T;T⁻¹]) • Kauffman.skeinClass M o L := by
  refine ⟨SkeinCube.isTameBall_of_mem_orientedCharts o hβ, ?_⟩
  have hm : Finsupp.single (Quot.mk _ L' : FramedLinkClass M) (1 : ℤ[T;T⁻¹]) +
      .single (Quot.mk _ L) (T 2 + T (-2)) ∈ Kauffman.skeinRelations M o :=
    .inr ⟨β, hβ, L, L', hL, h, rfl⟩
  have h' := (Submodule.Quotient.eq _).2 (Submodule.subset_span (R := ℤ[T;T⁻¹])
    (show Finsupp.single (Quot.mk _ L' : FramedLinkClass M) (1 : ℤ[T;T⁻¹]) -
      (-T 2 - T (-2) : ℤ[T;T⁻¹]) • Finsupp.single (Quot.mk _ L) 1 ∈ Kauffman.skeinRelations M o by
        convert hm using 1
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, sub_eq_add_neg, ← Finsupp.single_neg,
          neg_sub', neg_neg, sub_neg_eq_add]))
  exact h'

end SkeinRelations

section FramingNumber

/-- The framing number of a component is determined by the framed link. -/
theorem isFramingNumber_unique {L : FramedLink (ℝ × ℝ × ℝ)} {k : L.ι} {n m : ℤ}
    (hn : L.IsFramingNumber k n) (hm : L.IsFramingNumber k m) : n = m :=
  FramedLink.isFramingNumber_unique hn hm

/-- Isotopic framed knots have the same framing number. -/
theorem isFramingNumber_eq_of_isotopic {L L' : FramedLink (ℝ × ℝ × ℝ)} [Unique L.ι] [Unique L'.ι]
    (h : L.Isotopic L') {n m : ℤ} (hn : L.IsFramingNumber default n)
    (hm : L'.IsFramingNumber default m) : n = m := by
  obtain ⟨φ, hφ, h⟩ := h
  rw [FramedLink.ribbon_eq_range L, FramedLink.ribbon_eq_range L'] at h
  exact FramedLink.isFramingNumber_eq_of_image_eq hφ h hn hm

/-- The unit circle with a band that makes one full turn to the right about it has the framing
number `1` and no other. -/
theorem isFramingNumber_right_turn : ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι),
    (∀ z u, L.ribbonMap (k, z, u) =
      (Real.exp ((2 * (u : ℝ) - 1) / 4 * (z : ℂ).re) * (z : ℂ).re,
        Real.exp ((2 * (u : ℝ) - 1) / 4 * (z : ℂ).re) * (z : ℂ).im,
        -((2 * (u : ℝ) - 1) / 4 * (z : ℂ).im))) ∧
      ∀ n, L.IsFramingNumber k n ↔ n = 1 := by
  have h := FramedLink.isFramingNumber_turnedUnknot_of_pos one_ne_zero one_pos
  refine ⟨FramedLink.turnedUnknot 1 one_ne_zero, (), fun z u => ?_, fun n =>
    ⟨fun hn => isFramingNumber_unique hn h, fun hn => hn ▸ h⟩⟩
  rw [FramedLink.ribbonMap_turnedUnknot, one_mul]

/-- The unit circle with a band that makes one full turn to the left about it has the framing
number `-1` and no other. -/
theorem isFramingNumber_left_turn : ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι),
    (∀ z u, L.ribbonMap (k, z, u) =
      (Real.exp ((2 * (u : ℝ) - 1) / 4 * (z : ℂ).re) * (z : ℂ).re,
        Real.exp ((2 * (u : ℝ) - 1) / 4 * (z : ℂ).re) * (z : ℂ).im,
        (2 * (u : ℝ) - 1) / 4 * (z : ℂ).im)) ∧
      ∀ n, L.IsFramingNumber k n ↔ n = -1 := by
  have hs : (-1 : ℝ) ≠ 0 := by norm_num
  have h := FramedLink.isFramingNumber_turnedUnknot_of_neg hs (by norm_num)
  refine ⟨FramedLink.turnedUnknot (-1) hs, (), fun z u => ?_, fun n =>
    ⟨fun hn => isFramingNumber_unique hn h, fun hn => hn ▸ h⟩⟩
  rw [FramedLink.ribbonMap_turnedUnknot, neg_one_mul, neg_neg]

/-- The figure eight `t ↦ (sin t cos t, sin t)` is a diagram of the unknot with one crossing, and
the band that follows it in the plane is its blackboard framing.  Where the strand through
`t = 0` runs below the strand through `t = π`, the crossing is positive and the framing number is
`1`, the sum of the signs of the crossings. -/
theorem isFramingNumber_positive_curl : ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι),
    (∀ z u, L.ribbonMap (k, z, u) =
      ((z : ℂ).re * ((z : ℂ).im - (2 * (u : ℝ) - 1) / 400),
        (z : ℂ).im + (2 * (u : ℝ) - 1) / 400 * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2), -(z : ℂ).re)) ∧
      ∀ n, L.IsFramingNumber k n ↔ n = 1 := by
  have h := KinkedUnknotModel.isFramingNumber_posKinkBand
  refine ⟨KinkedUnknotModel.posKinkBand, (), fun z u => ?_, fun n =>
    ⟨fun hn => isFramingNumber_unique hn h, fun hn => hn ▸ h⟩⟩
  exact (KinkedUnknotModel.kinkMap_eq_ribbonMap (neg_ne_zero.2 one_ne_zero) z u).symm.trans
    (Prod.ext rfl (Prod.ext rfl (neg_one_mul _)))

/-- Where the strand through `t = 0` of the figure eight runs above the strand through `t = π`, the
crossing is negative and the framing number of the blackboard framing is `-1`. -/
theorem isFramingNumber_negative_curl : ∃ (L : FramedLink (ℝ × ℝ × ℝ)) (k : L.ι),
    (∀ z u, L.ribbonMap (k, z, u) =
      ((z : ℂ).re * ((z : ℂ).im - (2 * (u : ℝ) - 1) / 400),
        (z : ℂ).im + (2 * (u : ℝ) - 1) / 400 * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2), (z : ℂ).re)) ∧
      ∀ n, L.IsFramingNumber k n ↔ n = -1 := by
  have h := KinkedUnknotModel.isFramingNumber_negKinkBand
  refine ⟨KinkedUnknotModel.negKinkBand, (), fun z u => ?_, fun n =>
    ⟨fun hn => isFramingNumber_unique hn h, fun hn => hn ▸ h⟩⟩
  exact (KinkedUnknotModel.kinkMap_eq_ribbonMap one_ne_zero z u).symm.trans
    (Prod.ext rfl (Prod.ext rfl (one_mul _)))

end FramingNumber

end KauffmanBracketSanity

/-!
## The standard unknot and its bracket
-/

namespace UnknotSanity

open LaurentPolynomial
open scoped Manifold TensorProduct

/-- The standard unknot has one component, whose core is the flat circle of radius `e^{1/4}`. -/
theorem unknot_core (θ : Circle) : Nat.card FramedLink.unknot.ι = 1 ∧
    ∀ k, FramedLink.unknot.core k θ =
      (Real.exp (1 / 4) * (θ : ℂ).re, Real.exp (1 / 4) * (θ : ℂ).im, 0) := by
  refine ⟨(Nat.card_unique (α := Unit) :), fun k => ?_⟩
  show (Real.exp ((1 / 2 : ℝ) - 1 / 4) * (θ : ℂ).re, Real.exp ((1 / 2 : ℝ) - 1 / 4) * (θ : ℂ).im,
    -(((1 / 2 : ℝ) - 1 / 2) / 4)) = _
  norm_num

/-- The band of the standard unknot lies flat in the plane `z = 0`. -/
theorem unknot_ribbon_flat {x : ℝ × ℝ × ℝ} (hx : x ∈ FramedLink.unknot.ribbon) : x.2.2 = 0 := by
  obtain ⟨k, θ, s, rfl⟩ := hx
  show -(((1 / 2 : ℝ) - 1 / 2) / 4) = 0
  norm_num

/-- The bracket of the coloured unknot is additive and vanishes on the colour `0`. -/
theorem unknotBracket_add_zero (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (P Q : Polynomial ℤ[T;T⁻¹]) :
    Kauffman.unknotBracket o (P + Q) = Kauffman.unknotBracket o P + Kauffman.unknotBracket o Q ∧
      Kauffman.unknotBracket o 0 = 0 := by
  classical
  have : Subsingleton FramedLink.unknot.ι := inferInstanceAs (Subsingleton Unit)
  let k₀ : FramedLink.unknot.ι := ((() : Unit) : FramedLink.unknot.ι)
  let g := (Kauffman.multiBracket o FramedLink.unknot).compMultilinearMap
    (PiTensorProduct.tprod ℤ[T;T⁻¹])
  have e : ∀ R : Polynomial ℤ[T;T⁻¹], Function.update (fun _ => P) k₀ R = fun _ => R := fun R =>
    funext fun k => by obtain rfl := Subsingleton.elim k k₀; exact Function.update_self ..
  refine ⟨?_, g.map_coord_zero k₀ rfl⟩
  have h := g.map_update_add (fun _ => P) k₀ P Q
  rw [e, e, e] at h
  exact h

end UnknotSanity
