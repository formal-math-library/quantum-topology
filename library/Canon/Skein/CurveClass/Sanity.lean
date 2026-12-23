/-
Tests for the classes of curves in the skein algebra of a surface.
-/
import Canon.Skein.CurveClass
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.CurveClassPush
import Canon.Lemmas.Skein.SpiralPush
import Canon.Lemmas.Skein.HalfCylinder
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.TorusDoubleCrossing
import Canon.Bordism.HalfLine
import Canon.Lemmas.Skein.Punctured.CappingTheorem
import Canon.Lemmas.Skein.Punctured.Center
import Canon.Lemmas.Skein.Punctured.Commutators
import Canon.Lemmas.Skein.Punctured.Independent
import Canon.Lemmas.Skein.ThreadedIndependent
import Canon.Surface.Torus
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Skein.curveClass`

The tests record, for inward pushes and inward copies: standing still pushes exactly the sets of
the interior; a set of the interior, a set that is not a link and the empty set are their own
inward copies; the inward copy of a link with an inward push lies in the interior; a real inward
push on a surface with boundary, the half-cylinder.

For the class of a system of curves they record: the values on the empty set, on a curve
bounding a disc, on a system of two such curves and on a single point; the class of a link that
meets the boundary as the class of the vertical band over its image at the end of every inward
push, so that the choice of the push does not matter; on a Hausdorff surface, the existence of
an inward push for every link, so that the class of a link is always the class of a framed link,
and the equality of the classes of the links of a smooth family, on the boundary or not; on the
half-cylinder, the class of the boundary circle as the class of the parallel circle in the
interior, which is not the unit; the unit as value on every set that meets the boundary and is
not a link, and on every set that is not compact, such as a straight line of the plane, since
curves are closed; a real example (the round circle of the plane) and, for every link of a
surface, the framed link whose class is taken, with any interval of heights; the product of the
classes of disjoint curves and their commutation; invariance under isotopy of curves and under
maps of surfaces; the agreement of the vertical framing with the framing by a band lying flat in
the surface; the fact that the class of a curve is not the unit for suitable parameters; the
product of two links that may cross, as the class of the link with the first factor above the
second; the resolution of the products of two curves of the torus that cross once or twice; the
deformed commutators of three curves of the torus crossing one another once; commutativity
at `A = -1`; on the once-punctured torus, the resolution of the product of any two curves that
cross once, the generation of the skein algebra by three curves, the deformed commutators of
three curves crossing one another once, and a loop round the puncture
whose class is central, becomes the scalar `-(A² + A⁻²)` when the puncture is filled, and has
linearly independent powers; and, on every surface, that two curves bounding no disc have the
same class exactly when they are isotopic, and that the class of such a curve is transcendental.
-/

namespace Skein.CurveClassSanity

open scoped Manifold ContDiff

open Manifold

/-- Non-example: a smooth family of immersions of the plane that starts at the identity and ends
at a map with a period is not an inward push, of any set, since its last map is not injective. -/
theorem exists_immersions_not_isInwardPush :
    ∃ Φ : ℝ → ℂ → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (Function.uncurry Φ) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ u x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ u) x)) ∧
      ∀ C : Set ℂ, ¬ IsInwardPush 𝓘(ℝ, ℂ) C Φ := by
  refine ⟨spiralPush, ?_, spiralPush_zero, injective_mfderiv_spiralPush, fun C h => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 contDiff_spiralPush
  · exact not_injective_spiralPush_one (h.2.2.1 1 ⟨zero_le_one, le_rfl⟩).1

/-- In the plane, which has no boundary, the class of a system of curves is that of the vertical
band over the curves themselves, and the family of immersions above, which does not stay
injective, is no inward push of any of them. -/
theorem curveClass_plane_not_isInwardPush :
    (∀ (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (A : ℤˣ) (C : Set ℂ)
        (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)),
        (L : Set (ℂ × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1 →
        curveClass o ℤ A C = SkeinModule.mk (thickenedOrientation o) ℤ A L) ∧
      ∀ C : Set ℂ, ¬ IsInwardPush 𝓘(ℝ, ℂ) C spiralPush :=
  ⟨fun o A _ _ hL => curveClass_eq_mk_of_coe_eq o ℤ A hL,
    fun _ h => not_injective_spiralPush_one (h.2.2.1 1 ⟨zero_le_one, le_rfl⟩).1⟩

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Standing still is an inward push of a set exactly when the set lies in the interior: the
constant family of identity maps satisfies the conditions on the maps, and it moves nothing.  A
set with a point on the boundary needs a push that moves it. -/
theorem isInwardPush_id_iff {C : Set F} :
    IsInwardPush I C (fun (_ : ℝ) (x : F) => x) ↔ ∀ x ∈ C, I.IsInteriorPoint x :=
  Skein.isInwardPush_id_iff

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- An inward push starts at the identity and consists of injective maps which keep the
interior of the surface in the interior; its end moves the set into the interior. -/
theorem isInwardPush_apply {C : Set F} {Φ : ℝ → F → F} (hΦ : IsInwardPush I C Φ) :
    (∀ x, Φ 0 x = x) ∧ Function.Injective (Φ 1) ∧
      (∀ x, I.IsInteriorPoint x → I.IsInteriorPoint (Φ 1 x)) ∧
      ∀ x ∈ C, I.IsInteriorPoint (Φ 1 x) :=
  ⟨hΦ.2.1, (hΦ.2.2.1 1 (Set.right_mem_Icc.2 zero_le_one)).1,
    (hΦ.2.2.1 1 (Set.right_mem_Icc.2 zero_le_one)).2.2, fun _ hx => hΦ.isInteriorPoint_one hx⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A push of a set pushes each of its subsets. -/
theorem isInwardPush_mono {C C' : Set F} {Φ : ℝ → F → F} (hΦ : IsInwardPush I C Φ)
    (h : C' ⊆ C) : IsInwardPush I C' Φ :=
  hΦ.mono h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A set in the interior is its own inward copy. -/
theorem inwardCopy_eq_self_of_interior {C : Set F} (hC : ∀ x ∈ C, I.IsInteriorPoint x) :
    inwardCopy I C = C :=
  inwardCopy_of_forall_isInteriorPoint hC

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The empty set is its own inward copy. -/
theorem inwardCopy_empty_eq : inwardCopy I (∅ : Set F) = ∅ :=
  inwardCopy_empty

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A set which is not the union of the components of a link is its own inward copy, on the
boundary or not: only systems of curves are pushed. -/
theorem inwardCopy_eq_self_of_not_link {C : Set F}
    (hC : ¬ ∃ (n : ℕ) (K : Knot.Link I F n), K.carrier = C) : inwardCopy I C = C :=
  inwardCopy_of_not_link hC

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The inward copy of a link which meets the boundary and has an inward push is the image of
the link at the end of an inward push of it. -/
theorem exists_isInwardPush_inwardCopy_eq_image (K : Knot.Link I F n) {x : F}
    (hx : x ∈ K.carrier) (hb : ¬ I.IsInteriorPoint x)
    (hK : ∃ Φ : ℝ → F → F, IsInwardPush I K.carrier Φ) :
    ∃ Φ : ℝ → F → F, IsInwardPush I K.carrier Φ ∧ inwardCopy I K.carrier = Φ 1 '' K.carrier :=
  exists_isInwardPush_inwardCopy_eq ⟨x, hx, hb⟩ ⟨n, K, rfl⟩ hK

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The inward copy of a link that has an inward push lies in the interior of the surface,
whether the link meets the boundary or not. -/
theorem isInteriorPoint_of_mem_inwardCopy (K : Knot.Link I F n)
    (hK : ∃ Φ : ℝ → F → F, IsInwardPush I K.carrier Φ) {x : F}
    (hx : x ∈ inwardCopy I K.carrier) : I.IsInteriorPoint x := by
  by_cases hb : ∃ y ∈ K.carrier, ¬ I.IsInteriorPoint y
  · obtain ⟨Ψ, hΨ, hcopy⟩ := exists_isInwardPush_inwardCopy_eq hb ⟨n, K, rfl⟩ hK
    rw [hcopy] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hΨ.isInteriorPoint_one hy
  · rw [inwardCopy_of_forall_isInteriorPoint fun y hy => by_contra fun h => hb ⟨y, hy, h⟩] at hx
    exact by_contra fun h => hb ⟨x, hx, h⟩

/-- **The choice of the push does not matter.**  For a link `K` of the surface, which may meet
the boundary, and every inward push `Φ` of it, the class of the link is the class of the
vertical band over the pushed link `Φ 1 '' K.carrier`. -/
theorem curveClass_eq_mk_image_of_isInwardPush [T2Space F] (K : Knot.Link I F n) {Φ : ℝ → F → F}
    (hΦ : IsInwardPush I K.carrier Φ) :
    curveClass o R A K.carrier = SkeinModule.mk (thickenedOrientation o) R A
      (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((Φ 1 '' K.carrier) ×ˢ Set.Icc (-1 : ℝ) 1)) :=
  curveClass_eq_mk_ofSet_image o R A K hΦ

/-- Two inward pushes of a link give the same class. -/
theorem mk_image_eq_mk_image_of_isInwardPush [T2Space F] (K : Knot.Link I F n) {Φ Ψ : ℝ → F → F}
    (hΦ : IsInwardPush I K.carrier Φ) (hΨ : IsInwardPush I K.carrier Ψ) :
    SkeinModule.mk (thickenedOrientation o) R A
        (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((Φ 1 '' K.carrier) ×ˢ Set.Icc (-1 : ℝ) 1)) =
      SkeinModule.mk (thickenedOrientation o) R A
        (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((Ψ 1 '' K.carrier) ×ˢ Set.Icc (-1 : ℝ) 1)) := by
  rw [← curveClass_eq_mk_ofSet_image o R A K hΦ, ← curveClass_eq_mk_ofSet_image o R A K hΨ]

/-- A link and its parallel copy at the end of an inward push have the same class: pushing a
system of curves off the boundary does not change its class, and pushing a system of curves of
the interior further in does not either. -/
theorem curveClass_eq_curveClass_image_of_isInwardPush [T2Space F] (K : Knot.Link I F n)
    {Φ : ℝ → F → F}
    (hΦ : IsInwardPush I K.carrier Φ) :
    curveClass o R A K.carrier = curveClass o R A (Φ 1 '' K.carrier) :=
  curveClass_eq_curveClass_image o R A K hΦ

/-- The class of a link that has an inward push, on the boundary or not, is the class of a
framed link of the thickened surface: the vertical band over the pushed link. -/
theorem exists_framedLink_of_isInwardPush [T2Space F] (K : Knot.Link I F n) {Φ : ℝ → F → F}
    (hΦ : IsInwardPush I K.carrier Φ) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = (Φ 1 '' K.carrier) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
        curveClass o R A K.carrier = SkeinModule.mk (thickenedOrientation o) R A L := by
  have := K.isManifold
  have := K.t2Space
  obtain ⟨K', hK', hint⟩ := hΦ.exists_link_image K
  have hex := exists_isBandFamily_carrier_prod_Icc K' hint (by norm_num : (-1 : ℝ) < 1)
  rw [hK'] at hex
  exact ⟨_, FramedLink.coe_ofSet hex, curveClass_eq_mk_ofSet_image o R A K hΦ⟩

/-- The class of a link that has an inward push is not the default value in general, on the
boundary or not: for `A ^ 4 = -1` over a nontrivial ring, the class of a link with at least one
component is not the unit. -/
theorem curveClass_ne_one_of_isInwardPush [T2Space F] [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    (K : Knot.Link I F (n + 1)) {Φ : ℝ → F → F} (hΦ : IsInwardPush I K.carrier Φ) :
    curveClass o R A K.carrier ≠ 1 := by
  have := K.isManifold
  have := K.t2Space
  intro h
  obtain ⟨K', hK', hint⟩ := hΦ.exists_link_image K
  have h0 : SkeinModule.emptyIndicator (thickenedOrientation o) R A hA
      (curveClass o R A K.carrier) = 0 := by
    rw [curveClass_eq_mk_ofSet_image o R A K hΦ, ← hK']
    exact SkeinModule.emptyIndicator_mk_ofSet_carrier_prod_Icc _ R A hA K' hint (by norm_num)
  have h1 : SkeinModule.emptyIndicator (thickenedOrientation o) R A hA
      (1 : SkeinModule (thickenedOrientation o) R A) = 1 :=
    SkeinModule.emptyIndicator_mk_empty _ R A hA
  rw [h, h1] at h0
  exact one_ne_zero h0

/-- The classes of two disjoint links commute, on the boundary or not, when one inward push
moves both into the interior. -/
theorem commute_curveClass_of_isInwardPush [T2Space F] {m : ℕ} (K₁ : Knot.Link I F n)
    (K₂ : Knot.Link I F m) {Φ : ℝ → F → F}
    (hΦ : IsInwardPush I (K₁.carrier ∪ K₂.carrier) Φ) (hd : Disjoint K₁.carrier K₂.carrier) :
    Commute (curveClass o R A K₁.carrier) (curveClass o R A K₂.carrier) := by
  rw [curveClass_eq_mk_ofSet_image o R A K₁ (hΦ.mono Set.subset_union_left),
    curveClass_eq_mk_ofSet_image o R A K₂ (hΦ.mono Set.subset_union_right)]
  exact SkeinAlgebra.commute_mk_ofSet_prod o R A _ _
    ((Set.disjoint_image_iff (hΦ.2.2.1 1 (Set.right_mem_Icc.2 zero_le_one)).1).2 hd)

/-- The default value outside the domain: a set which meets the boundary of the surface and is
not the union of the components of a link has the class of the empty link, the unit. -/
theorem curveClass_eq_one_of_not_link [T2Space F] {C : Set F} {x : F} (hx : x ∈ C)
    (hb : ¬ I.IsInteriorPoint x) (hC : ¬ ∃ (n : ℕ) (K : Knot.Link I F n), K.carrier = C) :
    curveClass o R A C = 1 :=
  Skein.curveClass_eq_one_of_not_link o R A hx hb hC

end Push

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}

/-- **Every link can be pushed into the interior.**  On a Hausdorff surface, with boundary or
not, every link (finitely many disjoint smooth simple closed curves, on the boundary, across it
or inside) has an inward push, so the case of the definition without a push does not occur for
links. -/
theorem exists_isInwardPush_of_link (K : Knot.Link I F n) :
    ∃ Φ : ℝ → F → F, IsInwardPush I K.carrier Φ :=
  exists_isInwardPush_link K

/-- On a Hausdorff surface the inward copy of every link lies in the interior. -/
theorem isInteriorPoint_of_mem_inwardCopy_link (K : Knot.Link I F n) {x : F}
    (hx : x ∈ inwardCopy I K.carrier) : I.IsInteriorPoint x :=
  isInteriorPoint_of_mem_inwardCopy K (exists_isInwardPush_link K) hx

/-- **The class of a link is never a default.**  For every link `K` of a Hausdorff surface,
with components on the boundary or not, there are a parallel link `K'` in the interior, the
image of `K` at the end of an inward push `Φ`, and a framed link `L` of the thickened surface
with underlying set `K'.carrier × [-1, 1]`, such that the class of `K` is the class of `L`. -/
theorem exists_framedLink_of_link_hausdorff (K : Knot.Link I F n) :
    ∃ (Φ : ℝ → F → F) (K' : Knot.Link I F n) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
      IsInwardPush I K.carrier Φ ∧ K'.carrier = Φ 1 '' K.carrier ∧
        (∀ i t, I.IsInteriorPoint (K' i t)) ∧
        (L : Set (F × ℝ)) = K'.carrier ×ˢ Set.Icc (-1 : ℝ) 1 ∧
        curveClass o R A K.carrier = SkeinModule.mk (thickenedOrientation o) R A L :=
  exists_link_curveClass_eq_mk o R A K

/-- The class of a link with at least one component, on the boundary or not, is not the unit
when `A ^ 4 = -1` over a nontrivial ring. -/
theorem curveClass_ne_one_of_link [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    (K : Knot.Link I F (n + 1)) : curveClass o R A K.carrier ≠ 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_isInwardPush_link K
  exact curveClass_ne_one_of_isInwardPush o R A hA K hΦ

/-- **Curves are taken up to isotopy, on the boundary too.**  The links of a smooth family
`Φ u` of links of a Hausdorff surface have the same class; the links of the family may lie on
the boundary, cross it or leave it.  So a boundary curve, the same curve pushed slightly
inwards, and every curve in between have one class. -/
theorem curveClass_eq_of_link_family_hausdorff {Φ : ℝ → Knot.Link I F n}
    (hΦ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) :
    curveClass o R A (Φ 0).carrier = curveClass o R A (Φ 1).carrier :=
  curveClass_eq_of_smooth_link_family o R A hΦ

/-- On a Hausdorff surface, with boundary or not, isotopic links have the same class. -/
theorem curveClass_eq_of_isotopic_hausdorff {K K' : Knot.Link I F n} (h : K.IsotopicB K') :
    curveClass o R A K.carrier = curveClass o R A K'.carrier := by
  obtain ⟨Φ, hΦ, rfl, rfl⟩ := h
  exact curveClass_eq_of_smooth_link_family o R A hΦ

end Existence

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}

/-- The empty system of curves gives the unit of the skein algebra. -/
theorem curveClass_empty [T2Space F] : curveClass o R A (∅ : Set F) = 1 := by
  rw [curveClass_of_forall_isInteriorPoint o R A (C := (∅ : Set F)) (fun _ h => h.elim),
    Set.empty_prod, FramedLink.ofSet_empty]
  rfl

/-- For a subset `C` of the surface such that `C × [-1, 1]` is a framed link, the class of `C`
is the class of that framed link. -/
theorem curveClass_eq_mk [T2Space F] {C : Set F} {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1) :
    curveClass o R A C = SkeinModule.mk (thickenedOrientation o) R A L :=
  curveClass_eq_mk_of_coe_eq o R A hL

/-- A link of the surface (finitely many disjoint smooth simple closed curves) lying in the
interior of the surface does give a framed link: there is a framed link with underlying set
`K.carrier × [-1, 1]`, and the class of the link is the class of this framed link. -/
theorem exists_framedLink_of_link [T2Space F] (K : Knot.Link I F n)
    (hint : ∀ i t, I.IsInteriorPoint (K i t)) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = K.carrier ×ˢ Set.Icc (-1 : ℝ) 1 ∧
        curveClass o R A K.carrier = SkeinModule.mk (thickenedOrientation o) R A L := by
  obtain ⟨L, hL⟩ := exists_framedLink_carrier_prod_Icc K hint (a := -1) (b := 1) (by norm_num)
  exact ⟨L, hL, curveClass_eq_mk o R A hL⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The points of a link all of whose curves lie in the interior are interior points. -/
theorem isInteriorPoint_of_mem_carrier {K : Knot.Link I F n}
    (hint : ∀ i t, I.IsInteriorPoint (K i t)) : ∀ x ∈ K.carrier, I.IsInteriorPoint x := by
  intro x hx
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
  exact hint i t

/-- The interval of heights does not matter: the class of a link of the surface is the class of
the vertical framed link over it with any interval `[a, b]` of heights, `a < b`. -/
theorem curveClass_eq_mk_of_link [T2Space F] (K : Knot.Link I F n)
    (hint : ∀ i t, I.IsInteriorPoint (K i t)) {a b : ℝ} (hab : a < b)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = K.carrier ×ˢ Set.Icc a b) :
    curveClass o R A K.carrier = SkeinModule.mk (thickenedOrientation o) R A L := by
  rw [curveClass_of_forall_isInteriorPoint o R A (isInteriorPoint_of_mem_carrier hint)]
  exact SkeinModule.mk_ofSet_carrier_prod_Icc _ R A K hint (by norm_num) hab hL

/-- A real example in the source's own terms, with nothing left to other definitions: a smooth
simple closed curve `γ` of the surface, given as a `2π`-periodic smooth map of the line with
nowhere vanishing differential which identifies only parameters differing by a multiple of
`2π`, and lying in the interior of the surface.  The set `range γ × [-1, 1]` is a framed link of
the thickened surface and the class of the curve is the class of this framed link. -/
theorem exists_framedLink_of_curve [T2Space F] {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hper : ∀ t, γ (t + 2 * Real.pi) = γ t) (hder : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hint : ∀ t, I.IsInteriorPoint (γ t)) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = Set.range γ ×ˢ Set.Icc (-1 : ℝ) 1 ∧
        curveClass o R A (Set.range γ) = SkeinModule.mk (thickenedOrientation o) R A L := by
  let K : Knot.Link I F 1 :=
    ⟨fun _ => γ, fun _ => hγ, fun _ => hper, fun _ => hder,
      fun i j s t h => ⟨Subsingleton.elim i j, hinj s t h⟩⟩
  have hK : K.carrier = Set.range γ := by
    unfold Knot.Link.carrier
    exact Set.iUnion_const (ι := Fin 1) (Set.range γ)
  have h := exists_framedLink_of_link o R A K (fun _ t => hint t)
  rwa [hK] at h

/-- For the same curve the height and the width of the band are immaterial: every framed link
of the form `range γ × [a, b]` with `a < b` has the class of the curve. -/
theorem curveClass_eq_mk_of_curve [T2Space F] {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hper : ∀ t, γ (t + 2 * Real.pi) = γ t) (hder : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hint : ∀ t, I.IsInteriorPoint (γ t)) {a b : ℝ} (hab : a < b)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = Set.range γ ×ˢ Set.Icc a b) :
    curveClass o R A (Set.range γ) = SkeinModule.mk (thickenedOrientation o) R A L := by
  let K : Knot.Link I F 1 :=
    ⟨fun _ => γ, fun _ => hγ, fun _ => hper, fun _ => hder,
      fun i j s t h => ⟨Subsingleton.elim i j, hinj s t h⟩⟩
  have hK : K.carrier = Set.range γ := by
    unfold Knot.Link.carrier
    exact Set.iUnion_const (ι := Fin 1) (Set.range γ)
  have h := curveClass_eq_mk_of_link o R A K (fun _ t => hint t) hab (L := L) (hK ▸ hL)
  rwa [hK] at h

/-- The class of a disjoint union is the product of the classes: for disjoint subsets `C₁`, `C₂`
of the surface over which the vertical bands are framed links. -/
theorem curveClass_union [T2Space F] {C₁ C₂ : Set F}
    (h₁ : ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = C₁ ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = C₂ ×ˢ Set.Icc (-1 : ℝ) 1)
    (hd : Disjoint C₁ C₂) :
    curveClass o R A (C₁ ∪ C₂) = curveClass o R A C₁ * curveClass o R A C₂ := by
  have hi₁ := forall_isInteriorPoint_of_exists_framedLink h₁
  have hi₂ := forall_isInteriorPoint_of_exists_framedLink h₂
  rw [curveClass_of_forall_isInteriorPoint o R A hi₁,
    curveClass_of_forall_isInteriorPoint o R A hi₂,
    curveClass_of_forall_isInteriorPoint o R A (C := C₁ ∪ C₂)
      (fun x hx => hx.elim (hi₁ x) (hi₂ x))]
  exact SkeinAlgebra.mk_ofSet_union_prod o R A h₁ h₂ hd

/-- The class of the union of two disjoint links of the surface is the product of their
classes. -/
theorem curveClass_union_of_links [T2Space F] {m : ℕ} (K₁ : Knot.Link I F n) (K₂ : Knot.Link I F m)
    (hint₁ : ∀ i t, I.IsInteriorPoint (K₁ i t)) (hint₂ : ∀ i t, I.IsInteriorPoint (K₂ i t))
    (hd : Disjoint K₁.carrier K₂.carrier) :
    curveClass o R A (K₁.carrier ∪ K₂.carrier) =
      curveClass o R A K₁.carrier * curveClass o R A K₂.carrier :=
  curveClass_union o R A (exists_framedLink_carrier_prod_Icc K₁ hint₁ (by norm_num))
    (exists_framedLink_carrier_prod_Icc K₂ hint₂ (by norm_num)) hd

/-- The classes of disjoint subsets of the interior of the surface commute. -/
theorem commute_curveClass [T2Space F] {C₁ C₂ : Set F} (h₁ : ∀ x ∈ C₁, I.IsInteriorPoint x)
    (h₂ : ∀ x ∈ C₂, I.IsInteriorPoint x) (hd : Disjoint C₁ C₂) :
    Commute (curveClass o R A C₁) (curveClass o R A C₂) := by
  rw [curveClass_of_forall_isInteriorPoint o R A h₁,
    curveClass_of_forall_isInteriorPoint o R A h₂]
  exact SkeinAlgebra.commute_mk_ofSet_prod o R A _ _ hd

/-- The product of the classes of two links of the surface, which may cross each other, is the
class of a framed link of the thickened surface in which the first lies above the second: the
vertical band over the first link at the heights from `a` to `b`, together with the vertical band
over the second link at the lower heights from `c` to `d`. -/
theorem exists_framedLink_stack_of_links [T2Space F] {m : ℕ} (K₁ : Knot.Link I F n)
    (K₂ : Knot.Link I F m)
    (hint₁ : ∀ i t, I.IsInteriorPoint (K₁ i t)) (hint₂ : ∀ i t, I.IsInteriorPoint (K₂ i t))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a) :
    ∃ U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (U : Set (F × ℝ)) = K₁.carrier ×ˢ Set.Icc a b ∪ K₂.carrier ×ˢ Set.Icc c d ∧
        curveClass o R A K₁.carrier * curveClass o R A K₂.carrier =
          SkeinModule.mk (thickenedOrientation o) R A U := by
  obtain ⟨L₁, hL₁⟩ := exists_framedLink_carrier_prod_Icc K₁ hint₁ hab
  obtain ⟨L₂, hL₂⟩ := exists_framedLink_carrier_prod_Icc K₂ hint₂ hcd
  have hdisj : Disjoint (L₁ : Set (F × ℝ)) (L₂ : Set (F × ℝ)) := by
    rw [hL₁, hL₂, Set.disjoint_left]
    rintro ⟨x, t⟩ ⟨_, ht⟩ ⟨_, ht'⟩
    exact absurd (lt_of_le_of_lt ht'.2 (lt_of_lt_of_le hda ht.1)) (lt_irrefl t)
  refine ⟨L₁.union L₂, by rw [FramedLink.coe_union hdisj, hL₁, hL₂], ?_⟩
  rw [curveClass_eq_mk_of_link o R A K₁ hint₁ hab hL₁,
    curveClass_eq_mk_of_link o R A K₂ hint₂ hcd hL₂]
  refine SkeinAlgebra.mk_mul_mk_of_above o R A (fun p hp q hq _ => ?_)
    (FramedLink.coe_union hdisj)
  rw [hL₁] at hp
  rw [hL₂] at hq
  exact lt_of_le_of_lt hq.2.2 (lt_of_lt_of_le hda hp.2.1)

/-- Isotopic curves have the same class: the class of a link of the surface is unchanged along
a smooth family of links lying in the interior of the surface. -/
theorem curveClass_eq_of_link_family [T2Space F] {Φ : ℝ → Knot.Link I F n}
    (hΦ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hint : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, I.IsInteriorPoint (Φ u i t)) :
    curveClass o R A (Φ 0).carrier = curveClass o R A (Φ 1).carrier := by
  rw [curveClass_of_forall_isInteriorPoint o R A
      (isInteriorPoint_of_mem_carrier (hint 0 (Set.left_mem_Icc.2 zero_le_one))),
    curveClass_of_forall_isInteriorPoint o R A
      (isInteriorPoint_of_mem_carrier (hint 1 (Set.right_mem_Icc.2 zero_le_one)))]
  exact SkeinModule.mk_ofSet_eq_of_link_family _ R A hΦ hint (by norm_num)

/-- On a surface without boundary, isotopic links have the same class. -/
theorem curveClass_eq_of_isotopic [T2Space F] [BoundarylessManifold I F] {K K' : Knot.Link I F n}
    (h : K.IsotopicB K') : curveClass o R A K.carrier = curveClass o R A K'.carrier := by
  obtain ⟨Φ, hΦ, rfl, rfl⟩ := h
  exact curveClass_eq_of_link_family o R A hΦ
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint

/-- The vertical framing agrees with the blackboard framing: for a family `τ` of bands lying in
the surface, the class of their core curves is the class of the framed link made of these bands
at height `0`. -/
theorem curveClass_core_eq_mk_flat [T2Space F] {k : ℕ} {τ : Fin k → ℝ × ℝ → F}
    (hτ : IsBandFamily I τ)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = bandSet τ ×ˢ {0}) :
    curveClass o R A (⋃ i, Set.range fun t : ℝ => τ i (t, 0)) =
      SkeinModule.mk (thickenedOrientation o) R A L := by
  rw [curveClass_of_forall_isInteriorPoint o R A]
  · exact SkeinModule.mk_ofSet_core_prod_Icc _ R A hτ hL
  · intro x hx
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    exact hτ.2.2.2.2 i t 0 (by norm_num)

/-- A curve bounding a disc has the class `-(A² + A⁻²)`: for a coordinate square `ψ` of the
surface (smooth, with invertible differential, injective on the square `[-3, 3]²`), the class of
the image of the circle of radius `3/2`. -/
theorem curveClass_circle_chart [T2Space F] {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : ContMDiff (𝓡 2) I ∞ ψ) (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) :
    curveClass o R A (ψ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        (1 : SkeinModule (thickenedOrientation o) R A)) := by
  rw [curveClass_of_exists_bands o R A
    (SkeinModule.exists_isBandFamily_circle_chart hψ hbij hinj)]
  exact SkeinModule.mk_ofSet_circle_chart _ R A hψ hbij hinj

/-- A point is not a curve: the band over a single point is not a framed link, and the class of
a point, in the interior or on the boundary, is the default value, the unit. -/
theorem curveClass_singleton [T2Space F] (x : F) : curveClass o R A ({x} : Set F) = 1 := by
  obtain ⟨y, hy⟩ : ∃ y, inwardCopy I ({x} : Set F) = {y} := by
    unfold inwardCopy
    split_ifs with h
    · exact ⟨_, Set.image_singleton⟩
    · exact ⟨x, rfl⟩
  unfold curveClass
  rw [hy, FramedLink.ofSet_singleton_prod_Icc]
  rfl

/-- Curves have to be closed.  A subset `C` of the surface which is not compact, such as a
straight line of the plane, is outside the domain of the definition: links and framed links are
compact, so `C` is not pushed, the band over `C` is no framed link and the class of `C` is the
default value, the unit. -/
theorem curveClass_eq_one_of_not_isCompact [T2Space F] {C : Set F} (hC : ¬ IsCompact C) :
    curveClass o R A C = 1 := by
  have hK : ¬ ∃ (n : ℕ) (K : Knot.Link I F n), K.carrier = C := by
    rintro ⟨n, K, rfl⟩
    refine hC (isCompact_iUnion fun i => ?_)
    rw [← (K.periodic i).image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (K.contMDiff i).continuous
  have hS : ¬ ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) β ∧
      C ×ˢ Set.Icc (-1 : ℝ) 1 = bandSet β := by
    rintro ⟨k, β, hβ, hset⟩
    have hc : IsCompact (C ×ˢ Set.Icc (-1 : ℝ) 1) := by
      rw [hset, bandSet_eq_iUnion]
      exact isCompact_iUnion fun i => hβ.isCompact_band i
    refine hC ?_
    have hfst : Prod.fst '' (C ×ˢ Set.Icc (-1 : ℝ) 1) = C :=
      Set.fst_image_prod C ⟨0, by norm_num, by norm_num⟩
    rw [← hfst]
    exact hc.image continuous_fst
  unfold curveClass FramedLink.ofSet
  rw [inwardCopy_of_not_link hK, dif_neg hS]
  rfl

/-- The class of a curve is not the default value in general: for `A ^ 4 = -1` over a nontrivial
ring, the class of a link of the surface with at least one component is not the unit. -/
theorem curveClass_ne_one [T2Space F] [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    (K : Knot.Link I F (n + 1))
    (hint : ∀ i t, I.IsInteriorPoint (K i t)) : curveClass o R A K.carrier ≠ 1 :=
  curveClass_ne_one_of_isInwardPush o R A hA K
    (Skein.isInwardPush_id_iff.2 (isInteriorPoint_of_mem_carrier hint))

/-- Such parameters exist: over the integers modulo `17`, for every link of a surface with at
least one component there is a parameter for which its class is not the unit. -/
theorem exists_curveClass_ne_one_zmod [T2Space F] (K : Knot.Link I F (n + 1))
    (hint : ∀ i t, I.IsInteriorPoint (K i t)) :
    ∃ A : (ZMod 17)ˣ, curveClass o (ZMod 17) A K.carrier ≠ 1 := by
  have : Fact (1 < 17) := ⟨by norm_num⟩
  exact ⟨⟨2, 9, by decide, by decide⟩, curveClass_ne_one o (ZMod 17) _ (by decide) K hint⟩

end General

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']

/-- Naturality: a smooth injective orientation-preserving map `f : F → F'` of surfaces, thickened
to `f × id`, carries the class of a curve `C` to the class of the image curve `f '' C`. -/
theorem map_curveClass [T2Space F'] [T2Space F] (o : Manifold.Orientation I F)
    (o' : Manifold.Orientation I' F')
    (R : Type*) [CommRing R] (A : Rˣ) {f : F → F'} (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (ho : o.Preserves o' f) {C : Set F}
    (hC : ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1) :
    SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id)
      (curveClass o R A C) = curveClass o' R A (f '' C) := by
  have hint := forall_isInteriorPoint_of_exists_framedLink hC
  have hint' : ∀ y ∈ f '' C, I'.IsInteriorPoint y := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB, -⟩ := ho x
    refine (hf.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (fun v => ⟨B.symm v, ?_⟩) (hint x hx)
    rw [← hB, LinearEquiv.apply_symm_apply]
  rw [curveClass_of_forall_isInteriorPoint o R A hint,
    curveClass_of_forall_isInteriorPoint o' R A hint']
  exact SkeinAlgebra.map_mk_ofSet_prod o o' R A hf hinj ho hC

end Map

section Plane

/-- A real example: in the plane with its standard orientation, the band over the round circle
of radius `3/2` is a framed link of the thickened plane, and the class of the circle is the
class of this framed link. -/
theorem exists_framedLink_circle (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ),
      (L : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
        curveClass (Manifold.Orientation.euclidean 2) R A
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)) =
          SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R A L := by
  have hbij : ∀ x : EuclideanSpace ℝ (Fin 2), Function.Bijective
      (mfderiv (𝓡 2) (𝓡 2) (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x) := by
    intro x
    rw [mfderiv_id]
    exact Function.bijective_id
  obtain ⟨m, β, hβ, hset⟩ := SkeinModule.exists_isBandFamily_circle_chart
    (I := 𝓡 2) (ψ := id) contMDiff_id hbij (Set.injOn_id _)
  rw [Set.image_id] at hset
  exact ⟨⟨_, m, β, hβ, hset⟩, rfl, curveClass_eq_mk _ R A rfl⟩

/-- The value on the round circle of the plane, which bounds a disc: `-(A² + A⁻²)`. -/
theorem curveClass_circle (R : Type*) [CommRing R] (A : Rˣ) :
    curveClass (Manifold.Orientation.euclidean 2) R A
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        (1 : SkeinModule (thickenedOrientation (Manifold.Orientation.euclidean 2)) R A)) := by
  have hbij : ∀ x : EuclideanSpace ℝ (Fin 2), Function.Bijective
      (mfderiv (𝓡 2) (𝓡 2) (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x) := by
    intro x
    rw [mfderiv_id]
    exact Function.bijective_id
  have h := curveClass_circle_chart (Manifold.Orientation.euclidean 2) R A
    (ψ := id) contMDiff_id hbij (Set.injOn_id _)
  rwa [Set.image_id] at h

/-- A value over the integers modulo `17`: for the unit `A = 2` one has `A² + A⁻² = 4 + 13 = 0`,
so the round circle of the plane, which bounds a disc, has class `0`. -/
theorem curveClass_circle_zmod (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) = 2) :
    curveClass (Manifold.Orientation.euclidean 2) (ZMod 17) A
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)) = 0 := by
  have hinv : ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) = 9 := by
    have h1 : (A : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) = 1 := A.mul_inv
    rw [hA] at h1
    have h2 : ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) = 9 * (2 * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17)) := by
      rw [← mul_assoc]
      have h3 : (9 * 2 : ZMod 17) = 1 := by decide
      rw [h3, one_mul]
    rw [h2, h1, mul_one]
  rw [curveClass_circle, hA, hinv]
  have h0 : (2 * 2 + 9 * 9 : ZMod 17) = 0 := by decide
  rw [h0, zero_smul, neg_zero]

/-- A value on a system of two curves: the round circles of radius `3/2` of the plane around the
origin and around a point `c` at distance more than `3` from the origin are disjoint and bound
discs, and together they have the class `(A² + A⁻²)²`. -/
theorem curveClass_two_circles (R : Type*) [CommRing R] (A : Rˣ)
    (c : EuclideanSpace ℝ (Fin 2)) (hc : 3 < ‖c‖) :
    curveClass (Manifold.Orientation.euclidean 2) R A
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) ∪ Metric.sphere c (3 / 2)) =
      (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        (1 : SkeinModule (thickenedOrientation (Manifold.Orientation.euclidean 2)) R A) := by
  haveI : T2Space (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have hψ : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun y : EuclideanSpace ℝ (Fin 2) => y + c) :=
    contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
  have hbij : ∀ x : EuclideanSpace ℝ (Fin 2), Function.Bijective
      (mfderiv (𝓡 2) (𝓡 2) (fun y : EuclideanSpace ℝ (Fin 2) => y + c) x) := by
    intro x
    rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
    exact Function.bijective_id
  have hinj : Set.InjOn (fun y : EuclideanSpace ℝ (Fin 2) => y + c) {x | ∀ k, |x k| ≤ 3} :=
    (add_left_injective c).injOn
  have himg : (fun y : EuclideanSpace ℝ (Fin 2) => y + c) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) = Metric.sphere c (3 / 2) := by
    ext x
    simp only [Set.mem_image, mem_sphere_iff_norm, sub_zero]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [add_sub_cancel_right]
    · intro hx
      exact ⟨x - c, hx, sub_add_cancel x c⟩
  have hd : Disjoint (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2))
      (Metric.sphere c (3 / 2)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_sphere_iff_norm] at hx hx'
    rw [sub_zero] at hx
    have h3 : ‖c‖ ≤ ‖x‖ + ‖x - c‖ := by
      have h4 := norm_sub_le x (x - c)
      rwa [sub_sub_cancel] at h4
    linarith
  have hc' := curveClass_circle_chart (Manifold.Orientation.euclidean 2) R A hψ hbij hinj
  rw [himg] at hc'
  obtain ⟨L₁, hL₁, -⟩ := exists_framedLink_circle R A
  obtain ⟨m, β, hβ, hset⟩ := SkeinModule.exists_isBandFamily_circle_chart (I := 𝓡 2) hψ hbij hinj
  rw [himg] at hset
  rw [curveClass_union _ R A ⟨L₁, hL₁⟩ ⟨⟨_, m, β, hβ, hset⟩, rfl⟩ hd, curveClass_circle, hc',
    neg_mul_neg, smul_mul_smul_comm, mul_one]

/-- The empty system of curves of the plane has class `1` over the integers modulo `17`. -/
theorem curveClass_empty_plane (A : (ZMod 17)ˣ) :
    curveClass (Manifold.Orientation.euclidean 2) (ZMod 17) A
      (∅ : Set (EuclideanSpace ℝ (Fin 2))) = 1 :=
  curveClass_empty _ _ _

/-- An instance of the rule that curves are closed: a straight line of the plane is not a
closed curve, and its class is the unit. -/
theorem curveClass_line_plane (R : Type*) [CommRing R] (A : Rˣ) :
    curveClass (Manifold.Orientation.euclidean 2) R A
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} = 1 := by
  refine curveClass_eq_one_of_not_isCompact _ R A fun hc => ?_
  obtain ⟨r, hr⟩ := hc.isBounded.exists_norm_le
  have hmem : (EuclideanSpace.single (0 : Fin 2) (|r| + 1) : EuclideanSpace ℝ (Fin 2)) ∈
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} := by
    simp
  have h := hr _ hmem
  rw [PiLp.norm_single, Real.norm_eq_abs] at h
  have h1 := le_abs_self r
  have h2 : |(|r| + 1)| = |r| + 1 := abs_of_nonneg (by positivity)
  linarith

end Plane

section HalfPlane

/-- The boundary line of the closed half-plane is not a closed curve: it meets the boundary
and, not being compact, it is not a link, so it is not pushed and its class is the unit, for
every orientation of the half-plane. -/
theorem curveClass_boundary_halfPlane (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (R : Type*) [CommRing R] (A : Rˣ) :
    curveClass o R A {x : EuclideanHalfSpace 2 | x.1 0 = 0} = 1 := by
  refine curveClass_eq_one_of_not_isCompact o R A fun hc => ?_
  have hcont : Continuous fun x : EuclideanHalfSpace 2 => x.1 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  obtain ⟨r, hr⟩ := (hc.image hcont).bddAbove
  have h0 : (0 : ℝ) ≤
      (EuclideanSpace.single (1 : Fin 2) (|r| + 1) : EuclideanSpace ℝ (Fin 2)) 0 := by
    simp
  have h := hr ⟨⟨EuclideanSpace.single (1 : Fin 2) (|r| + 1), h0⟩, by simp, rfl⟩
  have h1 := le_abs_self r
  simp at h
  linarith

end HalfPlane

section HalfCylinder

/-- A real inward push on a surface with boundary: on the half-cylinder `[0, ∞) × S¹` the maps
`(t, z) ↦ (t + s u, z)`, with `s` a smooth step from `0` to `1`, push every subset into the
interior. -/
theorem isInwardPush_halfCylinderPush (C : Set (EuclideanHalfSpace 1 × Circle)) :
    IsInwardPush ((𝓡∂ 1).prod (𝓡 1)) C halfCylinderPush :=
  ⟨contMDiff_halfCylinderPush, halfCylinderPush_zero,
    fun u hu => ⟨injective_halfCylinderPush u, injective_mfderiv_halfCylinderPush u, fun x hx => by
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0, halfCylinderPush_zero]
        exact hx
      · exact isInteriorPoint_halfCylinderPush h0 x⟩,
    fun _ hu x _ => isInteriorPoint_halfCylinderPush hu.1 x⟩

/-- Standing still is not an inward push of the boundary circle of the half-cylinder. -/
theorem not_isInwardPush_id_halfCylinder :
    ¬ IsInwardPush ((𝓡∂ 1).prod (𝓡 1))
      {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 0}
      (fun (_ : ℝ) (x : EuclideanHalfSpace 1 × Circle) => x) := by
  intro h
  have hi := Skein.isInwardPush_id_iff.1 h (halfLineMk 0, 1) (by simp)
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    isBoundaryPoint_halfCylinder_iff] at hi
  exact hi (by simp)

/-- The inward copy of the boundary circle of the half-cylinder lies in the interior: it is not
the boundary circle. -/
theorem isInteriorPoint_of_mem_inwardCopy_halfCylinder {p : EuclideanHalfSpace 1 × Circle}
    (hp : p ∈ inwardCopy ((𝓡∂ 1).prod (𝓡 1))
      {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 0}) :
    0 < halfLineCoord p.1 := by
  rw [← carrier_halfCylinderCircle le_rfl] at hp
  have hi := isInteriorPoint_of_mem_inwardCopy (halfCylinderCircle 0)
    ⟨_, isInwardPush_halfCylinderPush _⟩ hp
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    isBoundaryPoint_halfCylinder_iff] at hi
  exact lt_of_le_of_ne (halfLineCoord_nonneg p.1) (Ne.symm hi)

variable (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle))
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **A boundary curve has the class of the parallel curve in the interior.**  On the
half-cylinder `[0, ∞) × S¹`, the class of the boundary circle `{0} × S¹` is the class of the
level circle `{1} × S¹`, which lies in the interior. -/
theorem curveClass_halfCylinder_boundary :
    curveClass o R A {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 0} =
      curveClass o R A {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 1} := by
  have h := curveClass_eq_curveClass_image o R A (halfCylinderCircle 0)
    (isInwardPush_halfCylinderPush _)
  rwa [carrier_halfCylinderCircle le_rfl, image_halfCylinderPush_one le_rfl, zero_add] at h

/-- The class of the boundary circle of the half-cylinder is the class of the vertical framed
link over the level circle `{1} × S¹`. -/
theorem curveClass_halfCylinder_boundary_eq_mk :
    curveClass o R A {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 0} =
      SkeinModule.mk (thickenedOrientation o) R A
        (FramedLink.ofSet (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
          ({p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 1} ×ˢ
            Set.Icc (-1 : ℝ) 1)) := by
  rw [curveClass_halfCylinder_boundary]
  refine curveClass_of_forall_isInteriorPoint o R A fun p hp => ?_
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_halfCylinder_iff,
    show halfLineCoord p.1 = 1 from hp]
  exact one_ne_zero

/-- **The class of a boundary curve is not the unit.**  When `A + A⁻¹ = 1` and `2 ≠ 0` in the
ring of coefficients, the class of the boundary circle of the half-cylinder is not the unit of
the skein algebra: a curve on the boundary does not get the class of the empty link. -/
theorem curveClass_halfCylinder_boundary_ne_one (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h2 : (2 : R) ≠ 0) :
    curveClass o R A {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 0} ≠ 1 := by
  rw [curveClass_halfCylinder_boundary_eq_mk, SkeinAlgebra.one_def]
  exact mk_ofSet_halfCylinder_level_ne_mk_empty (thickenedOrientation o) A hA h2 one_pos

/-- The same over the integers modulo `7` at `A = 3`, for the product of the standard
orientations of the half line and of the circle. -/
theorem curveClass_halfCylinder_boundary_ne_one_zmod :
    curveClass (BordismB.halfLine.prod Surface.circleOrientation) (ZMod 7)
        (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
        {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 0} ≠ 1 :=
  curveClass_halfCylinder_boundary_ne_one _ (ZMod 7) _ (by decide) (by decide)

end HalfCylinder

section Torus

/-- A value from the source (the relation `x₁ x₂ = A x₃ + A⁻¹ z` of Bullock and Przytycki for
two curves meeting once), on the torus `Circle × Circle`: the product of the class of the curve
`{(z, 1)}` with the class of the curve `{(1, z)}`, which crosses it once, is `A` times the class
of the diagonal `{(z, z)}` plus `A⁻¹` times the class of the antidiagonal `{(z, z⁻¹)}`. -/
theorem curveClass_torus_mul (R : Type*) [CommRing R] (A : Rˣ) :
    curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, (1 : Circle))) *
        curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => ((1 : Circle), z)) =
      (A : R) • curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, z)) +
        ((A⁻¹ : Rˣ) : R) •
          curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, z⁻¹)) := by
  have h := curveClass_torusCurve_mul_of_det_eq_one R A (p := 1) (q := 0) (r := 0) (s := 1)
    (by norm_num)
  simpa [torusCurve] using h

/-- The same two curves multiplied in the other order: the coefficients `A` and `A⁻¹` are
exchanged.  The product is not commutative in general, and the first factor lies above. -/
theorem curveClass_torus_mul_swap (R : Type*) [CommRing R] (A : Rˣ) :
    curveClass Surface.torusOrientation R A (Set.range fun z : Circle => ((1 : Circle), z)) *
        curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => (z, (1 : Circle))) =
      (A : R) • curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, z⁻¹)) +
        ((A⁻¹ : Rˣ) : R) •
          curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, z)) := by
  have h := curveClass_torusCurve_mul_of_det_eq_one R A (p := 0) (q := 1) (r := -1) (s := 0)
    (by norm_num)
  have h1 : (Set.range fun z : Circle => (z⁻¹, (1 : Circle))) =
      Set.range fun z : Circle => (z, (1 : Circle)) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  have h2 : (Set.range fun z : Circle => (z⁻¹, z)) = Set.range fun z : Circle => (z, z⁻¹) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  simp only [torusCurve, zpow_zero, zpow_one, zpow_neg, zero_add, add_zero, sub_neg_eq_add,
    sub_zero] at h
  rw [h1, h2] at h
  exact h

/-- A second value from the source (the relation `z x₃ = A² x₁² + A⁻² x₂² - A² - A⁻² + ∂` of
Bullock and Przytycki, in the closed torus, where the boundary curve `∂` bounds a disc and is
`-(A² + A⁻²)`): the antidiagonal and the diagonal cross twice, and the product of their classes
is `A² ([(z, 1)]² - 2) + A⁻² ([(1, z)]² - 2)`. -/
theorem curveClass_torus_mul_two_crossings (R : Type*) [CommRing R] (A : Rˣ) :
    curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, z⁻¹)) *
        curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, z)) =
      ((A : R) ^ 2) •
          (curveClass Surface.torusOrientation R A
            (Set.range fun z : Circle => (z, (1 : Circle))) ^ 2 - 2) +
        (((A⁻¹ : Rˣ) : R) ^ 2) •
          (curveClass Surface.torusOrientation R A
            (Set.range fun z : Circle => ((1 : Circle), z)) ^ 2 - 2) := by
  have h := curveClass_torusCurve_add_mul_sub_of_det_eq_one R A (p := 0) (q := 1) (r := -1)
    (s := 0) (by norm_num)
  have e1 : ((A ^ (2 : ℤ) : Rˣ) : R) = (A : R) ^ 2 := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val]
  have e2 : ((A ^ (-2 : ℤ) : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [e1, e2] at h
  have h1 : (Set.range fun z : Circle => (z⁻¹, (1 : Circle))) =
      Set.range fun z : Circle => (z, (1 : Circle)) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  have h2 : (Set.range fun z : Circle => (z⁻¹, z)) = Set.range fun z : Circle => (z, z⁻¹) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  simp only [torusCurve, zpow_zero, zpow_one, zpow_neg, zero_add, add_zero, sub_neg_eq_add,
    sub_zero] at h
  rw [h1, h2] at h
  rw [h, add_comm]

/-- The first relation of the presentation of Bullock and Przytycki, on the torus
`Circle × Circle`: for the curves `x₁ = {(z, 1)}`, `x₂ = {(1, z)}` and `x₃ = {(z, z)}`, which
cross one another once, the deformed commutator `A x₁ x₂ - A⁻¹ x₂ x₁` is `(A² - A⁻²) x₃`. -/
theorem curveClass_torus_deformed_commutator (R : Type*) [CommRing R] (A : Rˣ) :
    (A : R) • (curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => (z, (1 : Circle))) *
        curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => ((1 : Circle), z))) -
      ((A⁻¹ : Rˣ) : R) • (curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => ((1 : Circle), z)) *
        curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => (z, (1 : Circle)))) =
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
      curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, z)) := by
  rw [curveClass_torus_mul, curveClass_torus_mul_swap, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, A.mul_inv, A.inv_mul, sub_smul, pow_two, pow_two]
  abel

/-- The second relation, with the indices moved cyclically: `A x₂ x₃ - A⁻¹ x₃ x₂` is
`(A² - A⁻²) x₁`. -/
theorem curveClass_torus_deformed_commutator_snd (R : Type*) [CommRing R] (A : Rˣ) :
    (A : R) • (curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => ((1 : Circle), z)) *
        curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, z))) -
      ((A⁻¹ : Rˣ) : R) • (curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => (z, z)) *
        curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => ((1 : Circle), z))) =
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
      curveClass Surface.torusOrientation R A
        (Set.range fun z : Circle => (z, (1 : Circle))) := by
  have s10 : torusCurve 1 0 = Set.range fun z : Circle => (z, (1 : Circle)) := by
    simp [torusCurve]
  have s01 : torusCurve 0 1 = Set.range fun z : Circle => ((1 : Circle), z) := by
    simp [torusCurve]
  have s11 : torusCurve 1 1 = Set.range fun z : Circle => (z, z) := by
    simp [torusCurve]
  have sneg : ∀ p q : ℤ, torusCurve (-p) (-q) = torusCurve p q := by
    intro p q
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  have h23 := curveClass_torusCurve_mul_of_det_eq_one R A (p := 0) (q := 1) (r := -1) (s := -1)
    (by norm_num)
  have h32 := curveClass_torusCurve_mul_of_det_eq_one R A (p := 1) (q := 1) (r := 0) (s := 1)
    (by norm_num)
  have a1 : torusCurve (0 + -1) (1 + -1) = Set.range fun z : Circle => (z, (1 : Circle)) := by
    have := sneg 1 0
    norm_num at this ⊢
    rw [this, s10]
  have a2 : torusCurve (0 - -1) (1 - -1) = torusCurve (1 + 0) (1 + 1) := by norm_num
  have a3 : torusCurve (1 - 0) (1 - 1) = Set.range fun z : Circle => (z, (1 : Circle)) := by
    norm_num
    exact s10
  rw [sneg 1 1, s01, s11, a1, a2] at h23
  rw [s01, s11, a3] at h32
  rw [h23, h32, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, A.mul_inv,
    A.inv_mul, sub_smul, pow_two, pow_two]
  abel

/-- The third relation: `A x₃ x₁ - A⁻¹ x₁ x₃` is `(A² - A⁻²) x₂`. -/
theorem curveClass_torus_deformed_commutator_thd (R : Type*) [CommRing R] (A : Rˣ) :
    (A : R) • (curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, z)) *
        curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => (z, (1 : Circle)))) -
      ((A⁻¹ : Rˣ) : R) • (curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => (z, (1 : Circle))) *
        curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, z))) =
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
      curveClass Surface.torusOrientation R A
        (Set.range fun z : Circle => ((1 : Circle), z)) := by
  have s10 : torusCurve 1 0 = Set.range fun z : Circle => (z, (1 : Circle)) := by
    simp [torusCurve]
  have s01 : torusCurve 0 1 = Set.range fun z : Circle => ((1 : Circle), z) := by
    simp [torusCurve]
  have s11 : torusCurve 1 1 = Set.range fun z : Circle => (z, z) := by
    simp [torusCurve]
  have sneg : ∀ p q : ℤ, torusCurve (-p) (-q) = torusCurve p q := by
    intro p q
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  have h31 := curveClass_torusCurve_mul_of_det_eq_one R A (p := 1) (q := 1) (r := -1) (s := 0)
    (by norm_num)
  have h13 := curveClass_torusCurve_mul_of_det_eq_one R A (p := 1) (q := 0) (r := 1) (s := 1)
    (by norm_num)
  have b1 : torusCurve (1 + -1) (1 + 0) = Set.range fun z : Circle => ((1 : Circle), z) := by
    norm_num
    exact s01
  have b2 : torusCurve (1 - -1) (1 - 0) = torusCurve (1 + 1) (0 + 1) := by norm_num
  have b3 : torusCurve (1 - 1) (0 - 1) = Set.range fun z : Circle => ((1 : Circle), z) := by
    have := sneg 0 1
    norm_num at this ⊢
    rw [this, s01]
  have b4 : torusCurve (-1) 0 = Set.range fun z : Circle => (z, (1 : Circle)) := by
    have := sneg 1 0
    norm_num at this
    rw [this, s10]
  rw [b4, s11, b1, b2] at h31
  rw [s10, s11, b3] at h13
  rw [h31, h13, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, A.mul_inv,
    A.inv_mul, sub_smul, pow_two, pow_two]
  abel

/-- At `A = -1` the product is commutative: the two curves `{(z, 1)}` and `{(1, z)}` of the
torus, which cross once, have commuting classes. -/
theorem curveClass_torus_mul_comm_of_neg_one (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) = -1) :
    curveClass Surface.torusOrientation R A (Set.range fun z : Circle => (z, (1 : Circle))) *
        curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => ((1 : Circle), z)) =
      curveClass Surface.torusOrientation R A (Set.range fun z : Circle => ((1 : Circle), z)) *
        curveClass Surface.torusOrientation R A
          (Set.range fun z : Circle => (z, (1 : Circle))) := by
  have hinv : ((A⁻¹ : Rˣ) : R) = -1 := by
    have h1 : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
    rw [hA, neg_one_mul, neg_eq_iff_eq_neg] at h1
    exact h1
  rw [curveClass_torus_mul, curveClass_torus_mul_swap, hA, hinv, add_comm]

end Torus

section PuncturedTorus

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- A relation from the source (equation (2.1) of Bullock and Przytycki), on the once-punctured
torus, for any two curves `K₁`, `K₂` that cross once: there are two curves `K₃`, `K₄`, each
crossing `K₁` once and `K₂` once and not isotopic to one another, such that the product of the
classes of `K₁` and `K₂` is `A` times the class of `K₃` plus `A⁻¹` times the class of `K₄`.
Moreover the classes of `K₁`, `K₂`, `K₃` generate the skein algebra of the once-punctured
torus. -/
theorem curveClass_puncturedTorus_mul
    (K₁ K₂ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1)
    (h : Surface.CrossOnce K₁.carrier K₂.carrier) :
    ∃ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
      Surface.CrossOnce K₃.carrier K₁.carrier ∧ Surface.CrossOnce K₃.carrier K₂.carrier ∧
      Surface.CrossOnce K₄.carrier K₁.carrier ∧ Surface.CrossOnce K₄.carrier K₂.carrier ∧
      ¬ Surface.IsotopicB K₃.carrier K₄.carrier ∧
      curveClass o' R A K₁.carrier * curveClass o' R A K₂.carrier =
        (A : R) • curveClass o' R A K₃.carrier +
          ((A⁻¹ : Rˣ) : R) • curveClass o' R A K₄.carrier ∧
      Algebra.adjoin R {curveClass o' R A K₁.carrier, curveClass o' R A K₂.carrier,
        curveClass o' R A K₃.carrier} = ⊤ := by
  obtain ⟨o, -, ho⟩ := Punctured.exists_orientation_preserves_val o'
  obtain ⟨K₃, K₄, h31, h32, h41, h42, hni, -, x₃, x₄, rfl, rfl, hprod, hgen, -, -⟩ :=
    Punctured.exists_capping_link o' R A ho K₁ K₂ h _ _ rfl rfl
  exact ⟨K₃, K₄, h31, h32, h41, h42, hni, hprod, hgen⟩

/-- The relations of the presentation of Bullock and Przytycki, on the once-punctured torus: for
any two curves `K₁`, `K₂` that cross once there is a curve `K₃` crossing each of them once such
that the classes `x 0`, `x 1`, `x 2` of `K₁`, `K₂`, `K₃` satisfy
`A xᵢ xᵢ₊₁ - A⁻¹ xᵢ₊₁ xᵢ = (A² - A⁻²) xᵢ₊₂` for the three indices `i` modulo three. -/
theorem curveClass_puncturedTorus_deformed_commutators
    (K₁ K₂ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1)
    (h : Surface.CrossOnce K₁.carrier K₂.carrier) :
    ∃ (K₃ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1)
      (x : Fin 3 → SkeinModule (thickenedOrientation o') R A),
      Surface.CrossOnce K₃.carrier K₁.carrier ∧ Surface.CrossOnce K₃.carrier K₂.carrier ∧
      x 0 = curveClass o' R A K₁.carrier ∧ x 1 = curveClass o' R A K₂.carrier ∧
      x 2 = curveClass o' R A K₃.carrier ∧
      ∀ i : Fin 3, (A : R) • (x i * x (i + 1)) - ((A⁻¹ : Rˣ) : R) • (x (i + 1) * x i) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • x (i + 2) := by
  obtain ⟨K₃, h1, h2, r1, r2, r3⟩ := Punctured.exists_link_deformed_commutators o' R A K₁ K₂ h
  refine ⟨K₃, ![curveClass o' R A K₁.carrier, curveClass o' R A K₂.carrier,
    curveClass o' R A K₃.carrier], h1, h2, rfl, rfl, rfl, fun i => ?_⟩
  fin_cases i
  · exact r1
  · exact r2
  · exact r3

/-- The loop round the puncture, with a value from the source: the once-punctured torus has a
peripheral loop, a smooth simple closed curve going once round the puncture, whose class
commutes with every element of the skein algebra, is sent to the scalar `-(A² + A⁻²)` by the map
of skein algebras that fills the puncture (induced by the inclusion into the torus, for every
orientation of the torus that the inclusion preserves), and is itself no scalar: its powers are
linearly independent. -/
theorem exists_peripheralLoop_curveClass :
    ∃ K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
      Surface.IsPeripheralLoop K.carrier ∧
      (∀ x, curveClass o' R A K.carrier * x = x * curveClass o' R A K.carrier) ∧
      (∀ o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
        o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle) →
        SkeinModule.map (thickenedOrientation o') (thickenedOrientation o) R A
            (Prod.map Subtype.val id) (curveClass o' R A K.carrier) =
          -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
            (1 : SkeinModule (thickenedOrientation o) R A))) ∧
      LinearIndependent R (fun m : ℕ => curveClass o' R A K.carrier ^ m) := by
  obtain ⟨K, -, hK⟩ := Punctured.isPLoop_punctureLoop.exists_link
  have hcl : curveClass o' R A K.carrier = Punctured.punctureClass o' R A :=
    congrArg (curveClass o' R A) hK
  refine ⟨K, hK ▸ Punctured.isPeripheralLoop_pSet_punctureLoop, fun x => ?_, fun o ho => ?_, ?_⟩
  · rw [hcl]
    exact ((Subalgebra.mem_center_iff.1 (Punctured.punctureClass_mem_center o' R A)) x).symm
  · rw [hcl]
    have h := Punctured.mapAlgHom_val_punctureClass o' R A ho
    rw [← pow_two, ← pow_two] at h
    exact h
  · rw [hcl]
    have h := (Punctured.linearIndependent_mono o' R A).comp
      (fun m : ℕ => ((m, none) : ℕ × Option (ℕ × Punctured.Slope)))
      (fun a b hab => by simpa using hab)
    convert h using 1
    funext m
    simp [Punctured.mono, Punctured.slopeBasis]

end PuncturedTorus

section Essential

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
  [Nontrivial R] (A : Rˣ)

/-- **Curves are taken up to isotopy, and no further.**  On a surface, with boundary or not,
over a nontrivial ring: two smooth simple closed curves, neither of which bounds a disc, have the
same class in the skein algebra exactly when an isotopy of the surface carries one onto the
other. -/
theorem curveClass_eq_iff_smoothIsotopic {S S' : Set F}
    (hS : Surface.IsSmoothSimpleClosedCurve S) (hd : ¬ Surface.BoundsSmoothDisk S)
    (hS' : Surface.IsSmoothSimpleClosedCurve S') (hd' : ¬ Surface.BoundsSmoothDisk S') :
    curveClass o R A S = curveClass o R A S' ↔ Surface.SmoothIsotopic S S' :=
  ThreadedDiagram.curveClass_eq_iff_smoothIsotopic o R A hS hd hS' hd'

/-- The class of a smooth simple closed curve that bounds no disc satisfies no polynomial
equation over a nontrivial ring of coefficients: it is transcendental, so that the unit and the
powers of the class are linearly independent. -/
theorem transcendental_curveClass {S : Set F} (hS : Surface.IsSmoothSimpleClosedCurve S)
    (hd : ¬ Surface.BoundsSmoothDisk S) : Transcendental R (curveClass o R A S) :=
  transcendental_iff_injective.2 (ThreadedDiagram.aeval_curveClass_injective o R A hS hd)

end Essential

end Skein.CurveClassSanity
