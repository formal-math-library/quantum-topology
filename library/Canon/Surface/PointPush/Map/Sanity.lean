/-
Tests for the point-pushing map.
-/
import Canon.Surface.PointPush.Map
import Canon.Surface.PointPush.Sanity
import Canon.Lemmas.Manifold.InteriorPath

/-!
# Tests for `Surface.Mod.pointPush`

The general tests are stated for a finite-dimensional Hausdorff manifold `S`, with or without
boundary, with an orientation `o` and an interior point `x₀`.  They rest on the tests of the
relation `Surface.Mod.IsPointPush`; among these, `isPointPush_iff_of_mem_boundary` shows that a
point of the boundary cannot be pushed, which is why the map is defined at interior points.

* A mapping class is a point push along a class, in the sense of the relation
  `Surface.Mod.IsPointPush`, exactly when it is the class of a diffeomorphism that pushes the
  marked point along the class (`isPointPush_iff_exists_isPushAlong`).  The identity pushes the
  marked point along the trivial class (`isPushAlong_one_one`), and at a point of the boundary
  no other class is pushed along (`eq_one_of_isPushAlong_of_mem_boundary`).
* The value of the map at a class does not depend on the diffeomorphism chosen in its
  definition: it is the class of every diffeomorphism that pushes the marked point along the
  class (`mk_eq_pointPush_of_isPushAlong`), and every diffeomorphism in it pushes the marked
  point along the class (`isPushAlong_of_mk_eq_pointPush`).
* The value of the map at a class is a point push along the class (`isPointPush_pointPush`),
  and the relation characterises the map (`isPointPush_iff`).
* The map is a homomorphism (`pointPush_one`, `pointPush_mul`, `pointPush_inv`), for the
  product of the fundamental group in which `γ' * γ` is the class of a loop of class `γ`
  followed by a loop of class `γ'`.
* The image of the map is the kernel of the map forgetting the marked point
  (`exists_pointPush_eq_mk_iff`); more generally two mapping classes differ by a value of the
  map exactly when their diffeomorphisms are isotopic once the marked point may move
  (`exists_pointPush_mul_eq_iff`), and on a path-connected manifold every diffeomorphism is
  isotopic to one fixing the marked point
  (`exists_mem_diffeoGroup_singleton_smoothIsotopicThrough`): the Birman sequence is exact in
  the middle and on the right.
* The value at `γ` acts on the fundamental group as the conjugation `a ↦ γ * a * γ⁻¹`
  (`mapOfEq_eq_conj_of_pointPush_eq`), so the kernel of the map lies in the centre
  (`mem_center_of_pointPush_eq_one`) and the map is injective when the centre is trivial
  (`pointPush_injective_of_center_eq_bot`).
* On the plane without two points, a sphere with three punctures, the map is injective
  (`pointPush_pants_injective`), its value at the loop around one puncture is not the identity
  class (`pointPush_pantsLoopZero_ne_one`) and its values at the loops around the two punctures
  do not commute (`not_commute_pointPush_pantsLoop`).
* On the closed surface of genus `g ≥ 2` the value at the loop around the first hole is not the
  identity class (`pointPush_standardLoopZero_ne_one`) and the values at the loops around the
  first two holes do not commute (`not_commute_pointPush_standardLoop`).
* On the torus the map is trivial (`pointPush_torus`), and the class of the cat map is not a
  value of it (`pointPush_ne_mk_catMatrix`).
* On the closed disc, a surface with boundary, the map is trivial at every point of the open
  disc (`pointPush_closedDisc`).
* On the closed disc without two interior points, a surface with a boundary circle and two
  punctures, the value at the loop from the centre around a puncture is not the identity class
  (`pointPush_discLoopZero_ne_one`), and the values at the loops around the two punctures do
  not commute (`not_commute_pointPush_discLoop`).
-/

namespace Surface.PointPushMapSanity

open scoped Manifold ContDiff
open Surface.PointPushSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (x₀ : S) (hx₀ : I.IsInteriorPoint x₀)

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The relation `Surface.Mod.IsPointPush` and the diffeomorphisms of `Surface.IsPushAlong` say
the same: a mapping class is a point push along `γ` exactly when it is the class of a
diffeomorphism that pushes the marked point along `γ`. -/
theorem isPointPush_iff_exists_isPushAlong {γ : FundamentalGroup S x₀} {φ : Mod o {x₀}} :
    Mod.IsPointPush o x₀ γ φ ↔
      ∃ f : diffeoGroup o {x₀}, IsPushAlong o x₀ γ f ∧ QuotientGroup.mk f = φ := by
  constructor
  · rintro ⟨F, hF, hFs, hF0, h1, q, hq, hφ, hγ⟩
    exact ⟨⟨F 1, h1⟩, ⟨F, hF, hFs, hF0, rfl, q, hq, hγ⟩, hφ⟩
  · rintro ⟨f, ⟨F, hF, hFs, hF0, hF1, q, hq, hγ⟩, rfl⟩
    exact ⟨F, hF, hFs, hF0, hF1 ▸ f.2, q, hq, congrArg QuotientGroup.mk (Subtype.ext hF1), hγ⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The identity pushes the marked point along the trivial class, by the constant isotopy. -/
theorem isPushAlong_one_one : IsPushAlong o x₀ 1 1 :=
  ⟨fun _ => 1, fun _ => one_mem _, contMDiff_snd, rfl, rfl, Path.refl x₀, fun _ => rfl, rfl⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A point of the boundary cannot be pushed: the diffeomorphisms fix the boundary, so at a
boundary point a diffeomorphism pushes the marked point along the trivial class only. -/
theorem eq_one_of_isPushAlong_of_mem_boundary (hb : x₀ ∈ I.boundary S)
    {γ : FundamentalGroup S x₀} {f : diffeoGroup o {x₀}} (h : IsPushAlong o x₀ γ f) : γ = 1 :=
  ((isPointPush_iff_of_mem_boundary o x₀ hb).1
    ((isPointPush_iff_exists_isPushAlong o x₀).2 ⟨f, h, rfl⟩)).1

/-- The value of `Surface.Mod.pointPush` does not depend on the diffeomorphism chosen in its
definition: it is the mapping class of every diffeomorphism that pushes the marked point along
the class. -/
theorem mk_eq_pointPush_of_isPushAlong {γ : FundamentalGroup S x₀} {f : diffeoGroup o {x₀}}
    (h : IsPushAlong o x₀ γ f) : QuotientGroup.mk f = Mod.pointPush o x₀ hx₀ γ :=
  isPointPush_unique o x₀ hx₀ ((isPointPush_iff_exists_isPushAlong o x₀).2 ⟨f, h, rfl⟩)
    ((isPointPush_iff_exists_isPushAlong o x₀).2
      ⟨_, (exists_isPushAlong o hx₀ γ).choose_spec, rfl⟩)

/-- Every diffeomorphism in the mapping class `Surface.Mod.pointPush o x₀ hx₀ γ` pushes the
marked point along `γ`: an isotopy that fixes the marked point can be run after an isotopy that
pushes it along `γ`. -/
theorem isPushAlong_of_mk_eq_pointPush {γ : FundamentalGroup S x₀} {f : diffeoGroup o {x₀}}
    (h : QuotientGroup.mk f = Mod.pointPush o x₀ hx₀ γ) : IsPushAlong o x₀ γ f := by
  obtain ⟨g, hg, hfg⟩ : ∃ g : diffeoGroup o {x₀}, IsPushAlong o x₀ γ g ∧
      SmoothIsotopicThrough I (diffeoGroup o {x₀}) (g : S ≃ₜ S) f :=
    ⟨_, (exists_isPushAlong o hx₀ γ).choose_spec, (Mod.mk_eq_mk_iff.1 h).symm⟩
  obtain ⟨F, hF, hFs, hF0, hF1, q, hq, hγ⟩ := hg
  obtain ⟨M, hM, hMs, hM0, hM1⟩ := hfg
  have hg0 : (g : S ≃ₜ S) ∈ diffeoGroup o ∅ := mem_diffeoGroup_empty_of_mem_singleton g.2
  have hL : ∀ t, M t * (g : S ≃ₜ S)⁻¹ ∈ diffeoGroup o ∅ := fun t =>
    mul_mem (mem_diffeoGroup_empty_of_mem_singleton (hM t)) (inv_mem hg0)
  have hLs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun w : ℝ × S => (M w.1 * (g : S ≃ₜ S)⁻¹) w.2) :=
    hMs.comp (contMDiff_fst.prodMk ((contMDiff_symm_of_mem_diffeoGroup hg0).comp contMDiff_snd))
  have hL0 : M 0 * (g : S ≃ₜ S)⁻¹ = 1 := by rw [hM0, mul_inv_cancel]
  have hLx : ∀ t : unitInterval, Path.refl x₀ t = (M t * (g : S ≃ₜ S)⁻¹) x₀ := fun t =>
    (apply_eq_of_mem_diffeoGroup_singleton (mul_mem (hM t) (inv_mem g.2))).symm
  obtain ⟨K, r, hK, hKs, hK0, hK1, hr, hrh⟩ :=
    exists_isotopy_trans o hF hFs hF0 hL hLs hL0 hq hLx
  refine ⟨K, hK, hKs, hK0, ?_, r, hr, ?_⟩
  · rw [hK1, hM1, hF1, inv_mul_cancel_right]
  · rw [← hγ]
    exact FundamentalGroup.fromPath_mk_eq_iff.2 (hrh.trans ⟨Path.Homotopy.transRefl q⟩)

/-- The value of `Surface.Mod.pointPush` at a class is a point push along that class. -/
theorem isPointPush_pointPush (γ : FundamentalGroup S x₀) :
    Mod.IsPointPush o x₀ γ (Mod.pointPush o x₀ hx₀ γ) :=
  (isPointPush_iff_exists_isPushAlong o x₀).2
    ⟨_, (exists_isPushAlong o hx₀ γ).choose_spec, rfl⟩

/-- `Surface.Mod.pointPush` is characterised by the relation: a mapping class is a point push
along `γ` exactly when it is the value at `γ`. -/
theorem isPointPush_iff {γ : FundamentalGroup S x₀} {φ : Mod o {x₀}} :
    Mod.IsPointPush o x₀ γ φ ↔ Mod.pointPush o x₀ hx₀ γ = φ :=
  ⟨fun h => isPointPush_unique o x₀ hx₀ (isPointPush_pointPush o x₀ hx₀ γ) h,
    fun h => h ▸ isPointPush_pointPush o x₀ hx₀ γ⟩

/-- The point push of the trivial class is the identity class. -/
theorem pointPush_one : Mod.pointPush o x₀ hx₀ 1 = 1 :=
  (isPointPush_iff o x₀ hx₀).1 (isPointPush_one_one o x₀)

/-- The point-pushing map is multiplicative, for the product of the fundamental group in which
`γ' * γ` is the class of a loop of class `γ` followed by a loop of class `γ'`. -/
theorem pointPush_mul (γ γ' : FundamentalGroup S x₀) :
    Mod.pointPush o x₀ hx₀ (γ' * γ) = Mod.pointPush o x₀ hx₀ γ' * Mod.pointPush o x₀ hx₀ γ :=
  (isPointPush_iff o x₀ hx₀).1
    (isPointPush_mul o x₀ (isPointPush_pointPush o x₀ hx₀ γ) (isPointPush_pointPush o x₀ hx₀ γ'))

/-- The point push of the inverse class is the inverse mapping class. -/
theorem pointPush_inv (γ : FundamentalGroup S x₀) :
    Mod.pointPush o x₀ hx₀ γ⁻¹ = (Mod.pointPush o x₀ hx₀ γ)⁻¹ :=
  (isPointPush_iff o x₀ hx₀).1 (isPointPush_inv o x₀ (isPointPush_pointPush o x₀ hx₀ γ))

/-- The image of the point-pushing map is the kernel of the map forgetting the marked point: the
mapping class of a diffeomorphism `f` fixing the marked point is a value of
`Surface.Mod.pointPush` exactly when `f` is isotopic to the identity through diffeomorphisms
that may move the marked point. -/
theorem exists_pointPush_eq_mk_iff (f : diffeoGroup o {x₀}) :
    (∃ γ : FundamentalGroup S x₀, Mod.pointPush o x₀ hx₀ γ = QuotientGroup.mk f) ↔
      SmoothIsotopicThrough I (diffeoGroup o ∅) (1 : S ≃ₜ S) f := by
  rw [← exists_isPointPush_mk_iff]
  exact exists_congr fun γ => (isPointPush_iff o x₀ hx₀).symm

/-- The mapping classes of two diffeomorphisms fixing the marked point differ by a point push
exactly when the diffeomorphisms are isotopic through diffeomorphisms that may move the marked
point: the fibres of the map forgetting the marked point are the cosets of the image of the
point-pushing map. -/
theorem exists_pointPush_mul_eq_iff (f f' : diffeoGroup o {x₀}) :
    (∃ γ : FundamentalGroup S x₀,
        Mod.pointPush o x₀ hx₀ γ * QuotientGroup.mk f = QuotientGroup.mk f') ↔
      SmoothIsotopicThrough I (diffeoGroup o ∅) (f : S ≃ₜ S) f' := by
  have hf : (f : S ≃ₜ S) ∈ diffeoGroup o ∅ := mem_diffeoGroup_empty_of_mem_singleton f.2
  have e : ∀ γ : FundamentalGroup S x₀,
      Mod.pointPush o x₀ hx₀ γ * QuotientGroup.mk f = QuotientGroup.mk f' ↔
        Mod.pointPush o x₀ hx₀ γ = QuotientGroup.mk (f' * f⁻¹) := by
    intro γ
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, eq_mul_inv_iff_mul_eq]
  rw [exists_congr e, exists_pointPush_eq_mk_iff]
  constructor
  · intro h
    have h2 := h.mul (SmoothIsotopicThrough.refl hf (contMDiff_of_mem_diffeoGroup hf))
    simpa using h2
  · intro h
    have h2 := h.mul (SmoothIsotopicThrough.refl (inv_mem hf)
      (contMDiff_symm_of_mem_diffeoGroup hf))
    simpa using h2

include hx₀ in
/-- The right end of the Birman exact sequence: on a path-connected manifold every
diffeomorphism is smoothly isotopic to one that fixes the marked interior point, so the map
forgetting the marked point, whose fibres are described by `exists_pointPush_mul_eq_iff`, is
onto the mapping class group of the manifold without marked point. -/
theorem exists_mem_diffeoGroup_singleton_smoothIsotopicThrough [PathConnectedSpace S]
    {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o ∅) :
    ∃ f' ∈ diffeoGroup o {x₀}, SmoothIsotopicThrough I (diffeoGroup o ∅) f f' := by
  obtain ⟨q, hq⟩ := Manifold.exists_path_isInteriorPoint
    (isInteriorPoint_apply_of_mem_diffeoGroup hf hx₀) hx₀
    (PathConnectedSpace.somePath (f x₀) x₀)
  obtain ⟨F, p, hF, hFs, hF0, hp, -⟩ := exists_isotopy_tracking o q hq
  have hx : F 1 (f x₀) = x₀ := by
    have h := hp 1
    rw [p.target] at h
    exact h.symm
  refine ⟨F 1 * f, mem_diffeoGroup_singleton_iff.2 ⟨mul_mem (hF 1) hf, hx⟩,
    fun t => F t * f, fun t => mul_mem (hF t) hf, ?_, ?_, rfl⟩
  · exact hFs.comp (contMDiff_fst.prodMk ((contMDiff_of_mem_diffeoGroup hf).comp contMDiff_snd))
  · show F 0 * f = f
    rw [hF0, one_mul]

/-- A diffeomorphism in the class `Surface.Mod.pointPush o x₀ hx₀ γ` acts on the fundamental
group at the marked point as the conjugation `a ↦ γ * a * γ⁻¹`.  This fixes the direction in
which the point is dragged. -/
theorem mapOfEq_eq_conj_of_pointPush_eq {γ : FundamentalGroup S x₀} (f : diffeoGroup o {x₀})
    (h : Mod.pointPush o x₀ hx₀ γ = QuotientGroup.mk f) (a : FundamentalGroup S x₀) :
    FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
      (apply_eq_of_mem_diffeoGroup_singleton f.2) a = γ * a * γ⁻¹ :=
  mapOfEq_eq_conj_of_isPointPush o x₀ f ((isPointPush_iff o x₀ hx₀).2 h) a

/-- The kernel of the point-pushing map lies in the centre of the fundamental group. -/
theorem mem_center_of_pointPush_eq_one {γ : FundamentalGroup S x₀}
    (h : Mod.pointPush o x₀ hx₀ γ = 1) : γ ∈ Subgroup.center (FundamentalGroup S x₀) :=
  mem_center_of_isPointPush_one o x₀ ((isPointPush_iff o x₀ hx₀).2 h)

/-- When the centre of the fundamental group is trivial, as it is for the surfaces of negative
Euler characteristic, the point-pushing map is injective: the Birman exact sequence is exact
on the left. -/
theorem pointPush_injective_of_center_eq_bot
    (hc : Subgroup.center (FundamentalGroup S x₀) = ⊥) :
    Function.Injective (Mod.pointPush o x₀ hx₀) := fun γ γ' h =>
  eq_of_isPointPush_of_center_eq_bot o x₀ hc (isPointPush_pointPush o x₀ hx₀ γ)
    (h ▸ isPointPush_pointPush o x₀ hx₀ γ')

end General

section Torus

/-- The point-pushing map of the torus is trivial: the translations of the torus undo the motion
of the marked point.  (The fundamental group of the torus is commutative.) -/
theorem pointPush_torus (x₀ : Circle × Circle) (γ : FundamentalGroup (Circle × Circle) x₀) :
    Mod.pointPush torusOrientation x₀ BoundarylessManifold.isInteriorPoint γ = 1 :=
  eq_one_of_isPointPush_torus (isPointPush_pointPush torusOrientation x₀ _ γ)

/-- Not every mapping class is a value of the point-pushing map: on the torus marked at
`(1, 1)` the class of the cat map is not. -/
theorem pointPush_ne_mk_catMatrix (γ : FundamentalGroup (Circle × Circle) (1, 1)) :
    Mod.pointPush torusOrientation ((1 : Circle), (1 : Circle))
        BoundarylessManifold.isInteriorPoint γ ≠
      QuotientGroup.mk ⟨_, catMatrix_mem_diffeoGroup⟩ := fun h =>
  not_isPointPush_catMatrix γ ((isPointPush_iff torusOrientation _ _).2 h)

end Torus

section Pants

open PointPush

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) ↥twicePuncturedPlane)

/-- On the plane without the points `0` and `1`, a surface of negative Euler characteristic,
the point-pushing map at the point `1/2` is injective. -/
theorem pointPush_pants_injective :
    Function.Injective (Mod.pointPush o pantsBase BoundarylessManifold.isInteriorPoint) :=
  pointPush_injective_of_center_eq_bot o pantsBase _ center_pants_eq_bot

/-- A value of the point-pushing map that is not trivial: on the plane without the points `0`
and `1`, dragging the point `1/2` once around the point `0` gives a mapping class different
from the identity class. -/
theorem pointPush_pantsLoopZero_ne_one :
    Mod.pointPush o pantsBase BoundarylessManifold.isInteriorPoint
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero)) ≠ 1 :=
  isPointPush_pantsLoopZero_ne_one o (isPointPush_pointPush o pantsBase _ _)

/-- On the plane without the points `0` and `1` the point pushes around the point `0` and around
the point `1` do not commute: the point-pushing map does not factor through the homology of the
surface. -/
theorem not_commute_pointPush_pantsLoop :
    ¬ Commute
      (Mod.pointPush o pantsBase BoundarylessManifold.isInteriorPoint
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero)))
      (Mod.pointPush o pantsBase BoundarylessManifold.isInteriorPoint
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne))) :=
  not_commute_of_isPointPush_pantsLoop o (isPointPush_pointPush o pantsBase _ _)
    (isPointPush_pointPush o pantsBase _ _)

end Pants

section Closed

open PointPush

variable (g : ℕ) (hg : 2 ≤ g) (o : Manifold.Orientation (𝓡 2) ↥(standard g))

/-- A value of the point-pushing map of a closed surface of genus at least two that is not
trivial: on the standard surface of genus `g ≥ 2`, dragging the base point once around the
first hole gives a mapping class different from the identity class. -/
theorem pointPush_standardLoopZero_ne_one :
    Mod.pointPush o (standardBase g hg) BoundarylessManifold.isInteriorPoint
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg))) ≠ 1 :=
  isPointPush_standardLoopZero_ne_one g hg o (isPointPush_pointPush o _ _ _)

/-- On the closed surface of genus `g ≥ 2` the point pushes around the first hole and around
the second hole do not commute. -/
theorem not_commute_pointPush_standardLoop :
    ¬ Commute
      (Mod.pointPush o (standardBase g hg) BoundarylessManifold.isInteriorPoint
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopZero g hg))))
      (Mod.pointPush o (standardBase g hg) BoundarylessManifold.isInteriorPoint
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (standardLoopOne g hg)))) :=
  not_commute_of_isPointPush_standardLoop g hg o (isPointPush_pointPush o _ _ _)
    (isPointPush_pointPush o _ _ _)

end Closed

section Disc

open Manifold

variable (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2))

/-- On the closed disc, a surface with boundary, the point-pushing map is trivial at every
point of the open disc: the closed disc is simply connected. -/
theorem pointPush_closedDisc (x₀ : ClosedBall 2) (hx₀ : (𝓡∂ 2).IsInteriorPoint x₀)
    (γ : FundamentalGroup (ClosedBall 2) x₀) : Mod.pointPush o x₀ hx₀ γ = 1 := by
  rw [eq_one_of_closedDisc γ]
  exact pointPush_one o x₀ hx₀

end Disc

section PuncturedDisc

open PointPush Manifold

variable (o : Manifold.Orientation (𝓡∂ 2) ↥twicePuncturedDisc)

/-- A value of the point-pushing map of a surface with boundary that is not trivial: on the
closed disc without two interior points, dragging the centre once around the first puncture
gives a mapping class different from the identity class. -/
theorem pointPush_discLoopZero_ne_one :
    Mod.pointPush o discBase isInteriorPoint_discBase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero)) ≠ 1 :=
  isPointPush_discLoopZero_ne_one o (isPointPush_pointPush o discBase _ _)

/-- On the closed disc without two interior points the values of the point-pushing map at the
loops from the centre around the first and around the second puncture do not commute. -/
theorem not_commute_pointPush_discLoop :
    ¬ Commute
      (Mod.pointPush o discBase isInteriorPoint_discBase
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopZero)))
      (Mod.pointPush o discBase isInteriorPoint_discBase
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk discLoopOne))) :=
  not_commute_of_isPointPush_discLoop o (isPointPush_pointPush o discBase _ _)
    (isPointPush_pointPush o discBase _ _)

end PuncturedDisc

end Surface.PointPushMapSanity
