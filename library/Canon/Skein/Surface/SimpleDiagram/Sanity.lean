import Canon.Skein.Surface.SimpleDiagram
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.DiscRim
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.PolygonAngle
import Canon.Lemmas.Surface.PolygonHausdorff
import Canon.Lemmas.Surface.Primitive
import Canon.Lemmas.Skein.SimpleDiagram.TorusSlope
import Canon.Lemmas.Skein.SimpleDiagramExamples
import Canon.Lemmas.Skein.TrivialCurve
import Canon.Models.FirstHomology
import Canon.Models.PolygonBoundary
import Canon.Models.PuncturedSphereLoop
import Canon.Models.RiemannSphereOnePoint
import Canon.Geometry.Manifold.RiemannSurface.Moduli.Sanity

/-!
Tests for trivial circles on a surface: circles that bound an embedded disc.
-/

namespace TrivialCurveSanity

open Set Topology

variable {F : Type*} [TopologicalSpace F]

/-- The unit circle of the plane is trivial: it bounds the unit disc. -/
theorem isTrivialCurve_unitCircle : Surface.BoundsDisk (Metric.sphere (0 : ℂ) 1) := by
  refine ⟨Subtype.val, IsEmbedding.subtypeVal, Set.ext fun z => ⟨?_, fun hz => ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact mem_sphere_zero_iff_norm.2 hw
  · have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hz1.le⟩, hz1, rfl⟩

/-- Every round circle of the plane is trivial: it bounds a round disc. -/
theorem isTrivialCurve_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Surface.BoundsDisk (Metric.sphere c r) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨fun z => c + r * z,
    ((Homeomorph.mulLeft₀ (r : ℂ) hr0).trans (Homeomorph.addLeft c)).isEmbedding.comp
      IsEmbedding.subtypeVal, Set.ext fun w => ⟨?_, fun hw => ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, show ‖(z : ℂ)‖ = 1 from hz, mul_one]
  · have hw1 : ‖(w - c) / r‖ = 1 := by
      rw [norm_div, mem_sphere_iff_norm.1 hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        div_self hr.ne']
    exact ⟨⟨(w - c) / r, mem_closedBall_zero_iff.2 hw1.le⟩, hw1, by
      show c + r * ((w - c) / r) = w
      rw [mul_div_cancel₀ _ hr0, add_sub_cancel]⟩

/-- A trivial circle is a circle: the boundary of an embedded disc is a simple closed curve. -/
theorem isSimpleClosedCurve_of_isTrivialCurve {C : Set F} (h : Surface.BoundsDisk C) :
    Surface.IsSimpleClosedCurve C := by
  obtain ⟨e, he, rfl⟩ := h
  have hι : IsEmbedding fun z : Circle =>
      (⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ : Metric.closedBall (0 : ℂ) 1) :=
    IsEmbedding.subtypeVal.codRestrict _ _
  refine ⟨_, he.comp hι, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, Circle.norm_coe z, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩

/-- A trivial circle misses the image of the centre of its disc, so it is not the whole
surface. -/
theorem ne_univ_of_isTrivialCurve {C : Set F} (h : Surface.BoundsDisk C) : C ≠ univ := by
  obtain ⟨e, he, rfl⟩ := h
  intro hu
  obtain ⟨w, hw, hwe⟩ : e ⟨0, Metric.mem_closedBall_self zero_le_one⟩ ∈
      e '' {z | ‖(z : ℂ)‖ = 1} := hu ▸ mem_univ _
  have h0 : (w : ℂ) = 0 := congrArg Subtype.val (he.injective hwe)
  rw [mem_ofPred_eq, h0, norm_zero] at hw
  exact zero_ne_one hw

/-- The circle is a simple closed curve in itself that bounds no disc: it is not trivial. -/
theorem not_isTrivialCurve_univ_circle :
    Surface.IsSimpleClosedCurve (univ : Set Circle) ∧ ¬ Surface.BoundsDisk (univ : Set Circle) :=
  ⟨⟨id, IsEmbedding.id, range_id⟩, fun h => ne_univ_of_isTrivialCurve h rfl⟩

/-- A point of the plane is not a trivial circle. -/
theorem not_isTrivialCurve_singleton_zero : ¬ Surface.BoundsDisk ({0} : Set ℂ) := by
  rintro ⟨e, he, h⟩
  have h1 : e ⟨1, mem_closedBall_zero_iff.2 norm_one.le⟩ ∈ ({0} : Set ℂ) :=
    h ▸ mem_image_of_mem e (show ‖(1 : ℂ)‖ = 1 from norm_one)
  have h2 : e ⟨-1, mem_closedBall_zero_iff.2 (by rw [norm_neg, norm_one])⟩ ∈ ({0} : Set ℂ) :=
    h ▸ mem_image_of_mem e (show ‖(-1 : ℂ)‖ = 1 by rw [norm_neg, norm_one])
  have h3 := congrArg Subtype.val (he.injective (h1.trans h2.symm))
  norm_num at h3

/-- The empty set is not a trivial circle. -/
theorem not_isTrivialCurve_empty : ¬ Surface.BoundsDisk (∅ : Set F) := by
  rintro ⟨e, -, h⟩
  exact (h ▸ mem_image_of_mem e (show ‖(1 : ℂ)‖ = 1 from norm_one) :
    e ⟨1, mem_closedBall_zero_iff.2 norm_one.le⟩ ∈ (∅ : Set F))

/-- Trivial circles are carried to trivial circles by a homeomorphism of surfaces. -/
theorem isTrivialCurve_image_homeomorph {F' : Type*} [TopologicalSpace F'] (φ : F ≃ₜ F')
    {C : Set F} (h : Surface.BoundsDisk C) : Surface.BoundsDisk (φ '' C) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨φ ∘ e, φ.isEmbedding.comp he, image_comp φ e _⟩

end TrivialCurveSanity

/-! Tests for the polygon model `ClosedSurface g` of the closed orientable surface of genus `g`:
the gluing of the boundary of the disc read along the `4 g` sides of the polygon (the word
`a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_g b_g a_g⁻¹ b_g⁻¹`), the sphere in genus `0`, the torus in genus `1`, the
agreement with the model `Canon.Skein.ClosedSurface`, and the first topological properties.
The class of a point `z` of the closed disc is written `mk g z`; boundary points are written
`PolygonBoundary.turnPoint t`, the point `exp (2 π i t)` of the unit circle at the fraction `t`
of a full turn. -/

namespace ClosedSurfaceSanity

open Set Topology Real

open PolygonBoundary (turnPoint)

/-- The class in `ClosedSurface g` of a point of the closed unit disc. -/
noncomputable abbrev mk (g : ℕ) (z : Metric.closedBall (0 : ℂ) 1) : ClosedSurface g :=
  Quotient.mk _ z

/-- `ClosedSurface g` carries the quotient topology of the closed disc: every point is a class,
and a set of classes is open iff the points of the disc in them form an open set. -/
theorem isQuotientMap_mk (g : ℕ) : IsQuotientMap (mk g) :=
  isQuotientMap_quotient_mk'

/-- A point of the closed disc with the same class as a point of the open disc is that point:
the gluing only identifies points of the boundary circle. -/
theorem mk_eq_mk_iff_of_norm_lt (g : ℕ) {x z : Metric.closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) : mk g x = mk g z ↔ x = z := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h' := Quotient.exact h
  change Canon.Skein.polygonCode g x = Canon.Skein.polygonCode g z at h'
  unfold Canon.Skein.polygonCode at h'
  rw [if_pos hz] at h'
  by_cases hx : ‖(x : ℂ)‖ < 1
  · rw [if_pos hx] at h'
    exact Subtype.ext (Sum.inl.inj h')
  · rw [if_neg hx] at h'
    exact absurd h' Sum.inr_ne_inl

/-- `ClosedSurface g` has infinitely many points. -/
theorem infinite_closedSurface (g : ℕ) : Infinite (ClosedSurface g) := by
  have hmem : ∀ t : Icc (0 : ℝ) (1 / 2), ((t : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    linarith [t.2.2]
  have hlt : ∀ t : Icc (0 : ℝ) (1 / 2), ‖((t : ℝ) : ℂ)‖ < 1 := fun t => by
    rw [Complex.norm_real, Real.norm_of_nonneg t.2.1]
    linarith [t.2.2]
  have : Infinite (Icc (0 : ℝ) (1 / 2)) := infinite_coe_iff.2 (Icc_infinite (by norm_num))
  refine Infinite.of_injective (fun t : Icc (0 : ℝ) (1 / 2) => mk g ⟨((t : ℝ) : ℂ), hmem t⟩)
    fun s t h => ?_
  have h' := (mk_eq_mk_iff_of_norm_lt g (hlt t)).1 h
  exact Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h'))

/-- Genus `0`: the whole boundary circle of the disc is one point of `ClosedSurface 0`, the disc
with its boundary crushed. -/
theorem mk_eq_mk_of_norm_eq_one (x y : Metric.closedBall (0 : ℂ) 1) (hx : ‖(x : ℂ)‖ = 1)
    (hy : ‖(y : ℂ)‖ = 1) : mk 0 x = mk 0 y := by
  refine Quotient.sound ?_
  change Canon.Skein.polygonCode 0 x = Canon.Skein.polygonCode 0 y
  have hxn : ¬ ‖(x : ℂ)‖ < 1 := by rw [hx]; exact lt_irrefl 1
  have hyn : ¬ ‖(y : ℂ)‖ < 1 := by rw [hy]; exact lt_irrefl 1
  rw [Canon.Skein.polygonCode, Canon.Skein.polygonCode, if_neg hxn, if_neg hyn]
  simp [Canon.Skein.polygonEdgeCode]

/-- The gluing of the boundary circle, read on the polygon with `4 g` sides.  The sides are
numbered from `0` counterclockwise, and the point at position `s ∈ [0, 1)` of side `k` is
`exp (2 π i (k + s) / (4 g))`; it is a corner when `s = 0`.  Two such points are one point of
`ClosedSurface g` iff both are corners, or neither is and they are the same point or lie on the
sides `k` and `k + 2`, `k ≡ 0, 1` modulo `4`, at opposite positions `s + t = 1`: the four sides
of each handle are glued after the word `a b a⁻¹ b⁻¹`. -/
theorem mk_boundary_eq_iff (g k l : ℕ) (hk : k < 4 * g) (hl : l < 4 * g) (s t : ℝ)
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    mk g (turnPoint ((k + s) / (4 * g))) = mk g (turnPoint ((l + t) / (4 * g))) ↔
      (s = 0 ∧ t = 0) ∨ (0 < s ∧ 0 < t ∧ ((k = l ∧ s = t) ∨
        (s + t = 1 ∧ ((k % 4 < 2 ∧ l = k + 2) ∨ (l % 4 < 2 ∧ k = l + 2))))) := by
  have hg : 0 < g := by omega
  have key : ∀ (n : ℕ) (r : ℝ), n < 4 * g → r ∈ Ico (0 : ℝ) 1 →
      Canon.Skein.polygonCode g (turnPoint ((n + r) / (4 * g))) =
      if r = 0 then .inr none else
        .inr (some (n / 4, n % 2 == 1, if n % 4 < 2 then r else 1 - r)) := by
    intro n r hn hr
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((4 * g : ℕ) : ℝ) := Nat.cast_le.2 hn
    push_cast at h1
    have hnorm : ¬ ‖(turnPoint ((n + r) / (4 * g)) : ℂ)‖ < 1 := by
      rw [PolygonBoundary.norm_turnPoint]
      exact lt_irrefl 1
    rw [Canon.Skein.polygonCode, Canon.Skein.polygonEdgeCode, if_neg hnorm]
    rw [PolygonBoundary.coe_turnPoint, Surface.polygonParam_circleExp hg
      (add_nonneg (Nat.cast_nonneg n) hr.1) (by linarith [hr.2]),
      show Int.fract ((n : ℝ) + r) = r by
        rw [Int.fract_natCast_add]
        exact Int.fract_eq_self.2 ⟨hr.1, hr.2⟩,
      show ⌊(n : ℝ) + r⌋₊ = n by
        rw [add_comm, Nat.floor_add_natCast hr.1, Nat.floor_eq_zero.2 hr.2, zero_add]]
    split_ifs <;> rfl
  have hiff : mk g (turnPoint ((k + s) / (4 * g))) = mk g (turnPoint ((l + t) / (4 * g))) ↔
      (if s = 0 then (Sum.inr none : ℂ ⊕ Option (ℕ × Bool × ℝ)) else
        .inr (some (k / 4, k % 2 == 1, if k % 4 < 2 then s else 1 - s))) =
      if t = 0 then .inr none else
        .inr (some (l / 4, l % 2 == 1, if l % 4 < 2 then t else 1 - t)) := by
    rw [← key k s hk hs, ← key l t hl ht]
    exact Quotient.eq
  rw [hiff]
  rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  · simp [ht0.ne']
  · simp [hs0.ne']
  · rw [if_neg hs0.ne', if_neg ht0.ne']
    have hpar : (k % 2 == 1) = (l % 2 == 1) ↔ k % 2 = l % 2 := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one l with h' | h' <;> simp [h, h']
    simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq, hpar]
    constructor
    · rintro ⟨h4, h2, hpos⟩
      refine Or.inr ⟨hs0, ht0, ?_⟩
      split_ifs at hpos with hk4 hl4 hl4
      · exact Or.inl ⟨by omega, hpos⟩
      · exact Or.inr ⟨by linarith, Or.inl ⟨hk4, by omega⟩⟩
      · exact Or.inr ⟨by linarith, Or.inr ⟨hl4, by omega⟩⟩
      · exact Or.inl ⟨by omega, by linarith⟩
    · rintro (⟨rfl, -⟩ | ⟨-, -, (⟨rfl, rfl⟩ | ⟨hst, (⟨hk4, rfl⟩ | ⟨hl4, rfl⟩)⟩)⟩)
      · exact absurd hs0 (lt_irrefl 0)
      · exact ⟨rfl, rfl, rfl⟩
      · refine ⟨by omega, by omega, ?_⟩
        rw [if_pos hk4, if_neg (by omega)]
        linarith
      · refine ⟨by omega, by omega, ?_⟩
        rw [if_neg (by omega), if_pos hl4]
        linarith

/-- All `4 g` corners of the polygon are one point of `ClosedSurface g`. -/
theorem mk_corner_eq (g k l : ℕ) (hk : k < 4 * g) (hl : l < 4 * g) :
    mk g (turnPoint (k / (4 * g))) = mk g (turnPoint (l / (4 * g))) := by
  have h := (mk_boundary_eq_iff g k l hk hl 0 0 ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩).2
    (Or.inl ⟨rfl, rfl⟩)
  rwa [add_zero, add_zero] at h

/-- A corner of the polygon is glued to no point in the interior of a side. -/
theorem mk_corner_ne_side (g k l : ℕ) (hk : k < 4 * g) (hl : l < 4 * g) (s : ℝ)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    mk g (turnPoint (k / (4 * g))) ≠ mk g (turnPoint ((l + s) / (4 * g))) := by
  intro h
  rw [← add_zero (k : ℝ)] at h
  rcases (mk_boundary_eq_iff g k l hk hl 0 s ⟨le_rfl, one_pos⟩ ⟨hs.1.le, hs.2⟩).1 h with
    ⟨-, h0⟩ | ⟨h0, -⟩
  · exact hs.1.ne' h0
  · exact lt_irrefl 0 h0

/-- The first and the third side of each handle are glued head to tail: on handle `j` the point
at position `s` of side `4 j` is the point at position `1 - s` of side `4 j + 2` (the letter
`a_j` and its inverse). -/
theorem mk_side_a_eq (g j : ℕ) (hj : j < g) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    mk g (turnPoint ((4 * j + s) / (4 * g))) = mk g (turnPoint ((4 * j + 3 - s) / (4 * g))) := by
  have h := (mk_boundary_eq_iff g (4 * j) (4 * j + 2) (by omega) (by omega) s (1 - s)
    ⟨hs.1.le, hs.2⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
    (Or.inr ⟨hs.1, by linarith [hs.2], Or.inr ⟨by ring, Or.inl ⟨by omega, rfl⟩⟩⟩)
  have e1 : (((4 * j : ℕ) : ℝ) + s) = 4 * j + s := by push_cast; ring
  have e2 : (((4 * j + 2 : ℕ) : ℝ) + (1 - s)) = 4 * j + 3 - s := by push_cast; ring
  rwa [e1, e2] at h

/-- The second and the fourth side of each handle are glued head to tail: on handle `j` the point
at position `s` of side `4 j + 1` is the point at position `1 - s` of side `4 j + 3` (the letter
`b_j` and its inverse). -/
theorem mk_side_b_eq (g j : ℕ) (hj : j < g) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    mk g (turnPoint ((4 * j + 1 + s) / (4 * g))) =
      mk g (turnPoint ((4 * j + 4 - s) / (4 * g))) := by
  have h := (mk_boundary_eq_iff g (4 * j + 1) (4 * j + 3) (by omega) (by omega) s (1 - s)
    ⟨hs.1.le, hs.2⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
    (Or.inr ⟨hs.1, by linarith [hs.2], Or.inr ⟨by ring, Or.inl ⟨by omega, rfl⟩⟩⟩)
  have e1 : (((4 * j + 1 : ℕ) : ℝ) + s) = 4 * j + 1 + s := by push_cast; ring
  have e2 : (((4 * j + 3 : ℕ) : ℝ) + (1 - s)) = 4 * j + 4 - s := by push_cast; ring
  rwa [e1, e2] at h

/-- The two letters of a handle are different curves, and different handles do not meet along
their sides: a point inside a side `a_j` (side `4 j`) is glued to no point inside a side `b_j'`
(side `4 j' + 1`), and to no point inside a side `a_j'` with `j' ≠ j`. -/
theorem mk_side_a_ne (g j j' : ℕ) (hj : j < g) (hj' : j' < g) (s t : ℝ)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    mk g (turnPoint ((4 * j + s) / (4 * g))) ≠ mk g (turnPoint ((4 * j' + 1 + t) / (4 * g))) ∧
      (j ≠ j' →
        mk g (turnPoint ((4 * j + s) / (4 * g))) ≠ mk g (turnPoint ((4 * j' + t) / (4 * g)))) := by
  have e1 : (((4 * j : ℕ) : ℝ) + s) = 4 * j + s := by push_cast; ring
  have e2 : (((4 * j' + 1 : ℕ) : ℝ) + t) = 4 * j' + 1 + t := by push_cast; ring
  have e3 : (((4 * j' : ℕ) : ℝ) + t) = 4 * j' + t := by push_cast; ring
  refine ⟨fun h => ?_, fun hne h => ?_⟩
  · rw [← e1, ← e2] at h
    rcases (mk_boundary_eq_iff g (4 * j) (4 * j' + 1) (by omega) (by omega) s t
      ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩).1 h with
      ⟨h0, -⟩ | ⟨-, -, ⟨h1, -⟩ | ⟨-, ⟨-, h1⟩ | ⟨-, h1⟩⟩⟩
    · exact hs.1.ne' h0
    all_goals omega
  · rw [← e1, ← e3] at h
    rcases (mk_boundary_eq_iff g (4 * j) (4 * j') (by omega) (by omega) s t
      ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩).1 h with
      ⟨h0, -⟩ | ⟨-, -, ⟨h1, -⟩ | ⟨-, ⟨-, h1⟩ | ⟨-, h1⟩⟩⟩
    · exact hs.1.ne' h0
    all_goals omega

/-- The boundary of the polygon gives one point for the corners (`mk_corner_eq`) and exactly
`2 g` edges, each the image of two open sides: with the one open cell the Euler characteristic is
`1 - 2 g + 1 = 2 - 2 g`. -/
theorem ncard_edges (g : ℕ) :
    (range fun k : Fin (4 * g) =>
      (fun s : ℝ => mk g (turnPoint (((k : ℕ) + s) / (4 * g)))) '' Ioo 0 1).ncard = 2 * g := by
  let S : ℕ → Set (ClosedSurface g) := fun k =>
    (fun s : ℝ => mk g (turnPoint ((k + s) / (4 * g)))) '' Ioo 0 1
  let rep : Fin (2 * g) → ℕ := fun h => 4 * ((h : ℕ) / 2) + (h : ℕ) % 2
  have hrep : ∀ h, rep h < 4 * g := fun h => by have := h.2; simp only [rep]; omega
  have hflip : ∀ k, k % 4 < 2 → k + 2 < 4 * g → S (k + 2) = S k := fun k hk hlt => by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        (mk_boundary_eq_iff g k (k + 2) (by omega) hlt (1 - t) t
          ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨ht.1.le, ht.2⟩).2
          (Or.inr ⟨by linarith [ht.2], ht.1, Or.inr ⟨by ring, Or.inl ⟨hk, rfl⟩⟩⟩)⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        ((mk_boundary_eq_iff g k (k + 2) (by omega) hlt t (1 - t) ⟨ht.1.le, ht.2⟩
          ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
          (Or.inr ⟨ht.1, by linarith [ht.2], Or.inr ⟨by ring, Or.inl ⟨hk, rfl⟩⟩⟩)).symm⟩
  have hset : (range fun k : Fin (4 * g) => S k) = range fun h : Fin (2 * g) => S (rep h) := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun h => ⟨⟨rep h, hrep h⟩, rfl⟩)
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨2 * ((k : ℕ) / 4) + (k : ℕ) % 2, by have := k.2; omega⟩, ?_⟩
    change S (rep _) = S k
    by_cases hk : (k : ℕ) % 4 < 2
    · congr 1; simp only [rep]; omega
    · have h := hflip ((k : ℕ) - 2) (by omega) (by have := k.2; omega)
      rw [show (k : ℕ) - 2 + 2 = k by omega] at h
      rw [h]; congr 1; simp only [rep]; omega
  have hinj : Function.Injective fun h : Fin (2 * g) => S (rep h) := by
    intro a b hab
    obtain ⟨t, ht, hat⟩ : mk g (turnPoint ((rep a + 1 / 3) / (4 * g))) ∈ S (rep b) := by
      have hab' : S (rep a) = S (rep b) := hab
      rw [← hab']
      exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, rfl⟩
    rcases (mk_boundary_eq_iff g (rep b) (rep a) (hrep b) (hrep a) t (1 / 3) ⟨ht.1.le, ht.2⟩
      ⟨by norm_num, by norm_num⟩).1 hat with ⟨h0, -⟩ | ⟨-, -, ⟨h1, -⟩ | ⟨-, ⟨-, h1⟩ | ⟨-, h1⟩⟩⟩
    · exact absurd h0 ht.1.ne'
    all_goals (apply Fin.ext; simp only [rep] at h1; omega)
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Genus `1`, the square: the corners `1` and `i` are one point of the torus. -/
theorem mk_turnPoint_quarter : mk 1 (turnPoint (1 / 4)) = mk 1 (turnPoint 0) := by
  have h := mk_corner_eq 1 1 0 (by norm_num) (by norm_num)
  rwa [show ((1 : ℕ) : ℝ) / (4 * ((1 : ℕ) : ℝ)) = 1 / 4 by norm_num,
    show ((0 : ℕ) : ℝ) / (4 * ((1 : ℕ) : ℝ)) = 0 by norm_num] at h

/-- Genus `1`, the square: the opposite corners `1` and `-1` are one point of the torus. -/
theorem mk_turnPoint_half : mk 1 (turnPoint (1 / 2)) = mk 1 (turnPoint 0) := by
  have h := mk_corner_eq 1 2 0 (by norm_num) (by norm_num)
  rwa [show ((2 : ℕ) : ℝ) / (4 * ((1 : ℕ) : ℝ)) = 1 / 2 by norm_num,
    show ((0 : ℕ) : ℝ) / (4 * ((1 : ℕ) : ℝ)) = 0 by norm_num] at h

/-- Genus `1`, the square: the point one third of the way along the first side (at `1/12` of a
turn) is the point two thirds of the way along the third side (at `2/3` of a turn): the sides
`a` and `a⁻¹` are glued head to tail. -/
theorem mk_turnPoint_twelfth : mk 1 (turnPoint (1 / 12)) = mk 1 (turnPoint (2 / 3)) := by
  have h := mk_side_a_eq 1 0 one_pos (1 / 3) ⟨by norm_num, by norm_num⟩
  rwa [show (4 * ((0 : ℕ) : ℝ) + 1 / 3) / (4 * ((1 : ℕ) : ℝ)) = 1 / 12 by norm_num,
    show (4 * ((0 : ℕ) : ℝ) + 3 - 1 / 3) / (4 * ((1 : ℕ) : ℝ)) = 2 / 3 by norm_num] at h

/-- Genus `1`, the square: the point one third of the way along the second side (at `1/3` of a
turn) is the point two thirds of the way along the fourth side (at `11/12` of a turn): the sides
`b` and `b⁻¹` are glued head to tail. -/
theorem mk_turnPoint_third : mk 1 (turnPoint (1 / 3)) = mk 1 (turnPoint (11 / 12)) := by
  have h := mk_side_b_eq 1 0 one_pos (1 / 3) ⟨by norm_num, by norm_num⟩
  rwa [show (4 * ((0 : ℕ) : ℝ) + 1 + 1 / 3) / (4 * ((1 : ℕ) : ℝ)) = 1 / 3 by norm_num,
    show (4 * ((0 : ℕ) : ℝ) + 4 - 1 / 3) / (4 * ((1 : ℕ) : ℝ)) = 11 / 12 by norm_num] at h

/-- Genus `1`, the square: a point inside the side `a` is glued neither to a point inside the
side `b` nor to a corner. -/
theorem mk_turnPoint_twelfth_ne :
    mk 1 (turnPoint (1 / 12)) ≠ mk 1 (turnPoint (1 / 3)) ∧
      mk 1 (turnPoint 0) ≠ mk 1 (turnPoint (1 / 12)) := by
  have h1 := (mk_side_a_ne 1 0 0 one_pos one_pos (1 / 3) (1 / 3) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩).1
  have h2 := mk_corner_ne_side 1 0 0 (by norm_num) (by norm_num) (1 / 3)
    ⟨by norm_num, by norm_num⟩
  rw [show (4 * ((0 : ℕ) : ℝ) + 1 / 3) / (4 * ((1 : ℕ) : ℝ)) = 1 / 12 by norm_num,
    show (4 * ((0 : ℕ) : ℝ) + 1 + 1 / 3) / (4 * ((1 : ℕ) : ℝ)) = 1 / 3 by norm_num] at h1
  rw [show ((0 : ℕ) : ℝ) / (4 * ((1 : ℕ) : ℝ)) = 0 by norm_num,
    show (((0 : ℕ) : ℝ) + 1 / 3) / (4 * ((1 : ℕ) : ℝ)) = 1 / 12 by norm_num] at h2
  exact ⟨h1, h2⟩

/-- In every genus the quotient map of the disc glues two different points, `1` and `-1`: the
closed disc itself, with nothing glued, is not the model. -/
theorem not_injective_mk (g : ℕ) : ¬ Function.Injective (mk g) := by
  intro hinj
  have hne : turnPoint 0 ≠ turnPoint (1 / 2) := by
    intro h
    have h' := (PolygonBoundary.coe_turnPoint_eq_iff 0 (1 / 2)).1 (congrArg Subtype.val h)
    norm_num at h'
  refine hne (hinj ?_)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact mk_eq_mk_of_norm_eq_one _ _ (PolygonBoundary.norm_turnPoint _)
      (PolygonBoundary.norm_turnPoint _)
  · have h := mk_corner_eq g 0 (2 * g) (by omega) (by omega)
    have hg' : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
    rwa [Nat.cast_zero, zero_div, show ((2 * g : ℕ) : ℝ) / (4 * g) = 1 / 2 by
      push_cast
      field_simp
      norm_num] at h

/-- `ClosedSurface g` and the polygon model `Canon.Skein.ClosedSurface g` glue the same pairs of
points of the disc. -/
theorem mk_eq_mk_iff_polygonCode (g : ℕ) (x y : Metric.closedBall (0 : ℂ) 1) :
    mk g x = mk g y ↔ Canon.Skein.polygonCode g x = Canon.Skein.polygonCode g y :=
  Quotient.eq

/-- The identity of the disc passes to a homeomorphism from the polygon model
`Canon.Skein.ClosedSurface g` onto `ClosedSurface g`: the two models are the same space. -/
noncomputable def skeinHomeomorph (g : ℕ) : Canon.Skein.ClosedSurface g ≃ₜ ClosedSurface g :=
  Homeomorph.refl _

/-- The homeomorphism with the other polygon model is induced by the identity of the disc. -/
theorem skeinHomeomorph_mk (g : ℕ) (x : Metric.closedBall (0 : ℂ) 1) :
    skeinHomeomorph g (Quotient.mk _ x) = mk g x := rfl

/-- Genus `0` is the sphere: `ClosedSurface 0` is homeomorphic to the Riemann sphere `ℂ ∪ {∞}`. -/
noncomputable def sphereHomeomorph : ClosedSurface 0 ≃ₜ OnePoint ℂ :=
  (skeinHomeomorph 0).symm.trans Canon.Models.RiemannSphereOnePoint.surfaceZeroHomeomorph

/-- Under `sphereHomeomorph` the crushed boundary circle of the disc is the point at infinity and
the open disc is the plane. -/
theorem sphereHomeomorph_mk_eq_infty_iff (x : Metric.closedBall (0 : ℂ) 1) :
    sphereHomeomorph (mk 0 x) = OnePoint.infty ↔ ‖(x : ℂ)‖ = 1 := by
  change Canon.Models.RiemannSphereOnePoint.discToSphere x = OnePoint.infty ↔ _
  unfold Canon.Models.RiemannSphereOnePoint.discToSphere
  have hx : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  by_cases h : ‖(x : ℂ)‖ < 1
  · rw [if_pos h]
    exact ⟨fun h' => absurd h' (OnePoint.coe_ne_infty _), fun h' => absurd h' h.ne⟩
  · rw [if_neg h]
    exact ⟨fun _ => le_antisymm hx (not_lt.1 h), fun _ => rfl⟩

/-- The square torus `ℂ ⧸ (ℤ ⊕ iℤ)` is the product of two circles, by
`z ↦ (exp (2 π i Re z), exp (2 π i Im z))`. -/
noncomputable def torCircles : RiemannSurfaceModuliModels.Tor → Circle × Circle :=
  Quotient.lift (fun z : ℂ => (Circle.exp (2 * π * z.re), Circle.exp (2 * π * z.im))) (by
    intro a b h
    have h' : RiemannSurfaceModuliModels.torusMk a = RiemannSurfaceModuliModels.torusMk b :=
      Quotient.sound h
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (RiemannSurfaceModuliModels.mem_lattice_iff _).1
      ((RiemannSurfaceModuliModels.torusMk_eq_iff a b).1 h')
    rw [Complex.sub_re] at hm
    rw [Complex.sub_im] at hn
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨m, ?_⟩) (Circle.exp_eq_exp.2 ⟨n, ?_⟩)
    · rw [← hm]
      ring
    · rw [← hn]
      ring)

/-- The map of the square torus to the product of two circles is continuous. -/
theorem continuous_torCircles : Continuous torCircles :=
  Continuous.quotient_lift (by fun_prop) _

/-- The map of the square torus to the product of two circles is a bijection. -/
theorem bijective_torCircles : Function.Bijective torCircles := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨a⟩ ⟨b⟩ h
    have h1 : Circle.exp (2 * π * a.re) = Circle.exp (2 * π * b.re) := congrArg Prod.fst h
    have h2 : Circle.exp (2 * π * a.im) = Circle.exp (2 * π * b.im) := congrArg Prod.snd h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h2
    refine (RiemannSurfaceModuliModels.torusMk_eq_iff a b).2
      ((RiemannSurfaceModuliModels.mem_lattice_iff _).2 ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩)
    · rw [Complex.sub_re]
      have : 2 * π * (a.re - b.re - m) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (by positivity)
      · linarith
    · rw [Complex.sub_im]
      have : 2 * π * (a.im - b.im - n) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (by positivity)
      · linarith
  · rintro ⟨w₁, w₂⟩
    refine ⟨RiemannSurfaceModuliModels.torusMk
      ⟨Complex.arg w₁ / (2 * π), Complex.arg w₂ / (2 * π)⟩, Prod.ext ?_ ?_⟩
    · show Circle.exp (2 * π * (Complex.arg w₁ / (2 * π))) = w₁
      rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), Circle.exp_arg]
    · show Circle.exp (2 * π * (Complex.arg w₂ / (2 * π))) = w₂
      rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), Circle.exp_arg]

open scoped RiemannSurfaceModuliModels in
/-- Genus `1` is the torus: `ClosedSurface 1` is homeomorphic to the product of two circles. -/
noncomputable def torusHomeomorph : ClosedSurface 1 ≃ₜ Circle × Circle :=
  haveI : CompactSpace RiemannSurfaceModuliModels.Tor :=
    RiemannSurfaceModuliModels.polygonHomeomorph.compactSpace
  (skeinHomeomorph 1).symm.trans (RiemannSurfaceModuliModels.polygonHomeomorph.trans
    (continuous_torCircles.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective torCircles bijective_torCircles)))

/-- The open unit disc is an open cell of `ClosedSurface g`: its points have pairwise distinct
classes, and the classes of an open set of the open disc form an open set. -/
theorem isOpenEmbedding_mk_ball (g : ℕ) :
    IsOpenEmbedding (fun z : Metric.ball (0 : ℂ) 1 =>
      mk g ⟨z, Metric.ball_subset_closedBall z.2⟩) := by
  have hlt : ∀ z : Metric.ball (0 : ℂ) 1,
      ‖((⟨z, Metric.ball_subset_closedBall z.2⟩ : Metric.closedBall (0 : ℂ) 1) : ℂ)‖ < 1 :=
    fun z => mem_ball_zero_iff.1 z.2
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((isQuotientMap_mk g).continuous.comp (continuous_subtype_val.subtype_mk _))
    (fun z w h => ?_) ?_
  · have h1 := (mk_eq_mk_iff_of_norm_lt g (hlt w)).1 h
    exact Subtype.ext (congrArg (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) h1)
  · intro U hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    rw [← (isQuotientMap_mk g).isOpen_preimage]
    have hpre : mk g ⁻¹' ((fun z : Metric.ball (0 : ℂ) 1 =>
        mk g ⟨z, Metric.ball_subset_closedBall z.2⟩) '' (Subtype.val ⁻¹' W)) =
          Subtype.val ⁻¹' (W ∩ Metric.ball 0 1) := by
      ext x
      simp only [mem_preimage, mem_image, mem_inter_iff]
      constructor
      · rintro ⟨z, hz, hzx⟩
        rw [(mk_eq_mk_iff_of_norm_lt g (hlt z)).1 hzx.symm]
        exact ⟨hz, z.2⟩
      · rintro ⟨hxW, hxB⟩
        exact ⟨⟨x, hxB⟩, hxW, rfl⟩
    rw [hpre]
    exact (hW.inter Metric.isOpen_ball).preimage continuous_subtype_val

/-- Every `ClosedSurface g` is compact: a quotient of the closed disc. -/
theorem compactSpace (g : ℕ) : CompactSpace (ClosedSurface g) :=
  inferInstanceAs (CompactSpace (Quotient _))

/-- Every `ClosedSurface g` is connected: a quotient of the closed disc, which is convex. -/
theorem connectedSpace (g : ℕ) : ConnectedSpace (ClosedSurface g) :=
  have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
  inferInstanceAs (ConnectedSpace (Quotient _))

/-- Every `ClosedSurface g` is Hausdorff: the polygon model `Canon.Skein.ClosedSurface g` is, and
the two are the same space. -/
theorem t2Space (g : ℕ) : T2Space (ClosedSurface g) :=
  (skeinHomeomorph g).t2Space

/-- The plane is not a closed surface: it is homeomorphic to no `ClosedSurface g`, which is
compact. -/
theorem isEmpty_homeomorph_complex (g : ℕ) : IsEmpty (ℂ ≃ₜ ClosedSurface g) :=
  ⟨fun e => by
    have := compactSpace g
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℂ) e.symm.compactSpace⟩

end ClosedSurfaceSanity

/-!
Tests for surfaces of finite type: a closed surface with finitely many points removed.
-/

namespace FiniteTypeSurfaceSanity

open Set Topology

/-- A surface of finite type has infinitely many points, whatever the finite set of punctures. -/
theorem infinite (g : ℕ) (V : Finset (ClosedSurface g)) : Infinite (FiniteTypeSurface g V) := by
  have := ClosedSurfaceSanity.infinite_closedSurface g
  exact infinite_coe_iff.2 V.finite_toSet.infinite_compl

/-- With no puncture the surface is the closed surface. -/
theorem nonempty_homeomorph_closedSurface (g : ℕ) :
    Nonempty (FiniteTypeSurface g ∅ ≃ₜ ClosedSurface g) :=
  ⟨{  toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.notMem_empty x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }⟩

/-- The points of the closed surface that the surface reaches are those that are not
punctures. -/
theorem range_toCompletion (g : ℕ) (V : Finset (ClosedSurface g)) :
    range (FiniteTypeSurface.toCompletion : C(FiniteTypeSurface g V, ClosedSurface g)) =
      (↑V : Set (ClosedSurface g))ᶜ :=
  Subtype.range_coe_subtype

/-- The surface is an open subspace of the closed surface: the finite set of punctures is
closed. -/
theorem isOpenEmbedding_toCompletion (g : ℕ) (V : Finset (ClosedSurface g)) :
    IsOpenEmbedding
      (FiniteTypeSurface.toCompletion : C(FiniteTypeSurface g V, ClosedSurface g)) := by
  have := ClosedSurfaceSanity.t2Space g
  exact IsOpen.isOpenEmbedding_subtypeVal (s := {x | x ∉ V}) V.finite_toSet.isClosed.isOpen_compl

/-- The surface is dense in the closed surface: every puncture is a limit of points of the
surface, so that the closed surface is a compactification of it. -/
theorem denseRange_toCompletion (g : ℕ) (V : Finset (ClosedSurface g)) :
    DenseRange (FiniteTypeSurface.toCompletion : C(FiniteTypeSurface g V, ClosedSurface g)) := by
  have := ClosedSurfaceSanity.t2Space g
  have := ClosedSurfaceSanity.connectedSpace g
  have := ClosedSurfaceSanity.infinite_closedSurface g
  have : Nontrivial (ClosedSurface g) := Infinite.instNontrivial _
  rw [DenseRange, range_toCompletion, compl_eq_univ_sdiff]
  exact dense_univ.sdiff_finset V

/-- A surface of finite type is compact exactly when it has no puncture. -/
theorem compactSpace_iff (g : ℕ) (V : Finset (ClosedSurface g)) :
    CompactSpace (FiniteTypeSurface g V) ↔ V = ∅ := by
  have := ClosedSurfaceSanity.t2Space g
  have := ClosedSurfaceSanity.compactSpace g
  refine ⟨fun hc => ?_, ?_⟩
  · have hclosed : IsClosed (↑V : Set (ClosedSurface g))ᶜ := by
      rw [← range_toCompletion]
      exact (isCompact_range FiniteTypeSurface.toCompletion.continuous).isClosed
    have hdense := denseRange_toCompletion g V
    rw [DenseRange, range_toCompletion] at hdense
    have huniv : (↑V : Set (ClosedSurface g))ᶜ = univ := by
      rw [← hclosed.closure_eq]
      exact hdense.closure_eq
    exact Finset.coe_eq_empty.1 (compl_univ_iff.1 huniv)
  · rintro rfl
    obtain ⟨e⟩ := nonempty_homeomorph_closedSurface g
    exact e.symm.compactSpace

/-- In genus zero the whole boundary circle of the disc is one point of the sphere, and the
sphere with this one puncture is the open unit disc of the plane. -/
theorem nonempty_homeomorph_ball :
    Nonempty (Metric.ball (0 : ℂ) 1 ≃ₜ FiniteTypeSurface 0
      {ClosedSurfaceSanity.mk 0 ⟨1, mem_closedBall_zero_iff.2 norm_one.le⟩}) := by
  have hbd : ∀ x : Metric.closedBall (0 : ℂ) 1, ¬ ‖(x : ℂ)‖ < 1 →
      (Quotient.mk _ x : ClosedSurface 0) =
        Quotient.mk _ ⟨1, mem_closedBall_zero_iff.2 norm_one.le⟩ := fun x hx => by
    have h1 : ¬ ‖(1 : ℂ)‖ < 1 := by simp
    refine Quotient.sound ?_
    change Canon.Skein.polygonCode 0 x = Canon.Skein.polygonCode 0 _
    rw [Canon.Skein.polygonCode, Canon.Skein.polygonCode, if_neg hx, if_neg h1]
    simp [Canon.Skein.polygonEdgeCode]
  have hrange : range (fun z : Metric.ball (0 : ℂ) 1 =>
      (Quotient.mk _ ⟨z, Metric.ball_subset_closedBall z.2⟩ : ClosedSurface 0)) =
        {x | x ∉ ({(Quotient.mk _ ⟨1, mem_closedBall_zero_iff.2 norm_one.le⟩ :
          ClosedSurface 0)} : Finset (ClosedSurface 0))} := by
    ext q
    simp only [mem_range, Finset.mem_singleton, mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩ h
      have h1 := (ClosedSurfaceSanity.mk_eq_mk_iff_of_norm_lt 0 (mem_ball_zero_iff.1 z.2)).1 h.symm
      have h2 : ‖(1 : ℂ)‖ < 1 := by
        have := mem_ball_zero_iff.1 z.2
        rwa [← congrArg Subtype.val h1] at this
      simp at h2
    · intro hq
      induction q using Quotient.inductionOn with
      | h x =>
        by_cases hx : ‖(x : ℂ)‖ < 1
        · exact ⟨⟨x, mem_ball_zero_iff.2 hx⟩, rfl⟩
        · exact absurd (hbd x hx) hq
  exact ⟨((ClosedSurfaceSanity.isOpenEmbedding_mk_ball 0).toIsEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr hrange)⟩

/-- The surface of genus one without puncture is the torus, the quotient of the plane by the
lattice of Gaussian integers. -/
theorem nonempty_homeomorph_torus :
    Nonempty (RiemannSurfaceModuliModels.Tor ≃ₜ FiniteTypeSurface 1 ∅) := by
  obtain ⟨e⟩ := nonempty_homeomorph_closedSurface 1
  exact ⟨(RiemannSurfaceModuliModels.polygonHomeomorph.symm.trans
    (ClosedSurfaceSanity.skeinHomeomorph 1)).trans e.symm⟩

/-- The torus with one puncture is the complement of a point in the torus, the product of two
circles, whichever point of `ClosedSurface 1` is the puncture. -/
theorem nonempty_homeomorph_puncturedTorus (p : ClosedSurface 1) :
    Nonempty (FiniteTypeSurface 1 {p} ≃ₜ
      ({ClosedSurfaceSanity.torusHomeomorph p}ᶜ : Set (Circle × Circle))) :=
  ⟨ClosedSurfaceSanity.torusHomeomorph.subtype fun x => by
    rw [Finset.mem_singleton, mem_compl_iff, mem_singleton_iff]
    exact ClosedSurfaceSanity.torusHomeomorph.injective.eq_iff.not.symm⟩

/-- The sphere with punctures, one of them at infinity: when the punctures are the point at
infinity of the Riemann sphere and the points of a finite set `F` of the plane, the surface is
the plane without the points of `F`. -/
theorem nonempty_homeomorph_puncturedPlane (V : Finset (ClosedSurface 0)) (F : Finset ℂ)
    (hV : ∀ x, x ∈ V ↔ ClosedSurfaceSanity.sphereHomeomorph x = OnePoint.infty ∨
      ∃ z ∈ F, ClosedSurfaceSanity.sphereHomeomorph x = (z : OnePoint ℂ)) :
    Nonempty (FiniteTypeSurface 0 V ≃ₜ ((↑F : Set ℂ)ᶜ : Set ℂ)) := by
  have hemb : IsEmbedding (fun z : ((↑F : Set ℂ)ᶜ : Set ℂ) => ((z : ℂ) : OnePoint ℂ)) :=
    OnePoint.isOpenEmbedding_coe.toIsEmbedding.comp IsEmbedding.subtypeVal
  have hrange : range (fun z : ((↑F : Set ℂ)ᶜ : Set ℂ) => ((z : ℂ) : OnePoint ℂ)) =
      {y : OnePoint ℂ | ClosedSurfaceSanity.sphereHomeomorph.symm y ∉ V} := by
    ext y
    simp only [mem_range, mem_ofPred_eq, hV, Homeomorph.apply_symm_apply]
    constructor
    · rintro ⟨z, rfl⟩ (h | ⟨w, hw, h⟩)
      · exact OnePoint.coe_ne_infty _ h
      · exact z.2 (by rw [OnePoint.coe_eq_coe.1 h]; exact hw)
    · intro h
      induction y using OnePoint.rec with
      | infty => exact absurd (Or.inl rfl) h
      | coe z => exact ⟨⟨z, fun hz => h (Or.inr ⟨z, hz, rfl⟩)⟩, rfl⟩
  exact ⟨(ClosedSurfaceSanity.sphereHomeomorph.subtype (p := fun x => x ∉ V)
    (q := fun y => ClosedSurfaceSanity.sphereHomeomorph.symm y ∉ V) (fun x => by simp)).trans
      ((Homeomorph.setCongr hrange).symm.trans hemb.toHomeomorph.symm)⟩

/-- For every finite set `F` of the plane there is a sphere with `|F| + 1` punctures that is the
plane without the points of `F`. -/
theorem exists_puncturedSphere (F : Finset ℂ) :
    ∃ V : Finset (ClosedSurface 0), V.card = F.card + 1 ∧
      Nonempty (FiniteTypeSurface 0 V ≃ₜ ((↑F : Set ℂ)ᶜ : Set ℂ)) := by
  have hinf : (OnePoint.infty : OnePoint ℂ) ∉
      F.map ⟨fun z : ℂ => (z : OnePoint ℂ), OnePoint.coe_injective⟩ := by
    simp
  refine ⟨(Finset.cons OnePoint.infty _ hinf).map
    ClosedSurfaceSanity.sphereHomeomorph.symm.toEquiv.toEmbedding, by simp, ?_⟩
  refine nonempty_homeomorph_puncturedPlane _ F fun x => ?_
  rw [Finset.mem_map_equiv, Finset.mem_cons, Finset.mem_map]
  exact or_congr Iff.rfl (exists_congr fun z => and_congr Iff.rfl eq_comm)

/-- The sphere with two punctures is the plane without the origin, an open annulus. -/
theorem exists_twicePuncturedSphere :
    ∃ V : Finset (ClosedSurface 0), V.card = 2 ∧
      Nonempty (FiniteTypeSurface 0 V ≃ₜ (({0} : Set ℂ)ᶜ : Set ℂ)) := by
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_puncturedSphere {0}
  exact ⟨V, by simpa using hV, ⟨e.trans (Homeomorph.setCongr (by simp))⟩⟩

/-- The sphere with four punctures `S_{0,4}` is the plane without three points. -/
theorem exists_fourPuncturedSphere :
    ∃ V : Finset (ClosedSurface 0), V.card = 4 ∧
      Nonempty (FiniteTypeSurface 0 V ≃ₜ (({0, 1, -1} : Set ℂ)ᶜ : Set ℂ)) := by
  have h : ({0, 1, -1} : Finset ℂ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_puncturedSphere {0, 1, -1}
  exact ⟨V, by rw [hV, h], ⟨e.trans (Homeomorph.setCongr (by simp))⟩⟩

/-- The surface of genus three with one puncture, for any point `p` of the closed surface of
genus three: it is not compact, and it is the complement of `p`, an open dense subset of the
closed surface. -/
theorem genusThree_oncePunctured (p : ClosedSurface 3) :
    ¬ CompactSpace (FiniteTypeSurface 3 {p}) ∧
      range (FiniteTypeSurface.toCompletion : C(FiniteTypeSurface 3 {p}, ClosedSurface 3)) =
        {p}ᶜ ∧
      IsOpen ({p}ᶜ : Set (ClosedSurface 3)) ∧ Dense ({p}ᶜ : Set (ClosedSurface 3)) := by
  have hr := range_toCompletion 3 {p}
  rw [Finset.coe_singleton] at hr
  refine ⟨fun h => Finset.singleton_ne_empty p ((compactSpace_iff 3 {p}).1 h), hr, ?_, ?_⟩
  · rw [← hr]
    exact (isOpenEmbedding_toCompletion 3 {p}).isOpen_range
  · rw [← hr]
    exact denseRange_toCompletion 3 {p}

end FiniteTypeSurfaceSanity

/-! Tests for the geometric intersection number: its agreement with
`Surface.geometricIntersection`, its values for curves on the torus and in the plane, and its
first properties. -/

namespace GeometricIntersectionSanity

open Set Topology unitInterval

variable {F : Type*} [TopologicalSpace F]

/-- The geometric intersection number is that of `Surface.geometricIntersection`: the least
number of points of `α' ∩ β'` over the sets `α'`, `β'` into which isotopies of `F` with compact
support carry `α` and `β`. -/
theorem geometricIntersection_eq_surface (α β : Set F) :
    geometricIntersection α β = Surface.geometricIntersection α β :=
  rfl

/-- The number is symmetric in the two sets. -/
theorem geometricIntersection_comm (α β : Set F) :
    geometricIntersection α β = geometricIntersection β α := by
  rw [geometricIntersection_eq_surface, geometricIntersection_eq_surface,
    Surface.geometricIntersection_comm]

/-- The number is at most the number of points in which the two sets meet as they stand. -/
theorem geometricIntersection_le_encard_inter (α β : Set F) :
    geometricIntersection α β ≤ (α ∩ β).encard := by
  rw [geometricIntersection_eq_surface]
  exact Surface.geometricIntersection_le_encard_inter_self α β

/-- The least number of points is attained: some isotopy with compact support carries `β` to a
set `β'` that meets `α` in exactly `i(α, β)` points. -/
theorem exists_isotopy_encard_inter_eq (α β : Set F) :
    ∃ H : I → F ≃ₜ F, Continuous (fun p : I × F => H p.1 p.2) ∧ H 0 = .refl F ∧
      (∃ K, IsCompact K ∧ ∀ t, ∀ x ∉ K, H t x = x) ∧
      (α ∩ H 1 '' β).encard = geometricIntersection α β := by
  obtain ⟨β', ⟨H, hc, h0, hK, rfl⟩, h⟩ := Surface.exists_isotopic_encard_inter_eq α β
  exact ⟨H, hc, h0, hK, by rw [h, geometricIntersection_eq_surface]⟩

/-- The number does not change when the first set is moved by an isotopy with compact
support. -/
theorem geometricIntersection_image_isotopy (H : I → F ≃ₜ F)
    (hc : Continuous (fun p : I × F => H p.1 p.2)) (h0 : H 0 = .refl F)
    (hK : ∃ K, IsCompact K ∧ ∀ t, ∀ x ∉ K, H t x = x) (α β : Set F) :
    geometricIntersection (H 1 '' α) β = geometricIntersection α β := by
  rw [geometricIntersection_eq_surface, geometricIntersection_eq_surface]
  exact (Surface.geometricIntersection_congr_left ⟨H, hc, h0, hK, rfl⟩ β).symm

/-- A homeomorphism of surfaces preserves the number. -/
theorem geometricIntersection_image_homeomorph {F' : Type*} [TopologicalSpace F'] (e : F ≃ₜ F')
    (α β : Set F) : geometricIntersection (e '' α) (e '' β) = geometricIntersection α β := by
  rw [geometricIntersection_eq_surface, geometricIntersection_eq_surface,
    Surface.geometricIntersection_image]

/-- The empty 1-manifold meets nothing. -/
theorem geometricIntersection_empty_left (β : Set F) : geometricIntersection ∅ β = 0 := by
  rw [geometricIntersection_eq_surface, Surface.geometricIntersection_empty_left]

/-- On the torus the meridian and the longitude have geometric intersection number `1`. -/
theorem geometricIntersection_torus_meridian_longitude :
    geometricIntersection {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.1 = 1} = 1 := by
  rw [geometricIntersection_eq_surface, Surface.geometricIntersection_torus_meridian_longitude]

/-- On the torus the curves of coprime slopes `(p, q)` and `(r, s)` have geometric intersection
number `|p s - q r|`. -/
theorem geometricIntersection_torus_slope {p q r s : ℤ} (hpq : IsCoprime p q)
    (hrs : IsCoprime r s) :
    geometricIntersection (range fun z : Circle => (z ^ p, z ^ q))
      (range fun z : Circle => (z ^ r, z ^ s)) = (p * s - q * r).natAbs := by
  rw [geometricIntersection_eq_surface, Surface.geometricIntersection_torus_slope hpq hrs]

/-- The curves of slopes `(2, 3)` and `(1, 1)` on the torus cannot be made to meet in fewer
than one point, and those of slopes `(2, 3)` and `(3, 2)` in fewer than five. -/
theorem geometricIntersection_torus_examples :
    geometricIntersection (range fun z : Circle => (z ^ (2 : ℤ), z ^ (3 : ℤ)))
        (range fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ))) = 1 ∧
      geometricIntersection (range fun z : Circle => (z ^ (2 : ℤ), z ^ (3 : ℤ)))
        (range fun z : Circle => (z ^ (3 : ℤ), z ^ (2 : ℤ))) = 5 := by
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have h32 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have h11 : IsCoprime (1 : ℤ) 1 := isCoprime_one_left
  constructor
  · rw [geometricIntersection_torus_slope h23 h11]
    norm_num
  · rw [geometricIntersection_torus_slope h23 h32]
    norm_num

/-- The least number is taken over isotopic copies: the meridian of the torus meets itself in
infinitely many points, and its geometric intersection number with itself is `0`. -/
theorem geometricIntersection_torus_meridian_self :
    geometricIntersection {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = 1} = 0 := by
  rw [geometricIntersection_eq_surface, Surface.geometricIntersection_torus_meridian_self]

/-- A 1-manifold with two components: two parallel meridians of the torus have geometric
intersection number `2 |s|` with the curve of coprime slope `(r, s)`. -/
theorem geometricIntersection_torus_two_meridians_slope {r s : ℤ} (hrs : IsCoprime r s) :
    geometricIntersection ({p : Circle × Circle | p.2 = 1} ∪ {p : Circle × Circle | p.2 = -1})
      (range fun z : Circle => (z ^ r, z ^ s)) = ((2 * s.natAbs : ℕ) : ℕ∞) := by
  rw [geometricIntersection_eq_surface, Surface.geometricIntersection_torus_two_meridians_slope hrs]

/-- In the plane two compact sets can be moved apart: their number is `0`. -/
theorem geometricIntersection_complex_eq_zero {α β : Set ℂ} (hα : IsCompact α)
    (hβ : IsCompact β) : geometricIntersection α β = 0 := by
  rw [geometricIntersection_eq_surface, Surface.geometricIntersection_complex_eq_zero hα hβ]

/-- A point of the plane has number `0` with itself, though it meets itself in one point. -/
theorem geometricIntersection_complex_zero_zero :
    geometricIntersection ({0} : Set ℂ) {0} = 0 :=
  geometricIntersection_complex_eq_zero isCompact_singleton isCompact_singleton

/-- The isotopies have compact support: a straight line of the plane cannot be moved off
itself, since far away it stays where it is. -/
theorem geometricIntersection_complex_line_self :
    geometricIntersection {z : ℂ | z.re = 0} {z : ℂ | z.re = 0} = ⊤ := by
  rw [geometricIntersection_eq_surface]
  refine top_le_iff.1 (Surface.le_geometricIntersection fun α' β' hα hβ => ?_)
  obtain ⟨h, -, -, ⟨S, hS, hhS⟩, rfl⟩ := hα
  obtain ⟨k, -, -, ⟨T, hT, hkT⟩, rfl⟩ := hβ
  obtain ⟨R, hR⟩ := (hS.union hT).isBounded.exists_norm_le
  have hinf : (Complex.ofReal '' Ioi R).Infinite :=
    (Ioi_infinite R).image Complex.ofReal_injective.injOn
  refine top_le_iff.2 (Set.encard_eq_top_iff.2 (((hinf.image (f := fun z => Complex.I * z)
    (mul_right_injective₀ Complex.I_ne_zero).injOn)).mono ?_))
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have hmem : Complex.I * (y : ℂ) ∉ S ∪ T := fun hm => by
    have h1 := hR _ hm
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    exact absurd (lt_of_lt_of_le hy ((le_abs_self y).trans h1)) (lt_irrefl R)
  have hl : Complex.I * (y : ℂ) ∈ {z : ℂ | z.re = 0} := by simp
  exact ⟨⟨_, hl, hhS 1 _ fun hm => hmem (.inl hm)⟩, ⟨_, hl, hkT 1 _ fun hm => hmem (.inr hm)⟩⟩

/-- The value `⊤` occurs where no two copies meet in a finite set: the whole circle, inside the
circle, with itself. -/
theorem geometricIntersection_circle_univ_univ :
    geometricIntersection (univ : Set Circle) univ = ⊤ := by
  rw [geometricIntersection_eq_surface, Surface.geometricIntersection_circle_univ_univ]

end GeometricIntersectionSanity

/-!
Tests for the sign of a crossing: the orientation of an ordered pair of tangent vectors of the
plane.
-/

namespace CrossingSignSanity

open FiniteTypeSurface ComplexConjugate

/-- The sign of the determinant of the pair. -/
theorem crossingSign_eq (v w : ℂ) :
    crossingSign v w = SignType.sign ((conj v * w).im) := by
  rw [crossingSign]
  congr 2
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The pair `(1, i)`, the standard basis of the plane in its usual order, is positive. -/
theorem crossingSign_one_I : crossingSign 1 Complex.I = 1 := by
  simp [crossingSign]

/-- The pair `(i, 1)` is negative. -/
theorem crossingSign_I_one : crossingSign Complex.I 1 = -1 := by
  simp [crossingSign]

/-- Only the sign of the determinant counts, not its size: `(2, i)` has sign `1`. -/
theorem crossingSign_two_I : crossingSign 2 Complex.I = 1 := by
  simp [crossingSign]

/-- Exchanging the two vectors changes the sign. -/
theorem crossingSign_swap (v w : ℂ) : crossingSign w v = -crossingSign v w := by
  rw [crossingSign, crossingSign, ← SignType.coe_neg, ← Left.sign_neg, neg_sub]
  congr 3 <;> ring

/-- A vector and a real multiple of it do not cross: the sign is `0`. -/
theorem crossingSign_smul_self (r : ℝ) (v : ℂ) : crossingSign v (r • v) = 0 := by
  rw [crossingSign]
  have h : v.re * (r • v).im - v.im * (r • v).re = 0 := by
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [h, sign_zero, SignType.coe_zero]

/-- The sign is `1` exactly for a positively oriented pair. -/
theorem crossingSign_eq_one_iff (v w : ℂ) :
    crossingSign v w = 1 ↔ 0 < v.re * w.im - v.im * w.re := by
  rw [crossingSign]
  constructor
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.1 hn) with h1 | h1
    · rw [sign_neg h1] at h
      exact absurd h (by decide)
    · rw [h1, sign_zero] at h
      exact absurd h (by decide)
  · intro h
    rw [sign_pos h]
    rfl

/-- Multiplying both vectors by a nonzero complex number, a rotation with a dilation, keeps the
sign. -/
theorem crossingSign_mul_left {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    crossingSign (z * v) (z * w) = crossingSign v w := by
  rw [crossingSign, crossingSign]
  have h : (z * v).re * (z * w).im - (z * v).im * (z * w).re =
      Complex.normSq z * (v.re * w.im - v.im * w.re) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  rw [h, sign_mul, sign_pos (Complex.normSq_pos.2 hz), one_mul]

/-- Complex conjugation, which reverses the orientation of the plane, changes the sign. -/
theorem crossingSign_conj (v w : ℂ) : crossingSign (conj v) (conj w) = -crossingSign v w := by
  rw [crossingSign, crossingSign, ← SignType.coe_neg, ← Left.sign_neg]
  congr 2
  simp only [Complex.conj_re, Complex.conj_im]
  ring

end CrossingSignSanity

/-! Tests for `FiniteTypeSurface.IsPeripheralCurve`: a peripheral curve bounds a disc of the closed
surface that holds exactly one puncture. The circle of radius `1/2` in the polygon punctured at
its centre is one; with all the punctures inside it, this circle is peripheral exactly when there
is one puncture; a surface without punctures has none; the image of a peripheral curve in the
closed surface is a trivial curve. On diagrams: the empty diagram is peripheral, and so is the
diagram over the circle about one puncture. -/

namespace PeripheralCurveSanity

open Set Topology ClosedSurfaceSanity FiniteTypeSurface SurfaceFramedLink unitInterval

/-- The centre of the disc. -/
noncomputable def centre : Metric.closedBall (0 : ℂ) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- In the surface of genus `g` punctured at one point inside the circle of radius `1/2` about
the centre of the polygon, this circle is peripheral: it bounds the disc of radius `1/2`, which
holds the puncture. -/
theorem isPeripheralCurve_circle_of_norm_lt (g : ℕ) (p : Metric.closedBall (0 : ℂ) 1)
    (hp : ‖(p : ℂ)‖ < 1 / 2) :
    IsPeripheralCurve (g := g) (V := {mk g p})
      {x | ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 / 2 ∧ mk g z = x.1} := by
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, (2⁻¹ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_ofNat]
    linarith
  let half : Metric.closedBall (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 := fun z => ⟨2⁻¹ * z, hmem z⟩
  have hhalf : IsEmbedding half :=
    ((Homeomorph.mulLeft₀ (2⁻¹ : ℂ) (by norm_num)).isEmbedding.comp
      IsEmbedding.subtypeVal).codRestrict _ hmem
  have h2p : (2 : ℂ) * p ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
    linarith
  refine ⟨_, (isOpenEmbedding_mk_ball g).isEmbedding.comp hhalf, ?_, mk g p, ⟨?_, ?_⟩, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖(2⁻¹ : ℂ) * z‖ = 1 / 2 := by
        rw [norm_mul, norm_inv, Complex.norm_ofNat, show ‖(z : ℂ)‖ = 1 from hz]
        norm_num
      have hne : mk g ⟨2⁻¹ * z, Metric.ball_subset_closedBall (hmem z)⟩ ∉
          ({mk g p} : Finset (ClosedSurface g)) := by
        rw [Finset.mem_singleton, mk_eq_mk_iff_of_norm_lt g (by linarith)]
        intro h
        have h0 := congrArg (fun w : Metric.closedBall (0 : ℂ) 1 => ‖(w : ℂ)‖) h
        simp only at h0
        rw [hz'] at h0
        linarith
      exact ⟨⟨_, hne⟩, ⟨⟨2⁻¹ * z, Metric.ball_subset_closedBall (hmem z)⟩, hz', rfl⟩, rfl⟩
    · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
      have h2 : (2 : ℂ) * z ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat, hz]
        norm_num
      refine ⟨⟨2 * z, h2⟩, ?_, ?_⟩
      · show ‖(2 : ℂ) * z‖ = 1
        rw [norm_mul, Complex.norm_ofNat, hz]
        norm_num
      · rw [← hzx]
        show mk g ⟨2⁻¹ * (2 * (z : ℂ)), _⟩ = mk g z
        congr 1
        exact Subtype.ext (by simp)
  · simp
  · refine ⟨⟨2 * p, h2p⟩, ?_⟩
    show mk g ⟨2⁻¹ * (2 * (p : ℂ)), _⟩ = mk g p
    congr 1
    exact Subtype.ext (by simp)
  · rintro v ⟨hv, -⟩
    simpa using hv

/-- In the surface of genus `g` punctured at the centre of the polygon, the circle of radius
`1/2` about the centre is peripheral: it bounds the disc of radius `1/2`, which holds the
puncture. -/
theorem isPeripheralCurve_circle (g : ℕ) :
    IsPeripheralCurve (g := g) (V := {mk g centre})
      {x | ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 / 2 ∧ mk g z = x.1} :=
  isPeripheralCurve_circle_of_norm_lt g centre (by simp [centre])

/-- A disc of the closed surface bounded by the circle of radius `1/2` about the centre of the
polygon holds all the punctures inside the circle or none of them. So if every puncture lies
inside the circle and the circle is peripheral, there is exactly one puncture. -/
theorem card_eq_one_of_isPeripheralCurve_circle (g : ℕ) (V : Finset (ClosedSurface g))
    (hV : ∀ v ∈ V, ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 / 2 ∧ mk g z = v)
    (h : IsPeripheralCurve (V := V)
      {x | ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 / 2 ∧ mk g z = x.1}) :
    V.card = 1 := by
  classical
  have := t2Space g
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨e, he, hC, v₀, ⟨hv₀, hv₀e⟩, huniq⟩ := h
  -- the rim of the disc goes onto the circle of radius `1/2`
  have hrim : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ∃ w : Metric.closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 / 2 ∧ mk g w = e z := by
    intro z hz
    have hmem : e z ∈ e '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := ⟨z, hz, rfl⟩
    rw [hC] at hmem
    obtain ⟨x, ⟨w, hw, hwx⟩, hx⟩ := hmem
    exact ⟨w, hw, hwx.trans hx⟩
  have hcirc : ∀ w : Metric.closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 / 2 →
      ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧ e z = mk g w := by
    intro w hw
    have hwV : mk g w ∉ V := by
      intro hmem
      obtain ⟨z, hz, hzw⟩ := hV _ hmem
      have h1 := (mk_eq_mk_iff_of_norm_lt g (show ‖(w : ℂ)‖ < 1 by linarith)).1 hzw
      rw [h1] at hz
      linarith
    have hmem : mk g w ∈ Subtype.val '' {x : FiniteTypeSurface g V |
        ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 / 2 ∧ mk g z = x.1} :=
      ⟨⟨mk g w, hwV⟩, ⟨w, hw, rfl⟩, rfl⟩
    rw [← hC] at hmem
    exact hmem
  -- the open disc of radius `1/2` and the closed one, in the closed surface
  have hAopen : IsOpen (mk g '' {z | ‖(z : ℂ)‖ < 1 / 2}) := by
    have hA : mk g '' {z | ‖(z : ℂ)‖ < 1 / 2} =
        (fun z : Metric.ball (0 : ℂ) 1 => mk g ⟨z, Metric.ball_subset_closedBall z.2⟩) ''
          (Subtype.val ⁻¹' Metric.ball (0 : ℂ) (1 / 2)) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, mem_ball_zero_iff.2 (lt_trans hz (by norm_num))⟩, mem_ball_zero_iff.2 hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, Metric.ball_subset_closedBall z.2⟩, mem_ball_zero_iff.1 hz, rfl⟩
    rw [hA]
    exact (isOpenEmbedding_mk_ball g).isOpenMap _
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hBclosed : IsClosed (mk g '' {z | ‖(z : ℂ)‖ ≤ 1 / 2}) :=
    ((isClosed_le (continuous_norm.comp continuous_subtype_val)
      continuous_const).isCompact.image (isQuotientMap_mk g).continuous).isClosed
  -- the open disc in the source is connected, and its image misses the circle
  have hint : IsPreconnected {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} =
        Metric.ball (0 : ℂ) 1 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact mem_ball_zero_iff.2 hw
      · intro hz
        exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩
    rw [himg]
    exact (convex_ball (0 : ℂ) 1).isPreconnected
  have hcover : e '' {z | ‖(z : ℂ)‖ < 1} ⊆
      mk g '' {z | ‖(z : ℂ)‖ < 1 / 2} ∪ (mk g '' {z | ‖(z : ℂ)‖ ≤ 1 / 2})ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzB : e z ∈ mk g '' {z | ‖(z : ℂ)‖ ≤ 1 / 2}
    · obtain ⟨w, hw, hwz⟩ := hzB
      rcases (show ‖(w : ℂ)‖ ≤ 1 / 2 from hw).lt_or_eq with hlt | heq
      · exact Or.inl ⟨w, hlt, hwz⟩
      · obtain ⟨z', hz', hz'w⟩ := hcirc w heq
        rw [he.injective (hz'w.trans hwz)] at hz'
        exact absurd hz' (ne_of_lt hz)
    · exact Or.inr hzB
  have hdisj : Disjoint (mk g '' {z | ‖(z : ℂ)‖ < 1 / 2})
      (mk g '' {z | ‖(z : ℂ)‖ ≤ 1 / 2})ᶜ :=
    disjoint_compl_right_iff_subset.2
      (image_mono fun z (hz : ‖(z : ℂ)‖ < 1 / 2) => le_of_lt hz)
  rcases IsPreconnected.subset_or_subset hAopen hBclosed.isOpen_compl hdisj hcover
    (hint.image e he.continuous.continuousOn) with hin | hout
  · -- the disc lies inside the circle: it is the whole disc of radius `1/2`
    have hloc : ∀ z : Metric.closedBall (0 : ℂ) 1, ∃ w : Metric.closedBall (0 : ℂ) 1,
        (‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 / 2) ∧ (‖(z : ℂ)‖ = 1 → ‖(w : ℂ)‖ = 1 / 2) ∧
          ‖(w : ℂ)‖ < 1 ∧ mk g w = e z := by
      intro z
      rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hlt | heq
      · obtain ⟨w, hw, hwz⟩ := hin ⟨z, hlt, rfl⟩
        exact ⟨w, fun _ => hw, fun h => absurd h (ne_of_lt hlt),
          lt_trans hw (by norm_num), hwz⟩
      · obtain ⟨w, hw, hwz⟩ := hrim z heq
        exact ⟨w, fun h => absurd heq (ne_of_lt h), fun _ => hw, by rw [hw]; norm_num, hwz⟩
    have hrange : ∀ z, e z ∈ range
        (fun z : Metric.ball (0 : ℂ) 1 => mk g ⟨z, Metric.ball_subset_closedBall z.2⟩) := by
      intro z
      obtain ⟨w, -, -, hw, hwz⟩ := hloc z
      exact ⟨⟨w, mem_ball_zero_iff.2 hw⟩, hwz⟩
    -- the disc read in the chart of the open cell
    let φ := (isOpenEmbedding_mk_ball g).isEmbedding.toHomeomorph
    let G : Metric.closedBall (0 : ℂ) 1 → ℂ := fun z => (φ.symm ⟨e z, hrange z⟩ : ℂ)
    have hGc : Continuous G :=
      continuous_subtype_val.comp (φ.symm.continuous.comp (he.continuous.subtype_mk hrange))
    have hGi : Function.Injective G := fun z z' h =>
      he.injective (congrArg Subtype.val (φ.symm.injective (Subtype.ext h)))
    have hGmem : ∀ z, G z ∈ Metric.closedBall (0 : ℂ) 1 := fun z =>
      Metric.ball_subset_closedBall (φ.symm ⟨e z, hrange z⟩).2
    have hGe : ∀ z, mk g ⟨G z, hGmem z⟩ = e z := fun z =>
      congrArg Subtype.val (φ.apply_symm_apply ⟨e z, hrange z⟩)
    have hGw : ∀ (z : Metric.closedBall (0 : ℂ) 1) (w : Metric.closedBall (0 : ℂ) 1),
        ‖(w : ℂ)‖ < 1 → mk g w = e z → G z = w := fun z w hw hwz =>
      congrArg Subtype.val ((mk_eq_mk_iff_of_norm_lt g hw).1 ((hGe z).trans hwz.symm))
    let F : ℂ → ℂ := fun z => if h : z ∈ Metric.closedBall (0 : ℂ) 1 then G ⟨z, h⟩ else 0
    have hF : ∀ z : Metric.closedBall (0 : ℂ) 1, F z = G z := fun z => dif_pos z.2
    have hFc : ContinuousOn F (Metric.closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hGc using 1
      exact funext hF
    have hFi : InjOn F (Metric.closedBall 0 1) := fun z hz z' hz' h => by
      have h' := hGi ((hF ⟨z, hz⟩).symm.trans (h.trans (hF ⟨z', hz'⟩)))
      exact congrArg Subtype.val h'
    have hfill : Metric.ball (0 : ℂ) (1 / 2) ⊆ F '' Metric.ball 0 1 := by
      refine Complex.subset_image_ball_of_disjoint_image_sphere hFc hFi
        (convex_ball (0 : ℂ) (1 / 2)).isPreconnected ?_ ?_
      · obtain ⟨w, hw, -, hw1, hwz⟩ := hloc centre
        refine ⟨F 0, ?_, 0, Metric.mem_ball_self zero_lt_one, rfl⟩
        rw [show F 0 = G centre from hF centre, hGw centre w hw1 hwz]
        exact mem_ball_zero_iff.2 (hw (by simp [centre]))
      · rw [disjoint_left]
        rintro _ hx ⟨z, hz, rfl⟩
        have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
        obtain ⟨w, -, hw, hw1, hwz⟩ := hloc ⟨z, mem_closedBall_zero_iff.2 hz1.le⟩
        rw [hF ⟨z, mem_closedBall_zero_iff.2 hz1.le⟩, hGw _ w hw1 hwz, mem_ball_zero_iff,
          hw hz1] at hx
        exact lt_irrefl _ hx
    -- so every puncture is in the disc, and there is one only
    refine Finset.card_eq_one.2 ⟨v₀, Finset.eq_singleton_iff_unique_mem.2 ⟨hv₀, fun v hv => ?_⟩⟩
    refine huniq v ⟨hv, ?_⟩
    obtain ⟨z, hz, rfl⟩ := hV v hv
    obtain ⟨x, hx, hxz⟩ := hfill (mem_ball_zero_iff.2 hz)
    have hx' : x ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hx
    refine ⟨⟨x, hx'⟩, ?_⟩
    rw [← hGe ⟨x, hx'⟩]
    congr 1
    exact Subtype.ext ((hF ⟨x, hx'⟩).symm.trans hxz)
  · -- the disc lies outside the circle: it holds no puncture
    exfalso
    obtain ⟨z₀, hz₀, hzv⟩ := hV v₀ hv₀
    obtain ⟨x, hx⟩ := hv₀e
    rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hlt | heq
    · exact hout ⟨x, hlt, rfl⟩ ⟨z₀, le_of_lt hz₀, hzv.trans hx.symm⟩
    · obtain ⟨w, hw, hwx⟩ := hrim x heq
      have h1 := (mk_eq_mk_iff_of_norm_lt g (show ‖(z₀ : ℂ)‖ < 1 by linarith)).1
        (hwx.trans (hx.trans hzv.symm))
      rw [h1] at hw
      linarith

/-- With all the punctures inside the circle of radius `1/2` about the centre of the polygon,
the circle is peripheral exactly when there is one puncture: around two or more punctures it is
not. -/
theorem isPeripheralCurve_circle_iff (g : ℕ) (V : Finset (ClosedSurface g))
    (hV : ∀ v ∈ V, ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 / 2 ∧ mk g z = v) :
    IsPeripheralCurve (V := V)
      {x | ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 / 2 ∧ mk g z = x.1} ↔
      V.card = 1 := by
  refine ⟨card_eq_one_of_isPeripheralCurve_circle g V hV, fun h => ?_⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
  obtain ⟨p, hp, rfl⟩ := hV v (Finset.mem_singleton_self v)
  exact isPeripheralCurve_circle_of_norm_lt g p hp

/-- The point `1/4` of the disc. -/
noncomputable def quarter : Metric.closedBall (0 : ℂ) 1 :=
  ⟨1 / 4, by rw [mem_closedBall_zero_iff]; norm_num⟩

open Classical in
/-- In the surface of genus `g` punctured at the centre of the polygon and at the point `1/4`,
the circle of radius `1/2` about the centre is not peripheral: it runs around two punctures. -/
theorem not_isPeripheralCurve_circle_two (g : ℕ) :
    ¬IsPeripheralCurve (g := g) (V := {mk g centre, mk g quarter})
      {x | ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 / 2 ∧ mk g z = x.1} := by
  have hne : mk g centre ≠ mk g quarter := by
    rw [Ne, mk_eq_mk_iff_of_norm_lt g (by norm_num [quarter])]
    intro h
    have h0 := congrArg (fun w : Metric.closedBall (0 : ℂ) 1 => (w : ℂ)) h
    norm_num [centre, quarter] at h0
  rw [isPeripheralCurve_circle_iff, Finset.card_pair hne]
  · norm_num
  · intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ⟨centre, by norm_num [centre], rfl⟩
    · rw [Finset.mem_singleton.1 hv]
      exact ⟨quarter, by norm_num [quarter], rfl⟩

/-- A surface without punctures has no peripheral curve. -/
theorem not_isPeripheralCurve_of_empty (g : ℕ) (C : Set (FiniteTypeSurface g ∅)) :
    ¬IsPeripheralCurve C := by
  rintro ⟨e, -, -, v, ⟨hv, -⟩, -⟩
  exact absurd hv (Finset.notMem_empty v)

/-- The empty set is not a peripheral curve: a peripheral curve is a circle. (The empty diagram is
peripheral all the same, for it has no component: `isPeripheral_empty`.) -/
theorem not_isPeripheralCurve_empty (g : ℕ) (V : Finset (ClosedSurface g)) :
    ¬IsPeripheralCurve (∅ : Set (FiniteTypeSurface g V)) := by
  rintro ⟨e, -, h, -⟩
  rw [image_empty] at h
  have h1 : e ⟨1, by simp⟩ ∈ e '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
    ⟨_, by simp, rfl⟩
  rw [h] at h1
  exact h1

/-- A peripheral curve bounds a disc of the closed surface: its image there is a trivial curve,
so a simple closed curve. -/
theorem isTrivialCurve_image_of_isPeripheralCurve {g : ℕ} {V : Finset (ClosedSurface g)}
    {C : Set (FiniteTypeSurface g V)} (h : IsPeripheralCurve C) :
    Surface.BoundsDisk (Subtype.val '' C) ∧ Surface.IsSimpleClosedCurve (Subtype.val '' C) := by
  obtain ⟨e, he, hC, -⟩ := h
  exact ⟨⟨e, he, hC⟩, TrivialCurveSanity.isSimpleClosedCurve_of_isTrivialCurve ⟨e, he, hC⟩⟩

/-- The disc bounded by a peripheral curve holds a puncture: a peripheral curve passes through no
puncture, and the punctures are not all outside the disc that it bounds. -/
theorem exists_mem_of_isPeripheralCurve {g : ℕ} {V : Finset (ClosedSurface g)}
    {C : Set (FiniteTypeSurface g V)} (h : IsPeripheralCurve C) :
    V.Nonempty ∧ ∀ v ∈ V, v ∉ Subtype.val '' C := by
  obtain ⟨e, -, -, v, ⟨hv, -⟩, -⟩ := h
  exact ⟨⟨v, hv⟩, fun w hw ⟨x, _, hx⟩ => x.2 (hx ▸ hw)⟩

/-- The source's example, the empty simple diagram: a diagram is peripheral when each of its
component loops is a peripheral curve, and the empty diagram has no component. The empty set is
still not a peripheral curve, a curve being a circle. -/
theorem isPeripheral_empty (g : ℕ) (V : Finset (ClosedSurface g)) :
    IsPeripheral (FramedLink.empty (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) ∧
      ¬IsPeripheralCurve (∅ : Set (FiniteTypeSurface g V)) :=
  ⟨⟨⟨fun k => k.elim, fun a => a.1.elim, fun k => k.elim⟩, fun k => k.elim⟩,
    not_isPeripheralCurve_empty g V⟩

/-- A diagram with one component is peripheral exactly when the loop under its core is a
peripheral curve. -/
theorem isPeripheral_iff_of_unique {g : ℕ} {V : Finset (ClosedSurface g)}
    (L : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) [Unique L.ι] :
    IsPeripheral L ↔ IsSimpleDiagram L ∧ IsPeripheralCurve (range (core L default)) :=
  ⟨fun h => ⟨h.1, h.2 default⟩,
    fun h => ⟨h.1, fun k => by rw [Unique.eq_default k]; exact h.2⟩⟩

/-- A diagram with two components is peripheral exactly when both loops under its cores are
peripheral curves. -/
theorem isPeripheral_iff_of_pair {g : ℕ} {V : Finset (ClosedSurface g)}
    (L : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) (a b : L.ι)
    (hab : ∀ k, k = a ∨ k = b) :
    IsPeripheral L ↔
      IsSimpleDiagram L ∧ IsPeripheralCurve (range (core L a)) ∧
        IsPeripheralCurve (range (core L b)) :=
  ⟨fun h => ⟨h.1, h.2 a, h.2 b⟩,
    fun h => ⟨h.1, fun k => by rcases hab k with rfl | rfl; exacts [h.2.1, h.2.2]⟩⟩

/-- The point of the polygon at radius `(3 + 2t)/8` in the direction `θ`: for `t` in the unit
interval these points sweep the annulus between the radii `3/8` and `5/8`. -/
noncomputable def annulusPoint (θ : Circle) (t : I) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(((3 + 2 * (t : ℝ)) / 8 : ℝ) : ℂ) * θ, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.1])]
    linarith [t.2.2]⟩

/-- The point at radius `(3 + 2t)/8` has this norm. -/
theorem norm_annulusPoint (θ : Circle) (t : I) :
    ‖(annulusPoint θ t : ℂ)‖ = (3 + 2 * (t : ℝ)) / 8 := by
  rw [annulusPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [t.2.1])]

/-- The diagram over the circle of radius `1/2` about the puncture at the centre of the polygon:
one component, whose solid torus lies over the annulus between the radii `3/8` and `5/8`, at
heights between `-1/2` and `1/2`; its framing annulus is vertical. -/
noncomputable def circleLink (g : ℕ) :
    FramedLink (FiniteTypeSurface g {mk g centre} × Ioo (-1 : ℝ) 1) where
  ι := Unit
  toFun _ :=
    { toFun := fun x => (⟨mk g (annulusPoint x.1 x.2.2), by
          rw [Finset.mem_singleton, mk_eq_mk_iff_of_norm_lt g (by simp [centre])]
          intro h
          have h0 := norm_annulusPoint x.1 x.2.2
          rw [h] at h0
          simp only [centre, norm_zero] at h0
          linarith [x.2.2.2.1]⟩,
        ⟨(x.2.1 : ℝ) - 1 / 2, by linarith [x.2.1.2.1], by linarith [x.2.1.2.2]⟩)
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ((isQuotientMap_mk g).continuous.comp
          (Continuous.subtype_mk ?_ _)) _) (Continuous.subtype_mk (by fun_prop) _)
        fun_prop }
  injective := by
    rintro ⟨⟨⟩, θ, s, t⟩ ⟨⟨⟩, θ', s', t'⟩ h
    have h1 := congrArg (fun p : FiniteTypeSurface g {mk g centre} × Ioo (-1 : ℝ) 1 => p.1.1) h
    have h2 := congrArg (fun p : FiniteTypeSurface g {mk g centre} × Ioo (-1 : ℝ) 1 =>
      (p.2 : ℝ)) h
    simp only [ContinuousMap.coe_mk] at h1 h2
    have hlt : ‖(annulusPoint θ' t' : ℂ)‖ < 1 := by
      rw [norm_annulusPoint]; linarith [t'.2.2]
    have h3 := (mk_eq_mk_iff_of_norm_lt g hlt).1 h1
    have hn := congrArg (fun w : Metric.closedBall (0 : ℂ) 1 => ‖(w : ℂ)‖) h3
    simp only [norm_annulusPoint] at hn
    have ht : t = t' := Subtype.ext (by linarith)
    subst ht
    have hθ : θ = θ' := by
      have h4 := congrArg (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) h3
      simp only [annulusPoint] at h4
      have hne : ((((3 + 2 * (t : ℝ)) / 8 : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (by linarith [t.2.1])
      exact Circle.ext (mul_left_cancel₀ hne h4)
    have hs : s = s' := Subtype.ext (by linarith)
    rw [hθ, hs]

/-- The framing annulus of the diagram over the circle is vertical. -/
theorem isVertical_circleLink (g : ℕ) : IsVertical (circleLink g) := fun _ _ _ => rfl

/-- The loop under the core of the diagram over the circle is the circle of radius `1/2`. -/
theorem range_core_circleLink (g : ℕ) (k : (circleLink g).ι) :
    range (core (circleLink g) k) =
      {x | ∃ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 / 2 ∧ mk g z = x.1} := by
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨annulusPoint θ ⟨1 / 2, by norm_num, by norm_num⟩, ?_, rfl⟩
    rw [norm_annulusPoint]
    norm_num
  · rintro ⟨z, hz, hzx⟩
    have hz0 : (z : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      norm_num at hz
    refine ⟨⟨2 * (z : ℂ), by
      rw [Submonoid.unitSphere, ← SetLike.mem_coe, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk,
        mem_sphere_zero_iff_norm, norm_mul, Complex.norm_ofNat, hz]
      norm_num⟩, Subtype.ext ?_⟩
    rw [← hzx]
    show mk g (annulusPoint _ _) = mk g z
    congr 1
    refine Subtype.ext ?_
    simp only [annulusPoint]
    push_cast
    ring

/-- The loop under the core of the diagram over the circle is a peripheral curve. -/
theorem isPeripheralCurve_core_circleLink (g : ℕ) (k : (circleLink g).ι) :
    IsPeripheralCurve (range (core (circleLink g) k)) := by
  rw [range_core_circleLink]
  exact isPeripheralCurve_circle g

/-- A peripheral diagram has no trivial loop: the loops that bound a disc in the punctured
surface are left out, also when they run around a puncture. -/
theorem not_boundsDisk_of_isPeripheral {g : ℕ} {V : Finset (ClosedSurface g)}
    {L : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)} (h : IsPeripheral L) (k : L.ι) :
    ¬Surface.BoundsDisk (range (core L k)) :=
  h.1.2.2 k

/-- On the sphere with two punctures the circle around one of them, vertically framed, is a
peripheral simple diagram with one loop. -/
theorem isPeripheral_punctureKnot :
    IsPeripheral PuncturedSphereLoop.punctureKnot ∧
      Fintype.card PuncturedSphereLoop.punctureKnot.ι = 1 := by
  open PuncturedSphereLoop in
  refine ⟨⟨⟨isVertical_punctureKnot, ?_, fun k => ?_⟩, fun k => ?_⟩, card_punctureKnot⟩
  · intro a b h
    exact Prod.ext (Subsingleton.elim (α := Unit) a.1 b.1)
      (PuncturedSphereLoop.isEmbedding_punctureLoop.injective h)
  · rw [PuncturedSphereLoop.range_core_punctureKnot]
    refine not_isTrivialCurve_of_injOn PuncturedSphereLoop.cellAngle ?_
    rintro _ ⟨θ, rfl⟩ _ ⟨θ', rfl⟩ h
    have hθ : θ = θ' := by
      simpa only [PuncturedSphereLoop.punctureLoop, ContinuousMap.coe_mk,
        PuncturedSphereLoop.cellAngle_punctureCollar] using h
    rw [hθ]
  · rw [PuncturedSphereLoop.range_core_punctureKnot]
    exact ⟨PuncturedSphereLoop.punctureDisc, PuncturedSphereLoop.isEmbedding_punctureDisc,
      PuncturedSphereLoop.punctureDisc_image_boundary, PuncturedSphereLoop.cellCentre 0,
      ⟨PuncturedSphereLoop.mem_twoPunctures.2 (Or.inl rfl),
        (PuncturedSphereLoop.mem_range_punctureDisc_iff _
          (PuncturedSphereLoop.mem_twoPunctures.2 (Or.inl rfl))).2 rfl⟩,
      fun w hw => (PuncturedSphereLoop.mem_range_punctureDisc_iff w hw.1).1 hw.2⟩

end PeripheralCurveSanity

/-!
Tests for the vertical framing of a framed link in a thickened surface.
-/

namespace VerticalFramingSanity

open Set Topology unitInterval

/-- The flat band in the thickened annulus `(S¹ × [0,1]) × (-1,1)`: the solid torus
`(θ, s, t) ↦ ((θ, s), t - 1/2)`. Its framing annulus `t = 1/2` lies in the annulus at height
zero, so the framing is horizontal, parallel to the surface. -/
noncomputable def flatBand : FramedLink ((Circle × I) × Ioo (-1 : ℝ) 1) where
  ι := Unit
  toFun _ :=
    { toFun := fun x => ((x.1, x.2.1),
        ⟨(x.2.2 : ℝ) - 1 / 2, by linarith [x.2.2.2.1], by linarith [x.2.2.2.2]⟩)
      continuous_toFun := Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _) }
  injective := by
    rintro ⟨⟨⟩, θ, s, t⟩ ⟨⟨⟩, θ', s', t'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
    have h4 := congrArg (fun x : Ioo (-1 : ℝ) 1 => (x : ℝ)) h3
    simp only at h4
    have ht : t = t' := Subtype.ext (by linarith)
    rw [ht]

/-- A horizontally framed link is not vertically framed: along the flat band in the thickened
annulus the point of the surface under the framing annulus moves with the band coordinate. -/
theorem not_isVertical_flatBand : ¬ SurfaceFramedLink.IsVertical flatBand := by
  intro h
  have h1 := congrArg (fun p : Circle × I => (p.2 : ℝ)) (h () 1 0)
  simp only [flatBand, SurfaceFramedLink.core, ContinuousMap.coe_mk, FramedLink.band] at h1
  norm_num at h1

/-- Along the framing annulus of a vertically framed link the height is an injective function of
the band coordinate: over each point of the core the annulus is a vertical segment. -/
theorem injective_height_of_isVertical {F : Type*} [TopologicalSpace F]
    {L : FramedLink (F × Ioo (-1 : ℝ) 1)} (h : SurfaceFramedLink.IsVertical L) (k : L.ι)
    (θ : Circle) :
    Function.Injective fun s : I =>
      ((L.toFun k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2 : ℝ) := by
  intro s s' hs
  have h1 : L.toFun k (θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩) =
      L.toFun k (θ, FramedLink.band s', ⟨1 / 2, by norm_num, by norm_num⟩) :=
    Prod.ext ((h k θ s).trans (h k θ s').symm) (Subtype.ext hs)
  have h2 := L.injective (a₁ := (k, θ, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩))
    (a₂ := (k, θ, FramedLink.band s', ⟨1 / 2, by norm_num, by norm_num⟩)) h1
  simp only [Prod.mk.injEq, true_and, and_true] at h2
  have h3 := congrArg (fun x : I => (x : ℝ)) h2
  simp only [FramedLink.band] at h3
  exact Subtype.ext (by linarith)

end VerticalFramingSanity

/-!
Tests for the classes of simple diagrams and for the homology of a punctured surface modulo its
peripheral loops.
-/

namespace SimpleDiagramSanity

open Set Topology FiniteTypeSurface SurfaceFramedLink

/-- The empty set counts as a simple diagram: the class of the empty link lies in `S(F)`. -/
theorem empty_mem_simpleDiagrams (F : Type*) [TopologicalSpace F] :
    Quot.mk _ (FramedLink.empty (F × Ioo (-1 : ℝ) 1)) ∈ simpleDiagrams F :=
  ⟨FramedLink.empty _, ⟨fun k => k.elim, fun a => a.1.elim, fun k => k.elim⟩, rfl⟩

/-- The vertically framed circle around a puncture of the twice punctured sphere gives a class of
simple diagrams. -/
theorem punctureKnot_mem_simpleDiagrams :
    Quot.mk _ PuncturedSphereLoop.punctureKnot ∈
      simpleDiagrams (FiniteTypeSurface 0 PuncturedSphereLoop.twoPunctures) :=
  ⟨_, PeripheralCurveSanity.isPeripheral_punctureKnot.1.1, rfl⟩

/-- On the torus the curves of coprime slopes are simple diagrams, and two of them have the same
class exactly when the slopes are equal up to sign: different curves stay different. -/
theorem simpleDiagrams_torus {p q r s : ℤ} (h : IsCoprime p q) (h' : IsCoprime r s) :
    Quot.mk _ (SurfaceFramedLink.slope h) ∈ simpleDiagrams (Circle × Circle) ∧
      ((Quot.mk _ (SurfaceFramedLink.slope h) :
          FramedLinkClass ((Circle × Circle) × Ioo (-1 : ℝ) 1)) =
        Quot.mk _ (SurfaceFramedLink.slope h') ↔ p * s = q * r) :=
  ⟨⟨_, SurfaceFramedLink.isSimpleDiagram_slope h, rfl⟩, SurfaceFramedLink.mk_slope_eq_iff h h'⟩

/-- Isotopic diagrams have one class: what an isotopy of the surface carries a simple diagram to
gives the same element of `S(F)`. -/
theorem mk_mem_simpleDiagrams_of_isotopy {F : Type*} [TopologicalSpace F] {φ : C(F, F)}
    (H : (ContinuousMap.id F).HomotopicWith φ fun f => ∃ e : F ≃ₜ F, ⇑e = ⇑f)
    {L L' : FramedLink (F × Ioo (-1 : ℝ) 1)} (hL : IsSimpleDiagram L)
    (h : Prod.map φ id '' L.ribbon = L'.ribbon) :
    Quot.mk _ L' ∈ simpleDiagrams F ∧
      (Quot.mk _ L : FramedLinkClass (F × Ioo (-1 : ℝ) 1)) = Quot.mk _ L' :=
  ⟨⟨L, hL, SurfaceFramedLink.mk_eq_of_isotopy H h⟩, SurfaceFramedLink.mk_eq_of_isotopy H h⟩

/-- The class of a peripheral loop vanishes modulo the peripheral loops. -/
theorem mk_loopClass_eq_zero_of_isPeripheralCurve {g : ℕ} {V : Finset (ClosedSurface g)}
    (γ : C(Circle, FiniteTypeSurface g V)) (hγ : IsEmbedding γ)
    (h : IsPeripheralCurve (range γ)) :
    (QuotientAddGroup.mk (loopClass ℤ γ) : FirstHomologyModPeripheral g V) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨γ, ⟨hγ, h⟩, rfl⟩)

/-- The loop under the core of the band over the unit circle of the plane is the unit circle. -/
theorem core_planeKnot (θ : Circle) : core FramedLink.planeKnot () θ = (θ : ℂ) := by
  show ((1 / 2 + (1 / 2 : ℝ) : ℝ) : ℂ) * θ = θ
  norm_num

/-- The loop under the cores of the bands over the level circle of the annulus is that circle. -/
theorem range_core_levelKnot :
    range (core FramedLink.levelKnot ()) = {q : Circle × ℝ | q.2 = 0} := by
  ext ⟨z, r⟩
  constructor
  · rintro ⟨θ, h⟩
    rw [← h]
    show ((1 / 2 : ℝ) - 1 / 2) = 0
    norm_num
  · intro h
    exact ⟨z, Prod.ext rfl (by
      show ((1 / 2 : ℝ) - 1 / 2) = r
      rw [show r = 0 from h]; norm_num)⟩

/-- The vertical band over the unit circle of the plane is no simple diagram: it is vertical and
its loop is simple, but the loop bounds a disc. -/
theorem not_isSimpleDiagram_planeKnot :
    IsVertical FramedLink.planeKnot ∧
      (Function.uncurry (core FramedLink.planeKnot)).Injective ∧
        ¬ IsSimpleDiagram FramedLink.planeKnot := by
  refine ⟨fun _ _ _ => rfl, ?_, fun h => h.2.2 () ?_⟩
  · rintro ⟨⟨⟩, θ⟩ ⟨⟨⟩, θ'⟩ h
    exact Prod.ext rfl (Circle.ext ((core_planeKnot θ).symm.trans (h.trans (core_planeKnot θ'))))
  · have e : range (core FramedLink.planeKnot ()) = Metric.sphere (0 : ℂ) 1 := by
      ext z
      constructor
      · rintro ⟨θ, rfl⟩
        rw [core_planeKnot]
        exact θ.2
      · exact fun hz => ⟨⟨z, hz⟩, core_planeKnot _⟩
    rw [e]
    exact TrivialCurveSanity.isTrivialCurve_unitCircle

/-- The vertical band over a level circle of the open annulus is a simple diagram. -/
theorem isSimpleDiagram_levelKnot : IsSimpleDiagram FramedLink.levelKnot := by
  refine ⟨fun _ _ _ => rfl, ?_, fun k => ?_⟩
  · rintro ⟨⟨⟩, θ⟩ ⟨⟨⟩, θ'⟩ h
    exact Prod.ext rfl (congrArg Prod.fst h)
  · cases k
    rw [range_core_levelKnot]
    exact Surface.not_boundsDisk_annulus_level 0

/-- Two parallel bands at different heights over one level circle of the annulus are no simple
diagram: both are vertical, each loop is simple and bounds no disc, but the loops are not
disjoint. -/
theorem not_isSimpleDiagram_parallelLevelLink :
    IsVertical FramedLink.parallelLevelLink ∧
      (∀ k, Function.Injective (core FramedLink.parallelLevelLink k)) ∧
      (∀ k, ¬ Surface.BoundsDisk (range (core FramedLink.parallelLevelLink k))) ∧
        ¬ IsSimpleDiagram FramedLink.parallelLevelLink := by
  refine ⟨fun _ _ _ => rfl, fun k θ θ' h => congrArg Prod.fst h, fun k => ?_, fun h => ?_⟩
  · have e : range (core FramedLink.parallelLevelLink k) = range (core FramedLink.levelKnot ()) :=
      rfl
    rw [e, range_core_levelKnot]
    exact Surface.not_boundsDisk_annulus_level 0
  · exact Bool.noConfusion (congrArg Prod.fst
      (h.2.1 (a₁ := (false, (1 : Circle))) (a₂ := (true, (1 : Circle))) rfl))

/-- In the plane, where every simple closed curve bounds a disc, a simple diagram has no
components. -/
theorem isEmpty_of_isSimpleDiagram_complex {L : FramedLink (ℂ × Ioo (-1 : ℝ) 1)}
    (h : IsSimpleDiagram L) : IsEmpty L.ι := by
  refine ⟨fun k => h.2.2 k ?_⟩
  have hi : Function.Injective (coreLoop L k) := fun θ θ' e =>
    congrArg Prod.snd (h.2.1 (a₁ := (k, θ)) (a₂ := (k, θ')) e)
  exact Surface.IsSimpleClosedCurve.boundsDisk_complex (C := range (core L k))
    ⟨_, ((coreLoop L k).continuous.isClosedEmbedding hi).isEmbedding, rfl⟩

/-- The class of the band over the unit circle is outside `S(ℂ)`: a link with a component is
isotopic to no link without one. -/
theorem planeKnot_notMem_simpleDiagrams :
    Quot.mk _ FramedLink.planeKnot ∉ simpleDiagrams ℂ := by
  rintro ⟨L, hL, e⟩
  let f : FramedLinkClass (ℂ × Ioo (-1 : ℝ) 1) → Prop :=
    Quot.lift (fun K => K.ribbon.Nonempty) fun K K' ⟨φ, _, hK⟩ => propext
      ⟨fun hne => hK ▸ hne.image φ, fun hne => image_nonempty.1 (hK.symm ▸ hne)⟩
  have hne : FramedLink.planeKnot.ribbon.Nonempty := ⟨_, (), 1, 0, rfl⟩
  obtain ⟨x, k, -⟩ : L.ribbon.Nonempty := (congrArg f e).mpr hne
  exact (isEmpty_of_isSimpleDiagram_complex hL).false k

/-- Two bands over disjoint parallel circles of the annulus form a simple diagram with two
loops, and its class is in `S(F)`: parallel essential loops are allowed. -/
theorem isSimpleDiagram_separatedLevelLink :
    IsSimpleDiagram FramedLink.separatedLevelLink ∧
      Fintype.card FramedLink.separatedLevelLink.ι = 2 ∧
        Quot.mk _ FramedLink.separatedLevelLink ∈ simpleDiagrams (Circle × ℝ) := by
  have h : IsSimpleDiagram FramedLink.separatedLevelLink := by
    refine ⟨fun _ _ _ => rfl, ?_, fun k => ?_⟩
    · rintro ⟨b, θ⟩ ⟨b', θ'⟩ h
      have h1 : θ = θ' := congrArg Prod.fst h
      have h2 : ((1 / 2 : ℝ) - 1 / 2 + cond b 2 0) = (1 / 2 - 1 / 2 + cond b' 2 0) :=
        congrArg Prod.snd h
      subst h1
      cases b <;> cases b' <;> first | rfl | (exfalso; simp at h2)
    · have e : range (core FramedLink.separatedLevelLink k) =
          {q : Circle × ℝ | q.2 = cond k 2 0} := by
        ext ⟨z, r⟩
        constructor
        · rintro ⟨θ, h⟩
          rw [← h]
          show ((1 / 2 : ℝ) - 1 / 2 + cond k 2 0) = cond k 2 0
          norm_num
        · intro h
          exact ⟨z, Prod.ext rfl (by
            show ((1 / 2 : ℝ) - 1 / 2 + cond k 2 0) = r
            rw [show r = cond k 2 0 from h]; norm_num)⟩
      rw [e]
      exact Surface.not_boundsDisk_annulus_level _
  exact ⟨h, Fintype.card_bool, _, h, rfl⟩

/-- A band lying flat over an essential circle of the annulus is no simple diagram, although its
loop is simple and bounds no disc: the framing has to be vertical. -/
theorem not_isSimpleDiagram_flatLevelKnot :
    (Function.uncurry (core FramedLink.flatLevelKnot)).Injective ∧
      (∀ k, ¬ Surface.BoundsDisk (range (core FramedLink.flatLevelKnot k))) ∧
        ¬ IsSimpleDiagram FramedLink.flatLevelKnot := by
  refine ⟨?_, fun k => ?_, fun h => ?_⟩
  · rintro ⟨⟨⟩, θ⟩ ⟨⟨⟩, θ'⟩ h
    exact Prod.ext rfl (congrArg Prod.fst h)
  · have e : range (core FramedLink.flatLevelKnot k) = {q : Circle × ℝ | q.2 = 0} :=
      range_core_levelKnot
    rw [e]
    exact Surface.not_boundsDisk_annulus_level 0
  · have h1 := congrArg (fun p : Circle × ℝ => p.2) (h.1 () 1 0)
    simp only [core, FramedLink.flatLevelKnot, ContinuousMap.coe_mk, FramedLink.band] at h1
    norm_num at h1

end SimpleDiagramSanity

namespace FirstHomologyModPeripheralSanity

open Set Topology FiniteTypeSurface SurfaceFramedLink

/-- The class of a loop is the class of the same loop in the computation of first homology by
paths. -/
theorem loopClass_eq_clsMap {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) :
    loopClass ℤ γ = FirstHomology.clsMap ℤ γ := by
  rw [FirstHomology.clsMap_eq]
  refine FirstHomology.Singular.toOpc_injective ?_
  rw [FirstHomology.toOpc_cls, FirstHomology.Singular.opc_ch]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((FirstHomology.singularComplex ℤ X).homology_π_ι 1)) _).trans ?_
  refine (congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((FirstHomology.singularComplex ℤ X).liftCycles_i _ 0 (ChainComplex.next_nat_succ 0) (ιChainComplex_loopSimplex_d ℤ γ))) 1)).trans ?_
  rfl

/-- Without punctures there is no peripheral loop, so `H̄₁` is first homology itself. -/
theorem bijective_mk_firstHomologyModPeripheral (g : ℕ) :
    Function.Bijective
      (QuotientAddGroup.mk : FirstHomology g ∅ → FirstHomologyModPeripheral g ∅) := by
  refine ⟨fun a b h => ?_, QuotientAddGroup.mk_surjective⟩
  have hP : peripheralHomology g (∅ : Finset (ClosedSurface g)) = ⊥ := by
    rw [peripheralHomology, AddSubgroup.closure_eq_bot_iff]
    rintro _ ⟨δ, ⟨-, hδ⟩, rfl⟩
    exact absurd hδ (PeripheralCurveSanity.not_isPeripheralCurve_of_empty g _)
  rw [QuotientAddGroup.eq, hP, AddSubgroup.mem_bot, neg_add_eq_zero] at h
  exact h

/-- On the closed torus, which has no peripheral loop, the class of the meridian is not zero in
`H̄₁`: an embedded loop is not killed unless it is peripheral. -/
theorem exists_mk_loopClass_ne_zero :
    ∃ (γ : C(Circle, FiniteTypeSurface 1 ∅)) (x : FirstHomologyModPeripheral 1 ∅),
      IsEmbedding γ ∧ x = QuotientAddGroup.mk (loopClass ℤ γ) ∧ x ≠ 0 := by
  let t := ClosedSurfaceSanity.torusHomeomorph
  let e : C(Circle × Circle, FiniteTypeSurface 1 ∅) :=
    ⟨fun x => ⟨t.symm x, Finset.notMem_empty _⟩, by fun_prop⟩
  let p : C(FiniteTypeSurface 1 ∅, Circle) := ⟨fun x => (t x.1).1, by fun_prop⟩
  let γ : C(Circle, FiniteTypeSurface 1 ∅) := e.comp ⟨fun z => (z, 1), by fun_prop⟩
  have hpγ : p.comp γ = ContinuousMap.id Circle := by
    ext z; simp [p, γ, e]
  refine ⟨γ, _, Function.LeftInverse.isEmbedding (f := p) (g := γ)
    (fun z => congrArg (fun q : C(Circle, Circle) => q z) hpγ) p.continuous γ.continuous,
    rfl, fun h => ?_⟩
  have hb : loopClass ℤ γ = 0 := (bijective_mk_firstHomologyModPeripheral 1).1 h
  rw [loopClass_eq_clsMap] at hb
  have h1 := congrArg (FirstHomology.H1map ℤ p) hb
  rw [FirstHomology.H1map_clsMap, hpγ, map_zero] at h1
  have h2 := congrArg (FirstHomology.circleEquiv ℤ) h1
  rw [map_zero, FirstHomology.clsMap_eq] at h2
  have h3 : FirstHomology.cls ℤ (FirstHomology.circPath.map (ContinuousMap.id Circle).continuous) = FirstHomology.cls ℤ FirstHomology.circPath := rfl
  rw [h3, FirstHomology.circleEquiv_circPath] at h2
  exact one_ne_zero h2

/-- `H̄₁` of the closed torus is not trivial. -/
theorem nontrivial_firstHomologyModPeripheral_torus :
    Nontrivial (FirstHomologyModPeripheral 1 ∅) :=
  have ⟨_, x, _, _, hx⟩ := exists_mk_loopClass_ne_zero
  ⟨⟨x, 0, hx⟩⟩

/-- A peripheral loop is null-homologous in the surface with the punctures filled in. -/
theorem clsMap_toCompletion_eq_zero_of_isPeripheralCurve {g : ℕ} {V : Finset (ClosedSurface g)}
    (γ : C(Circle, FiniteTypeSurface g V)) (h : IsPeripheralCurve (range γ)) :
    FirstHomology.clsMap ℤ (toCompletion.comp γ) = 0 := by
  obtain ⟨e, he, him, -⟩ := h
  have hmem : ∀ z, toCompletion (γ z) ∈ range e := fun z => by
    have : (γ z).1 ∈ Subtype.val '' range γ := ⟨γ z, mem_range_self z, rfl⟩
    rw [← him] at this
    exact image_subset_range _ _ this
  let f := he.toHomeomorph
  let ec : C(Metric.closedBall (0 : ℂ) 1, ClosedSurface g) := ⟨e, he.continuous⟩
  let d : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun z => f.symm ⟨_, hmem z⟩, by fun_prop⟩
  have hd : toCompletion.comp γ = ec.comp d := by
    ext z
    exact (congrArg Subtype.val (f.apply_symm_apply ⟨_, hmem z⟩)).symm
  rw [hd, ← FirstHomology.H1map_clsMap]
  suffices h0 : FirstHomology.clsMap ℤ d = 0 by rw [h0, map_zero]
  rw [FirstHomology.clsMap_eq]
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  rw [FirstHomology.cls_homotopic ℤ (SimplyConnectedSpace.paths_homotopic _ (Path.refl _)),
    FirstHomology.cls_refl]

/-- On the torus with one puncture the class of the meridian is not zero in `H̄₁`: only the
peripheral loops are divided out. -/
theorem exists_mk_loopClass_ne_zero_puncture :
    ∃ (p : ClosedSurface 1) (γ : C(Circle, FiniteTypeSurface 1 {p}))
      (x : FirstHomologyModPeripheral 1 {p}),
      IsEmbedding γ ∧ x = QuotientAddGroup.mk (loopClass ℤ γ) ∧ x ≠ 0 := by
  classical
  let t := ClosedSurfaceSanity.torusHomeomorph
  let p := t.symm (1, -1)
  have hne : ∀ z : Circle, t.symm (z, 1) ∉ ({p} : Finset (ClosedSurface 1)) := fun z h => by
    have h1 := congrArg Prod.snd (t.symm.injective (Finset.mem_singleton.1 h))
    have h2 := congrArg (fun c : Circle => (c : ℂ)) h1
    norm_num at h2
  let γ : C(Circle, FiniteTypeSurface 1 {p}) := ⟨fun z => ⟨t.symm (z, 1), hne z⟩, by fun_prop⟩
  let q : C(ClosedSurface 1, Circle) := ⟨fun x => (t x).1, by fun_prop⟩
  have hqγ : (q.comp toCompletion).comp γ = ContinuousMap.id Circle := by
    ext z; simp [q, γ, toCompletion]
  refine ⟨p, γ, _, Function.LeftInverse.isEmbedding (f := q.comp toCompletion) (g := γ)
    (fun z => congrArg (fun r : C(Circle, Circle) => r z) hqγ) (q.comp toCompletion).continuous
    γ.continuous, rfl, fun h => ?_⟩
  have hle : peripheralHomology 1 ({p} : Finset (ClosedSurface 1)) ≤
      (FirstHomology.H1map ℤ (toCompletion (g := 1) (V := {p}))).toAddMonoidHom.ker := by
    rw [peripheralHomology, AddSubgroup.closure_le]
    rintro _ ⟨δ, ⟨-, hδ⟩, rfl⟩
    show FirstHomology.H1map ℤ toCompletion (loopClass ℤ δ) = 0
    rw [loopClass_eq_clsMap, FirstHomology.H1map_clsMap]
    exact clsMap_toCompletion_eq_zero_of_isPeripheralCurve δ hδ
  have h1 : FirstHomology.H1map ℤ (toCompletion (g := 1) (V := {p})) (loopClass ℤ γ) = 0 :=
    hle ((QuotientAddGroup.eq_zero_iff _).1 h)
  have h2 := congrArg (FirstHomology.H1map ℤ q) h1
  rw [loopClass_eq_clsMap, FirstHomology.H1map_clsMap, FirstHomology.H1map_clsMap, map_zero,
    ← ContinuousMap.comp_assoc, hqγ, FirstHomology.clsMap_eq] at h2
  have h3 := congrArg (FirstHomology.circleEquiv ℤ) h2
  have h4 : FirstHomology.cls ℤ
      (FirstHomology.circPath.map (ContinuousMap.id Circle).continuous) =
      FirstHomology.cls ℤ FirstHomology.circPath := rfl
  rw [h4, FirstHomology.circleEquiv_circPath, map_zero] at h3
  exact one_ne_zero h3

/-- The vertical band over the meridian of the closed torus is a simple diagram, as the meridian
is not null-homologous, and it is not peripheral. -/
theorem exists_isSimpleDiagram_not_isPeripheral :
    ∃ L : FramedLink (FiniteTypeSurface 1 ∅ × Ioo (-1 : ℝ) 1),
      IsSimpleDiagram L ∧ ¬ IsPeripheral L := by
  let t := ClosedSurfaceSanity.torusHomeomorph
  let e : C(Circle × Circle, FiniteTypeSurface 1 ∅) :=
    ⟨fun x => ⟨t.symm x, Finset.notMem_empty _⟩, by fun_prop⟩
  have hei : Function.Injective e := fun a b h => t.symm.injective (congrArg Subtype.val h)
  let L : FramedLink (FiniteTypeSurface 1 ∅ × Ioo (-1 : ℝ) 1) :=
    { ι := Unit
      toFun := fun _ =>
        { toFun := fun x => (e (x.1, Circle.exp ((x.2.2 : ℝ) - 1 / 2)),
            ⟨(x.2.1 : ℝ) - 1 / 2, by linarith [x.2.1.2.1], by linarith [x.2.1.2.2]⟩)
          continuous_toFun :=
            Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _) }
      injective := by
        rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
        simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨rfl, h3⟩ := Prod.mk.inj (hei h1)
        have h2 := congrArg Subtype.val h2
        obtain rfl : s = s' := Subtype.ext (by linarith)
        have hu : ∀ v : unitInterval, (v : ℝ) - 1 / 2 ∈ Ioc (-Real.pi) Real.pi := fun v =>
          ⟨by linarith [v.2.1, Real.pi_gt_three], by linarith [v.2.2, Real.pi_gt_three]⟩
        have h4 := congrArg (fun c : Circle => Complex.arg c) h3
        simp only [Circle.arg_exp (hu u).1 (hu u).2, Circle.arg_exp (hu u').1 (hu u').2] at h4
        obtain rfl : u = u' := Subtype.ext (by linarith)
        rfl }
  have hcore : ∀ k θ, core L k θ = e (θ, 1) := fun k θ => by
    show e (θ, Circle.exp ((1 / 2 : ℝ) - 1 / 2)) = e (θ, 1)
    rw [sub_self, Circle.exp_zero]
  have hs : IsSimpleDiagram L := by
    refine ⟨fun _ _ _ => rfl, ?_, fun k h => ?_⟩
    · rintro ⟨⟨⟩, θ⟩ ⟨⟨⟩, θ'⟩ h
      have h' : e (θ, 1) = e (θ', 1) := (hcore () θ).symm.trans (h.trans (hcore () θ'))
      exact Prod.ext rfl (congrArg Prod.fst (hei h'))
    · obtain ⟨d, hd, him⟩ := h
      let γ : C(Circle, FiniteTypeSurface 1 ∅) := e.comp ⟨fun z => (z, 1), by fun_prop⟩
      let q : C(FiniteTypeSurface 1 ∅, Circle) := ⟨fun x => (t x.1).1, by fun_prop⟩
      have hqγ : q.comp γ = ContinuousMap.id Circle := by
        ext z; simp [q, γ, e]
      have hmem : ∀ z, γ z ∈ range d := fun z => by
        have : γ z ∈ range (core L k) := ⟨z, (hcore k z).trans rfl⟩
        rw [← him] at this
        exact image_subset_range _ _ this
      let f := hd.toHomeomorph
      let a : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
        ⟨fun z => f.symm ⟨_, hmem z⟩, by fun_prop⟩
      have ha : γ = (⟨d, hd.continuous⟩ : C(_, _)).comp a := by
        ext z
        exact congrArg (fun x : FiniteTypeSurface 1 ∅ => x.1)
          (congrArg Subtype.val (f.apply_symm_apply ⟨_, hmem z⟩)).symm
      have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
        (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
      have h0 : FirstHomology.clsMap ℤ a = 0 := by
        rw [FirstHomology.clsMap_eq,
          FirstHomology.cls_homotopic ℤ (SimplyConnectedSpace.paths_homotopic _ (Path.refl _)),
          FirstHomology.cls_refl]
      have h1 : FirstHomology.H1map ℤ q (FirstHomology.clsMap ℤ γ) = 0 := by
        rw [ha, ← FirstHomology.H1map_clsMap, h0, map_zero, map_zero]
      rw [FirstHomology.H1map_clsMap, hqγ, FirstHomology.clsMap_eq] at h1
      have h2 := congrArg (FirstHomology.circleEquiv ℤ) h1
      have h4 : FirstHomology.cls ℤ
          (FirstHomology.circPath.map (ContinuousMap.id Circle).continuous) =
          FirstHomology.cls ℤ FirstHomology.circPath := rfl
      rw [h4, FirstHomology.circleEquiv_circPath, map_zero] at h2
      exact one_ne_zero h2
  exact ⟨L, hs, fun h => PeripheralCurveSanity.not_isPeripheralCurve_of_empty 1 _ (h.2 ())⟩

end FirstHomologyModPeripheralSanity
