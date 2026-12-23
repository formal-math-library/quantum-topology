import Canon.Skein.CharacterVariety.APolynomial
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of Newton polygons and their slopes

The Newton polygon of a finitely supported family on `ℤ × ℤ` and the slopes of a plane set are
tested on the elements `e_{a,b} + e_{-a,-b}` of the quantum torus (the image of the curve of slope
`a/b` on the torus), on the sum of the meridian and the longitude, and on degenerate polygons.
-/

noncomputable section

namespace Skein.APolynomialSanity

open Skein

/-- The lattice point `(a, b)` as a point of the real plane. -/
def latticePoint (a : ℤ × ℤ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))

/-- The image in the quantum torus of the torus curve `(a, b)_T`: the family with value `1` at
`(a, b)` and at `(-a, -b)`. -/
def curveElement (a b : ℤ) : ℤ × ℤ →₀ ℤ :=
  Finsupp.single (a, b) 1 + Finsupp.single (-a, -b) 1

/-- The sum of the images of the longitude `(1, 0)_T` and the meridian `(0, 1)_T`. -/
def crossElement : ℤ × ℤ →₀ ℤ := curveElement 1 0 + curveElement 0 1

/-- The closed unit ball of the sum norm of the plane. -/
def diamond : Set (ℝ × ℝ) := {x | |x.1| + |x.2| ≤ 1}

theorem newtonPolygon_eq_convexHull_image {R : Type*} [Zero R] (z : ℤ × ℤ →₀ R) :
    newtonPolygon z = convexHull ℝ (latticePoint '' (z.support : Set (ℤ × ℤ))) :=
  rfl

/-- The zero family has empty Newton polygon (the source takes `z ≠ 0`). -/
theorem newtonPolygon_zero {R : Type*} [Zero R] : newtonPolygon (0 : ℤ × ℤ →₀ R) = ∅ := by
  rw [newtonPolygon_eq_convexHull_image, Finsupp.support_zero, Finset.coe_empty, Set.image_empty,
    convexHull_empty]

/-- Every point of the support lies in the Newton polygon. -/
theorem latticePoint_mem_newtonPolygon {R : Type*} [Zero R] (z : ℤ × ℤ →₀ R) {a : ℤ × ℤ}
    (ha : z a ≠ 0) : latticePoint a ∈ newtonPolygon z :=
  subset_convexHull ℝ _ ⟨a, Finsupp.mem_support_iff.mpr ha, rfl⟩

/-- A Newton polygon is convex. -/
theorem convex_newtonPolygon {R : Type*} [Zero R] (z : ℤ × ℤ →₀ R) : Convex ℝ (newtonPolygon z) :=
  convex_convexHull ℝ _

/-- A Newton polygon is compact: it is the convex hull of a finite set. -/
theorem isCompact_newtonPolygon {R : Type*} [Zero R] (z : ℤ × ℤ →₀ R) :
    IsCompact (newtonPolygon z) :=
  (z.support.finite_toSet.image latticePoint).isCompact_convexHull ℝ

/-- The Newton polygon is the least convex set that contains the support. -/
theorem newtonPolygon_subset {R : Type*} [Zero R] (z : ℤ × ℤ →₀ R) {C : Set (ℝ × ℝ)}
    (hC : Convex ℝ C) (h : ∀ a, z a ≠ 0 → latticePoint a ∈ C) : newtonPolygon z ⊆ C :=
  convexHull_min (by rintro _ ⟨a, ha, rfl⟩; exact h a (Finsupp.mem_support_iff.mp ha)) hC

/-- The Newton polygon of a monomial is a point. -/
theorem newtonPolygon_single {R : Type*} [Zero R] (a : ℤ × ℤ) {r : R} (hr : r ≠ 0) :
    newtonPolygon (Finsupp.single a r) = {latticePoint a} := by
  rw [newtonPolygon_eq_convexHull_image, Finsupp.support_single a hr, Finset.coe_singleton,
    Set.image_singleton, convexHull_singleton]

/-- The Newton polygon of the monomial `e_{1,0}` is the point `(1, 0)`: the first exponent is the
first coordinate. -/
theorem newtonPolygon_single_one_zero :
    newtonPolygon (Finsupp.single ((1 : ℤ), (0 : ℤ)) (1 : ℤ)) = {((1 : ℝ), (0 : ℝ))} := by
  rw [newtonPolygon_single _ one_ne_zero]
  simp [latticePoint]

theorem support_curveElement {a b : ℤ} (h : (a, b) ≠ (0, 0)) :
    (curveElement a b).support = {(a, b), (-a, -b)} := by
  have hne : (a, b) ≠ (-a, -b) := by
    intro he
    apply h
    rw [Prod.mk.injEq] at he ⊢
    constructor <;> omega
  ext x
  simp only [curveElement, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : (a, b) = x
  · have h2 : ¬ (-a, -b) = x := fun h2 => hne (h1.trans h2.symm)
    rw [if_pos h1, if_neg h2]
    exact ⟨fun _ => Or.inl h1.symm, fun _ => by norm_num⟩
  · by_cases h2 : (-a, -b) = x
    · rw [if_neg h1, if_pos h2]
      exact ⟨fun _ => Or.inr h2.symm, fun _ => by norm_num⟩
    · rw [if_neg h1, if_neg h2]
      exact ⟨fun h0 => absurd (add_zero 0) h0, fun h0 => h0.elim (fun e => absurd e.symm h1)
        (fun e => absurd e.symm h2)⟩

/-- The Newton polygon of the image of the curve `(a, b)_T` is the segment from `(-a, -b)` to
`(a, b)`. -/
theorem newtonPolygon_curveElement {a b : ℤ} (h : (a, b) ≠ (0, 0)) :
    newtonPolygon (curveElement a b) = segment ℝ (latticePoint (a, b)) (latticePoint (-a, -b)) := by
  rw [newtonPolygon_eq_convexHull_image, support_curveElement h, Finset.coe_insert,
    Finset.coe_singleton, Set.image_pair, convexHull_pair]

/-- The Newton polygon of the longitude `(1, 0)_T` is the segment from `(-1, 0)` to `(1, 0)`. -/
theorem newtonPolygon_longitude :
    newtonPolygon (curveElement 1 0) = segment ℝ ((1 : ℝ), (0 : ℝ)) ((-1 : ℝ), (0 : ℝ)) := by
  rw [newtonPolygon_curveElement (by decide)]
  simp [latticePoint]

/-- The centre `(0, 0)` lies in the Newton polygon of the longitude, though it is not in the
support. -/
theorem zero_mem_newtonPolygon_longitude :
    ((0 : ℝ), (0 : ℝ)) ∈ newtonPolygon (curveElement 1 0) := by
  rw [newtonPolygon_longitude]
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext <;> simp

theorem support_crossElement :
    crossElement.support = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
  ext x
  obtain ⟨x1, x2⟩ := x
  simp only [crossElement, curveElement, Finsupp.mem_support_iff, Finsupp.add_apply,
    Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, neg_zero]
  constructor
  · intro h
    by_contra hcon
    apply h
    simp only [not_or, not_and] at hcon
    obtain ⟨h1, h2, h3, h4⟩ := hcon
    have e1 : ¬ (1 = x1 ∧ 0 = x2) := fun ⟨p, q⟩ => h1 p.symm q.symm
    have e2 : ¬ (-1 = x1 ∧ 0 = x2) := fun ⟨p, q⟩ => h2 p.symm q.symm
    have e3 : ¬ (0 = x1 ∧ 1 = x2) := fun ⟨p, q⟩ => h3 p.symm q.symm
    have e4 : ¬ (0 = x1 ∧ -1 = x2) := fun ⟨p, q⟩ => h4 p.symm q.symm
    simp [e1, e2, e3, e4]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

theorem convex_diamond : Convex ℝ diamond := by
  have h : diamond = {x | x.1 + x.2 ≤ 1} ∩ {x | x.1 - x.2 ≤ 1} ∩ {x | -x.1 + x.2 ≤ 1} ∩
      {x | -x.1 - x.2 ≤ 1} := by
    ext x
    simp only [diamond, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro hx
      have h1 := le_abs_self x.1
      have h2 := neg_abs_le x.1
      have h3 := le_abs_self x.2
      have h4 := neg_abs_le x.2
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> linarith
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      rcases abs_cases x.1 with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases x.2 with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
        rw [e1, e2] <;> linarith
  rw [h]
  have hl (a b : ℝ) : Convex ℝ {x : ℝ × ℝ | a * x.1 + b * x.2 ≤ 1} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
  refine (((?_ : Convex ℝ _).inter ?_).inter ?_).inter ?_
  · simpa using hl 1 1
  · simpa [sub_eq_add_neg] using hl 1 (-1)
  · simpa using hl (-1) 1
  · simpa [sub_eq_add_neg] using hl (-1) (-1)

/-- The Newton polygon of the longitude plus the meridian is the square with corners
`(±1, 0)` and `(0, ±1)`. -/
theorem newtonPolygon_crossElement : newtonPolygon crossElement = diamond := by
  apply Set.Subset.antisymm
  · refine newtonPolygon_subset _ convex_diamond fun a ha => ?_
    have hmem := Finsupp.mem_support_iff.mpr ha
    rw [support_crossElement] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp [diamond, latticePoint]
  · intro x hx
    have hx' : |x.1| + |x.2| ≤ 1 := hx
    have hmem (a : ℤ × ℤ) (ha : a ∈ crossElement.support) :
        latticePoint a ∈ newtonPolygon crossElement :=
      latticePoint_mem_newtonPolygon _ (Finsupp.mem_support_iff.mp ha)
    have hE : ((1 : ℝ), (0 : ℝ)) ∈ newtonPolygon crossElement := by
      simpa [latticePoint] using hmem (1, 0) (by rw [support_crossElement]; decide)
    have hW : ((-1 : ℝ), (0 : ℝ)) ∈ newtonPolygon crossElement := by
      simpa [latticePoint] using hmem (-1, 0) (by rw [support_crossElement]; decide)
    have hN : ((0 : ℝ), (1 : ℝ)) ∈ newtonPolygon crossElement := by
      simpa [latticePoint] using hmem (0, 1) (by rw [support_crossElement]; decide)
    have hS : ((0 : ℝ), (-1 : ℝ)) ∈ newtonPolygon crossElement := by
      simpa [latticePoint] using hmem (0, -1) (by rw [support_crossElement]; decide)
    have hc := convex_newtonPolygon crossElement
    have hsum {ι : Type} (s : Finset ι) (w : ι → ℝ) (p : ι → ℝ × ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
        (h1 : ∑ i ∈ s, w i = 1) (hp : ∀ i ∈ s, p i ∈ newtonPolygon crossElement) :
        ∑ i ∈ s, w i • p i ∈ newtonPolygon crossElement := hc.sum_mem hw h1 hp
    have key := hsum (Finset.univ : Finset (Fin 5))
      ![(|x.1| + x.1) / 2, (|x.1| - x.1) / 2, (|x.2| + x.2) / 2, (|x.2| - x.2) / 2,
        (1 - |x.1| - |x.2|) / 2 + (1 - |x.1| - |x.2|) / 2]
      ![((1 : ℝ), (0 : ℝ)), ((-1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (-1 : ℝ)),
        ((1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((-1 : ℝ), (0 : ℝ)))]
      (by
        intro i _
        have h1 := neg_abs_le x.1
        have h2 := le_abs_self x.1
        have h3 := neg_abs_le x.2
        have h4 := le_abs_self x.2
        fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_five]; ring)
      (by
        intro i _
        fin_cases i
        · exact hE
        · exact hW
        · exact hN
        · exact hS
        · exact hc hE hW (by norm_num) (by norm_num) (by norm_num))
    convert key using 1
    ext
    · simp [Fin.sum_univ_five]; ring
    · simp [Fin.sum_univ_five]; ring

/-- A lattice point outside the square is not in the Newton polygon of the longitude plus the
meridian. -/
theorem latticePoint_one_one_notMem_newtonPolygon_crossElement :
    latticePoint (1, 1) ∉ newtonPolygon crossElement := by
  rw [newtonPolygon_crossElement]
  simp [diamond, latticePoint]

/-- The empty set has no slopes. -/
theorem not_isPolygonSlope_empty (p q : ℤ) : ¬ IsPolygonSlope ∅ p q := by
  rintro ⟨B, hB, ⟨u, hu, -⟩, -⟩
  exact (hB.subset hu).elim

/-- A point has no sides, hence no slopes. -/
theorem not_isPolygonSlope_singleton (x : ℝ × ℝ) (p q : ℤ) : ¬ IsPolygonSlope {x} p q := by
  rintro ⟨B, hB, ⟨u, hu, v, hv, huv⟩, -⟩
  exact huv ((hB.subset hu).trans (hB.subset hv).symm)

/-- The Newton polygon of a monomial has no slopes. -/
theorem not_isPolygonSlope_newtonPolygon_single {R : Type*} [Zero R] (a : ℤ × ℤ) {r : R}
    (hr : r ≠ 0) (p q : ℤ) : ¬ IsPolygonSlope (newtonPolygon (Finsupp.single a r)) p q := by
  rw [newtonPolygon_single a hr]
  exact not_isPolygonSlope_singleton _ p q

/-- No plane set has the slope `(0, 0)`. -/
theorem not_isPolygonSlope_zero (P : Set (ℝ × ℝ)) : ¬ IsPolygonSlope P 0 0 := by
  rintro ⟨B, -, ⟨u, hu, v, hv, huv⟩, hB⟩
  obtain ⟨t, ht⟩ := hB u hu v hv
  apply huv
  have h0 : v - u = 0 := by rw [ht]; simp
  exact (sub_eq_zero.mp h0).symm

/-- Slopes do not depend on the scaling of the direction: `(p, q)` and `(k p, k q)` give the same
slope `p / q`. -/
theorem isPolygonSlope_mul_iff (P : Set (ℝ × ℝ)) (p q : ℤ) {k : ℤ} (hk : k ≠ 0) :
    IsPolygonSlope P (k * p) (k * q) ↔ IsPolygonSlope P p q := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  constructor
  · rintro ⟨B, hB, h2, h3⟩
    refine ⟨B, hB, h2, fun u hu v hv => ?_⟩
    obtain ⟨t, ht⟩ := h3 u hu v hv
    refine ⟨t * k, ?_⟩
    rw [ht]
    ext <;> simp <;> ring
  · rintro ⟨B, hB, h2, h3⟩
    refine ⟨B, hB, h2, fun u hu v hv => ?_⟩
    obtain ⟨t, ht⟩ := h3 u hu v hv
    refine ⟨t / k, ?_⟩
    rw [ht]
    ext <;> simp <;> field_simp

/-- The slopes of a non-degenerate segment: the directions parallel to it. Its single side is the
segment itself. -/
theorem isPolygonSlope_segment_iff {x y : ℝ × ℝ} (hxy : x ≠ y) (p q : ℤ) :
    IsPolygonSlope (segment ℝ x y) p q ↔ ∃ t : ℝ, y - x = t • ((p : ℝ), (q : ℝ)) := by
  constructor
  · rintro ⟨B, hB, ⟨u, hu, v, hv, huv⟩, h3⟩
    obtain ⟨t, ht⟩ := h3 u hu v hv
    obtain ⟨a1, b1, -, -, hab1, rfl⟩ := hB.subset hu
    obtain ⟨a2, b2, -, -, hab2, rfl⟩ := hB.subset hv
    have h1 : a2 • x + b2 • y - (a1 • x + b1 • y) = (b2 - b1) • (y - x) := by
      have e1 : a1 = 1 - b1 := by linarith
      have e2 : a2 = 1 - b2 := by linarith
      rw [e1, e2]
      module
    have hb : b2 - b1 ≠ 0 := by
      intro h0
      apply huv
      have e1 : a1 = a2 := by linarith
      have e2 : b1 = b2 := by linarith
      rw [e1, e2]
    refine ⟨(b2 - b1)⁻¹ * t, ?_⟩
    rw [mul_smul, ← ht, h1, smul_smul, inv_mul_cancel₀ hb, one_smul]
  · rintro ⟨t, ht⟩
    refine ⟨segment ℝ x y, ?_, ⟨x, left_mem_segment ℝ x y, y, right_mem_segment ℝ x y, hxy⟩, ?_⟩
    · intro _
      refine ⟨0, ?_⟩
      ext z
      simp
    · rintro u ⟨a1, b1, -, -, hab1, rfl⟩ v ⟨a2, b2, -, -, hab2, rfl⟩
      refine ⟨(b2 - b1) * t, ?_⟩
      rw [mul_smul, ← ht]
      have e1 : a1 = 1 - b1 := by linarith
      have e2 : a2 = 1 - b2 := by linarith
      rw [e1, e2]
      module

/-- The segment from `(0, 0)` to `(2, 1)` has the slope `2 / 1` and not the slope `1 / 2`. -/
theorem isPolygonSlope_segment_two_one :
    IsPolygonSlope (segment ℝ ((0 : ℝ), (0 : ℝ)) ((2 : ℝ), (1 : ℝ))) 2 1 ∧
      ¬ IsPolygonSlope (segment ℝ ((0 : ℝ), (0 : ℝ)) ((2 : ℝ), (1 : ℝ))) 1 2 := by
  have hne : ((0 : ℝ), (0 : ℝ)) ≠ ((2 : ℝ), (1 : ℝ)) := by
    intro h
    have := congrArg Prod.fst h
    norm_num at this
  rw [isPolygonSlope_segment_iff hne, isPolygonSlope_segment_iff hne]
  refine ⟨⟨1, by ext <;> simp⟩, ?_⟩
  rintro ⟨t, ht⟩
  have h1 : (2 : ℝ) - 0 = t * 1 := by simpa using congrArg Prod.fst ht
  have h2 : (1 : ℝ) - 0 = t * 2 := by simpa using congrArg Prod.snd ht
  linarith

/-- The origin, as a one-point polygon, does not have the slope `1 / 0`. -/
theorem not_isPolygonSlope_singleton_origin :
    ¬ IsPolygonSlope {((0 : ℝ), (0 : ℝ))} 1 0 :=
  not_isPolygonSlope_singleton _ 1 0

/-- The Newton polygon of the image of the curve `(a, b)_T` has exactly one slope, `a / b`, the
slope of the curve: `(p, q)` is a slope if and only if it is a non-zero vector parallel to
`(a, b)`. -/
theorem isPolygonSlope_newtonPolygon_curveElement_iff {a b : ℤ} (h : (a, b) ≠ (0, 0)) (p q : ℤ) :
    IsPolygonSlope (newtonPolygon (curveElement a b)) p q ↔
      p * b = q * a ∧ (p, q) ≠ (0, 0) := by
  have hne : latticePoint (a, b) ≠ latticePoint (-a, -b) := by
    intro he
    apply h
    simp only [latticePoint, Prod.mk.injEq, Int.cast_neg] at he
    obtain ⟨h1, h2⟩ := he
    have h1' : (a : ℝ) = 0 := by linarith
    have h2' : (b : ℝ) = 0 := by linarith
    rw [Prod.mk.injEq]
    exact ⟨Int.cast_eq_zero.mp h1', Int.cast_eq_zero.mp h2'⟩
  rw [newtonPolygon_curveElement h, isPolygonSlope_segment_iff hne]
  simp only [latticePoint, Prod.mk_sub_mk, Int.cast_neg, Prod.smul_mk, smul_eq_mul,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : ((p * b : ℤ) : ℝ) = ((q * a : ℤ) : ℝ) := by
        push_cast
        have e1 : (a : ℝ) = -(t * p) / 2 := by linarith
        have e2 : (b : ℝ) = -(t * q) / 2 := by linarith
        rw [e1, e2]
        ring
      exact_mod_cast this
    · rintro ⟨rfl, rfl⟩
      apply h
      simp only [Int.cast_zero, mul_zero] at h1 h2
      have h1' : (a : ℝ) = 0 := by linarith
      have h2' : (b : ℝ) = 0 := by linarith
      rw [Prod.mk.injEq]
      exact ⟨Int.cast_eq_zero.mp h1', Int.cast_eq_zero.mp h2'⟩
  · rintro ⟨hpq, hne0⟩
    have hpq' : (p : ℝ) * b = q * a := by exact_mod_cast hpq
    by_cases hp : p = 0
    · have hq : q ≠ 0 := fun hq => hne0 (by rw [hp, hq])
      have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      have ha : (a : ℝ) = 0 := by
        rw [hp] at hpq'
        simp only [Int.cast_zero, zero_mul] at hpq'
        rcases mul_eq_zero.mp hpq'.symm with h0 | h0
        · exact absurd h0 hq'
        · exact h0
      refine ⟨-2 * b / q, ?_, ?_⟩
      · rw [ha, hp]; simp
      · field_simp; ring
    · have hp' : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp
      refine ⟨-2 * a / p, ?_, ?_⟩
      · field_simp; ring
      · field_simp
        linarith

/-- The Newton polygon of the curve `(2, 1)_T` has the slope `2 / 1` and not the slope `1 / 2`:
the first coordinate is the numerator. -/
theorem isPolygonSlope_curveElement_two_one :
    IsPolygonSlope (newtonPolygon (curveElement 2 1)) 2 1 ∧
      ¬ IsPolygonSlope (newtonPolygon (curveElement 2 1)) 1 2 := by
  rw [isPolygonSlope_newtonPolygon_curveElement_iff (by decide),
    isPolygonSlope_newtonPolygon_curveElement_iff (by decide)]
  decide

/-- The longitude `(1, 0)_T` has the slope `1 / 0 = ∞` and not the slope `0 / 1 = 0`. -/
theorem isPolygonSlope_longitude :
    IsPolygonSlope (newtonPolygon (curveElement 1 0)) 1 0 ∧
      ¬ IsPolygonSlope (newtonPolygon (curveElement 1 0)) 0 1 := by
  rw [isPolygonSlope_newtonPolygon_curveElement_iff (by decide),
    isPolygonSlope_newtonPolygon_curveElement_iff (by decide)]
  decide

/-- The slopes of the Newton polygon of the longitude plus the meridian are `1` and `-1`: its
sides are the four sides of the square, and neither its corners nor the whole square count. -/
theorem isPolygonSlope_newtonPolygon_crossElement_iff (p q : ℤ) :
    IsPolygonSlope (newtonPolygon crossElement) p q ↔ p ≠ 0 ∧ (p = q ∨ p = -q) := by
  rw [newtonPolygon_crossElement]
  have hE : ((1 : ℝ), (0 : ℝ)) ∈ diamond := by simp [diamond]
  have hW : ((-1 : ℝ), (0 : ℝ)) ∈ diamond := by simp [diamond]
  have hN : ((0 : ℝ), (1 : ℝ)) ∈ diamond := by simp [diamond]
  have hS : ((0 : ℝ), (-1 : ℝ)) ∈ diamond := by simp [diamond]
  constructor
  · rintro ⟨B, hB, ⟨u, hu, v, hv, huv⟩, h3⟩
    obtain ⟨l, rfl⟩ := hB ⟨u, hu⟩
    have hl (z : ℝ × ℝ) : l z = l (1, 0) * z.1 + l (0, 1) * z.2 := by
      have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    set a := l (1, 0) with ha
    set b := l (0, 1) with hb
    have huv' : l u = l v := le_antisymm (hv.2 u hu.1) (hu.2 v hv.1)
    have hEu := hu.2 _ hE
    have hWu := hu.2 _ hW
    have hNu := hu.2 _ hN
    have hSu := hu.2 _ hS
    rw [hl u] at hEu hWu hNu hSu huv'
    rw [hl] at hEu hWu hNu hSu
    rw [hl v] at huv'
    simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg] at hEu hWu hNu hSu
    have hu1 : |u.1| + |u.2| ≤ 1 := hu.1
    have hv1 : |v.1| + |v.2| ≤ 1 := hv.1
    obtain ⟨t, ht⟩ := h3 u hu v hv
    have ht1 : v.1 - u.1 = t * p := by simpa using congrArg Prod.fst ht
    have ht2 : v.2 - u.2 = t * q := by simpa using congrArg Prod.snd ht
    have htne : t ≠ 0 := by
      rintro rfl
      apply huv
      ext <;> linarith
    have hab : |a| = |b| := by
      by_contra hne
      apply huv
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have key (z : ℝ × ℝ) (hz : |z.1| + |z.2| ≤ 1) (hM : b ≤ a * z.1 + b * z.2)
            (hM' : -b ≤ a * z.1 + b * z.2) : z.1 = 0 := by
          by_contra h0
          have hpos : 0 < |z.1| := abs_pos.mpr h0
          have h1 : a * z.1 ≤ |a| * |z.1| := by rw [← abs_mul]; exact le_abs_self _
          have h2 : b * z.2 ≤ |b| * |z.2| := by rw [← abs_mul]; exact le_abs_self _
          have h3 : |b| ≤ a * z.1 + b * z.2 := abs_le'.mpr ⟨hM, hM'⟩
          nlinarith [abs_nonneg z.2, abs_nonneg b, abs_nonneg a]
        have hu0 := key u hu1 hNu hSu
        have hv0 := key v hv1 (by linarith) (by linarith)
        have hb0 : b ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hlt
          exact absurd hlt (not_lt.mpr (abs_nonneg a))
        ext
        · rw [hu0, hv0]
        · rw [hu0, hv0] at huv'
          simp only [mul_zero, zero_add] at huv'
          exact mul_left_cancel₀ hb0 huv'
      · have key (z : ℝ × ℝ) (hz : |z.1| + |z.2| ≤ 1) (hM : a ≤ a * z.1 + b * z.2)
            (hM' : -a ≤ a * z.1 + b * z.2) : z.2 = 0 := by
          by_contra h0
          have hpos : 0 < |z.2| := abs_pos.mpr h0
          have h1 : a * z.1 ≤ |a| * |z.1| := by rw [← abs_mul]; exact le_abs_self _
          have h2 : b * z.2 ≤ |b| * |z.2| := by rw [← abs_mul]; exact le_abs_self _
          have h3 : |a| ≤ a * z.1 + b * z.2 := abs_le'.mpr ⟨hM, hM'⟩
          nlinarith [abs_nonneg z.1, abs_nonneg b, abs_nonneg a]
        have hu0 := key u hu1 hEu hWu
        have hv0 := key v hv1 (by linarith) (by linarith)
        have ha0 : a ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hlt
          exact absurd hlt (not_lt.mpr (abs_nonneg b))
        ext
        · rw [hu0, hv0] at huv'
          simp only [mul_zero, add_zero] at huv'
          exact mul_left_cancel₀ ha0 huv'
        · rw [hu0, hv0]
    have hd : a * (t * p) + b * (t * q) = 0 := by
      rw [← ht1, ← ht2]; linarith
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := by
        rw [ha0, abs_zero] at hab
        exact abs_eq_zero.mp hab.symm
      have hall (z : ℝ × ℝ) (hz : z ∈ diamond) : z ∈ {x | x ∈ diamond ∧ ∀ y ∈ diamond, l y ≤ l x} := by
        refine ⟨hz, fun y _ => ?_⟩
        rw [hl y, hl z, ha0, hb0]
        simp
      obtain ⟨t1, e1⟩ := h3 _ (hall _ hE) _ (hall _ hW)
      obtain ⟨t2, e2⟩ := h3 _ (hall _ hE) _ (hall _ hN)
      have f1 : (0 : ℝ) = t1 * q := by simpa using congrArg Prod.snd e1
      have f2 : (-1 : ℝ) - 1 = t1 * p := by simpa using congrArg Prod.fst e1
      have f3 : (1 : ℝ) = t2 * q := by simpa using congrArg Prod.snd e2
      have hq0 : (q : ℝ) = 0 := by
        rcases mul_eq_zero.mp f1.symm with h0 | h0
        · rw [h0] at f2; norm_num at f2
        · exact h0
      rw [hq0] at f3
      norm_num at f3
    · have hpq : |(p : ℝ)| = |(q : ℝ)| := by
        have h1 : a * p = -(b * q) := by
          have : t * (a * p + b * q) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0
          · exact absurd h0 htne
          · linarith
        have h2 : |a| * |(p : ℝ)| = |a| * |(q : ℝ)| := by
          rw [← abs_mul, h1, abs_neg, abs_mul, hab]
        exact mul_left_cancel₀ (abs_ne_zero.mpr ha0) h2
      have hpq' : |p| = |q| := by exact_mod_cast hpq
      refine ⟨?_, ?_⟩
      · rintro rfl
        rw [abs_zero] at hpq'
        have hq0 : q = 0 := abs_eq_zero.mp hpq'.symm
        apply huv
        rw [hq0] at ht2
        simp only [Int.cast_zero, mul_zero] at ht1 ht2
        ext <;> linarith
      · exact abs_eq_abs.mp hpq'
  · rintro ⟨hp, hpq | hpq⟩
    · subst hpq
      have hp' : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp
      refine ⟨{x | x ∈ diamond ∧ ∀ y ∈ diamond,
        (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) y ≤
          (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) x}, fun _ => ⟨_, rfl⟩, ?_, ?_⟩
      · have hle (y : ℝ × ℝ) (hy : y ∈ diamond) : y.2 - y.1 ≤ 1 := by
          have hy' : |y.1| + |y.2| ≤ 1 := hy
          have h1 := neg_abs_le y.1
          have h2 := le_abs_self y.2
          linarith
        refine ⟨(-1, 0), ⟨hW, fun y hy => ?_⟩, (0, 1), ⟨hN, fun y hy => ?_⟩, ?_⟩
        · simpa using hle y hy
        · simpa using hle y hy
        · intro h
          have := congrArg Prod.fst h
          norm_num at this
      · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩
        have h1 := hu' v hv
        have h2 := hv' u hu
        simp only [sub_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.coe_fst'] at h1 h2
        refine ⟨(v.1 - u.1) / p, ?_⟩
        ext
        · simp; field_simp
        · simp; field_simp; linarith
    · obtain rfl : q = -p := by omega
      have hp' : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp
      refine ⟨{x | x ∈ diamond ∧ ∀ y ∈ diamond,
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) y ≤
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) x}, fun _ => ⟨_, rfl⟩, ?_, ?_⟩
      · have hle (y : ℝ × ℝ) (hy : y ∈ diamond) : y.1 + y.2 ≤ 1 := by
          have hy' : |y.1| + |y.2| ≤ 1 := hy
          have h1 := le_abs_self y.1
          have h2 := le_abs_self y.2
          linarith
        refine ⟨(1, 0), ⟨hE, fun y hy => ?_⟩, (0, 1), ⟨hN, fun y hy => ?_⟩, ?_⟩
        · simpa using hle y hy
        · simpa using hle y hy
        · intro h
          have := congrArg Prod.fst h
          norm_num at this
      · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩
        have h1 := hu' v hv
        have h2 := hv' u hu
        simp only [add_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.coe_fst'] at h1 h2
        refine ⟨(v.1 - u.1) / p, ?_⟩
        ext
        · simp; field_simp
        · simp; field_simp; linarith

/-- The square has the slopes `1 / 1` and `1 / (-1)`; the axis directions `1 / 0` and `0 / 1`,
which join opposite corners, are not slopes. -/
theorem isPolygonSlope_crossElement_values :
    IsPolygonSlope (newtonPolygon crossElement) 1 1 ∧
      IsPolygonSlope (newtonPolygon crossElement) 1 (-1) ∧
      ¬ IsPolygonSlope (newtonPolygon crossElement) 1 0 ∧
      ¬ IsPolygonSlope (newtonPolygon crossElement) 0 1 := by
  simp only [isPolygonSlope_newtonPolygon_crossElement_iff]
  decide

end Skein.APolynomialSanity

end
