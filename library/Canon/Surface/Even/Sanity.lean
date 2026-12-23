/-
Tests for `Surface.IsEvenDiagram`.
-/
import Canon.Surface.Even
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.TorusEvenDegree
import Canon.Lemmas.Surface.TorusEvenMeridians
import Canon.Lemmas.Surface.TorusEvenPairs
import Mathlib.Data.ZMod.Basic

/-!
# Tests for even diagrams

The examples live in the punctured plane `{z : ℂ // z ≠ 0}`, where every multicurve is even, in
the plane `ℂ`, where the unit circle meets every curve evenly but is not a simple diagram, on
the circle itself, which meets itself infinitely often, and on the torus `Circle × Circle`.
There no curve of rational slope is even (it meets another one exactly once), while two
parallel meridians form an even diagram whose intersection numbers do not all vanish: it meets
the curve of slope `(r, s)` in `2 |s|` points, the longitude twice, and every simple closed
curve an even number of times (`Surface.TorusEven.isEvenDiagram_torus_two_meridians`, proved in
`Canon.Lemmas.Surface.TorusEvenMeridians` without a classification of the curves of the torus).
The same holds for two parallel longitudes, two parallel diagonals and two parallel
antidiagonals, the images of the two meridians under homeomorphisms of the torus.
In the other direction, an even diagram of the torus is even in homology: its components wind
an even number of times in total around each of the two factors.  So no simple closed curve of
the torus is an even diagram, and an odd number of parallel longitudes is never even.
-/

namespace Surface.EvenSanity

open Topology Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Unfolding -/

/-- An even diagram is a multicurve. -/
theorem isMulticurve_of_isEvenDiagram {α : Set X} (h : IsEvenDiagram α) : IsMulticurve α :=
  h.1

/-- The wording of the source: a simple diagram `α` is even when the class modulo `2` of the
intersection number `i(α, β)` vanishes for every simple closed curve `β`.  The intersection
numbers are finite here. -/
theorem isEvenDiagram_iff_zmod_two (α : Set X) :
    IsEvenDiagram α ↔ IsMulticurve α ∧ ∀ β : Set X, IsSimpleClosedCurve β →
      geometricIntersection α β ≠ ⊤ ∧ ((geometricIntersection α β).toNat : ZMod 2) = 0 := by
  refine and_congr_right fun _ => forall_congr' fun β => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨n, hn, h⟩
    rw [h]
    refine ⟨ENat.natCast_ne_top n, ?_⟩
    rw [ENat.toNat_natCast]
    exact (ZMod.natCast_eq_zero_iff_even).2 hn
  · rintro ⟨hne, h⟩
    exact ⟨(geometricIntersection α β).toNat, (ZMod.natCast_eq_zero_iff_even).1 h,
      (ENat.natCast_toNat hne).symm⟩

/-- The intersection number of an even diagram with a simple closed curve is never odd. -/
theorem even_of_isEvenDiagram {α β : Set X} (h : IsEvenDiagram α) (hβ : IsSimpleClosedCurve β)
    {n : ℕ} (hn : geometricIntersection α β = n) : Even n := by
  obtain ⟨m, hm, h'⟩ := h.2 β hβ
  rw [hn] at h'
  rwa [Nat.cast_inj.1 h']

/-- A set that has geometric intersection number one with some simple closed curve is not an
even diagram. -/
theorem not_isEvenDiagram_of_geometricIntersection_eq_one {α β : Set X}
    (hβ : IsSimpleClosedCurve β) (h : geometricIntersection α β = 1) : ¬ IsEvenDiagram α :=
  fun hα => by
    have := even_of_isEvenDiagram hα hβ (n := 1) (by simpa using h)
    exact absurd this (by decide)

/-- The intersection number of an even diagram with a simple closed curve is neither `1`
nor `3`. -/
theorem geometricIntersection_ne_one_of_isEvenDiagram {α β : Set X} (h : IsEvenDiagram α)
    (hβ : IsSimpleClosedCurve β) :
    geometricIntersection α β ≠ 1 ∧ geometricIntersection α β ≠ 3 :=
  ⟨fun h1 => absurd (even_of_isEvenDiagram h hβ (n := 1) (by simpa using h1)) (by decide),
    fun h3 => absurd (even_of_isEvenDiagram h hβ (n := 3) (by simpa using h3)) (by decide)⟩

/-- A multicurve whose intersection number with every simple closed curve is `0` or `2` is an
even diagram: the value `2` is allowed. -/
theorem isEvenDiagram_of_forall_eq_zero_or_two {α : Set X} (h : IsMulticurve α)
    (h02 : ∀ β : Set X, IsSimpleClosedCurve β →
      geometricIntersection α β = 0 ∨ geometricIntersection α β = 2) : IsEvenDiagram α :=
  ⟨h, fun β hβ => (h02 β hβ).elim (fun h0 => ⟨0, Even.zero, by simpa using h0⟩)
    fun h2 => ⟨2, even_two, by simpa using h2⟩⟩

/-- A multicurve that can be moved off every simple closed curve is an even diagram. -/
theorem isEvenDiagram_of_forall_eq_zero {α : Set X} (h : IsMulticurve α)
    (h0 : ∀ β : Set X, IsSimpleClosedCurve β → geometricIntersection α β = 0) :
    IsEvenDiagram α :=
  ⟨h, fun β hβ => ⟨0, Even.zero, by simpa using h0 β hβ⟩⟩

/-! ### Examples -/

/-- The empty diagram is even. -/
theorem isEvenDiagram_empty : IsEvenDiagram (∅ : Set X) :=
  isEvenDiagram_of_forall_eq_zero isMulticurve_empty fun β _ =>
    geometricIntersection_empty_left β

/-- In the punctured plane every multicurve is an even diagram: it can be pushed towards
infinity, off any given simple closed curve. -/
theorem isEvenDiagram_punctured_plane_of_isMulticurve {α : Set {z : ℂ // z ≠ 0}}
    (h : IsMulticurve α) : IsEvenDiagram α :=
  isEvenDiagram_of_forall_eq_zero h fun _ hβ =>
    geometricIntersection_puncturedPlane_eq_zero h.isCompact hβ.isCompact

/-- The unit circle is an even diagram of the punctured plane. -/
theorem isEvenDiagram_punctured_plane_unit_circle :
    IsEvenDiagram {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} :=
  isEvenDiagram_punctured_plane_of_isMulticurve isMulticurve_punctured_plane_unit_circle

/-- Two concentric circles form an even diagram of the punctured plane with two parallel
components. -/
theorem isEvenDiagram_punctured_plane_two_circles :
    IsEvenDiagram {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1 ∨ ‖(z : ℂ)‖ = 2} := by
  refine isEvenDiagram_punctured_plane_of_isMulticurve ?_
  -- the circle of radius `2`, parametrised by `z ↦ 2 z`
  let γ : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨2 * (z : ℂ), mul_ne_zero two_ne_zero z.coe_ne_zero⟩, by fun_prop⟩
  have hγ : IsEmbedding γ := by
    refine IsEmbedding.of_comp γ.continuous continuous_subtype_val ?_
    exact (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).isEmbedding.comp Circle.isEmbedding_coe
  have hr : range γ = {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 2} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      simp [γ, Circle.norm_coe]
    · intro hz
      have hz2 : ‖(z : ℂ)‖ = 2 := hz
      refine ⟨⟨(z : ℂ) / 2, mem_sphere_zero_iff_norm.2 (by rw [norm_div, hz2]; simp)⟩,
        Subtype.ext ?_⟩
      show 2 * ((z : ℂ) / 2) = z
      ring
  have h2 : IsMulticurve {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 2} := by
    rw [← hr]
    refine IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve ⟨γ, hγ, rfl⟩
      (not_isContractibleCurve_of_retraction γ hγ Circle.ofNonzero fun z => ?_)
    apply Circle.ext
    show (2 * (z : ℂ)) / ‖(2 * (z : ℂ))‖ = z
    rw [norm_mul, Circle.norm_coe]
    simp
  have h := isMulticurve_punctured_plane_unit_circle.union h2 (by
    rw [disjoint_left]
    intro z h1 h2
    have h1' : ‖(z : ℂ)‖ = 1 := h1
    have h2' : ‖(z : ℂ)‖ = 2 := h2
    rw [h1'] at h2'
    norm_num at h2')
  exact h

/-! ### Non-examples -/

/-- In the plane the unit circle has geometric intersection number zero with every simple
closed curve, and yet it is not an even diagram: it bounds a disc, so it is not a simple
diagram. -/
theorem not_isEvenDiagram_unit_circle :
    (∀ β : Set ℂ, IsSimpleClosedCurve β → geometricIntersection (Metric.sphere (0 : ℂ) 1) β = 0) ∧
      ¬ IsEvenDiagram (Metric.sphere (0 : ℂ) 1) :=
  ⟨fun _ hβ => geometricIntersection_complex_eq_zero (isCompact_sphere 0 1) hβ.isCompact,
    fun h => not_isMulticurve_unit_circle h.1⟩

/-- The meridian of the torus is a simple diagram but not an even one: it meets the longitude
once, and no isotopies remove that point. -/
theorem not_isEvenDiagram_torus_meridian :
    ¬ IsEvenDiagram {p : Circle × Circle | p.2 = 1} :=
  not_isEvenDiagram_of_geometricIntersection_eq_one isSimpleClosedCurve_torus_longitude
    geometricIntersection_torus_meridian_longitude

/-- The longitude of the torus is not an even diagram either. -/
theorem not_isEvenDiagram_torus_longitude :
    ¬ IsEvenDiagram {p : Circle × Circle | p.1 = 1} :=
  not_isEvenDiagram_of_geometricIntersection_eq_one isSimpleClosedCurve_torus_meridian
    geometricIntersection_torus_longitude_meridian

/-- No curve of rational slope on the torus is an even diagram: the curve of coprime slope
`(p, q)` meets a curve of slope `(r, s)` with `p * s - q * r = 1` exactly once, however the two
are moved by isotopies. -/
theorem not_isEvenDiagram_torus_slope {p q : ℤ} (h : IsCoprime p q) :
    ¬ IsEvenDiagram (range fun z : Circle => (z ^ p, z ^ q)) := by
  obtain ⟨a, b, hab⟩ := h
  have hrs : IsCoprime (-b) a := ⟨-q, p, by linarith⟩
  have hi := geometricIntersection_torus_slope (p := p) (q := q) ⟨a, b, hab⟩ hrs
  have hd : p * a - q * -b = 1 := by linarith
  rw [hd] at hi
  exact not_isEvenDiagram_of_geometricIntersection_eq_one
    ⟨_, Torus.isEmbedding_slopeMap hrs, rfl⟩ (by simpa using hi)

/-- The circle, as a space of its own, is a simple diagram of itself: it does not bound a disc
there. -/
theorem isMulticurve_circle_univ : IsMulticurve (univ : Set Circle) := by
  have h := not_isContractibleCurve_of_retraction (ContinuousMap.id Circle)
    Topology.IsEmbedding.id (ContinuousMap.id Circle) fun _ => rfl
  have e : range (ContinuousMap.id Circle) = univ := range_id
  rw [e] at h
  exact isSimpleClosedCurve_circle_univ.isMulticurve_of_not_isContractibleCurve h

/-- No simple closed curve of the circle is an even diagram of the circle.  Such a curve is the
whole circle, and every set isotopic to the whole circle is the whole circle, so its geometric
intersection number with itself is infinite; an infinite intersection number does not count as
even. -/
theorem not_isEvenDiagram_circle {C : Set Circle} (hC : IsSimpleClosedCurve C) :
    geometricIntersection C C = ⊤ ∧ ¬ IsEvenDiagram C := by
  have hu : C = univ := hC.eq_univ_of_circle
  subst hu
  refine ⟨geometricIntersection_circle_univ_univ, fun h => ?_⟩
  obtain ⟨n, -, hn⟩ := h.2 univ isSimpleClosedCurve_circle_univ
  rw [geometricIntersection_circle_univ_univ] at hn
  exact ENat.top_ne_natCast n hn

/-- The only even diagram of the circle is the empty one. -/
theorem isEvenDiagram_circle_iff (α : Set Circle) : IsEvenDiagram α ↔ α = ∅ := by
  constructor
  · intro h
    obtain ⟨n, c, hc, -, hα⟩ := h.1
    rcases n with _ | n
    · rw [hα]
      simp
    · exfalso
      have h0 : c 0 = univ := (hc 0).1.eq_univ_of_circle
      have hu : α = univ := by
        rw [hα]
        exact eq_univ_of_univ_subset (h0 ▸ subset_iUnion c 0)
      exact (not_isEvenDiagram_circle (hu ▸ isSimpleClosedCurve_circle_univ)).2 h
  · rintro rfl
    exact isEvenDiagram_empty

/-! ### Two parallel meridians of the torus -/

/-- Two parallel meridians of the torus meet the curve of coprime slope `(r, s)` in `2 |s|`
points, however the two are moved by isotopies: against every curve of rational slope the
diagram has an even intersection number, and the number is not zero unless the curve is a
meridian. -/
theorem even_geometricIntersection_torus_two_meridians {r s : ℤ} (hrs : IsCoprime r s) :
    ∃ n : ℕ, Even n ∧ geometricIntersection {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}
      (range fun z : Circle => (z ^ r, z ^ s)) = n :=
  ⟨2 * s.natAbs, even_two_mul _, geometricIntersection_torus_two_meridians_slope hrs⟩

/-- Two parallel meridians of the torus meet the longitude twice, however the two are moved by
isotopies. -/
theorem geometricIntersection_torus_two_meridians_longitude :
    geometricIntersection {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}
      {p : Circle × Circle | p.1 = 1} = 2 := by
  have h := geometricIntersection_torus_two_meridians_slope (r := 0) (s := 1) isCoprime_one_right
  rw [Torus.range_slopeMap_zero_one] at h
  exact h

/-- Two parallel meridians of the torus form an even diagram: their geometric intersection
number with every simple closed curve of the torus is even.  The intersection numbers are not
all zero: the one with the longitude is two. -/
theorem isEvenDiagram_torus_two_meridians :
    IsEvenDiagram {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∧
      geometricIntersection {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}
        {p : Circle × Circle | p.1 = 1} = 2 :=
  ⟨TorusEven.isEvenDiagram_torus_two_meridians,
    geometricIntersection_torus_two_meridians_longitude⟩

/-- On the torus, a surface, there is an even diagram with a non-zero intersection number: two
parallel meridians meet the longitude twice, however the two are moved by isotopies.  So an
even diagram is not the same as a diagram that can be moved off every curve. -/
theorem exists_isEvenDiagram_torus_geometricIntersection_eq_two :
    ∃ α β : Set (Circle × Circle), IsEvenDiagram α ∧ IsSimpleClosedCurve β ∧
      geometricIntersection α β = 2 :=
  ⟨_, _, isEvenDiagram_torus_two_meridians.1, isSimpleClosedCurve_torus_longitude,
    isEvenDiagram_torus_two_meridians.2⟩

/-- One meridian of the torus is not an even diagram, two parallel meridians are: evenness is
not inherited by the components of a diagram. -/
theorem isEvenDiagram_torus_two_meridians_and_not_meridian :
    IsEvenDiagram {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∧
      ¬ IsEvenDiagram {p : Circle × Circle | p.2 = 1} :=
  ⟨isEvenDiagram_torus_two_meridians.1, not_isEvenDiagram_torus_meridian⟩

/-- The diagram of two parallel meridians of the torus has a non-zero geometric intersection
number with a simple closed curve, the longitude. -/
theorem exists_geometricIntersection_torus_two_meridians_ne_zero :
    ∃ β : Set (Circle × Circle), IsSimpleClosedCurve β ∧
      geometricIntersection {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} β ≠ 0 :=
  ⟨_, isSimpleClosedCurve_torus_longitude, by
    rw [geometricIntersection_torus_two_meridians_longitude]
    norm_num⟩

/-! ### Other pairs of parallel curves of the torus -/

/-- Two parallel longitudes of the torus form an even diagram, and they meet the meridian twice,
however the two are moved by isotopies. -/
theorem isEvenDiagram_torus_two_longitudes :
    IsEvenDiagram {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} ∧
      geometricIntersection {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1}
        {p : Circle × Circle | p.2 = 1} = 2 := by
  refine ⟨TorusEven.isEvenDiagram_torus_two_longitudes, ?_⟩
  rw [← TorusEven.prodComm_image_two_meridians, ← TorusEven.prodComm_image_longitude,
    geometricIntersection_image]
  exact geometricIntersection_torus_two_meridians_longitude

/-- Two parallel diagonals `y = x`, `y = -x` of the torus form an even diagram, and they meet
the longitude twice, however the two are moved by isotopies. -/
theorem isEvenDiagram_torus_two_diagonals :
    IsEvenDiagram {p : Circle × Circle | p.2 = p.1 ∨ p.2 = -p.1} ∧
      geometricIntersection {p : Circle × Circle | p.2 = p.1 ∨ p.2 = -p.1}
        {p : Circle × Circle | p.1 = 1} = 2 := by
  refine ⟨TorusEven.isEvenDiagram_torus_two_diagonals, ?_⟩
  rw [← TorusEven.shearMulRight_image_two_meridians, ← TorusEven.shearMulRight_image_longitude,
    geometricIntersection_image]
  exact geometricIntersection_torus_two_meridians_longitude

/-- Two parallel antidiagonals `y = x⁻¹`, `y = -x⁻¹` of the torus form an even diagram, and
they meet the longitude twice, however the two are moved by isotopies. -/
theorem isEvenDiagram_torus_two_antidiagonals :
    IsEvenDiagram {p : Circle × Circle | p.2 = p.1⁻¹ ∨ p.2 = -p.1⁻¹} ∧
      geometricIntersection {p : Circle × Circle | p.2 = p.1⁻¹ ∨ p.2 = -p.1⁻¹}
        {p : Circle × Circle | p.1 = 1} = 2 := by
  refine ⟨TorusEven.isEvenDiagram_torus_two_antidiagonals, ?_⟩
  rw [← geometricIntersection_image (Homeomorph.shearMulRight Circle),
    TorusEven.shearMulRight_image_two_antidiagonals, TorusEven.shearMulRight_image_longitude]
  exact geometricIntersection_torus_two_meridians_longitude

/-! ### A necessary condition on the torus -/

/-- An even diagram of the torus is even in homology: its components, each run in any
direction, wind an even number of times in total around the first factor, and an even number of
times in total around the second.  The two sums have the parities of the intersection numbers
with the longitude and with the meridian. -/
theorem even_sum_degree_of_isEvenDiagram_torus {n : ℕ} {γ : Fin n → C(Circle, Circle × Circle)}
    (hinj : ∀ i, Function.Injective (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i)))
    (h : IsEvenDiagram (⋃ i, range (γ i))) :
    Even (∑ i, Circle.degree (ContinuousMap.fst.comp (γ i))) ∧
      Even (∑ i, Circle.degree (ContinuousMap.snd.comp (γ i))) :=
  ⟨TorusEven.even_sum_loopClass_of_isEvenDiagram hinj hdisj h 0,
    TorusEven.even_sum_loopClass_of_isEvenDiagram hinj hdisj h 1⟩

/-- No simple closed curve of the torus is an even diagram: an even diagram of the torus which
is not empty has at least two components. -/
theorem not_isEvenDiagram_torus_of_isSimpleClosedCurve {C : Set (Circle × Circle)}
    (hC : IsSimpleClosedCurve C) : ¬ IsEvenDiagram C :=
  TorusEven.not_isEvenDiagram_of_isSimpleClosedCurve hC

/-- An odd number of parallel longitudes `{u i} × Circle` of the torus is not an even diagram:
each of them winds once around the second factor. -/
theorem not_isEvenDiagram_torus_longitudes {n : ℕ} (hn : Odd n) {u : Fin n → Circle}
    (hu : Function.Injective u) :
    ¬ IsEvenDiagram (⋃ i, {p : Circle × Circle | p.1 = u i}) := by
  intro h
  let γ : Fin n → C(Circle, Circle × Circle) := fun i => ⟨fun z => (u i, z), by fun_prop⟩
  have hr : ∀ i, range (γ i) = {p : Circle × Circle | p.1 = u i} := fun i => by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨x, hx⟩
      exact (congrArg Prod.fst hx).symm
    · intro hz
      exact ⟨w, Prod.ext (Eq.symm hz) rfl⟩
  have hinj : ∀ i, Function.Injective (γ i) := fun i z w hzw => congrArg Prod.snd hzw
  have hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i)) := fun i j hij => by
    show Disjoint (range (γ i)) (range (γ j))
    rw [hr i, hr j, disjoint_left]
    intro p hp hp'
    exact hij (hu (hp.symm.trans hp'))
  have hU : (⋃ i, range (γ i)) = ⋃ i, {p : Circle × Circle | p.1 = u i} :=
    iUnion_congr hr
  rw [← hU] at h
  have he := (even_sum_degree_of_isEvenDiagram_torus hinj hdisj h).2
  have hdeg : ∀ i, Circle.degree (ContinuousMap.snd.comp (γ i)) = 1 := fun i => by
    have e : ContinuousMap.snd.comp (γ i) = ContinuousMap.id Circle := rfl
    rw [e, Circle.degree_id]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at he
  exact (Int.not_even_iff_odd.2 (by exact_mod_cast hn)) he

/-! ### Invariance -/

/-- A homeomorphism maps even diagrams to even diagrams. -/
theorem isEvenDiagram_image_homeomorph (e : X ≃ₜ Y) {α : Set X} (h : IsEvenDiagram α) :
    IsEvenDiagram (e '' α) :=
  h.image_homeomorph e

/-- Evenness depends only on the isotopy class of the diagram. -/
theorem isEvenDiagram_of_isotopicWithCompactSupport {α α' : Set X} (h : IsEvenDiagram α)
    (hi : IsotopicWithCompactSupport α α') : IsEvenDiagram α' := by
  obtain ⟨f, rfl⟩ := hi.exists_homeomorph
  refine ⟨h.1.image_homeomorph f, fun β hβ => ?_⟩
  obtain ⟨n, hn, h'⟩ := h.2 β hβ
  exact ⟨n, hn, by rw [← geometricIntersection_congr_left hi β, h']⟩

end Surface.EvenSanity
