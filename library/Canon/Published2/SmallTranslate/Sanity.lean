/-
Tests for small isotopic translates of circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairedGenerators
import Canon.Lemmas.Links2.SmallTranslate.ShiftedCircles
import Canon.Published2.GenusOneDiagram.Sanity
import Canon.Published2.SmallTranslate

/-!
# Tests for small isotopic translates

* Examples: on the torus the circle `x = sin y` is a small translate of the circle `x = 0`; on the
  sphere a round circle that is shifted a little is one, if no basepoint is between the two circles.
* No translates: disjoint circles, and round circles with a basepoint between them.
* The notion is symmetric.  A translate meets no other circle, so `n` circles and their translates
  have `2 ^ n` generators, as in Section 9.1 of Ozsváth and Szabó.
* In the terms of the library the translates are in position subordinate to a link without
  components.
-/

namespace Published2.SmallTranslate.Sanity

open Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {avoid : Set S}

/-! ### One circle -/

section One

variable {c c' : Circle → S}

/-- Two curves cross each other with opposite signs. -/
theorem crossingSign_swap (c c' : Circle → S) (s t : Circle) :
    crossingSign c' c t s = -crossingSign c c' s t := by
  have h : (starRingEnd ℂ (velocity c' t) * velocity c s).im =
      -(starRingEnd ℂ (velocity c s) * velocity c' t).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [crossingSign, crossingSign, h, Left.sign_neg, SignType.coe_neg]

/-- If a circle is a translate of another one, the other one is a translate of it. -/
theorem isSmallTranslate_symm (h : IsSmallTranslate avoid c c') : IsSmallTranslate avoid c' c where
  isSmoothEmbedding := h.isSmoothEmbedding.symm
  isotopic := by
    obtain ⟨F, hF, h0, h1, ht⟩ := h.isotopic
    refine ⟨fun i p => F i (1 - p.1, p.2), fun i => (hF i).comp ?_, by simpa using h1,
      by simpa using h0, fun t ht' => ht (1 - t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩⟩
    exact ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  crossings := by
    obtain ⟨p, q, hpq, hp, hq⟩ := h.crossings
    refine ⟨q.swap, p.swap, ?_, ?_, ?_⟩
    · ext r
      have := Set.ext_iff.1 hpq r.swap
      simp only [mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, mem_insert_iff, mem_singleton_iff,
        Prod.swap_eq_iff_eq_swap] at this ⊢
      rw [eq_comm, this, or_comm]
    · simp only [Prod.fst_swap, Prod.snd_swap]
      rw [crossingSign_swap c, hq, neg_neg]
    · simp only [Prod.fst_swap, Prod.snd_swap]
      rw [crossingSign_swap c, hp]

/-- A circle and its translate have two points in common. -/
theorem ncard_inter (h : IsSmallTranslate avoid c c') : (range c ∩ range c').ncard = 2 := by
  obtain ⟨p, q, hpq, hp, hq⟩ := h.crossings
  have hne : p ≠ q := fun e => by
    rw [e, hq] at hp
    exact absurd hp (by decide)
  have hi : range c ∩ range c' = (fun r : Circle × Circle => c r.1) '' {p, q} := by
    rw [← hpq]
    ext x
    constructor
    · rintro ⟨⟨s, rfl⟩, t, ht⟩
      exact ⟨(s, t), ht.symm, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨_, rfl⟩, _, hr.symm⟩
  have hmem : ∀ r ∈ ({p, q} : Set (Circle × Circle)), c r.1 = c' r.2 := fun r hr => by
    rw [← hpq] at hr
    exact hr
  rw [hi, InjOn.ncard_image, ncard_pair hne]
  intro r hr r' hr' e
  exact Prod.ext (h.isSmoothEmbedding.1.isEmbedding.injective e)
    (h.isSmoothEmbedding.2.isEmbedding.injective
      ((hmem r hr).symm.trans (e.trans (hmem r' hr'))))

/-- Neither the circle nor its translate meets the set that the isotopy avoids. -/
theorem disjoint_avoid (h : IsSmallTranslate avoid c c') :
    Disjoint (range c) avoid ∧ Disjoint (range c') avoid := by
  have key : ∀ {d d' : Circle → S}, IsSmoothCircleIsotopy avoid (fun _ : Fin 1 => d)
      (fun _ : Fin 1 => d') → Disjoint (range d) avoid := fun {d _} ⟨F, _, h0, _, ht⟩ => by
    obtain ⟨k, hk⟩ : range d ∈ range fun k => range fun u => F k (0, u) :=
      h0 ▸ mem_range_self (f := range ∘ fun _ : Fin 1 => d) 0
    exact hk ▸ ((ht 0 ⟨le_rfl, zero_le_one⟩).1 k).2
  exact ⟨key h.isotopic, key (isSmallTranslate_symm h).isotopic⟩

/-- Disjoint circles are no translates. -/
theorem not_isSmallTranslate_of_disjoint (h : Disjoint (range c) (range c')) :
    ¬ IsSmallTranslate avoid c c' := fun h' => by
  have := ncard_inter h'
  rw [h.inter_eq, ncard_empty] at this
  exact absurd this (by norm_num)

/-- A circle is no translate of itself: the two have to cross. -/
theorem not_isSmallTranslate_self : ¬ IsSmallTranslate avoid c c := fun h => by
  obtain ⟨p, q, hpq, hp, -⟩ := h.crossings
  have h₁ : c p.1 = c p.2 := (hpq ▸ mem_insert p {q} : p ∈ {r : Circle × Circle | c r.1 = c r.2})
  rw [← h.isSmoothEmbedding.1.isEmbedding.injective h₁, crossingSign,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, sign_zero] at hp
  exact absurd hp (by decide)

end One

/-! ### Families of circles -/

section Family

variable {γ γ' : Fin n → Circle → S}

/-- The circles and their translates are disjoint, except for a circle and its own translate. -/
theorem disjoint_of_ne (h : AreSmallTranslates avoid γ γ') {i j : Fin n} (hij : i ≠ j) :
    Disjoint (range (γ i)) (range (γ j)) ∧ Disjoint (range (γ i)) (range (γ' j)) ∧
      Disjoint (range (γ' i)) (range (γ' j)) := by
  have hj : ∀ A : Set S, A ⊆ range (γ j) ∪ range (γ' j) →
      A ⊆ avoid ∪ ⋃ k ≠ i, (range (γ k) ∪ range (γ' k)) := fun A hA x hx =>
    Or.inr (mem_iUnion₂.2 ⟨j, hij.symm, hA hx⟩)
  exact ⟨(disjoint_avoid (h i)).1.mono_right (hj _ subset_union_left),
    (disjoint_avoid (h i)).1.mono_right (hj _ subset_union_right),
    (disjoint_avoid (h i)).2.mono_right (hj _ subset_union_right)⟩

/-- If the upper circles of a pointed diagram are small translates of the lower circles, it has
`2 ^ d` generators. -/
theorem natCard_generator {D : PointedDiagram}
    (h : AreSmallTranslates (range D.w) D.lower D.upper) : Nat.card D.Generator = 2 ^ D.d :=
  HS.natCard_generator_of_paired (fun _ _ hij => (disjoint_of_ne h hij).2.1) fun i =>
    ncard_inter (h i)

/-- Circles and their small translates are in position subordinate to a framed link without
components. -/
theorem hasSubordinatePosition {z : S} (h : AreSmallTranslates {z} γ γ') :
    HasSubordinatePosition γ γ' z 0 := by
  refine ⟨1, ∅, rfl, fun i j hij => (disjoint_of_ne h (Ne.symm hij)).2.1, by simp, fun i _ =>
    ⟨ncard_inter (h i), ?_⟩⟩
  obtain ⟨F, hF, h0, h1, ht⟩ := (h i).isotopic
  have e0 : range (fun u => F 0 (0, u)) = range (γ i) := by
    obtain ⟨k, hk⟩ : range (fun u => F 0 (0, u)) ∈ range (range ∘ fun _ : Fin 1 => γ i) :=
      h0 ▸ mem_range_self (f := fun k => range fun u => F k (0, u)) 0
    exact hk.symm
  have e1 : range (fun u => F 0 (1, u)) = range (γ' i) := by
    obtain ⟨k, hk⟩ : range (fun u => F 0 (1, u)) ∈ range (range ∘ fun _ : Fin 1 => γ' i) :=
      h1 ▸ mem_range_self (f := fun k => range fun u => F k (1, u)) 0
    exact hk.symm
  -- the parameter of the moving circle at time `0` at which it is at the point `γ i u`
  have hF0 := ((ht 0 ⟨le_rfl, zero_le_one⟩).1 0).1.isEmbedding
  let θ : Circle → Circle := fun u => hF0.toHomeomorph.symm ⟨γ i u, e0 ▸ mem_range_self u⟩
  have hθ : ∀ u, F 0 (0, θ u) = γ i u := fun u =>
    congrArg Subtype.val (hF0.toHomeomorph.apply_symm_apply ⟨γ i u, e0 ▸ mem_range_self u⟩)
  have hθc : Continuous θ := hF0.toHomeomorph.symm.continuous.comp
    ((h i).isSmoothEmbedding.1.isEmbedding.continuous.subtype_mk _)
  have hθs : Function.Surjective θ := fun v => by
    obtain ⟨u, hu⟩ : F 0 (0, v) ∈ range (γ i) := e0 ▸ mem_range_self v
    exact ⟨u, hF0.injective ((hθ u).trans hu)⟩
  refine ⟨fun p => F 0 ((p.1 : ℝ), θ p.2), ?_, fun u => by simpa using hθ u, ?_, ?_, ?_⟩
  · exact (hF 0).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hθc.comp continuous_snd))
  · intro u v huv
    have h₂ : θ u = θ v := ((ht 1 ⟨zero_le_one, le_rfl⟩).1 0).1.isEmbedding.injective
      (by simpa using huv)
    exact (h i).isSmoothEmbedding.1.isEmbedding.injective
      ((hθ u).symm.trans ((congrArg (fun x => F 0 (0, x)) h₂).trans (hθ v)))
  · rw [Equiv.Perm.one_apply, ← e1]
    exact (hθs.range_comp fun v => F 0 (((1 : unitInterval) : ℝ), v)).trans (by simp)
  · intro p hp
    refine disjoint_left.1 ((ht p.1 p.1.2).1 0).2 (mem_range_self (θ p.2)) ?_
    rcases hp with hp | (hp | hp) | (hp | hp)
    · exact Or.inl hp
    · exact hp.elim
    · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hp
      exact Or.inr (mem_iUnion₂.2 ⟨j, hj, Or.inl hx⟩)
    · exact hp.elim
    · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hp
      exact Or.inr (mem_iUnion₂.2 ⟨j, hj, Or.inr hx⟩)

end Family

/-! ### Examples -/

/-- Example. On the torus the circle `x = sin y` is a small translate of the circle `x = 0`, off
every point that is not between them. -/
theorem isSmallTranslate_bigon {p : AngleTorus}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p.1 ≠ Circle.exp (t * (p.2 : ℂ).im)) :
    IsSmallTranslate {p} (TorusBigon.lowerCurve 0) (TorusBigon.upperCurve 0) where
  isSmoothEmbedding := ⟨TorusBigon.isSmoothEmbedding_lowerCurve 0,
    TorusBigon.isSmoothEmbedding_upperCurve 0⟩
  isotopic := GenusOneDiagram.Sanity.isSmoothCircleIsotopy_bigon hp
  crossings := by
    have hs : ∀ s t : Circle, crossingSign (TorusBigon.lowerCurve 0) (TorusBigon.upperCurve 0) s t =
        SignType.sign (-(t : ℂ).re) := fun s t => by
      rw [crossingSign, TorusBigon.velocity_lowerCurve, TorusBigon.velocity_upperCurve]
      simp
    refine ⟨(-1, -1), (1, 1), ?_, ?_, ?_⟩
    · ext r
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · intro h
        have h₁ : r.1 = r.2 := congrArg Prod.snd h
        have h₂ : (r.2 : ℂ).im = 0 := by
          have h₃ := (Complex.abs_im_le_norm (r.2 : ℂ)).trans_eq (Circle.norm_coe r.2)
          have h₄ : (1 : Circle) = Circle.exp (r.2 : ℂ).im := congrArg Prod.fst h
          rw [abs_le] at h₃
          rw [← Circle.arg_exp (show -Real.pi < (r.2 : ℂ).im by linarith [Real.pi_gt_three])
            (show (r.2 : ℂ).im ≤ Real.pi by linarith [Real.pi_gt_three]), ← h₄]
          simp
        have h₅ : (r.2 : ℂ).re * (r.2 : ℂ).re = 1 := by
          have := Circle.normSq_coe r.2
          rwa [Complex.normSq_apply, h₂, mul_zero, add_zero] at this
        rcases mul_self_eq_one_iff.1 h₅ with h₆ | h₆
        · have h₇ : r.2 = 1 := Circle.ext (Complex.ext (by simpa using h₆) (by simpa using h₂))
          exact Or.inr (Prod.ext (h₁.trans h₇) h₇)
        · have h₇ : r.2 = -1 := Circle.ext (Complex.ext (by simpa using h₆) (by simpa using h₂))
          exact Or.inl (Prod.ext (h₁.trans h₇) h₇)
      · rintro (rfl | rfl) <;> exact Prod.ext (by simp [TorusBigon.lowerCurve,
          TorusBigon.upperCurve, AngleTorus.mk]) rfl
    · rw [hs]; simp
    · rw [hs]; simp

/-- Example. In the genus one diagram of `S¹ × S²` with two crossings, the upper circle is a small
translate of the lower one. -/
theorem areSmallTranslates_bigon {p : AngleTorus}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p.1 ≠ Circle.exp (t * (p.2 : ℂ).im)) :
    AreSmallTranslates (range (GenusOneDiagram.bigon p hp).w) (GenusOneDiagram.bigon p hp).lower
      (GenusOneDiagram.bigon p hp).upper := fun i => by
  have h : (⋃ j ≠ i, (range ((GenusOneDiagram.bigon p hp).lower j) ∪
      range ((GenusOneDiagram.bigon p hp).upper j))) = ∅ :=
    eq_empty_of_forall_notMem fun x hx =>
      let ⟨j, hj, _⟩ := mem_iUnion₂.1 hx
      hj (Subsingleton.elim (α := Fin 1) j i)
  rw [h, union_empty, show range (GenusOneDiagram.bigon p hp).w = {p} from range_const (ι := Fin 1)]
  exact isSmallTranslate_bigon hp

section Sphere

open Canon.Models.RiemannSphereOnePoint PlaneCircles

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- Example. On the sphere the circle of radius one about `6 / 5` is a small translate of the unit
circle, off the point `3 / 5` inside of both circles and the point `∞` outside of them. -/
theorem isSmallTranslate_planeCircle :
    IsSmallTranslate ({((3 / 5 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ))
      (planeCircle 0 1) (planeCircle (6 / 5) 1) := by
  have h := isSmoothCircleIsotopy_shift
    (avoid := {((3 / 5 : ℂ) : OnePoint ℂ), OnePoint.infty}) 0 fun t ht => by
      rw [disjoint_right]
      rintro _ (rfl | rfl) hm
      · have h₁ := (coe_mem_range_planeCircle one_pos).1 hm
        rw [show (3 / 5 : ℂ) - (0 + ((6 / 5 * t : ℝ) : ℂ)) = ((3 / 5 - 6 / 5 * t : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h₁
        have h₂ : |3 / 5 - 6 / 5 * t| ≤ 3 / 5 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith
      · exact infty_notMem_range_planeCircle _ _ hm
  have h' := setOf_planeCircle_eq 0
  rw [zero_add] at h h'
  exact ⟨⟨isSmoothEmbedding_planeCircle 0 one_ne_zero,
    isSmoothEmbedding_planeCircle (6 / 5) one_ne_zero⟩, h, _, _, h', crossingSign_planeCircle _ _⟩

/-- Two circles that a basepoint separates are no translates: the unit circle goes round `0`, the
circle of radius one about `6 / 5` does not. -/
theorem not_isSmallTranslate_planeCircle :
    ¬ IsSmallTranslate ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ))
      (planeCircle 0 1) (planeCircle (6 / 5) 1) := fun h => by
  obtain ⟨F, hF, h0, h1, ht⟩ := (isSmallTranslate_symm h).isotopic
  have e0 : range (fun u => F 0 (0, u)) = range (planeCircle (6 / 5) 1) := by
    obtain ⟨i, hi⟩ := (h0 ▸ mem_range_self (0 : Fin 1) :
      range (fun u => F 0 (0, u)) ∈ range (range ∘ fun _ : Fin 1 => planeCircle (6 / 5) 1))
    exact hi.symm
  have e1 : range (fun u => F 0 (1, u)) = range (planeCircle 0 1) := by
    obtain ⟨i, hi⟩ := (h1 ▸ mem_range_self (0 : Fin 1) :
      range (fun u => F 0 (1, u)) ∈ range (range ∘ fun _ : Fin 1 => planeCircle 0 1))
    exact hi.symm
  refine false_of_family (a := 0) (c := 6 / 5) (c' := 0) (r := 1) (R := 1) one_pos (by norm_num)
    (by norm_num) (F := fun p : unitInterval × Circle => F 0 ((p.1 : ℝ), p.2))
    ((hF 0).continuous.comp (by fun_prop))
    (fun p => disjoint_left.1 ((ht _ p.1.2).1 0).2 (mem_range_self p.2)) ?_ ?_ ?_ ?_
  · simpa using e0
  · simpa using ((ht 0 (by norm_num)).1 0).1.isEmbedding
  · simpa using e1
  · simpa using ((ht 1 (by norm_num)).1 0).1.isEmbedding

end Sphere

end Published2.SmallTranslate.Sanity
