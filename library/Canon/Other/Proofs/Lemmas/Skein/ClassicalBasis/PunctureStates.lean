import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureTwist
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneWindow
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueStates
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash

/-!
# The smoothings of equally spaced rays crossed by a circle

Equally spaced rays at a puncture cross a circle round it in small squares of polar coordinates.
When all crossings are smoothed alike, the rays and the circle become twisted rays; when two
neighbouring crossings are smoothed differently, towards one another, they contain a loop at the
puncture which is apart from the rest.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface} (Q : PunctureChart S) (ε η a R : ℝ)

/-- The square of polar coordinates at the crossing of the circle of radius `ε` with the ray at
the angle `k * a`, continued to the plane. -/
def cornerMap (k : ℤ) (p : EuclideanSpace ℝ (Fin 2)) : S.carrier :=
  Q.polar (ε + η * Skein.Torus.squash (p 1)) (k * a + η * Skein.Torus.squash (p 0))

/-- The rays at the angles `k * a` inside the ball of radius `R`, with the circle of radius
`ε`. -/
def raysAndCircle : Set S.carrier :=
  (⋃ k : ℤ, (fun r => Q.polar r (k * a)) '' Ico 0 R) ∪ range (Q.polar ε)

/-- The rays and the circle with the crossings smoothed by the choices `c`. -/
def smoothedRays (c : ℤ → Bool) : Set S.carrier :=
  raysAndCircle Q ε a R \ (⋃ k, cornerMap Q ε η a k '' modelSquare) ∪
    ⋃ k, cornerMap Q ε η a k '' (smoothingShape (c k) ∩ modelSquare)

/-- The loop which runs out along the ray at the angle `j * a`, turns onto the circle and returns
along the next ray, less the puncture. -/
def cornerLoop (j : ℤ) : Set S.carrier :=
  (fun τ => Q.polar (loopRadius ε η a τ) (j * a + twistAngle η a τ)) '' Ioo (-ε) (a + ε)

variable {Q ε η a R}

lemma cornerMap_of_mem {k : ℤ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ modelSquare) :
    cornerMap Q ε η a k p = Q.polar (ε + η * p 1) (k * a + η * p 0) := by
  rw [cornerMap, Skein.Torus.squash_eq_self (hp 0).le, Skein.Torus.squash_eq_self (hp 1).le]

lemma planePoint_mem_modelSquare {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    Canon.planePoint u v ∈ modelSquare := fun i => by fin_cases i <;> simpa [Canon.planePoint]

lemma smoothingShape_true : smoothingShape true = smoothingShapeA := rfl

lemma smoothingShape_false : smoothingShape false = smoothingShapeB := rfl

lemma abs_turnProfile_lt_one {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    |turnProfile x| < 1 ∧ |turnProfile (-x)| < 1 := by
  rw [abs_of_nonneg (turnProfile_nonneg _), abs_of_nonneg (turnProfile_nonneg _)]
  exact ⟨turnProfile_lt_one hx.2, turnProfile_lt_one (by linarith [hx.1])⟩

variable {m : ℕ} (hm : (m : ℝ) * a = 2 * π)
include hm

lemma cornerMap_add_mul (k n : ℤ) :
    cornerMap Q ε η a (k + n * m) = cornerMap Q ε η a k := by
  funext p
  rw [cornerMap, cornerMap, PunctureChart.polar, PunctureChart.polar]
  congr 1
  rw [← polarPlane_add_int_mul _ (k * a + η * Skein.Torus.squash (p 0)) n, ← hm]
  congr 1
  push_cast
  ring

variable (hη : 0 < η) (hε : η < ε)
include hη hε

/-- The points of the squares in polar coordinates. -/
lemma polar_mem_iUnion_cornerMap_iff {r θ : ℝ} (hr : 0 ≤ r) :
    Q.polar r θ ∈ (⋃ k, cornerMap Q ε η a k '' modelSquare) ↔
      |r - ε| < η ∧ ∃ k : ℤ, |θ - k * a| < η := by
  simp only [mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨k, p, hp, he⟩
    have h1 := abs_lt.1 (hp 1)
    rw [cornerMap_of_mem hp] at he
    obtain ⟨rfl, n, rfl⟩ := (Q.polar_eq_iff (by nlinarith) hr).1 he
    refine ⟨?_, k + n * m, ?_⟩
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos hη]
      exact mul_lt_of_lt_one_right hη (hp 1)
    · rw [← hm]
      push_cast
      rw [show (k : ℝ) * a + η * p 0 + n * ((m : ℝ) * a) - (k + n * m) * a = η * p 0 by ring,
        abs_mul, abs_of_pos hη]
      exact mul_lt_of_lt_one_right hη (hp 0)
  · rintro ⟨hr', k, hk⟩
    have hu : |(θ - k * a) / η| < 1 := by rwa [abs_div, abs_of_pos hη, div_lt_one hη]
    have hv : |(r - ε) / η| < 1 := by rwa [abs_div, abs_of_pos hη, div_lt_one hη]
    refine ⟨k, _, planePoint_mem_modelSquare hu hv, ?_⟩
    rw [cornerMap_of_mem (planePoint_mem_modelSquare hu hv)]
    simp [Canon.planePoint, mul_div_cancel₀ _ hη.ne']

variable (ha : 2 * η ≤ a) (hR : ε + η < R / 2)
include ha hR

/-- **Smoothed alike, the rays and the circle are twisted rays.** -/
theorem smoothedRays_const (b : Bool) {δ : ℤ} (hδ : δ = bif b then 1 else -1) :
    smoothedRays Q ε η a R (fun _ => b) = ⋃ k : ℤ,
      (fun τ => Q.polar (twistRadius ε η a τ) (k * a + δ * (twistAngle η a τ - a))) ''
        Ico (-ε) (a + R - ε) := by
  have hδ1 : δ = 1 ∨ δ = -1 := by cases b <;> simp_all
  -- the two branches in a square
  have hshape : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p ∈ smoothingShape b ∩ modelSquare ↔
      ∃ x ∈ Ioo (-1 : ℝ) 1, (p 0 = δ * turnProfile x ∧ p 1 = -turnProfile (-x)) ∨
        (p 0 = -(δ * turnProfile x) ∧ p 1 = turnProfile (-x)) := by
    intro p
    cases b
    · simp only [smoothingShape_false, mem_smoothingShapeB_inter_modelSquare_iff, hδ,
        Bool.cond_false]
      push_cast
      simp only [neg_one_mul, neg_neg]
    · simp only [smoothingShape_true, mem_smoothingShapeA_inter_modelSquare_iff, hδ,
        Bool.cond_true]
      push_cast
      simp only [one_mul]
  apply subset_antisymm
  · rintro x (⟨hx, hsq⟩ | hx)
    · rcases hx with hx | ⟨θ, rfl⟩
      · obtain ⟨k, r, hr, rfl⟩ := mem_iUnion.1 hx
        rw [polar_mem_iUnion_cornerMap_iff hm hη hε hr.1] at hsq
        have hfar : η ≤ |r - ε| :=
          not_lt.1 fun h => hsq ⟨h, k, by simpa using hη⟩
        rcases le_abs.1 hfar with h | h
        · refine mem_iUnion.2 ⟨k, r - ε + a, ⟨by linarith, by linarith [hr.2]⟩, ?_⟩
          simp only [twistRadius,
            twistAngle_eq_right hη ha (show a + η / 2 ≤ r - ε + a by linarith)]
          congr 1 <;> ring
        · refine mem_iUnion.2 ⟨k + δ, r - ε, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
          simp only [twistRadius, twistAngle_eq_zero hη ha (show r - ε ≤ -(η / 2) by linarith)]
          congr 1 <;> push_cast <;> ring
      · rw [polar_mem_iUnion_cornerMap_iff hm hη hε (by linarith)] at hsq
        have hfar : ∀ k : ℤ, η ≤ |θ - k * a| := fun k =>
          not_lt.1 fun h => hsq ⟨by simpa using hη, k, h⟩
        have ha0 : 0 < a := by linarith
        set n := ⌊θ / a⌋
        have h0 : n * a ≤ θ := (le_div_iff₀ ha0).1 (Int.floor_le _)
        have h1 : θ < (n + 1) * a := (div_lt_iff₀ ha0).1 (Int.lt_floor_add_one _)
        have h0' := hfar n
        have h1' := hfar (n + 1)
        rw [abs_of_nonneg (by linarith)] at h0'
        push_cast at h1'
        rw [abs_of_nonpos (by linarith)] at h1'
        rcases hδ1 with rfl | rfl
        · refine mem_iUnion.2 ⟨n + 1, θ - n * a, ⟨by linarith, by linarith⟩, ?_⟩
          simp only [twistRadius, twistAngle_eq_self hη (show η / 2 ≤ θ - n * a by linarith)
            (show θ - n * a ≤ a - η / 2 by linarith)]
          congr 1 <;> push_cast <;> ring
        · refine mem_iUnion.2 ⟨n, (n + 1) * a - θ, ⟨by linarith, by linarith⟩, ?_⟩
          simp only [twistRadius, twistAngle_eq_self hη (show η / 2 ≤ (n + 1) * a - θ by linarith)
            (show (n + 1) * a - θ ≤ a - η / 2 by linarith)]
          congr 1 <;> push_cast <;> ring
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨x, hx, hp'⟩ := hshape.1 hp
      have hxη : |η * x| < η := by
        rw [abs_mul, abs_of_pos hη]
        exact mul_lt_of_lt_one_right hη (abs_lt.2 hx)
      have hxη' := abs_lt.1 hxη
      rw [cornerMap_of_mem hp.2]
      rcases hp' with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · refine mem_iUnion.2 ⟨k + δ, η * x, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [twistRadius, twistAngle_of_le hη ha (show η * x ≤ a / 2 by linarith),
          mul_div_cancel_left₀ _ hη.ne', h0, h1, turnProfile_neg]
        congr 1 <;> push_cast <;> ring
      · refine mem_iUnion.2 ⟨k, a - η * x, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [twistRadius, twistAngle_of_ge hη ha (show a / 2 ≤ a - η * x by linarith),
          sub_sub_cancel, mul_div_cancel_left₀ _ hη.ne', h0, h1, turnProfile_neg]
        congr 1 <;> ring
  · rintro y hy
    obtain ⟨k, τ, hτ, rfl⟩ := mem_iUnion.1 hy
    rcases le_or_gt τ (-η) with h | h
    · left
      simp only [twistRadius, twistAngle_eq_zero hη ha (show τ ≤ -(η / 2) by linarith), sub_zero]
      rw [show (k : ℝ) * a + δ * (0 - a) = ((k - δ : ℤ) : ℝ) * a by push_cast; ring]
      refine ⟨.inl (mem_iUnion.2 ⟨k - δ, _, ⟨by linarith [hτ.1], by linarith⟩, rfl⟩), fun hh => ?_⟩
      rw [polar_mem_iUnion_cornerMap_iff hm hη hε (by linarith [hτ.1])] at hh
      linarith [(abs_lt.1 hh.1).1]
    rcases lt_or_ge τ η with h' | h'
    · right
      have hx : τ / η ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by rw [lt_div_iff₀ hη]; linarith, by rwa [div_lt_one hη]⟩
      obtain ⟨hu, hv⟩ := abs_turnProfile_lt_one hx
      have hp : Canon.planePoint (δ * turnProfile (τ / η)) (-turnProfile (-(τ / η))) ∈
          smoothingShape b ∩ modelSquare :=
        hshape.2 ⟨τ / η, hx, .inl ⟨by simp [Canon.planePoint], by simp [Canon.planePoint]⟩⟩
      refine mem_iUnion.2 ⟨k - δ, _, hp, ?_⟩
      rw [cornerMap_of_mem hp.2]
      simp only [twistRadius, twistAngle_of_le hη ha (show τ ≤ a / 2 by linarith),
        turnProfile_neg, Canon.planePoint]
      congr 1 <;> simp <;> field_simp <;> ring
    rcases le_or_gt τ (a - η) with h'' | h''
    · left
      simp only [twistRadius, twistAngle_eq_self hη (show η / 2 ≤ τ by linarith)
        (show τ ≤ a - η / 2 by linarith), add_sub_cancel_right]
      refine ⟨.inr (mem_range_self _), fun hh => ?_⟩
      rw [polar_mem_iUnion_cornerMap_iff hm hη hε (by linarith)] at hh
      obtain ⟨-, n, hn⟩ := hh
      obtain ⟨hn1, hn2⟩ := abs_lt.1 hn
      rcases hδ1 with rfl | rfl <;> push_cast at hn1 hn2
      · rcases le_or_gt n (k - 1) with hnk | hnk
        · have : (n : ℝ) ≤ k - 1 := by exact_mod_cast hnk
          nlinarith
        · have : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
          nlinarith
      · rcases le_or_gt n k with hnk | hnk
        · have : (n : ℝ) ≤ k := by exact_mod_cast hnk
          nlinarith
        · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hnk
          nlinarith
    rcases lt_or_ge τ (a + η) with h''' | h'''
    · right
      have hx : (a - τ) / η ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by rw [lt_div_iff₀ hη]; linarith, by rw [div_lt_one hη]; linarith⟩
      have hp : Canon.planePoint (-(δ * turnProfile ((a - τ) / η)))
          (turnProfile (-((a - τ) / η))) ∈ smoothingShape b ∩ modelSquare :=
        hshape.2 ⟨(a - τ) / η, hx, .inr ⟨by simp [Canon.planePoint], by simp [Canon.planePoint]⟩⟩
      refine mem_iUnion.2 ⟨k, _, hp, ?_⟩
      rw [cornerMap_of_mem hp.2]
      simp only [twistRadius, twistAngle_of_ge hη ha (show a / 2 ≤ τ by linarith),
        turnProfile_neg, Canon.planePoint]
      congr 1 <;> simp <;> field_simp
      ring
    · left
      simp only [twistRadius, twistAngle_eq_right hη ha (show a + η / 2 ≤ τ by linarith),
        sub_self, mul_zero, add_zero]
      refine ⟨.inl (mem_iUnion.2 ⟨k, _, ⟨by linarith, by linarith [hτ.2]⟩, rfl⟩), fun hh => ?_⟩
      rw [polar_mem_iUnion_cornerMap_iff hm hη hε (by linarith)] at hh
      linarith [(abs_lt.1 hh.1).2]

omit hm hR in
/-- The loop stays between its rays and off the puncture. -/
lemma loopRadius_pos {τ : ℝ} (hτ : τ ∈ Ioo (-ε) (a + ε)) : 0 < loopRadius ε η a τ := by
  rcases le_total τ (a / 2) with h | h
  · rw [loopRadius_of_le hη ha h]
    exact twistRadius_pos hη ha hε hτ.1
  · have e : loopRadius ε η a τ = loopRadius ε η a (a - τ) := by
      simp only [loopRadius]
      ring_nf
    rw [e, loopRadius_of_le hη ha (by linarith)]
    exact twistRadius_pos hη ha hε (by linarith [hτ.2])

/-- **Smoothed towards one another, two neighbouring crossings give a loop apart from the
rest.** -/
theorem exists_cornerLoop {c : ℤ → Bool} (hc : Function.Periodic c m) {j : ℤ} (hj : c j = true)
    (hj' : c (j + 1) = false) :
    cornerLoop Q ε η a j ⊆ smoothedRays Q ε η a R c ∧
      ∃ F : Set S.carrier, IsCompact F ∧ F ⊆ Q.toFun '' Metric.closedBall 0 R ∧
        Disjoint (cornerLoop Q ε η a j) F ∧
        smoothedRays Q ε η a R c ⊆ cornerLoop Q ε η a j ∪ F := by
  have ha0 : 0 < a := by linarith
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | n
    · simp at hm
    · have := hc j
      push_cast at this
      rw [hj, hj'] at this
      simp at this
    · omega
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  refine ⟨?_, ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    rcases le_or_gt τ (-η) with h | h
    · left
      simp only [loopRadius_of_le hη ha (show τ ≤ a / 2 by linarith),
        twistAngle_eq_zero hη ha (show τ ≤ -(η / 2) by linarith), sub_zero, add_zero]
      refine ⟨.inl (mem_iUnion.2 ⟨j, _, ⟨by linarith [hτ.1], by linarith⟩, rfl⟩), fun hh => ?_⟩
      rw [polar_mem_iUnion_cornerMap_iff hm hη hε (by linarith [hτ.1])] at hh
      linarith [(abs_lt.1 hh.1).1]
    rcases lt_or_ge τ η with h' | h'
    · right
      have hx : τ / η ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by rw [lt_div_iff₀ hη]; linarith, by rwa [div_lt_one hη]⟩
      have hp : Canon.planePoint (turnProfile (τ / η)) (-turnProfile (-(τ / η))) ∈
          smoothingShape (c j) ∩ modelSquare := by
        rw [hj, smoothingShape_true]
        exact mem_smoothingShapeA_inter_modelSquare_iff.2
          ⟨τ / η, hx, .inl ⟨by simp [Canon.planePoint], by simp [Canon.planePoint]⟩⟩
      refine mem_iUnion.2 ⟨j, _, hp, ?_⟩
      rw [cornerMap_of_mem hp.2]
      simp only [loopRadius_of_le hη ha (show τ ≤ a / 2 by linarith),
        twistAngle_of_le hη ha (show τ ≤ a / 2 by linarith), turnProfile_neg, Canon.planePoint]
      congr 1; simp; field_simp; ring
    rcases le_or_gt τ (a - η) with h'' | h''
    · left
      have hl : loopRadius ε η a τ = ε := by
        simp only [loopRadius,
          turnProfile_eq_zero (x := -(τ / η)) (by rw [← neg_div, div_le_iff₀ hη]; linarith),
          turnProfile_eq_zero (x := (τ - a) / η) (by rw [div_le_iff₀ hη]; linarith)]
        ring
      simp only [hl, twistAngle_eq_self hη (show η / 2 ≤ τ by linarith)
        (show τ ≤ a - η / 2 by linarith)]
      refine ⟨.inr (mem_range_self _), fun hh => ?_⟩
      rw [polar_mem_iUnion_cornerMap_iff hm hη hε (by linarith)] at hh
      obtain ⟨-, n, hn⟩ := hh
      obtain ⟨hn1, hn2⟩ := abs_lt.1 hn
      rcases le_or_gt n j with hnk | hnk
      · have : (n : ℝ) ≤ j := by exact_mod_cast hnk
        nlinarith
      · have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hnk
        nlinarith
    rcases lt_or_ge τ (a + η) with h''' | h'''
    · right
      have hx : (a - τ) / η ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by rw [lt_div_iff₀ hη]; linarith, by rw [div_lt_one hη]; linarith⟩
      have hp : Canon.planePoint (-turnProfile ((a - τ) / η)) (-turnProfile (-((a - τ) / η))) ∈
          smoothingShape (c (j + 1)) ∩ modelSquare := by
        rw [hj', smoothingShape_false]
        exact mem_smoothingShapeB_inter_modelSquare_iff.2
          ⟨(a - τ) / η, hx, .inl ⟨by simp [Canon.planePoint], by simp [Canon.planePoint]⟩⟩
      refine mem_iUnion.2 ⟨j + 1, _, hp, ?_⟩
      rw [cornerMap_of_mem hp.2]
      simp only [loopRadius_of_ge hη ha (show a / 2 ≤ τ by linarith),
        twistAngle_of_ge hη ha (show a / 2 ≤ τ by linarith), turnProfile_neg, Canon.planePoint]
      congr 1 <;> simp <;> field_simp <;> ring
    · left
      simp only [loopRadius_of_ge hη ha (show a / 2 ≤ τ by linarith),
        twistAngle_eq_right hη ha (show a + η / 2 ≤ τ by linarith)]
      rw [show (j : ℝ) * a + a = ((j + 1 : ℤ) : ℝ) * a by push_cast; ring]
      refine ⟨.inl (mem_iUnion.2 ⟨j + 1, _, ⟨by linarith [hτ.2], by linarith⟩, rfl⟩), fun hh => ?_⟩
      rw [polar_mem_iUnion_cornerMap_iff hm hη hε (by linarith [hτ.2])] at hh
      linarith [(abs_lt.1 hh.1).1]
  -- the other points, in one turn from the bisector before the loop
  set G : Set (ℝ × ℝ) := (Icc 0 R ×ˢ Icc (j * a - a / 2) (j * a - a / 2 + 2 * π)) ∩
    {q | j * a + 3 * a / 2 ≤ q.2 ∨ q.2 - j * a ≤ q.1 - ε ∨ (j + 1) * a - q.2 ≤ q.1 - ε}
  set P : ℝ × ℝ → S.carrier := fun q => Q.polar q.1 q.2
  have hP : Continuous P := Q.contMDiff.continuous.comp
    (contDiff_polarPlane contDiff_fst contDiff_snd).continuous
  refine ⟨P '' G, ((isCompact_Icc.prod isCompact_Icc).inter_right
    (((isClosed_le continuous_const continuous_snd)).union
      ((isClosed_le (continuous_snd.sub continuous_const)
        (continuous_fst.sub continuous_const)).union
        (isClosed_le (continuous_const.sub continuous_snd)
          (continuous_fst.sub continuous_const))))).image hP, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact Q.polar_mem_closedBall _ hq.1.1
  · rw [disjoint_left]
    rintro _ ⟨τ, hτ, rfl⟩ ⟨q, ⟨⟨hq1, hq2⟩, hq⟩, he⟩
    have hpos := loopRadius_pos hη hε ha hτ
    obtain ⟨hr, n, hn⟩ := (Q.polar_eq_iff hpos hq1.1).1 he.symm
    have hΘ := twistAngle_mem_Icc (τ := τ) hη ha
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [hq2.2, hΘ.1, pi_pos]
      have h2 : ((-1 : ℤ) : ℝ) < n := by push_cast; nlinarith [hq2.1, hΘ.2, pi_pos]
      rw [Int.cast_lt] at h1 h2
      omega
    subst hn0
    simp only [Int.cast_zero, zero_mul, add_zero] at hn
    have hle := loopRadius_le (τ := τ) (ε := ε) (a := a) hη
    rcases hq with h | h | h
    · linarith [hΘ.2]
    · have h0 : twistAngle η a τ = 0 := by linarith [hΘ.1]
      have hneg := neg_of_twistAngle_eq_zero hη ha h0
      rw [loopRadius_of_le hη ha (by linarith), h0] at hr
      linarith
    · have h0 : twistAngle η a τ = a := by linarith [hΘ.2]
      have hgt := lt_of_twistAngle_eq_right hη ha h0
      rw [loopRadius_of_ge hη ha (by linarith), h0] at hr
      linarith
  -- representatives of the indices in one period
  have hrep : ∀ k : ℤ, ∃ n : ℤ, j ≤ k + n * m ∧ k + n * m < j + m := fun k => by
    refine ⟨-((k - j) / m), ?_, ?_⟩ <;>
      nlinarith [Int.emod_add_mul_ediv (k - j) m,
        Int.emod_nonneg (k - j) (show (m : ℤ) ≠ 0 by omega),
        Int.emod_lt_of_pos (k - j) (show (0 : ℤ) < m by omega)]
  have hfar : ∀ k : ℤ, j + 2 ≤ k → k < j + m →
      (j : ℝ) * a + 2 * a ≤ k * a ∧ (k : ℝ) * a ≤ j * a + 2 * π - a := fun k h1 h2 => by
    have e1 : (j : ℝ) + 2 ≤ k := by exact_mod_cast h1
    have e2 : (k : ℝ) + 1 ≤ j + m := by exact_mod_cast h2
    constructor <;> nlinarith
  have hcases : ∀ k : ℤ, j ≤ k → k < j + m → k = j ∨ k = j + 1 ∨ j + 2 ≤ k := fun k _ _ => by omega
  rintro x (⟨hx, hsq⟩ | hx)
  · rcases hx with hx | ⟨θ, rfl⟩
    · obtain ⟨k₀, r, hr, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨n, hn1, hn2⟩ := hrep k₀
      obtain ⟨k, hk⟩ : ∃ k, k = k₀ + n * m := ⟨_, rfl⟩
      rw [← hk] at hn1 hn2
      have hp : Q.polar r (k₀ * a) = Q.polar r (k * a) := by
        rw [PunctureChart.polar, PunctureChart.polar, ← polarPlane_add_int_mul r (k₀ * a) n, ← hm,
          hk]
        congr 2
        push_cast
        ring
      simp only [hp] at hsq ⊢
      rw [polar_mem_iUnion_cornerMap_iff hm hη hε hr.1] at hsq
      have hfr : η ≤ |r - ε| := not_lt.1 fun h => hsq ⟨h, k, by simpa using hη⟩
      have hG : (j * a + 3 * a / 2 ≤ k * a ∨ (k : ℝ) * a - j * a ≤ r - ε ∨
          (j + 1) * a - k * a ≤ r - ε) → (k : ℝ) * a ∈ Icc (j * a - a / 2) (j * a - a / 2 + 2 * π) →
          Q.polar r (k * a) ∈ cornerLoop Q ε η a j ∪ P '' G := fun h h' =>
        .inr ⟨(r, k * a), ⟨⟨⟨hr.1, hr.2.le⟩, h'⟩, h⟩, rfl⟩
      rcases hcases k hn1 hn2 with rfl | rfl | h2
      · rcases le_abs.1 hfr with h | h
        · exact hG (.inr (.inl (by linarith))) ⟨by linarith, by nlinarith⟩
        rcases hr.1.eq_or_lt with h0 | h0
        · exact .inr ⟨(0, k * a - a / 2 + 2 * π),
            ⟨⟨⟨le_rfl, by linarith⟩, ⟨by linarith [pi_pos], le_rfl⟩⟩,
            .inl (show _ ≤ _ by nlinarith)⟩, by simp [P, ← h0]⟩
        refine .inl ⟨r - ε, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [loopRadius_of_le hη ha (show r - ε ≤ a / 2 by linarith),
          twistAngle_eq_zero hη ha (show r - ε ≤ -(η / 2) by linarith)]
        congr 1 <;> ring
      · push_cast
        rcases le_abs.1 hfr with h | h
        · refine .inr ⟨(r, (j + 1) * a), ⟨⟨⟨hr.1, hr.2.le⟩, ⟨by linarith, by nlinarith⟩⟩,
            .inr (.inr (by linarith))⟩, rfl⟩
        rcases hr.1.eq_or_lt with h0 | h0
        · exact .inr ⟨(0, j * a - a / 2 + 2 * π),
            ⟨⟨⟨le_rfl, by linarith⟩, ⟨by linarith [pi_pos], le_rfl⟩⟩,
            .inl (show _ ≤ _ by nlinarith)⟩, by simp [P, ← h0]⟩
        refine .inl ⟨a + ε - r, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [loopRadius_of_ge hη ha (show a / 2 ≤ a + ε - r by linarith),
          twistAngle_eq_right hη ha (show a + η / 2 ≤ a + ε - r by linarith)]
        congr 1 <;> ring
      · obtain ⟨e1, e2⟩ := hfar k h2 hn2
        exact hG (.inl (by linarith)) ⟨by linarith, by linarith⟩
    · set θ' := toIcoMod two_pi_pos (j * a - a / 2) θ
      have hθ' := toIcoMod_mem_Ico two_pi_pos (j * a - a / 2) θ
      have hp : Q.polar ε θ = Q.polar ε θ' := by
        rw [PunctureChart.polar, PunctureChart.polar,
          ← polarPlane_add_int_mul ε θ' (toIcoDiv two_pi_pos (j * a - a / 2) θ)]
        congr 2
        have := self_sub_toIcoDiv_zsmul two_pi_pos (j * a - a / 2) θ
        rw [zsmul_eq_mul] at this
        linarith
      rw [hp] at hsq ⊢
      rw [polar_mem_iUnion_cornerMap_iff hm hη hε (by linarith)] at hsq
      have hfr : ∀ k : ℤ, η ≤ |θ' - k * a| := fun k =>
        not_lt.1 fun h => hsq ⟨by simpa using hη, k, h⟩
      by_cases h0 : θ' < j * a
      · exact .inr ⟨(ε, θ'), ⟨⟨⟨by linarith, by linarith⟩, hθ'.1, hθ'.2.le⟩,
          .inr (.inl (by linarith))⟩, rfl⟩
      by_cases h1 : (j + 1) * a < θ'
      · exact .inr ⟨(ε, θ'), ⟨⟨⟨by linarith, by linarith⟩, hθ'.1, hθ'.2.le⟩,
          .inr (.inr (by linarith))⟩, rfl⟩
      have e1 := hfr j
      have e2 := hfr (j + 1)
      push_cast at e2
      rw [abs_of_nonneg (by linarith [not_lt.1 h0])] at e1
      rw [abs_of_nonpos (by linarith [not_lt.1 h1])] at e2
      refine .inl ⟨θ' - j * a, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [loopRadius, twistAngle_eq_self hη (show η / 2 ≤ θ' - j * a by linarith)
          (show θ' - j * a ≤ a - η / 2 by linarith),
        turnProfile_eq_zero (x := -((θ' - j * a) / η)) (by
          rw [← neg_div, div_le_iff₀ hη]; linarith),
        turnProfile_eq_zero (x := (θ' - j * a - a) / η) (by rw [div_le_iff₀ hη]; linarith)]
      congr 1 <;> ring
  · obtain ⟨k₀, p, hp, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn1, hn2⟩ := hrep k₀
    obtain ⟨k, hk⟩ : ∃ k, k = k₀ + n * m := ⟨_, rfl⟩
    rw [← hk] at hn1 hn2
    have hck : c k = c k₀ := by rw [hk]; exact (hc.int_mul n k₀)
    rw [← hck] at hp
    rw [← cornerMap_add_mul hm k₀ n, ← hk, cornerMap_of_mem hp.2]
    have hu := abs_lt.1 (hp.2 0)
    have hv := abs_lt.1 (hp.2 1)
    have hu' : -η < η * p 0 ∧ η * p 0 < η := ⟨by nlinarith, by nlinarith⟩
    have hv' : -η < η * p 1 ∧ η * p 1 < η := ⟨by nlinarith, by nlinarith⟩
    have hG : (j * a + 3 * a / 2 ≤ k * a + η * p 0 ∨ k * a + η * p 0 - j * a ≤ η * p 1 ∨
        (j + 1) * a - (k * a + η * p 0) ≤ η * p 1) →
        (k : ℝ) * a + η * p 0 ∈ Icc (j * a - a / 2) (j * a - a / 2 + 2 * π) →
        Q.polar (ε + η * p 1) (k * a + η * p 0) ∈ cornerLoop Q ε η a j ∪ P '' G := fun h h' =>
      .inr ⟨(ε + η * p 1, k * a + η * p 0), ⟨⟨⟨by linarith, by linarith⟩, h'⟩, by
        rcases h with h | h | h
        exacts [.inl h, .inr (.inl (by linarith)), .inr (.inr (by linarith))]⟩, rfl⟩
    rcases hcases k hn1 hn2 with rfl | rfl | h2
    · rw [hj, smoothingShape_true, mem_smoothingShapeA_inter_modelSquare_iff] at hp
      obtain ⟨x, hx, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hp
      · have hxη : η * x < η ∧ -η < η * x := ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
        refine .inl ⟨η * x, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [loopRadius_of_le hη ha (show η * x ≤ a / 2 by linarith),
          twistAngle_of_le hη ha (show η * x ≤ a / 2 by linarith), mul_div_cancel_left₀ _ hη.ne',
          h0, h1, turnProfile_neg]
        congr 1; ring
      · refine hG (.inr (.inl ?_)) ⟨by linarith, by nlinarith⟩
        rw [h0, h1]
        nlinarith [turnProfile_nonneg x, turnProfile_nonneg (-x)]
    · rw [hj', smoothingShape_false, mem_smoothingShapeB_inter_modelSquare_iff] at hp
      push_cast
      obtain ⟨x, hx, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hp
      · have hxη : η * x < η ∧ -η < η * x := ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
        refine .inl ⟨a - η * x, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [loopRadius_of_ge hη ha (show a / 2 ≤ a - η * x by linarith),
          twistAngle_of_ge hη ha (show a / 2 ≤ a - η * x by linarith), sub_sub_cancel,
          mul_div_cancel_left₀ _ hη.ne', h0, h1, turnProfile_neg]
        congr 1 <;> ring
      · push_cast at hG
        refine hG (.inr (.inr ?_)) ⟨by linarith, by nlinarith⟩
        rw [h0, h1]
        nlinarith [turnProfile_nonneg x, turnProfile_nonneg (-x)]
    · obtain ⟨e1, e2⟩ := hfar k h2 hn2
      exact hG (.inl (by linarith)) ⟨by linarith, by linarith⟩

end Canon.MarkedSurface

end
