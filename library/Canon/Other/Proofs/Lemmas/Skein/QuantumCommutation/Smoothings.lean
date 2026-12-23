import Canon.Other.Proofs.Lemmas.Skein.Bullock.ShadowProduct
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Crossings

/-!
# The four smoothings of the axes of a pillowcase

Smoothing the two crossings of the axes alike gives a zigzag, which is isotopic to a line of slope
one or minus one. Smoothing them differently gives a link whose projection misses a wavy curve
isotopic to either axis, so it commutes with both axes.
-/

noncomputable section

open Real Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon.QuantumCommutation

open Skein Skein.Torus

/-- The smoothing that turns the axes towards slope `σ`, a sign. -/
def slopeModel (σ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 * (σ * p 1) = -bend ((p 0 + σ * p 1) ^ 2) ∧ p 2 = 0}

lemma slopeModel_one : slopeModel 1 = smoothingModelA := by simp [slopeModel, smoothingModelA]

lemma slopeModel_neg_one : slopeModel (-1) = smoothingModelB := by
  simp [slopeModel, smoothingModelB, ← sub_eq_add_neg]

/-- The zigzag path along the diagonal of slope `σ`, flattened by `a`. -/
def zigzagPath (σ a t : ℝ) : ℝ × ℝ :=
  ((8 * π * t + ((1 - a) * zigzag Real.two_pi_pos (8 * π * t) + a * π)) / 2,
    σ * ((8 * π * t - ((1 - a) * zigzag Real.two_pi_pos (8 * π * t) + a * π)) / 2))

lemma contDiff_zigzagPath (σ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => zigzagPath σ p.1 p.2 := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => zigzag Real.two_pi_pos (8 * π * p.2) :=
    (contDiff_zigzag Real.two_pi_pos one_lt_two_pi).comp (contDiff_const.mul contDiff_snd)
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.1) * zigzag Real.two_pi_pos (8 * π * p.2) + p.1 * π :=
    ((contDiff_const.sub contDiff_fst).mul hz).add (contDiff_fst.mul contDiff_const)
  exact (((contDiff_const.mul contDiff_snd).add hw).div_const 2).prodMk
    (contDiff_const.mul (((contDiff_const.mul contDiff_snd).sub hw).div_const 2))

lemma exists_int_eq_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ σ = e := by
  rcases hσ with rfl | rfl
  exacts [⟨1, .inl rfl, by simp⟩, ⟨-1, .inr rfl, by simp⟩]

theorem isPillowPath_zigzagPath {σ a : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (0 : ℝ) 1) :
    IsPillowPath (zigzagPath σ a) := by
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set w := fun t => (1 - a) * zigzag Real.two_pi_pos (8 * π * t) + a * π
  have hw : ∀ t, 0 < w t ∧ w t < 2 * π := fun t => by
    obtain ⟨h₀, h₁⟩ := zigzag_mem Real.two_pi_pos one_lt_two_pi (8 * π * t)
    simp only [w]
    rcases eq_or_lt_of_le ha.2 with h | h
    · subst h; constructor <;> linarith [Real.pi_pos]
    · constructor <;>
        nlinarith [mul_pos (sub_pos.2 h) h₀, mul_pos (sub_pos.2 h) (sub_pos.2 h₁),
          mul_nonneg ha.1 Real.pi_pos.le]
  have hx : ∀ t, (zigzagPath σ a t).1 + σ * (zigzagPath σ a t).2 = 8 * π * t ∧
      (zigzagPath σ a t).1 - σ * (zigzagPath σ a t).2 = w t := fun t => by
    simp only [zigzagPath, ← mul_assoc, hσ', one_mul, w]; constructor <;> ring
  obtain ⟨e, he, rfl⟩ := exists_int_eq_sign hσ
  refine ⟨(contDiff_zigzagPath e).comp (contDiff_const.prodMk contDiff_id), fun t => ?_,
    fun t => ?_, fun s t => ?_, fun t h0 => ?_⟩
  · rw [mem_pillowDomain_iff]
    rintro m n ⟨h₁, h₂⟩
    have h := (hx t).2
    rw [h₁, h₂] at h
    obtain ⟨w₀, w₁⟩ := hw t
    rw [← h] at w₀ w₁
    have key : ∃ j : ℤ, (2 * m + 1 : ℝ) * π - e * ((2 * n + 1) * π) = (j : ℝ) * (2 * π) := by
      rcases he with rfl | rfl
      · exact ⟨m - n, by push_cast; ring⟩
      · exact ⟨m + n + 1, by push_cast; ring⟩
    obtain ⟨j, hj⟩ := key
    rw [hj] at w₀ w₁
    have hj₀ : (0 : ℤ) < j := Int.cast_pos.1 ((pos_iff_pos_of_mul_pos w₀).2 Real.two_pi_pos)
    have hj₁ : j < 1 := by
      have : (j : ℝ) < 1 := (mul_lt_iff_lt_one_left Real.two_pi_pos).1 w₁
      exact_mod_cast this
    omega
  · have hp : zigzag Real.two_pi_pos (8 * π * (t + 1)) = zigzag Real.two_pi_pos (8 * π * t) := by
      rw [← (periodic_zigzag Real.two_pi_pos).int_mul 2 (8 * π * t)]
      push_cast; ring_nf
    refine ⟨1, e, .inl ⟨?_, ?_⟩⟩ <;> simp only [zigzagPath, hp] <;> push_cast <;> ring
  · rintro ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · have hd : w s - w t = ((m - e * n : ℤ) : ℝ) * (4 * π) := by
        rw [← (hx s).2, ← (hx t).2, h₁, h₂]; push_cast; ring
      have hz : m - e * n = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 4 * π) (by
        rw [← hd, abs_lt]; constructor <;> linarith [(hw s).1, (hw s).2, (hw t).1, (hw t).2,
          Real.pi_pos])
      have hzR : (m : ℝ) = e * n := by exact_mod_cast sub_eq_zero.1 hz
      refine ⟨-m, mul_left_cancel₀ (a := 8 * π) (by positivity) ?_⟩
      have hs := (hx s).1
      rw [h₁, h₂] at hs
      push_cast
      linear_combination hs - (hx t).1 + 4 * π * hzR
    · exfalso
      have hd : ∃ j : ℤ, w s + w t = (j : ℝ) * (4 * π) := by
        rw [← (hx s).2, ← (hx t).2, h₁, h₂]
        rcases he with rfl | rfl
        · exact ⟨m - n, by push_cast; ring⟩
        · exact ⟨m + n + 1, by push_cast; ring⟩
      obtain ⟨j, hj⟩ := hd
      have hj₀ : (0 : ℤ) < j := Int.cast_pos.1 ((pos_iff_pos_of_mul_pos
        (hj ▸ add_pos (hw s).1 (hw t).1)).2 (by positivity))
      have hj₁ : j < 1 := by
        have : (j : ℝ) * (4 * π) < 4 * π := hj ▸ by linarith [(hw s).2, (hw t).2]
        have := (mul_lt_iff_lt_one_left (by positivity : (0 : ℝ) < 4 * π)).1 this
        exact_mod_cast this
      omega
  · have hV : HasDerivAt (zigzagPath e a) 0 t := h0 ▸
      (((contDiff_zigzagPath e).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        t).hasDerivAt
    have h₁ : HasDerivAt (fun u => (zigzagPath e a u).1) 0 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hV
    have h₂ : HasDerivAt (fun u => (e : ℝ) * (zigzagPath e a u).2) 0 t := by
      simpa using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hV).const_mul
        (e : ℝ)
    have h₃ := h₁.fun_add h₂
    rw [funext fun u => (hx u).1] at h₃
    have := h₃.unique ((hasDerivAt_id t).const_mul (8 * π))
    simp [pi_ne_zero] at this

/-- The points of the plane over the zigzag of slope `σ`. -/
def IsOnSlope (σ : ℝ) (v : ℝ × ℝ) : Prop := IsOnDiagonal v.1 (σ * v.2)

lemma isOnSlope_zigzagPath {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    IsOnSlope σ (zigzagPath σ 0 t) := by
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨0, ?_⟩
  simp only [zigzagPath, ← mul_assoc, hσ', one_mul, sub_zero, zero_mul, add_zero, Int.cast_zero]
  rw [show ∀ s z : ℝ, (s + z) / 2 - (s - z) / 2 = z from fun s z => by ring,
    show ∀ s z : ℝ, (s + z) / 2 + (s - z) / 2 = s from fun s z => by ring]
  exact abs_of_pos (zigzag_mem Real.two_pi_pos one_lt_two_pi _).1

lemma IsOnSlope.of_rel {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v w : ℝ × ℝ} (hw : IsOnSlope σ w)
    (h : PillowRel v w) : IsOnSlope σ v := by
  have hp := periodic_zigzag Real.two_pi_pos
  obtain ⟨e, he, rfl⟩ := exists_int_eq_sign hσ
  obtain ⟨j, hj⟩ := hw
  obtain ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · refine ⟨j + m - e * n, ?_⟩
    rw [h₁, h₂, show w.1 + m * (4 * π) + e * (w.2 + n * (4 * π)) =
      w.1 + e * w.2 + ((m + e * n : ℤ) : ℝ) * (2 * (2 * π)) by push_cast; ring,
      hp.int_mul (m + e * n) _, ← hj]
    congr 1; push_cast; ring
  · have key : ∃ a b : ℤ, 2 * π - w.1 + m * (4 * π) + e * (2 * π - w.2 + n * (4 * π)) =
        -(w.1 + e * w.2) + (a : ℝ) * (2 * (2 * π)) ∧
        2 * π - w.1 + m * (4 * π) - e * (2 * π - w.2 + n * (4 * π)) - (b : ℝ) * (4 * π) =
          -(w.1 - e * w.2 - j * (4 * π)) := by
      rcases he with rfl | rfl
      · exact ⟨m + n + 1, m - n - j, by push_cast; ring, by push_cast; ring⟩
      · exact ⟨m - n, m + n + 1 - j, by push_cast; ring, by push_cast; ring⟩
    obtain ⟨a, b, ha, hb⟩ := key
    refine ⟨b, ?_⟩
    rw [h₁, h₂, ha, hb, hp.int_mul a _, zigzag_neg Real.two_pi_pos one_lt_two_pi, abs_neg, hj]

lemma IsOnSlope.exists_rel {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v : ℝ × ℝ} (h : IsOnSlope σ v) :
    ∃ t, PillowRel v (zigzagPath σ 0 t) := by
  have hp := periodic_zigzag Real.two_pi_pos
  obtain ⟨j, hj⟩ := h
  have hpath : ∀ {s z : ℝ}, zigzag Real.two_pi_pos s = z →
      zigzagPath σ 0 (s / (8 * π)) = ((s + z) / 2, σ * ((s - z) / 2)) := fun {s z} hz => by
    simp [zigzagPath, mul_div_cancel₀ s (by positivity : (8 * π) ≠ 0), hz]
  have hv : σ * (σ * v.2) = v.2 := by rcases hσ with rfl | rfl <;> simp
  generalize hY : σ * v.2 = Y at hj hv
  generalize hz : zigzag Real.two_pi_pos (v.1 + Y) = z at hj
  have hz₀ : 0 < z := hz ▸ (zigzag_mem Real.two_pi_pos one_lt_two_pi _).1
  rcases (abs_eq hz₀.le).1 hj with hd | hd
  · have hs : zigzag Real.two_pi_pos (v.1 + Y + ((-j : ℤ) : ℝ) * (2 * (2 * π))) = z := by
      rw [hp.int_mul (-j) _, hz]
    refine ⟨(v.1 + Y + ((-j : ℤ) : ℝ) * (2 * (2 * π))) / (8 * π), j, 0, .inl ?_⟩
    rw [hpath hs]
    rcases hσ with rfl | rfl <;> push_cast <;> constructor <;> linarith
  · obtain ⟨i, hi⟩ : ∃ i : ℤ, (σ = 1 ∧ i = j + 1) ∨ (σ = -1 ∧ i = j - 1) := by
      rcases hσ with rfl | rfl
      exacts [⟨_, .inl ⟨rfl, rfl⟩⟩, ⟨_, .inr ⟨rfl, rfl⟩⟩]
    have hs : zigzag Real.two_pi_pos (-(v.1 + Y) + (i : ℝ) * (2 * (2 * π))) = z := by
      rw [hp.int_mul i _, zigzag_neg Real.two_pi_pos one_lt_two_pi, hz]
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(-(v.1 + Y) + ((j + 1 : ℤ) : ℝ) * (2 * (2 * π))) / (8 * π), j, 0, .inr ?_⟩
      rw [hpath hs]
      push_cast
      constructor <;> linarith
    · refine ⟨(-(v.1 + Y) + ((j - 1 : ℤ) : ℝ) * (2 * (2 * π))) / (8 * π), j - 1, 0, .inr ?_⟩
      rw [hpath hs]
      push_cast
      constructor <;> linarith

lemma isOnSlope_iff_isGridPoint {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v : ℝ × ℝ}
    (hv : ¬IsNearVertex v) : IsOnSlope σ v ↔ IsGridPoint v := by
  obtain ⟨e, he, rfl⟩ := exists_int_eq_sign hσ
  refine (isOnDiagonal_outside (z := 1 / 2) rfl fun hb => hv ?_).trans (or_congr ?_ Iff.rfl)
  · obtain ⟨p, hp, hv', -⟩ := hb
    obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 hv'
    simp only [originWindow_angles] at hm hn
    have hp₀ : |p 0| < 1 := hp 0
    have hp₁ : |p 1| < 1 := hp 1
    refine ⟨m, e * n, ?_, ?_⟩
    · rw [show v.1 - m * (2 * π) = p 0 * modelScale by linarith]
      simp [modelScale, abs_mul]; linarith
    · rcases he with rfl | rfl <;> push_cast at hn ⊢
      · rw [show v.2 - 1 * n * (2 * π) = p 1 * modelScale by linarith]
        simp [modelScale, abs_mul]; linarith
      · rw [show v.2 - -1 * n * (2 * π) = -(p 1 * modelScale) by linarith]
        simp [modelScale, abs_mul]; linarith
  · rcases he with rfl | rfl <;> push_cast
    · simp
    · constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨-n, by push_cast; linarith⟩

lemma isOnSlope_window {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {k : ℤ} (hk : k = 0 ∨ k = 1) {x y : ℝ}
    (hx : |x| < 1) (hy : |y| < 1) :
    IsOnSlope σ (k * (2 * π) + x * modelScale, ((0 : ℤ) : ℝ) * (2 * π) + y * modelScale) ↔
      x * (σ * y) = -bend ((x + σ * y) ^ 2) := by
  have hy' : |σ * y| < 1 := by rcases hσ with rfl | rfl <;> simpa
  rw [← isOnDiagonal_box hx hy', IsOnSlope]
  simp only [Int.cast_zero, zero_mul, zero_add, ← mul_assoc σ y modelScale]
  rcases hk with rfl | rfl
  · simp
  · set X := x * modelScale
    set Y := σ * y * modelScale
    have hz : zigzag Real.two_pi_pos (((1 : ℤ) : ℝ) * (2 * π) + X + Y) =
        2 * π - zigzag Real.two_pi_pos (X + Y) := by
      rw [← zigzag_add_half Real.two_pi_pos one_lt_two_pi]; push_cast; ring_nf
    have hpos := zigzag_mem Real.two_pi_pos one_lt_two_pi (X + Y)
    simp only [IsOnDiagonal]
    rw [hz]
    simp only [abs_eq hpos.1.le, abs_eq (sub_pos.2 hpos.2).le]
    constructor
    · rintro ⟨j, h | h⟩
      · exact ⟨j, .inr (by push_cast at h ⊢; linarith)⟩
      · exact ⟨j - 1, .inl (by push_cast at h ⊢; linarith)⟩
    · rintro ⟨j, h | h⟩
      · exact ⟨j + 1, .inr (by push_cast at h ⊢; linarith)⟩
      · exact ⟨j, .inl (by push_cast at h ⊢; linarith)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {P : ℝ × ℝ → F}
  {S T : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- The plane points of a smoothed link. -/
def smoothedSet (S T : Set (EuclideanSpace ℝ (Fin 3))) : Set (ℝ × ℝ) :=
  {v | IsGridPoint v ∧ ¬IsNearVertex v} ∪
    {v | ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ ∃ p ∈ (if k = 0 then S else T) ∩ modelBox,
      v = (k * (2 * π) + p 0 * modelScale, ((0 : ℤ) : ℝ) * (2 * π) + p 1 * modelScale)}

lemma smoothedSet_subset_pillowDomain : smoothedSet S T ⊆ pillowDomain := by
  rintro v (⟨hg, -⟩ | ⟨k, -, p, ⟨-, hp⟩, rfl⟩)
  · exact IsPillowMap.mem_pillowDomain_of_grid hg
  · refine mem_pillowDomain_of_near (k := k) ?_
    simp [modelScale, abs_mul]
    linarith [hp 0, Real.pi_gt_three]

namespace IsSmoothed

omit [FiniteDimensional ℝ E] in
/-- All points of a smoothed link are at the middle height. -/
lemma image_eq_image (hL : IsPillowMap.IsSmoothed P S T L) (hS : ∀ p ∈ S, p 2 = 0)
    (hT : ∀ p ∈ T, p 2 = 0) :
    L.image = (fun v => (P v, toHeight (1 / 2))) '' smoothedSet S T := by
  rw [hL.image_eq, smoothedSet, image_union, IsPillowMap.gridRest]
  congr 1
  have hh : ∀ {p : EuclideanSpace ℝ (Fin 3)}, p 2 = 0 → Window.height (p 2) = 1 / 2 := fun h => by
    rw [h]; simp [Window.height]
  ext x
  constructor
  · rintro (⟨p, ⟨hp, hpb⟩, rfl⟩ | ⟨p, ⟨hp, hpb⟩, rfl⟩)
    · exact ⟨_, ⟨0, .inl rfl, p, ⟨by simpa using hp, hpb⟩, rfl⟩,
        by rw [gridCube_apply hpb, hh (hS p hp)]⟩
    · exact ⟨_, ⟨1, .inr rfl, p, ⟨by simpa using hp, hpb⟩, rfl⟩,
        by rw [gridCube_apply hpb, hh (hT p hp)]⟩
  · rintro ⟨_, ⟨k, rfl | rfl, p, ⟨hp, hpb⟩, rfl⟩, rfl⟩
    · have hp' : p ∈ S := by simpa using hp
      exact .inl ⟨p, ⟨hp', hpb⟩, by rw [gridCube_apply hpb, hh (hS p hp')]⟩
    · have hp' : p ∈ T := by simpa using hp
      exact .inr ⟨p, ⟨hp', hpb⟩, by rw [gridCube_apply hpb, hh (hT p hp')]⟩

end IsSmoothed

lemma slopeModel_height {σ : ℝ} : ∀ p ∈ slopeModel σ, p 2 = 0 := fun _ hp => hp.2

namespace IsPillowMap

variable [T2Space F]

/-- Pillow paths through the same points give curves with the same points. -/
lemma mk_curve_congr (hP : IsPillowMap o P) (R : Type*) [CommRing R] (A : Rˣ)
    {V W : ℝ → ℝ × ℝ} (hV : IsPillowPath V) (hW : IsPillowPath W) {σ : ℝ → ℝ}
    (hσ : Surjective σ) (h : ∀ t, PillowRel (V (σ t)) (W t)) :
    SkeinAlgebra.mk o R A (hP.curve hV).flatLift = SkeinAlgebra.mk o R A (hP.curve hW).flatLift :=
        by
  refine SkeinAlgebra.mk_eq_of_isIsotopic o R A
    (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq ?_)
  rw [range_curve, range_curve, show (fun t => P (V t)) = P ∘ V from rfl, ← hσ.range_comp]
  exact congrArg range (funext fun t => hP.eq_of_rel (hV.mem _) (hW.mem t) (h t))

/-- Two equal smoothings give the zigzag, hence the line of their slope. -/
theorem mk_isSmoothed_slope (hP : IsPillowMap o P) (R : Type*) [CommRing R] (A : Rˣ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hL : IsSmoothed P (slopeModel σ) (slopeModel σ) L) :
    SkeinAlgebra.mk o R A L = SkeinAlgebra.mk o R A
      (hP.curve (isPillowPath_zigzagPath hσ (a := 1) (by norm_num))).flatLift := by
  have hZ := isPillowPath_zigzagPath hσ (a := 0) (by norm_num)
  refine Eq.trans ?_ (SkeinAlgebra.mk_eq_of_isIsotopic o R A (hP.curve_isIsotopic
    (W := fun p => zigzagPath σ p.1 p.2) (contDiff_zigzagPath σ)
    fun u hu => isPillowPath_zigzagPath hσ hu).flatLift)
  have himg := IsSmoothed.image_eq_image hL slopeModel_height slopeModel_height
  have hshadow : L.shadowPoints = (hP.curve hZ).range := by
    rw [show L.shadowPoints = Prod.fst '' L.image by
      rw [FramedLink.shadowPoints_eq_image, FramedLink.image, image_image], himg,
      image_image, range_curve]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t, PillowRel v (zigzagPath σ 0 t) := by
        refine IsOnSlope.exists_rel hσ ?_
        rcases hv with ⟨hg, hn⟩ | ⟨k, hk, p, ⟨hp, hpb⟩, rfl⟩
        · exact (isOnSlope_iff_isGridPoint hσ hn).2 hg
        · rw [ite_self] at hp
          exact (isOnSlope_window hσ hk (hpb 0) (hpb 1)).2 hp.1
      exact ⟨t, (hP.eq_of_rel (smoothedSet_subset_pillowDomain hv) (hZ.mem t) ht).symm⟩
    · rintro _ ⟨t, rfl⟩
      have hon := isOnSlope_zigzagPath hσ t
      by_cases hn : IsNearVertex (zigzagPath σ 0 t)
      · obtain ⟨k, hk, x, y, hx, hy, hrel⟩ := exists_rel_vertex hn
        let p : EuclideanSpace ℝ (Fin 3) := !₂[x, y, 0]
        have hpb : p ∈ modelBox := fun i => by fin_cases i <;> simp [p, hx, hy]
        have hmem : ((k : ℝ) * (2 * π) + x * modelScale,
            ((0 : ℤ) : ℝ) * (2 * π) + y * modelScale) ∈ smoothedSet (slopeModel σ) (slopeModel σ) :=
          .inr ⟨k, hk, p, ⟨by
            rw [ite_self]
            exact ⟨by simpa [p] using (isOnSlope_window hσ hk hx hy).1 (hon.of_rel hσ hrel.symm),
              by simp [p]⟩, hpb⟩, rfl⟩
        exact ⟨_, hmem, (hP.eq_of_rel (hZ.mem t) (smoothedSet_subset_pillowDomain hmem) hrel).symm⟩
      · exact ⟨_, .inl ⟨(isOnSlope_iff_isGridPoint hσ hn).1 hon, hn⟩, rfl⟩
  have hmid : ∀ i t, (L.curve i t).2 = toHeight (1 / 2) := fun i t => by
    obtain ⟨v, -, hv⟩ := himg.subset (FramedLink.mem_image.2 ⟨i, t, rfl⟩)
    exact congrArg Prod.snd hv.symm
  refine SkeinAlgebra.mk_eq_of_shadowPoints_eq o R A hL.framing.isVerticallyFramed
    (fun i j s t h => L.isFramedLinkBand.injective i j s t
      (Prod.ext h ((hmid i s).trans (hmid j t).symm)))
    (fun _ _ => ⟨1, one_pos, rfl⟩) (fun i j s t h => ⟨Subsingleton.elim (α := Fin 1) i j,
      (hP.curve hZ).injective_mod s t h⟩) ?_
  rw [hshadow]
  show _ = ⋃ _ : Fin 1, range fun t => (hP.curve hZ) t
  rw [iUnion_const]
  rfl

/-- Two `A`-smoothings give the rising line. -/
theorem mk_isSmoothed_AA (hP : IsPillowMap o P) (R : Type*) [CommRing R] (A : Rˣ)
    (hL : IsSmoothed P smoothingModelA smoothingModelA L) :
    SkeinAlgebra.mk o R A L =
      SkeinAlgebra.mk o R A (hP.curve isPillowPath_risingLine).flatLift := by
  rw [hP.mk_isSmoothed_slope R A (σ := 1) (.inl rfl) (by rwa [slopeModel_one])]
  refine hP.mk_curve_congr R A _ _ (σ := fun t => t + 1 / 8)
    (fun y => ⟨y - 1 / 8, by ring⟩) fun t => ⟨0, 0, .inl ⟨?_, ?_⟩⟩ <;>
    simp [zigzagPath, linePath] <;> ring

/-- Two `B`-smoothings give the falling line. -/
theorem mk_isSmoothed_BB (hP : IsPillowMap o P) (R : Type*) [CommRing R] (A : Rˣ)
    (hL : IsSmoothed P smoothingModelB smoothingModelB L) :
    SkeinAlgebra.mk o R A L =
      SkeinAlgebra.mk o R A (hP.curve isPillowPath_fallingLine).flatLift := by
  rw [hP.mk_isSmoothed_slope R A (σ := -1) (.inr rfl) (by rwa [slopeModel_neg_one])]
  refine hP.mk_curve_congr R A _ _ (σ := fun t => 1 / 8 - t)
    (fun y => ⟨1 / 8 - y, by ring⟩) fun t => ⟨0, 0, .inl ⟨?_, ?_⟩⟩ <;>
    simp [zigzagPath, linePath] <;> ring

end IsPillowMap

end Canon.QuantumCommutation
