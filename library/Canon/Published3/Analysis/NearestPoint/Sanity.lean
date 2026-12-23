/-
Tests of nearest-point projections.
-/
import Canon.Published3.Analysis.NearestPoint
import Canon.Lemmas.Links3.Analysis.NearestPoint

/-!
# Tests of nearest-point projections

* A nearest-point projection of the `δ`-neighbourhood exists exactly when every point of the
  neighbourhood has a unique nearest point, and it is unique there.
* For the unit sphere it is `x ↦ x / ‖x‖`, with `δ = 1` and no more: the centre has all points of
  the sphere as nearest points.
* A closed convex set has a nearest-point projection of the whole space.
* Two crossing lines have none, however small `δ` is.
* In a Euclidean space the projection is continuous, and it is characterised by Federer's theorem:
  it sends the end of every normal vector shorter than `δ` to the foot of the vector.
-/

namespace Published3.NearestPointSanity

open Metric Set
open scoped RealInnerProductSpace

section Metric

variable {X : Type*} [MetricSpace X] {A : Set X} {δ : ℝ} {ρ ρ' : X → X}

/-- A nearest-point projection of the `δ`-neighbourhood exists exactly when every point of the
neighbourhood has a unique nearest point in the set. -/
theorem exists_iff : (∃ ρ, IsNearestPointProjection A δ ρ) ↔
    ∀ x ∈ thickening δ A, ∃! a, a ∈ A ∧ dist x a = infDist x A := by
  constructor
  · rintro ⟨ρ, h⟩ x hx
    exact ⟨ρ x, ⟨(h x hx).1, h.dist_eq_infDist hx⟩, fun a ha =>
      (h.eq_of_dist_le hx ha.1 (by rw [ha.2, h.dist_eq_infDist hx])).symm⟩
  · intro h
    choose! ρ hρ hu using h
    refine ⟨ρ, fun x hx => ⟨(hρ x hx).1, fun a ha hne => ?_⟩⟩
    rw [(hρ x hx).2]
    exact (infDist_le_dist_of_mem ha).lt_of_ne fun he => hne (hu x hx a ⟨ha, he.symm⟩)

/-- Two nearest-point projections of the neighbourhood agree on it. -/
theorem eqOn (h : IsNearestPointProjection A δ ρ) (h' : IsNearestPointProjection A δ ρ') :
    EqOn ρ ρ' (thickening δ A) := fun x hx =>
  h.eq_of_dist_le hx (h' x hx).1 (h'.dist_le hx (h x hx).1)

/-- The projection does not move the points of the set. -/
theorem apply_of_mem (h : IsNearestPointProjection A δ ρ) (hδ : 0 < δ) {a : X} (ha : a ∈ A) :
    ρ a = a := h.apply_of_mem hδ ha

end Metric

/-! ### Spheres, convex sets and crossing lines -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nearest-point projection onto the unit sphere is `x ↦ x / ‖x‖`, for all points but the
centre. -/
theorem isNearestPointProjection_sphere :
    IsNearestPointProjection (sphere (0 : E) 1) 1 fun x => ‖x‖⁻¹ • x := by
  intro x hx
  obtain ⟨c, hc, hcx⟩ := mem_thickening_iff.1 hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [dist_zero_left, mem_sphere_zero_iff_norm.1 hc] at hcx
    exact lt_irrefl _ hcx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  refine ⟨mem_sphere_zero_iff_norm.2 h1, fun a ha hne => ?_⟩
  have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 ha
  rw [dist_eq_norm, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have h2 : ⟪x, a⟫ < ‖x‖ * ‖a‖ := by
    refine (inner_lt_norm_mul_iff_real).2 fun h => hne ?_
    rw [ha1, one_smul] at h
    exact (eq_inv_smul_iff₀ hn.ne').2 h.symm
  rw [ha1, mul_one] at h2
  rw [norm_sub_sq_real, norm_sub_sq_real, h1, ha1, inner_smul_right, real_inner_self_eq_norm_sq]
  have h3 : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
  rw [h3]
  linarith

/-- No neighbourhood of the unit sphere that contains the centre has a nearest-point projection. -/
theorem not_exists_sphere [Nontrivial E] {δ : ℝ} (hδ : 1 < δ) :
    ¬ ∃ ρ, IsNearestPointProjection (sphere (0 : E) 1) δ ρ := by
  rintro ⟨ρ, h⟩
  obtain ⟨a, ha⟩ := exists_norm_eq E zero_le_one
  have h0 : (0 : E) ∈ thickening δ (sphere (0 : E) 1) :=
    mem_thickening_iff.2 ⟨a, mem_sphere_zero_iff_norm.2 ha, by rwa [dist_zero_left, ha]⟩
  have h1 : ∀ c : E, ‖c‖ = 1 → ρ 0 = c := fun c hc =>
    h.eq_of_dist_le h0 (mem_sphere_zero_iff_norm.2 hc) (by
      rw [dist_zero_left, dist_zero_left, hc, mem_sphere_zero_iff_norm.1 (h 0 h0).1])
  have h2 : a = -a := (h1 a ha).symm.trans (h1 (-a) (by rwa [norm_neg]))
  have h3 : (2 : ℝ) • a = 0 := by rw [two_smul, ← sub_neg_eq_add, ← h2, sub_self]
  rw [(smul_eq_zero.1 h3).resolve_left two_ne_zero, norm_zero] at ha
  exact zero_ne_one ha

/-- A closed convex set in a Hilbert space has a nearest-point projection of the whole space. -/
theorem exists_of_convex [CompleteSpace E] {K : Set E} (hK : IsClosed K) (hc : Convex ℝ K)
    (hne : K.Nonempty) : ∃ ρ : E → E, ∀ δ, IsNearestPointProjection K δ ρ := by
  choose ρ hρ hmin using fun x => exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hc x
  refine ⟨ρ, fun δ x _ => ⟨hρ x, fun a ha hne => ?_⟩⟩
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hc (hρ x)).1 (hmin x) a ha
  rw [dist_eq_norm, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← sub_sub_sub_cancel_right x a (ρ x), norm_sub_sq_real (x - ρ x)]
  have h2 : 0 < ‖a - ρ x‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2
  linarith

/-- The union of the two coordinate axes of the plane has no nearest-point projection, of however
small a neighbourhood: the points of the diagonals have two nearest points. -/
theorem not_exists_cross {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ ρ, IsNearestPointProjection {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0} δ ρ := by
  rintro ⟨ρ, h⟩
  set s := δ / 2 with hs
  have hs0 : 0 < s := by positivity
  set p : EuclideanSpace ℝ (Fin 2) := !₂[s, s] with hp
  have hd : ∀ a b : ℝ, dist p !₂[a, b] = √((s - a) ^ 2 + (s - b) ^ 2) := fun a b => by
    rw [EuclideanSpace.dist_eq]
    simp [hp, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hp0 : p ∈ thickening δ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0} :=
    mem_thickening_iff.2 ⟨!₂[s, 0], Or.inr rfl, by
      rw [hd, sub_self, sub_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hs0.le]
      linarith⟩
  have hmin : s ≤ dist p (ρ p) := by
    have h1 := EuclideanSpace.dist_eq p (ρ p)
    rw [Fin.sum_univ_two] at h1
    rw [h1]
    refine Real.le_sqrt_of_sq_le ?_
    rcases (h p hp0).1 with h2 | h2 <;> rw [h2] <;> simp [hp, Real.dist_eq, sq_abs] <;> positivity
  have h1 : ρ p = !₂[s, 0] := h.eq_of_dist_le hp0 (Or.inr rfl) (by
    rw [hd, sub_self, sub_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hs0.le]
    exact hmin)
  have h2 : ρ p = !₂[0, s] := h.eq_of_dist_le hp0 (Or.inl rfl) (by
    rw [hd, sub_self, sub_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hs0.le]
    exact hmin)
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) (h1.symm.trans h2)
  simp at h3
  exact hs0.ne' h3

/-! ### Federer's theorem -/

section Euclidean

variable [FiniteDimensional ℝ E] {A : Set E} {δ : ℝ} {ρ : E → E}

/-- A nearest-point projection is continuous. -/
theorem continuousOn (h : IsNearestPointProjection A δ ρ) (hδ : 0 < δ) :
    ContinuousOn ρ (thickening δ A) := h.continuousOn hδ

/-- **Feet of normals.**  A map is the nearest-point projection of the `δ`-neighbourhood of a
closed set exactly when it sends the end of every normal vector shorter than `δ` to the foot of the
vector. -/
theorem iff_foot (hA : IsClosed A) : IsNearestPointProjection A δ ρ ↔
    ∀ a ∈ A, ∀ v : E, (∀ w ∈ posTangentConeAt A a, ⟪v, w⟫ ≤ 0) → ‖v‖ < δ → ρ (a + v) = a :=
  isNearestPointProjection_iff_foot hA

end Euclidean

end Published3.NearestPointSanity
