import Canon.Lemmas.Links3.Hyperbolic.KleinSegment
import Canon.Published3.Hyperbolic.CentreOfMass
import Canon.Published3.Hyperbolic.RayPoint

/-!
# Tests for the hyperbolic centre of mass
-/

namespace Published3.KleinModel

open Finset

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ E] in
/-- The weight of a point of the open unit ball is positive. -/
theorem weight_pos {x : E} (hx : ‖x‖ < 1) : 0 < (√(1 - ‖x‖ ^ 2))⁻¹ :=
  inv_pos.2 (Real.sqrt_pos.2 (by nlinarith [norm_nonneg x]))

/-- The centre of mass of a point. -/
theorem centreOfMass_singleton {x : E} (hx : ‖x‖ < 1) : centreOfMass {x} = x :=
  centerMass_singleton _ id (weight_pos hx).ne'

/-- The centre of mass lies in the Euclidean convex hull of the points. -/
theorem centreOfMass_mem_convexHull {s : Finset E} (hs : s.Nonempty) (h : ∀ x ∈ s, ‖x‖ < 1) :
    centreOfMass s ∈ convexHull ℝ (s : Set E) :=
  centerMass_mem_convexHull _ (fun x hx => (weight_pos (h x hx)).le)
    (sum_pos (fun x hx => weight_pos (h x hx)) hs) fun _ hx => hx

/-- The centre of mass is a point of the open unit ball. -/
theorem norm_centreOfMass_lt_one {s : Finset E} (hs : s.Nonempty) (h : ∀ x ∈ s, ‖x‖ < 1) :
    ‖centreOfMass s‖ < 1 := by
  have := convexHull_min (fun x hx => mem_ball_zero_iff.2 (h x hx)) (convex_ball (0 : E) 1)
    (centreOfMass_mem_convexHull hs h)
  exact mem_ball_zero_iff.1 this

/-- Rotations carry centres of mass to centres of mass. -/
theorem centreOfMass_map (f : E →ₗᵢ[ℝ] F) (s : Finset E) :
    centreOfMass (s.map ⟨f, f.injective⟩) = f (centreOfMass s) := by
  simp only [centreOfMass, centerMass, sum_map, Function.Embedding.coeFn_mk, f.norm_map, id,
    map_smul, map_sum]

/-- On the line the centre of mass of `0` and `4 / 5` is `1 / 2`, not `2 / 5`. -/
theorem centreOfMass_pair : centreOfMass ({0, 4 / 5} : Finset ℝ) = 1 / 2 := by
  have h : √(1 - ‖(4 / 5 : ℝ)‖ ^ 2) = 3 / 5 := by
    rw [Real.norm_eq_abs, sq_abs, show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [centreOfMass, centerMass, sum_pair (by norm_num), sum_pair (by norm_num), h]
  norm_num

section Hyperboloid

open Hyperboloid Published3.Hyperbolic

variable {n : ℕ}

/-- The point of the projective model on the ray of a vector of Minkowski space. -/
noncomputable def onRay (X : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (X 0)⁻¹ • WithLp.toLp 2 fun i => X i.succ

/-- The weight of a point is the time coordinate of its vector on the hyperboloid. -/
theorem weight_onRay {X : Fin (n + 1) → ℝ} (hX : X ∈ sheet n) :
    (√(1 - ‖onRay X‖ ^ 2))⁻¹ = X 0 := by
  have h := hX.1
  rw [lorentzForm_eq] at h
  have hn : ‖onRay X‖ ^ 2 = (X 0)⁻¹ ^ 2 * ∑ i : Fin n, X i.succ ^ 2 := by
    rw [onRay, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    simp only [Real.norm_eq_abs, sq_abs]
  have h0 := hX.2
  have e : 1 - ‖onRay X‖ ^ 2 = (X 0)⁻¹ ^ 2 := by
    rw [hn, show ∑ i : Fin n, X i.succ ^ 2 = X 0 ^ 2 - 1 by linarith]
    field_simp
    ring
  rw [e, Real.sqrt_sq (inv_pos.2 h0).le, inv_inv]

/-- **The hyperboloid.**  The centre of mass of finitely many points of the hyperboloid lies on the
ray of their sum. -/
theorem centreOfMass_image_onRay {s : Finset (Fin (n + 1) → ℝ)} (hs : ∀ X ∈ s, X ∈ sheet n) :
    centreOfMass (s.image onRay) = onRay (∑ X ∈ s, X) := by
  have hinj : Set.InjOn onRay (s : Set (Fin (n + 1) → ℝ)) := by
    intro X hX Y hY h
    have h0 : X 0 = Y 0 := by rw [← weight_onRay (hs X hX), ← weight_onRay (hs Y hY), h]
    have h1 : (fun i : Fin n => X i.succ) = fun i => Y i.succ := by
      have hne : (Y 0)⁻¹ ≠ 0 := (inv_pos.2 (hs Y hY).2).ne'
      rw [onRay, onRay, h0] at h
      exact WithLp.toLp_injective 2 (smul_right_injective _ hne h)
    funext i
    exact Fin.cases h0 (congrFun h1) i
  have e1 : ∑ X ∈ s, (√(1 - ‖onRay X‖ ^ 2))⁻¹ = (∑ X ∈ s, X) 0 := by
    rw [Finset.sum_apply]
    exact sum_congr rfl fun X hX => weight_onRay (hs X hX)
  have e2 : ∑ X ∈ s, (√(1 - ‖onRay X‖ ^ 2))⁻¹ • onRay X =
      WithLp.toLp 2 fun i : Fin n => (∑ X ∈ s, X) i.succ := by
    have : ∀ X ∈ s, (√(1 - ‖onRay X‖ ^ 2))⁻¹ • onRay X =
        WithLp.toLp 2 fun i : Fin n => X i.succ := fun X hX => by
      rw [weight_onRay (hs X hX), onRay, smul_inv_smul₀ (hs X hX).2.ne']
    rw [sum_congr rfl this]
    ext i
    simp
  rw [centreOfMass, centerMass, sum_image hinj, sum_image hinj, e1]
  exact congrArg _ e2

end Hyperboloid

section HalfSpace

open _root_.Hyperbolic.IsBorromeanStructure Published3.Links
open scoped InnerProductSpace

/-- The point of the projective model for a point of the upper half-space. -/
noncomputable def ofHalfSpace (p : Hyperbolic.UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (kleinCoord p)

/-- The square of the length of a point of the projective model. -/
theorem norm_ofHalfSpace_sq (p : Hyperbolic.UpperHalfSpace) :
    ‖ofHalfSpace p‖ ^ 2 = ∑ j, kleinCoord p j ^ 2 := by
  rw [ofHalfSpace, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The points of the upper half-space go to points of the open unit ball. -/
theorem norm_ofHalfSpace_lt_one (p : Hyperbolic.UpperHalfSpace) : ‖ofHalfSpace p‖ < 1 := by
  have := Hyperbolic.sum_sq_kleinCoord_lt_one p
  rw [← norm_ofHalfSpace_sq] at this
  nlinarith [norm_nonneg (ofHalfSpace p)]

/-- Different points of the upper half-space go to different points. -/
theorem ofHalfSpace_injective : Function.Injective ofHalfSpace :=
  (WithLp.toLp_injective 2).comp Hyperbolic.kleinCoord_injective

/-- The centre of mass is a point of hyperbolic space. -/
theorem exists_ofHalfSpace_eq_centreOfMass {s : Finset Hyperbolic.UpperHalfSpace}
    (hs : s.Nonempty) : ∃ c, ofHalfSpace c = centreOfMass (s.image ofHalfSpace) := by
  have h := norm_centreOfMass_lt_one (hs.image ofHalfSpace) fun x hx => by
    obtain ⟨p, -, rfl⟩ := mem_image.1 hx
    exact norm_ofHalfSpace_lt_one p
  set k := centreOfMass (s.image ofHalfSpace)
  have hk : ∑ j, k.ofLp j ^ 2 < 1 := by
    have : ‖k‖ ^ 2 = ∑ j, k.ofLp j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [← this]
    nlinarith [norm_nonneg k]
  obtain ⟨c, hc⟩ := Hyperbolic.exists_kleinCoord_eq hk
  exact ⟨c, by rw [ofHalfSpace, hc]⟩

/-- The distance of two points in the projective model. -/
theorem cosh_dist (p q : Hyperbolic.UpperHalfSpace) :
    Real.cosh (dist p q) = (√(1 - ‖ofHalfSpace p‖ ^ 2))⁻¹ * (√(1 - ‖ofHalfSpace q‖ ^ 2))⁻¹ *
      (1 - ⟪ofHalfSpace p, ofHalfSpace q⟫_ℝ) := by
  have h : ∀ r : Hyperbolic.UpperHalfSpace,
      (√(1 - ‖ofHalfSpace r‖ ^ 2))⁻¹ = KleinSegment.height r := fun r => by
    have h0 := KleinSegment.height_pos r
    have h1 := KleinSegment.height_sq r
    have e : 1 - ‖ofHalfSpace r‖ ^ 2 = (KleinSegment.height r)⁻¹ ^ 2 := by
      rw [norm_ofHalfSpace_sq, Fin.sum_univ_three]
      field_simp
      linarith
    rw [e, Real.sqrt_sq (inv_pos.2 h0).le, inv_inv]
  rw [h, h, KleinSegment.cosh_dist, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [ofHalfSpace, RCLike.inner_apply, conj_trivial]
  ring

/-- **The moment of inertia.**  The sum of the hyperbolic cosines of the distances from finitely
many points to a point `x` is the sum for their centre of mass, times the hyperbolic cosine of the
distance from the centre to `x`. -/
theorem sum_cosh_dist {s : Finset Hyperbolic.UpperHalfSpace} {c : Hyperbolic.UpperHalfSpace}
    (hc : ofHalfSpace c = centreOfMass (s.image ofHalfSpace)) (x : Hyperbolic.UpperHalfSpace) :
    ∑ p ∈ s, Real.cosh (dist p x) =
      (∑ p ∈ s, Real.cosh (dist p c)) * Real.cosh (dist c x) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  set w : Hyperbolic.UpperHalfSpace → ℝ := fun p => (√(1 - ‖ofHalfSpace p‖ ^ 2))⁻¹ with hw
  have hpos : ∀ p, 0 < w p := fun p => weight_pos (norm_ofHalfSpace_lt_one p)
  have hW : 0 < ∑ p ∈ s, w p := sum_pos (fun p _ => hpos p) hs
  have hsum : ∑ p ∈ s, w p • ofHalfSpace p = (∑ p ∈ s, w p) • ofHalfSpace c := by
    rw [hc, centreOfMass, centerMass, sum_image ofHalfSpace_injective.injOn,
      sum_image ofHalfSpace_injective.injOn, smul_inv_smul₀ hW.ne']
    rfl
  have key : ∀ y, ∑ p ∈ s, Real.cosh (dist p y) =
      (∑ p ∈ s, w p) * w y * (1 - ⟪ofHalfSpace c, ofHalfSpace y⟫_ℝ) := fun y => by
    have h1 : ∀ p ∈ s, Real.cosh (dist p y) =
        w y * (w p - ⟪w p • ofHalfSpace p, ofHalfSpace y⟫_ℝ) := fun p _ => by
      rw [cosh_dist, real_inner_smul_left]
      ring
    rw [sum_congr rfl h1, ← mul_sum, sum_sub_distrib, ← sum_inner, hsum, real_inner_smul_left]
    ring
  have h2 : w c * w c * (1 - ⟪ofHalfSpace c, ofHalfSpace c⟫_ℝ) = 1 := by
    rw [← cosh_dist, dist_self, Real.cosh_zero]
  rw [key, key, cosh_dist]
  linear_combination -(∑ p ∈ s, w p) * w x * (1 - ⟪ofHalfSpace c, ofHalfSpace x⟫_ℝ) * h2

/-- The centre of mass of two points is the midpoint of the geodesic segment between them. -/
theorem dist_centreOfMass_pair {p q c : Hyperbolic.UpperHalfSpace} (hpq : p ≠ q)
    (hc : ofHalfSpace c = centreOfMass {ofHalfSpace p, ofHalfSpace q}) :
    dist p c = dist p q / 2 ∧ dist q c = dist p q / 2 := by
  classical
  have key := sum_cosh_dist (s := {p, q}) (c := c) (by rw [hc, image_insert, image_singleton])
  have hp := key p
  have hq := key q
  rw [sum_pair hpq, sum_pair hpq, dist_self, Real.cosh_zero, dist_comm c p, dist_comm q p] at hp
  rw [sum_pair hpq, sum_pair hpq, dist_self, Real.cosh_zero, dist_comm c q] at hq
  have hpos : 0 < Real.cosh (dist p c) + Real.cosh (dist q c) :=
    add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have h1 : Real.cosh (dist p c) = Real.cosh (dist q c) :=
    mul_left_cancel₀ hpos.ne' (by linarith)
  have h2 : dist p c = dist q c :=
    Hyperbolic.HalfSpaceAux.eq_of_cosh_eq dist_nonneg dist_nonneg h1
  have h3 : dist p q = 2 * dist p c := by
    refine Hyperbolic.HalfSpaceAux.eq_of_cosh_eq dist_nonneg (by positivity) ?_
    rw [Real.cosh_two_mul, Real.sinh_sq]
    rw [← h1] at hp
    linarith
  constructor <;> linarith

end HalfSpace

end Published3.KleinModel
