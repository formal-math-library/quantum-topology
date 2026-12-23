/-
Tests of the set of boundary slopes of a knot.
-/
import Canon.Slope.BoundarySlopeSet
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Lemmas.Slope.TrefoilAnnulus
import Canon.Lemmas.Slope.TubeIndependence
import Canon.Lemmas.Slope.UnknotSlope
import Canon.Lemmas.Slope.UnknotSlopes

/-!
# Tests of the set of boundary slopes

Membership in the set `bs_K` in terms of surfaces, in one tube and in every tube; the link with
the predicate `Knot.IsBoundarySlope` for ratios of integers that need not be coprime; the values
on the unknot, whose only boundary slope is `0`, and on the trefoil, of which `6` is a boundary
slope; and slopes that do not belong to the set.
-/

namespace Knot.BoundarySlopeSet.Sanity

open scoped Manifold OnePoint

variable (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-! ### The point `a/b` of `ℚ ∪ {1/0}` -/

/-- Two pairs of integers with the same quotient in `ℚ ∪ {1/0}` are proportional. -/
theorem mul_eq_mul_of_ofPair_eq {a b a' b' : ℤ} (h : Slope.ofPair a b = Slope.ofPair a' b') :
    a * b' = b * a' := by
  unfold Slope.ofPair at h
  by_cases hb : b = 0
  · by_cases hb' : b' = 0
    · rw [hb, hb']; ring
    · simp [hb, hb'] at h
  · by_cases hb' : b' = 0
    · simp [hb, hb'] at h
    · simp only [hb, hb', if_false, OnePoint.coe_eq_coe] at h
      have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
      have hbq' : (b' : ℚ) ≠ 0 := by exact_mod_cast hb'
      rw [div_eq_div_iff hbq hbq'] at h
      have h' : ((a * b' : ℤ) : ℚ) = ((b * a' : ℤ) : ℚ) := by
        push_cast
        linear_combination h
      exact_mod_cast h'

/-- Two proportional pairs of integers, neither of them `(0, 0)`, have the same quotient in
`ℚ ∪ {1/0}`. -/
theorem ofPair_eq_of_mul_eq_mul {a b a' b' : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) (hab' : a' ≠ 0 ∨ b' ≠ 0)
    (h : a * b' = b * a') : Slope.ofPair a b = Slope.ofPair a' b' := by
  unfold Slope.ofPair
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.2 hb)
    have hb' : b' = 0 := by
      rw [hb, zero_mul] at h
      exact (mul_eq_zero.1 h).resolve_left ha
    rw [if_pos hb, if_pos hb']
  · have hb' : b' ≠ 0 := by
      rintro rfl
      rw [mul_zero] at h
      have ha' : a' = 0 := (mul_eq_zero.1 h.symm).resolve_left hb
      exact hab'.elim (fun h0 => h0 ha') fun h0 => h0 rfl
    rw [if_neg hb, if_neg hb', OnePoint.coe_eq_coe]
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hbq' : (b' : ℚ) ≠ 0 := by exact_mod_cast hb'
    rw [div_eq_div_iff hbq hbq']
    have h' : ((a * b' : ℤ) : ℚ) = ((b * a' : ℤ) : ℚ) := by rw [h]
    push_cast at h'
    linear_combination h'

/-! ### Membership -/

/-- Link with `Knot.IsBoundarySlope`: for integers `a` and `b`, not both zero and not
necessarily coprime, the point `a/b` of `ℚ ∪ {1/0}` belongs to `bs_K` exactly when the ratio
`a/b` is a boundary slope of `K`. -/
theorem ofPair_mem_boundarySlopes_iff (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    Slope.ofPair a b ∈ boundarySlopes K ↔
      IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  constructor
  · rintro ⟨p, q, -, hs, hpq⟩
    exact hpq.of_mul_eq (mul_eq_mul_of_ofPair_eq hs) hab
  · intro h
    obtain ⟨-, p, q, hco, hpq, T, S, hS⟩ := h
    have hpq0 : p ≠ 0 ∨ q ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      rw [hc.1, hc.2] at hco
      exact not_isCoprime_zero_zero hco
    exact ⟨p, q, hco, ofPair_eq_of_mul_eq_mul hpq0 hab (by linear_combination -hpq),
      hS.isBoundarySlope⟩

/-- A rational number `a/b`, with `b ≠ 0`, belongs to `bs_K` exactly when the ratio `a/b` is a
boundary slope of `K`. -/
theorem coe_mem_boundarySlopes_iff (a b : ℤ) (hb : b ≠ 0) :
    (((a : ℚ) / (b : ℚ) : ℚ) : OnePoint ℚ) ∈ boundarySlopes K ↔
      IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  rw [← ofPair_mem_boundarySlopes_iff K a b (Or.inr hb)]
  unfold Slope.ofPair
  rw [if_neg hb]

/-- An integer `a` belongs to `bs_K` exactly when `a/1` is a boundary slope of `K`. -/
theorem intCast_mem_boundarySlopes_iff (a : ℤ) :
    (((a : ℚ) : ℚ) : OnePoint ℚ) ∈ boundarySlopes K ↔
      IsBoundarySlope (Manifold.sphereOrientation 3) K a 1 := by
  rw [← coe_mem_boundarySlopes_iff K a 1 one_ne_zero]
  simp

/-- The point `1/0` belongs to `bs_K` exactly when the meridional slope is a boundary slope of
`K`. -/
theorem infty_mem_boundarySlopes_iff :
    (∞ : OnePoint ℚ) ∈ boundarySlopes K ↔
      IsBoundarySlope (Manifold.sphereOrientation 3) K 1 0 := by
  rw [← ofPair_mem_boundarySlopes_iff K 1 0 (Or.inl one_ne_zero)]
  unfold Slope.ofPair
  rw [if_pos rfl]

/-- The set `bs_K` is the set of the quotients `a/b` of all the pairs of integers whose ratio is
a boundary slope of `K`: restricting to coprime pairs loses nothing. -/
theorem boundarySlopes_eq_image :
    boundarySlopes K = (fun x : ℤ × ℤ => Slope.ofPair x.1 x.2) ''
      {x | IsBoundarySlope (Manifold.sphereOrientation 3) K x.1 x.2} := by
  ext s
  constructor
  · rintro ⟨p, q, -, rfl, h⟩
    exact ⟨(p, q), h, rfl⟩
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    exact (ofPair_mem_boundarySlopes_iff K a b h.1).2 h

/-- The definition in terms of surfaces: for coprime `p` and `q`, the point `p/q` belongs to
`bs_K` exactly when, for some tube of `K` that is zero-framed and preserves the orientation, the
exterior contains an essential surface whose boundary circles have slope `p/q`. -/
theorem ofPair_mem_boundarySlopes_iff_exists_surface (p q : ℤ) (h : IsCoprime p q) :
    Slope.ofPair p q ∈ boundarySlopes K ↔
      ∃ (T : Tube K) (S : Set ↥T.exterior), Manifold3.IsEssentialSurface S ∧
        T.HasBoundarySlope (Manifold.sphereOrientation 3) S p q := by
  have h0 : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    rw [hc.1, hc.2] at h
    exact not_isCoprime_zero_zero h
  rw [ofPair_mem_boundarySlopes_iff K p q h0, isBoundarySlope_iff_of_isCoprime h]
  rfl

/-- The tubular neighbourhood does not matter: for coprime `p` and `q`, the point `p/q` belongs
to `bs_K` exactly when the exterior of every tube of `K` that is zero-framed and preserves the
orientation contains an essential surface whose boundary circles have slope `p/q`. -/
theorem ofPair_mem_boundarySlopes_iff_forall_tube (p q : ℤ) (h : IsCoprime p q) :
    Slope.ofPair p q ∈ boundarySlopes K ↔
      ∀ T : Tube K, T.IsZeroFramed → T.PreservesOrientation (Manifold.sphereOrientation 3) →
        ∃ S : Set ↥T.exterior, Manifold3.IsEssentialSurface S ∧
          T.HasBoundarySlope (Manifold.sphereOrientation 3) S p q := by
  have h0 : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    rw [hc.1, hc.2] at h
    exact not_isCoprime_zero_zero h
  rw [ofPair_mem_boundarySlopes_iff K p q h0, isBoundarySlope_iff_forall_tube]
  constructor
  · rintro ⟨-, hall⟩ T hT0 hTo
    obtain ⟨p', q', hco, hpq, S, hS⟩ := hall T hT0 hTo
    rcases Tube.eq_or_eq_neg_of_mul_eq_mul hco h (by linear_combination -hpq) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨S, hS⟩
    · exact ⟨S, hS.1, hS.2.neg⟩
  · intro hall
    exact ⟨h0, fun T hT0 hTo => ⟨p, q, h, mul_comm p q, hall T hT0 hTo⟩⟩

/-- The slope of an essential surface in the exterior of `K` belongs to `bs_K`. -/
theorem ofPair_mem_boundarySlopes_of_isSlopeSurface (T : Tube K) (S : Set ↥T.exterior)
    (p q : ℤ) (h : T.IsSlopeSurface (Manifold.sphereOrientation 3) S p q) :
    Slope.ofPair p q ∈ boundarySlopes K :=
  ⟨p, q, h.isCoprime, rfl, h.isBoundarySlope⟩

/-! ### The unknot -/

/-- Value: the only boundary slope of the unknot is `0`, the slope of its spanning disc. -/
theorem boundarySlopes_greatCircle :
    boundarySlopes SphereTube.greatCircle = {((0 : ℚ) : OnePoint ℚ)} := by
  ext s
  constructor
  · rintro ⟨p, q, -, rfl, h⟩
    obtain ⟨rfl, hq⟩ := (SphereTube.isBoundarySlope_greatCircle_iff p q).1 h
    unfold Slope.ofPair
    rw [if_neg hq]
    simp
  · rintro rfl
    have h := (ofPair_mem_boundarySlopes_iff SphereTube.greatCircle 0 1
      (Or.inr one_ne_zero)).2 SphereTube.isBoundarySlope_greatCircle_zero_one
    unfold Slope.ofPair at h
    rw [if_neg one_ne_zero] at h
    simpa using h

/-- Non-example: the meridional slope `1/0` is not a boundary slope of the unknot, although the
exterior of the unknot contains a properly embedded annulus whose boundary circles are
meridians: that annulus is not essential. -/
theorem infty_not_mem_boundarySlopes_greatCircle :
    (∞ : OnePoint ℚ) ∉ boundarySlopes SphereTube.greatCircle := by
  rw [boundarySlopes_greatCircle]
  simp

/-- Non-example: `6` is not a boundary slope of the unknot. -/
theorem six_not_mem_boundarySlopes_greatCircle :
    (((6 : ℚ) : ℚ) : OnePoint ℚ) ∉ boundarySlopes SphereTube.greatCircle := by
  rw [boundarySlopes_greatCircle, Set.mem_singleton_iff, OnePoint.coe_eq_coe]
  norm_num

/-! ### The trefoil -/

/-- Example: `6` is a boundary slope of the trefoil `T(2, 3)`, the slope of its cabling
annulus. -/
theorem six_mem_boundarySlopes_trefoil (h : Int.gcd 2 3 = 1) :
    (((6 : ℚ) : ℚ) : OnePoint ℚ) ∈ boundarySlopes (torusKnot 2 3 h) := by
  have h6 := (intCast_mem_boundarySlopes_iff (torusKnot 2 3 h) 6).2
    (TorusKnotTube.isBoundarySlope_torusKnot_two_three h)
  simpa using h6

/-- The set of boundary slopes tells the trefoil from the unknot. -/
theorem boundarySlopes_trefoil_ne_greatCircle (h : Int.gcd 2 3 = 1) :
    boundarySlopes (torusKnot 2 3 h) ≠ boundarySlopes SphereTube.greatCircle := fun he =>
  six_not_mem_boundarySlopes_greatCircle (he ▸ six_mem_boundarySlopes_trefoil h)

end Knot.BoundarySlopeSet.Sanity
