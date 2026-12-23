/-
Tests for the change of Walker's invariant between two slopes.
-/
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Canon.Published3.Manifold3.WalkerSlopeChange

/-!
# The change of Walker's invariant between two slopes, tested

The formula does not depend on the auxiliary class `x`.  For the meridian as the first slope it is
the right-hand side in the characterisation of Walker's invariant, so it is the change of that
invariant. The changes add up along three slopes.  On the three-sphere the values are those of lens
spaces, plus the term with the Alexander polynomial.
-/

namespace Published3.WalkerSlopeChangeSanity

open Casson.IsWalkerInvariant

/-- The Dedekind sum of a class with `x` depends on `x` only up to multiples of `y`. -/
theorem signedDedekindSum_add_mul (h m k : ℤ) :
    signedDedekindSum (h + k * m) m = signedDedekindSum h m := by
  rw [signedDedekindSum, signedDedekindSum]
  congr 1
  conv_lhs => rw [show k * m = k * m.sign * (m.natAbs : ℤ) by
    rw [mul_assoc, Int.sign_mul_natAbs]]
  exact dedekindSum_add_intCast_mul _ _ _

/-- The formula holds with any `x` such that `⟨x, y⟩ = 1`, where `ℓ = δ y` with `δ > 0`. -/
theorem walkerSlopeChange_eq {x y : ℤ × ℤ} (h : bracket x y = 1) {δ : ℕ} (hδ : 0 < δ) (a b : ℤ × ℤ)
    (Γ : ℚ) : walkerSlopeChange a b (δ * y.1, δ * y.2) Γ =
      signedDedekindSum (bracket x b) (bracket y b) -
        signedDedekindSum (bracket x a) (bracket y a) +
          (((δ : ℚ) ^ 2 - 1) / 12 + Γ) *
            (bracket a b / ((δ * bracket a y) * (δ * bracket b y))) := by
  have h1 : Int.gcd y.1 y.2 = 1 :=
    Int.isCoprime_iff_gcd_eq_one.1 ⟨-x.2, x.1, by rw [← h, bracket]; ring⟩
  have hδ' : ((δ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hg : Int.gcd (δ * y.1) (δ * y.2) = δ := by
    rw [Int.gcd_mul_left, h1, mul_one, Int.natAbs_natCast]
  have hB : y.1 * Int.gcdA y.1 y.2 + y.2 * Int.gcdB y.1 y.2 = 1 := by
    rw [← Int.gcd_eq_gcd_ab, h1, Nat.cast_one]
  have hs : ∀ c : ℤ × ℤ,
      signedDedekindSum (bracket (Int.gcdB y.1 y.2, -Int.gcdA y.1 y.2) c) (bracket y c) =
        signedDedekindSum (bracket x c) (bracket y c) := fun c => by
    rw [← signedDedekindSum_add_mul (bracket x c) (bracket y c)
      (bracket x (Int.gcdB y.1 y.2, -Int.gcdA y.1 y.2))]
    congr 1
    simp only [bracket] at h ⊢
    linear_combination (x.1 * c.2 - x.2 * c.1) * hB -
      (Int.gcdB y.1 y.2 * c.2 + Int.gcdA y.1 y.2 * c.1) * h
  have hb : ∀ c : ℤ × ℤ, (bracket c (δ * y.1, δ * y.2) : ℚ) = δ * bracket c y := fun c => by
    simp only [bracket]
    push_cast
    ring
  simp only [walkerSlopeChange, hg, Int.mul_ediv_cancel_left _ hδ', hs, hb]

/-- For the meridian and a slope `b` this is the right-hand side in the library's characterisation
of Walker's invariant. -/
theorem surgeryJump_eq {x y : ℤ × ℤ} (h : bracket x y = 1) {δ : ℕ} (hδ : 0 < δ) (b : ℤ × ℤ)
    (Γ : ℚ) : surgeryJump x y b δ Γ = walkerSlopeChange (1, 0) b (δ * y.1, δ * y.2) Γ := by
  rw [walkerSlopeChange_eq h hδ, surgeryJump]
  ring

open scoped Manifold in
/-- Walker's surgery formula: the surgery with slope `b` on a knot with the rational longitude `δ y`
changes Walker's invariant by this number. -/
theorem sub_eq_walkerSlopeChange {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ} (h : Casson.IsWalkerInvariant lam)
    {M N : BordismB.ClosedOrientedManifold 3} (hM hN) {K : Knot.Link (𝓡 3) M.carrier 1}
    {T : Knot.Tube K} {b x y : ℤ × ℤ} {δ : ℕ}
    {φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ}
    (hφ : Function.Surjective φ) {Δ : AddMonoidAlgebra ℤ ℤ}
    (hb : Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => b.1) (fun _ => b.2)
      N.orientation)
    (hl : IsLongitude (torusClass T) x y δ)
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.Module φ hφ) Δ) :
    lam N hN - lam M hM = walkerSlopeChange (1, 0) b (δ * y.1, δ * y.2) (gamma Δ) := by
  rw [h.2.2.1 M N hM hN K T b x y δ φ hφ Δ hb hl hΔ, surgeryJump_eq hl.1 hl.2.1]

/-- A slope does not differ from itself. -/
theorem walkerSlopeChange_self (a ℓ : ℤ × ℤ) (Γ : ℚ) : walkerSlopeChange a a ℓ Γ = 0 := by
  simp [walkerSlopeChange, bracket, mul_comm]

/-- The changes from `a` to `b` and from `b` to `c` add up to the change from `a` to `c`. -/
theorem walkerSlopeChange_add {a b c ℓ : ℤ × ℤ} (Γ : ℚ) (ha : bracket a ℓ ≠ 0)
    (hb : bracket b ℓ ≠ 0) (hc : bracket c ℓ ≠ 0) :
    walkerSlopeChange a b ℓ Γ + walkerSlopeChange b c ℓ Γ = walkerSlopeChange a c ℓ Γ := by
  have hP : (bracket a b : ℚ) * bracket c ℓ + bracket b c * bracket a ℓ =
      bracket a c * bracket b ℓ := by
    simp only [bracket]
    push_cast
    ring
  have ha' : (bracket a ℓ : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (bracket b ℓ : ℚ) ≠ 0 := by exact_mod_cast hb
  have hc' : (bracket c ℓ : ℚ) ≠ 0 := by exact_mod_cast hc
  have hF : (bracket a b : ℚ) / (bracket a ℓ * bracket b ℓ) +
      bracket b c / (bracket b ℓ * bracket c ℓ) = bracket a c / (bracket a ℓ * bracket c ℓ) := by
    field_simp
    linear_combination hP
  simp only [walkerSlopeChange]
  linear_combination (((Int.gcd ℓ.1 ℓ.2 : ℚ) ^ 2 - 1) / 12 + Γ) * hF

/-- Value: for a knot of the three-sphere, whose longitude is `(0, 1)`, the slope `p / q` changes
the invariant by `-s(q, p) + (q / p) Γ`, the first part being the invariant of the lens space. -/
theorem walkerSlopeChange_sphere (p q : ℤ) (Γ : ℚ) :
    walkerSlopeChange (1, 0) (p, q) (0, 1) Γ = -signedDedekindSum q p + q / p * Γ := by
  have h := walkerSlopeChange_eq (x := (1, 0)) (y := (0, 1)) rfl one_pos (1, 0) (p, q) Γ
  simp only [bracket, Nat.cast_one, one_mul, mul_zero, zero_mul, mul_one, sub_zero, zero_sub] at h
  rw [h]
  simp [signedDedekindSum, dedekindSum, Int.sign_neg]
  ring

/-- Value: surgery with slope `1` on a trefoil, with `Γ = 2`, gives a homology sphere with
`λ_W = 2`, twice its Casson invariant. -/
theorem walkerSlopeChange_trefoil : walkerSlopeChange (1, 0) (1, 1) (0, 1) 2 = 2 := by
  decide +kernel

/-- Value: surgery with slope `3` on the unknot gives a lens space with `λ_W = -1 / 18`. -/
theorem walkerSlopeChange_lens : walkerSlopeChange (1, 0) (3, 1) (0, 1) 0 = -1 / 18 := by
  decide +kernel

/-- Value: a rational longitude `(2, 2)` of order two, with `Γ = 1 / 4`. -/
theorem walkerSlopeChange_order_two :
    walkerSlopeChange (1, 0) (3, 1) (2, 2) (1 / 4) = 1 / 16 := by
  decide +kernel

end Published3.WalkerSlopeChangeSanity
