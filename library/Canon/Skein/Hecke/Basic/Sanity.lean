import Canon.Skein.Hecke.Basic
import Canon.Lemmas.Hecke.CrossingFamily
import Canon.Lemmas.Hecke.CutFamily
import Canon.Lemmas.Hecke.HeightMove
import Canon.Lemmas.Hecke.PermBraid
import Canon.Lemmas.Hecke.TwistFamily
import Canon.Lemmas.Hecke.VerticalGraph
import Canon.Lemmas.Hecke.VerticalIsotopy
import Canon.Lemmas.Hecke.StackingUnique
import Canon.Lemmas.Hecke.VerticalStacking
import Canon.RepresentationTheory.Hecke.TypeA.Sanity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for notions of `Canon.Skein.Hecke.Basic`

## Framed sets of points

The object `1` (the origin, framed along the positive real axis, with sign `+`), its negative,
a second framing of the origin, a point on the boundary circle, which no framed set contains,
and the empty framed set.
-/

namespace FramedPointsSanity

open Homfly

/-- The object `1`: the origin, framed along the positive real axis, with sign `+`. -/
noncomputable def one : FramedPoints :=
  ⟨{0}, fun p hp => by rw [Finset.mem_singleton.1 hp, norm_zero]; exact one_pos, fun _ => 1,
    fun _ => 1⟩

/-- The origin framed along the positive imaginary axis, with sign `+`. -/
noncomputable def oneUp : FramedPoints :=
  ⟨{0}, fun p hp => by rw [Finset.mem_singleton.1 hp, norm_zero]; exact one_pos,
    fun _ => Circle.exp (Real.pi / 2), fun _ => 1⟩

/-- The object `1` has the origin as its only point, framed by the direction `1` of the
positive real axis, with sign `+1`. -/
theorem one_spec :
    one.points = {0} ∧ (∀ p, ((one.direction p : Circle) : ℂ) = 1) ∧ ∀ p, one.sign p = 1 :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The negative of the object `1`: the same point and the same direction, with sign `-1`. -/
theorem neg_one_spec :
    (-one).points = {0} ∧ (∀ p, (((-one).direction p : Circle) : ℂ) = 1) ∧
      ∀ p, (-one).sign p = -1 :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The negative of a framed set of points has the same points and the same directions, and
the opposite signs. -/
theorem neg_spec (ℓ : FramedPoints) :
    (-ℓ).points = ℓ.points ∧ ∀ (p : ℂ) (hp : p ∈ ℓ.points),
      (-ℓ).direction ⟨p, hp⟩ = ℓ.direction ⟨p, hp⟩ ∧ (-ℓ).sign ⟨p, hp⟩ = -ℓ.sign ⟨p, hp⟩ :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Taking the negative twice gives the framed set back. -/
theorem neg_neg (ℓ : FramedPoints) : - -ℓ = ℓ := by
  obtain ⟨P, hP, v, ε⟩ := ℓ
  show FramedPoints.mk P hP v (fun p => - -ε p) = FramedPoints.mk P hP v ε
  simp only [_root_.neg_neg]

/-- The object `1` is not its own negative: the signs differ. -/
theorem neg_one_ne : -one ≠ one := fun h => by
  have h1 : ∀ ℓ : FramedPoints, ℓ = one → ∀ p, ℓ.sign p = 1 := fun ℓ hℓ => by
    subst hℓ
    exact fun _ => rfl
  exact absurd (h1 _ h ⟨0, Finset.mem_singleton_self 0⟩) (by decide)

/-- The direction is part of the datum: the origin framed along the imaginary axis is another
framed set with the same point and the same sign. -/
theorem oneUp_ne : oneUp.points = one.points ∧ oneUp ≠ one := by
  refine ⟨rfl, fun h => ?_⟩
  have h1 : ∀ ℓ : FramedPoints, ℓ = one → ∀ p, ((ℓ.direction p : Circle) : ℂ) = 1 :=
    fun ℓ hℓ => by
      subst hℓ
      exact fun _ => rfl
  have h2 := h1 _ h ⟨0, Finset.mem_singleton_self 0⟩
  have h3 : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = 1 := h2
  rw [Circle.coe_exp] at h3
  have h4 := congrArg Complex.re h3
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, Complex.one_re] at h4
  exact zero_ne_one h4

/-- The origin is a point of a framed set. -/
theorem exists_zero_mem : ∃ ℓ : FramedPoints, (0 : ℂ) ∈ ℓ.points :=
  ⟨one, Finset.mem_singleton_self 0⟩

/-- The points of a framed set lie in the interior of the disc: none contains the point `1` of
the boundary circle. -/
theorem not_exists_one_mem : ¬ ∃ ℓ : FramedPoints, (1 : ℂ) ∈ ℓ.points := fun ⟨ℓ, h⟩ => by
  have := ℓ.norm_lt_one 1 h
  rw [norm_one] at this
  exact lt_irrefl _ this

/-- The empty framed set has no point. -/
theorem empty_points : FramedPoints.empty.points = ∅ :=
  rfl

/-- A framed set without points is the empty framed set. -/
theorem eq_empty_of_points_eq (ℓ : FramedPoints) (h : ℓ.points = ∅) :
    ℓ = FramedPoints.empty := by
  obtain ⟨P, hP, v, ε⟩ := ℓ
  subst h
  show FramedPoints.mk ∅ hP v ε = FramedPoints.mk ∅ _ (fun _ => 1) fun _ => 1
  have hv : v = fun _ => 1 := funext fun p => absurd p.2 (Finset.notMem_empty _)
  have hε : ε = fun _ => 1 := funext fun p => absurd p.2 (Finset.notMem_empty _)
  rw [hv, hε]

/-- The empty framed set is its own negative. -/
theorem neg_empty : -FramedPoints.empty = FramedPoints.empty :=
  eq_empty_of_points_eq _ rfl

end FramedPointsSanity

/-!
## The Hecke algebra with the parameters of a level

`HeckeAlgebra.SlNParam x N n` is the quotient of the group algebra of the braid group on `n`
strands in which `x σᵢ − x⁻¹ σᵢ⁻¹ = x ^ N − x ^ (-N)`; for `x = q ^ (1 / 2N)` this is the relation
`q^{1/2N} σᵢ − q^{-1/2N} σᵢ⁻¹ = q^{1/2} − q^{-1/2}`.  Its generators `HeckeAlgebra.generator`
are invertible, satisfy the braid relations and the quadratic relation with the two roots
`x ^ (N - 1)` and `-x ^ (-(N + 1))`, and each root is the value of a character on them.  The
algebra has rank `n !`.  Over `ℚ` with `x = 2`, `N = 1` the roots are `1` and `-1/4`; the roots
`4` and `-1` of the relation with `x` and `x⁻¹` exchanged are not values of a character, and the
generator is not a scalar.
-/

namespace HeckeSlNSanity

open HeckeAlgebra HeckeAlgebraSanity

variable {k : Type*} [Field k] (x : kˣ) (N n : ℕ)

/-- The relation of the source: `x σᵢ − x⁻¹ σᵢ⁻¹ = x ^ N − x ^ (-N)`, the inverse of `σᵢ` being
the image of the inverse braid generator. -/
theorem generator_relation (i : Fin (n - 1)) :
    (x : k) • generator x N n i -
        (↑x⁻¹ : k) • (ofBraid (BraidGroup.sigma i)⁻¹ : SlNParam x N n) =
      algebraMap k (SlNParam x N n) ((x : k) ^ N - ((x : k) ^ N)⁻¹) := by
  have h := quadratic (Λ := k) (x := x⁻¹) (z := (x : k) ^ N - ((x : k) ^ N)⁻¹) (n := n) i
  rwa [inv_inv] at h

/-- The generators are invertible. -/
theorem generator_mul_inv (i : Fin (n - 1)) :
    generator x N n i * (ofBraid (BraidGroup.sigma i)⁻¹ : SlNParam x N n) = 1 ∧
      (ofBraid (BraidGroup.sigma i)⁻¹ : SlNParam x N n) * generator x N n i = 1 :=
  T_mul_inv i

/-- The quadratic relation in polynomial form: `σᵢ² = x⁻¹ (x ^ N − x ^ (-N)) σᵢ + x⁻²`. -/
theorem generator_sq (i : Fin (n - 1)) :
    generator x N n i ^ 2 = ((↑x⁻¹ : k) * ((x : k) ^ N - ((x : k) ^ N)⁻¹)) • generator x N n i +
      algebraMap k (SlNParam x N n) ((↑x⁻¹ : k) ^ 2) :=
  T_sq i

/-- Generators that are not neighbours commute. -/
theorem generator_comm (i j : Fin (n - 1)) (h : i.val + 1 < j.val) :
    generator x N n i * generator x N n j = generator x N n j * generator x N n i :=
  T_comm i j h

/-- Neighbouring generators satisfy the braid relation. -/
theorem generator_braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    generator x N n i * generator x N n j * generator x N n i =
      generator x N n j * generator x N n i * generator x N n j :=
  T_braid i j h

/-- The first root of the quadratic relation: a character sends every generator to
`x ^ N * x⁻¹ = x ^ (N - 1)`. -/
theorem exists_character_generator_eq :
    ∃ φ : SlNParam x N n →ₐ[k] k, ∀ i, φ (generator x N n i) = (x : k) ^ N * (↑x⁻¹ : k) := by
  refine ⟨character n (x ^ N * x⁻¹) ?_, fun i => ?_⟩
  · have hx : (x : k) ≠ 0 := x.ne_zero
    simp only [inv_inv, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      mul_inv_rev]
    field_simp
  · rw [generator, character_T]
    simp

/-- The second root of the quadratic relation: a character sends every generator to
`-x ^ (-(N + 1))`. -/
theorem exists_character_generator_eq_neg :
    ∃ φ : SlNParam x N n →ₐ[k] k, ∀ i, φ (generator x N n i) = -((x : k) ^ (N + 1))⁻¹ := by
  refine ⟨character n (-(x ^ (N + 1))⁻¹) ?_, fun i => ?_⟩
  · have hx : (x : k) ≠ 0 := x.ne_zero
    simp only [inv_inv, Units.val_neg, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      inv_neg]
    field_simp
    ring
  · rw [generator, character_T]
    simp

/-- A character takes on a generator one of the two roots and no other value. -/
theorem character_generator (φ : SlNParam x N n →ₐ[k] k) (i : Fin (n - 1)) :
    φ (generator x N n i) = (x : k) ^ N * (↑x⁻¹ : k) ∨
      φ (generator x N n i) = -((x : k) ^ (N + 1))⁻¹ := by
  have h := character_T_sq φ i
  have hx : (x : k) ≠ 0 := x.ne_zero
  have hxN : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
  have hfac : (φ (generator x N n i) - (x : k) ^ N * (↑x⁻¹ : k)) *
      (φ (generator x N n i) + ((x : k) ^ (N + 1))⁻¹) = 0 := by
    change (φ (T i) - (x : k) ^ N * (↑x⁻¹ : k)) * (φ (T i) + ((x : k) ^ (N + 1))⁻¹) = 0
    simp only [Units.val_inv_eq_inv_val] at h ⊢
    have h' : φ (T i) ^ 2 - (x : k)⁻¹ * ((x : k) ^ N - ((x : k) ^ N)⁻¹) * φ (T i) -
        ((x : k)⁻¹) ^ 2 = 0 := by rw [h]; ring
    rw [← h']
    field_simp
    ring
  rcases mul_eq_zero.1 hfac with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

/-- The algebra has rank `n !` over the ground field. -/
theorem finrank_slNParam :
    Module.finrank k (SlNParam x N n) = n.factorial :=
  finrank_eq_factorial _ _ n

/-- The algebra is a quotient of finite rank, so over the field with two elements it is finite. -/
theorem finite_slNParam : Finite (SlNParam (k := ZMod 2) 1 1 2) := by
  have : FiniteDimensional (ZMod 2) (SlNParam (k := ZMod 2) 1 1 2) :=
    Module.finite_of_finrank_pos (by rw [finrank_slNParam]; exact Nat.factorial_pos 2)
  exact Module.finite_of_finite (ZMod 2)

/-- Over a field, a scalar `r` is the value of a character of the Hecke algebra `H_n(x, z)` on a
generator exactly when it is a root of the quadratic relation, `r² = x z r + x²`. -/
@[simp]
theorem exists_character_T_eq_iff (z : k) (i : Fin (n - 1)) (r : k) :
    (∃ φ : HeckeAlgebra k x z n →ₐ[k] k, φ (T i) = r) ↔ r ^ 2 = x * z * r + (x : k) ^ 2 := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact character_T_sq φ i
  · intro h
    have hx : (x : k) ≠ 0 := x.ne_zero
    have hr : r ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, mul_zero, zero_add] at h
      exact hx (pow_eq_zero_iff two_ne_zero |>.1 h.symm)
    refine ⟨character n (Units.mk0 r hr) ?_, character_T _ _ i⟩
    simp only [Units.val_mk0, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination h

/-- Over `ℚ` with `x = 2` and `N = 1` the relation is `2σ − σ⁻¹/2 = 3/2`, with the roots `1` and
`-1/4`: on two strands a character sends the generator to `1`. -/
theorem exists_character_generator_eq_one :
    ∃ φ : SlNParam (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 →ₐ[ℚ] ℚ,
      φ (generator (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 0) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_character_generator_eq (Units.mk0 (2 : ℚ) two_ne_zero) 1 2
  exact ⟨φ, by rw [hφ]; norm_num⟩

/-- The other root: a character sends the generator to `-1/4`. -/
theorem exists_character_generator_eq_neg_quarter :
    ∃ φ : SlNParam (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 →ₐ[ℚ] ℚ,
      φ (generator (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 0) = -1 / 4 := by
  obtain ⟨φ, hφ⟩ := exists_character_generator_eq_neg (Units.mk0 (2 : ℚ) two_ne_zero) 1 2
  exact ⟨φ, by rw [hφ]; norm_num⟩

/-- The number `4`, a root of the relation `σ/2 − 2σ⁻¹ = 3/2` in which `x` and `x⁻¹` are
exchanged, is not the value of a character on the generator. -/
theorem not_exists_character_generator_eq_four :
    ¬ ∃ φ : SlNParam (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 →ₐ[ℚ] ℚ,
      φ (generator (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 0) = 4 := by
  rintro ⟨φ, h⟩
  rcases character_generator (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 φ 0 with h1 | h1 <;>
    · rw [h] at h1
      norm_num at h1

/-- The generator on two strands is not a scalar: two characters take different values on it. -/
theorem generator_ne_algebraMap (c : ℚ) :
    generator (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 0 ≠ algebraMap ℚ _ c := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_character_generator_eq_one
  obtain ⟨ψ, hψ⟩ := exists_character_generator_eq_neg_quarter
  have h1 := congrArg φ h
  have h2 := congrArg ψ h
  rw [hφ, AlgHom.commutes] at h1
  rw [hψ, AlgHom.commutes] at h2
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
  linarith

/-! ### The parameter of a level -/

/-- The parameter `x = q ^ (1 / 2N)` of a level: its `2N`-th power is `q = e^{2πi/(K+N)}`. -/
theorem andersenUenoParameter_pow_two_mul {N : ℕ} (hN : N ≠ 0) (K : ℕ) :
    ((andersenUenoParameter N K : ℂˣ) : ℂ) ^ (2 * N) =
      Complex.exp (2 * Real.pi * Complex.I / (K + N)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hKN : ((K : ℂ) + N) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.2 (by omega)
  rw [andersenUenoParameter, Units.val_mk0, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- Its `N`-th power is the root `q ^ (1 / 2) = e^{2πi/(2(K+N))}`. -/
theorem andersenUenoParameter_pow {N : ℕ} (hN : N ≠ 0) (K : ℕ) :
    ((andersenUenoParameter N K : ℂˣ) : ℂ) ^ N =
      Complex.exp (2 * Real.pi * Complex.I / (2 * (K + N))) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hKN : ((K : ℂ) + N) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.2 (by omega)
  rw [andersenUenoParameter, Units.val_mk0, ← Complex.exp_nat_mul]
  congr 1
  field_simp

/-- So `q = x ^ (2N)` is a primitive `(K+N)`-th root of unity. -/
theorem isPrimitiveRoot_andersenUenoParameter_pow {N : ℕ} (hN : N ≠ 0) (K : ℕ) :
    IsPrimitiveRoot (((andersenUenoParameter N K : ℂˣ) : ℂ) ^ (2 * N)) (K + N) := by
  rw [andersenUenoParameter_pow_two_mul hN]
  have h := Complex.isPrimitiveRoot_exp (K + N) (by omega)
  rwa [Nat.cast_add] at h

/-- For `N = 1` and `K = 1` the parameter is `e^{2πi/4} = i`. -/
theorem andersenUenoParameter_one_one :
    ((andersenUenoParameter 1 1 : ℂˣ) : ℂ) = Complex.I := by
  rw [andersenUenoParameter, Units.val_mk0]
  have h : 2 * (Real.pi : ℂ) * Complex.I / (2 * ((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The parameter of the level `N = 1`, `K = 1` is not `1`, and not a square root of `1`. -/
theorem andersenUenoParameter_one_one_sq :
    ((andersenUenoParameter 1 1 : ℂˣ) : ℂ) ^ 2 = -1 := by
  rw [andersenUenoParameter_one_one, Complex.I_sq]

end HeckeSlNSanity

/-!
## The local pictures of the skein relations

The relations of the skein module compare special ribbon graphs that agree outside a small ball.
Inside the ball the graphs are copies of fixed pictures, drawn in the standard box
`Homfly.SpecialRibbonGraph.stdBox`, the cube `[-1, 1]³` of `ℂ × ℝ`, and carried into the cylinder
by a chart `Homfly.SpecialRibbonGraph.boxChart`, a homothety followed by a translation.  A
picture is a set of flags: curves in the bands, marked `false`, and in the coupons, marked `true`,
which are monotone in both parameters of the band or coupon
(`Homfly.SpecialRibbonGraph.pieceFlags`), or in the angle and the radial parameter of an annulus
(`Homfly.SpecialRibbonGraph.annulusFlags`).

* `braidPicture β lo hi`: the bands of a geometric braid between the heights `lo` and `hi`; they
  start and end on the standard slots of the real axis, and at a positive crossing the band that
  moves to the right passes on the side of the negative imaginary parts.
* `twistPicture ε`: one band over the slot of a single strand, turning `ε` times
  counterclockwise about its vertical core.
* `circlePicture`: the flat annulus between the radii `1/4` and `1/2` at the height `0`, run
  counterclockwise.
* `couponCutPicture N`: two coupons facing each other, `N` straight bands below the lower one and
  `N` above the upper one, and nothing between the coupons.
-/

namespace PictureSanity

open Homfly Homfly.SpecialRibbonGraph Set Metric unitInterval

/-- The lines along a piece, run forwards, are flags of it. -/
theorem longitude_mem_pieceFlags (f : I × I → ℂ × ℝ) (c : Bool) (s₀ : I) :
    ((fun u : I => f (u, s₀)), c) ∈ pieceFlags f c :=
  ⟨ContinuousMap.id I, ContinuousMap.const I s₀, monotone_id, fun _ _ _ => le_rfl, rfl⟩

/-- The lines across a piece, run forwards, are flags of it. -/
theorem crossSection_mem_pieceFlags (f : I × I → ℂ × ℝ) (c : Bool) (t₀ : I) :
    ((fun u : I => f (t₀, u)), c) ∈ pieceFlags f c :=
  ⟨ContinuousMap.const I t₀, ContinuousMap.id I, fun _ _ _ => le_rfl, monotone_id, rfl⟩

/-- The diagonal of a piece is a flag of it, and so is every constant curve at one of its
points. -/
theorem diagonal_mem_pieceFlags (f : I × I → ℂ × ℝ) (c : Bool) :
    ((fun u : I => f (u, u)), c) ∈ pieceFlags f c ∧
      ∀ p : I × I, ((fun _ : I => f p), c) ∈ pieceFlags f c :=
  ⟨⟨ContinuousMap.id I, ContinuousMap.id I, monotone_id, monotone_id, rfl⟩, fun p =>
    ⟨ContinuousMap.const I p.1, ContinuousMap.const I p.2, fun _ _ _ => le_rfl,
      fun _ _ _ => le_rfl, rfl⟩⟩

/-- A flag of a piece run along a monotone change of parameter is a flag of the piece. -/
theorem comp_mem_pieceFlags {f : I × I → ℂ × ℝ} {c : Bool} {q : (I → ℂ × ℝ) × Bool}
    (hq : q ∈ pieceFlags f c) (φ : C(I, I)) (hφ : Monotone φ) :
    (q.1 ∘ φ, q.2) ∈ pieceFlags f c := by
  obtain ⟨t, s, ht, hs, rfl⟩ := hq
  exact ⟨t.comp φ, s.comp φ, ht.comp hφ, hs.comp hφ, rfl⟩

/-- A flag of a piece carries the mark of the piece and runs in its image. -/
theorem snd_eq_of_mem_pieceFlags {f : I × I → ℂ × ℝ} {c : Bool} {q : (I → ℂ × ℝ) × Bool}
    (hq : q ∈ pieceFlags f c) : q.2 = c ∧ ∀ u, q.1 u ∈ range f := by
  obtain ⟨t, s, -, -, rfl⟩ := hq
  exact ⟨rfl, fun u => ⟨(t u, s u), rfl⟩⟩

/-- The flags of a band and the flags of a coupon are different, even for the same
parametrisation. -/
theorem disjoint_pieceFlags (f : I × I → ℂ × ℝ) :
    Disjoint (pieceFlags f true) (pieceFlags f false) :=
  Set.disjoint_left.2 fun _ h1 h2 =>
    Bool.noConfusion ((snd_eq_of_mem_pieceFlags h1).1.symm.trans (snd_eq_of_mem_pieceFlags h2).1)

/-- The flags of the image of a piece under a map of the ambient space are the images of its
flags. -/
theorem pieceFlags_comp (g : ℂ × ℝ → ℂ × ℝ) (f : I × I → ℂ × ℝ) (c : Bool) :
    pieceFlags (g ∘ f) c = (fun q : (I → ℂ × ℝ) × Bool => (g ∘ q.1, q.2)) '' pieceFlags f c := by
  ext q
  constructor
  · rintro ⟨t, s, ht, hs, rfl⟩
    exact ⟨_, ⟨t, s, ht, hs, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, s, ht, hs, rfl⟩, rfl⟩
    exact ⟨t, s, ht, hs, rfl⟩

/-- Flags are oriented: on the flat square, whose parameter along the piece is the real
coordinate of the plane and whose parameter across it is the height, a line along the piece run
backwards is not a flag. -/
theorem reversed_notMem_pieceFlags (c : Bool) (s₀ : I) :
    ((fun u : I => ((((σ u : I) : ℝ) : ℂ), (s₀ : ℝ))), c) ∉
      pieceFlags (fun p : I × I => (((p.1 : ℝ) : ℂ), (p.2 : ℝ))) c := by
  rintro ⟨t, s, ht, -, heq⟩
  have key : ∀ u : I, ((σ u : I) : ℝ) = t u := fun u => by
    have h2 := congrArg (fun z : ℂ × ℝ => z.1.re) (congrFun (congrArg Prod.fst heq) u)
    simpa using h2
  have h01 : (t 0 : ℝ) ≤ t 1 := ht (show (0 : I) ≤ 1 from zero_le_one)
  rw [← key 0, ← key 1] at h01
  norm_num at h01

/-- Flags are oriented across the piece as well: on the flat square a line across the piece
run backwards, from the height `1` to the height `0`, is not a flag. -/
theorem crossSection_reversed_notMem_pieceFlags (c : Bool) (t₀ : I) :
    ((fun u : I => (((t₀ : ℝ) : ℂ), ((σ u : I) : ℝ))), c) ∉
      pieceFlags (fun p : I × I => (((p.1 : ℝ) : ℂ), (p.2 : ℝ))) c := by
  rintro ⟨t, s, -, hs, heq⟩
  have key : ∀ u : I, ((σ u : I) : ℝ) = s u := fun u => by
    have h2 := congrArg (fun z : ℂ × ℝ => z.2) (congrFun (congrArg Prod.fst heq) u)
    simpa using h2
  have h01 : (s 0 : ℝ) ≤ s 1 := hs (show (0 : I) ≤ 1 from zero_le_one)
  rw [← key 0, ← key 1] at h01
  norm_num at h01

/-- The arcs along an annulus, run in the direction of growing angle, are flags of it; they
may go around any number of times. -/
theorem arc_mem_annulusFlags (f : ℝ × I → ℂ × ℝ) {a b : ℝ} (hab : a ≤ b) (s₀ : I) :
    ((fun u : I => f (a + (b - a) * (u : ℝ), s₀)), false) ∈ annulusFlags f :=
  ⟨⟨fun u : I => a + (b - a) * (u : ℝ), by fun_prop⟩, ContinuousMap.const I s₀,
    fun u v huv => by
      have : (u : ℝ) ≤ v := huv
      show a + (b - a) * (u : ℝ) ≤ a + (b - a) * (v : ℝ)
      nlinarith, fun _ _ _ => le_rfl, rfl⟩

/-- The lines across an annulus, run forwards, are flags of it. -/
theorem crossSection_mem_annulusFlags (f : ℝ × I → ℂ × ℝ) (θ₀ : ℝ) :
    ((fun u : I => f (θ₀, u)), false) ∈ annulusFlags f :=
  ⟨ContinuousMap.const I θ₀, ContinuousMap.id I, fun _ _ _ => le_rfl, monotone_id, rfl⟩

/-- A flag of an annulus run along a monotone change of parameter is a flag of the annulus, and
no flag of an annulus is marked as a coupon. -/
theorem comp_mem_annulusFlags {f : ℝ × I → ℂ × ℝ} {q : (I → ℂ × ℝ) × Bool}
    (hq : q ∈ annulusFlags f) (φ : C(I, I)) (hφ : Monotone φ) :
    (q.1 ∘ φ, q.2) ∈ annulusFlags f ∧ q.2 = false := by
  obtain ⟨θ, s, hθ, hs, rfl⟩ := hq
  exact ⟨⟨θ.comp φ, s.comp φ, hθ.comp hφ, hs.comp hφ, rfl⟩, rfl⟩

/-- The flags of an annulus do not depend on the origin of the angles. -/
theorem annulusFlags_shift (f : ℝ × I → ℂ × ℝ) (c : ℝ) :
    annulusFlags (fun p => f (p.1 + c, p.2)) = annulusFlags f := by
  ext q
  constructor
  · rintro ⟨θ, s, hθ, hs, rfl⟩
    exact ⟨⟨fun u => θ u + c, by fun_prop⟩, s, fun u v huv => add_le_add_left (hθ huv) c, hs,
      rfl⟩
  · rintro ⟨θ, s, hθ, hs, rfl⟩
    refine ⟨⟨fun u => θ u - c, by fun_prop⟩, s, fun u v huv => sub_le_sub_right (hθ huv) c, hs,
      ?_⟩
    refine Prod.ext (funext fun u => ?_) rfl
    simp only [ContinuousMap.coe_mk, sub_add_cancel]

/-- Flags are oriented: on the flat strip, whose angle is the real coordinate of the plane and
whose parameter across is the height, an arc run against the angle is not a flag. -/
theorem reversed_notMem_annulusFlags (s₀ : I) :
    ((fun u : I => (((-(u : ℝ) : ℝ) : ℂ), (s₀ : ℝ))), false) ∉
      annulusFlags (fun p : ℝ × I => ((p.1 : ℂ), (p.2 : ℝ))) := by
  rintro ⟨θ, s, hθ, -, heq⟩
  have key : ∀ u : I, -(u : ℝ) = θ u := fun u => by
    have h2 := congrArg (fun z : ℂ × ℝ => z.1.re) (congrFun (congrArg Prod.fst heq) u)
    simpa using h2
  have h01 : θ 0 ≤ θ 1 := hθ (show (0 : I) ≤ 1 from zero_le_one)
  rw [← key 0, ← key 1] at h01
  norm_num at h01

/-- Flags are oriented across the annulus as well: on the flat strip a line across the strip run
backwards, from the height `1` to the height `0`, is not a flag. -/
theorem crossSection_reversed_notMem_annulusFlags (θ₀ : ℝ) :
    ((fun u : I => ((θ₀ : ℂ), ((σ u : I) : ℝ))), false) ∉
      annulusFlags (fun p : ℝ × I => ((p.1 : ℂ), (p.2 : ℝ))) := by
  rintro ⟨θ, s, -, hs, heq⟩
  have key : ∀ u : I, ((σ u : I) : ℝ) = s u := fun u => by
    have h2 := congrArg (fun z : ℂ × ℝ => z.2) (congrFun (congrArg Prod.fst heq) u)
    simpa using h2
  have h01 : (s 0 : ℝ) ≤ s 1 := hs (show (0 : I) ≤ 1 from zero_le_one)
  rw [← key 0, ← key 1] at h01
  norm_num at h01

/-- The standard box is the cube `[-1, 1]³`: the square `[-1, 1] × [-1, 1]` of the complex plane
times the interval `[-1, 1]` of heights. -/
theorem stdBox_eq_prod : stdBox = (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1 := by
  ext p
  simp only [stdBox, mem_ofPred_eq, mem_prod, Complex.mem_reProdIm, mem_Icc, abs_le, and_assoc]

/-- The standard box is closed and bounded, hence compact. -/
theorem isCompact_stdBox : IsCompact stdBox := by
  rw [stdBox_eq_prod]
  refine IsCompact.prod ?_ isCompact_Icc
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
    ((isBounded_Icc _ _).reProdIm (isBounded_Icc _ _))

/-- The standard box is convex. -/
theorem convex_stdBox : Convex ℝ stdBox := by
  have key : ∀ {a b x y : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → |x| ≤ 1 → |y| ≤ 1 →
      |a * x + b * y| ≤ 1 := fun {a b x y} ha hb hab hx hy =>
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by rw [mul_one, mul_one, hab]
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simpa using key ha hb hab hp.1 hq.1
  · simpa using key ha hb hab hp.2.1 hq.2.1
  · simpa using key ha hb hab hp.2.2 hq.2.2

/-- The interior of the standard box is the open cube `(-1, 1)³`. -/
theorem interior_stdBox :
    interior stdBox = {p : ℂ × ℝ | |p.1.re| < 1 ∧ |p.1.im| < 1 ∧ |p.2| < 1} := by
  rw [stdBox_eq_prod, interior_prod_eq, Complex.interior_reProdIm, interior_Icc]
  ext p
  simp only [mem_ofPred_eq, mem_prod, Complex.mem_reProdIm, mem_Ioo, abs_lt, and_assoc]

/-- The corners of the cube, such as `(1 + i, 1)` and `(-1 - i, -1)`, are points of the standard
box; they are at distance more than `1` from the centre, so the box is not the round ball. -/
theorem corner_mem_stdBox :
    ((1 + Complex.I, 1) : ℂ × ℝ) ∈ stdBox ∧ ((-1 - Complex.I, -1) : ℂ × ℝ) ∈ stdBox ∧
      1 < ‖(1 + Complex.I : ℂ)‖ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [stdBox]
  · simp [stdBox]
  · have h : (1 + Complex.I : ℂ) = ⟨1, 1⟩ := by apply Complex.ext <;> simp
    rw [h, Complex.norm_def, Complex.normSq_mk, Real.lt_sqrt (by norm_num)]
    norm_num

/-- The centre is an interior point of the standard box. -/
theorem zero_mem_interior_stdBox : (0 : ℂ × ℝ) ∈ interior stdBox := by
  rw [interior_stdBox]
  simp

/-- Points beyond a face are not in the standard box: `2` and `2i` at height `0`, and the
centre of the plane at height `2`. -/
theorem notMem_stdBox :
    ((2, 0) : ℂ × ℝ) ∉ stdBox ∧ ((2 * Complex.I, 0) : ℂ × ℝ) ∉ stdBox ∧
      ((0, 2) : ℂ × ℝ) ∉ stdBox := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [stdBox]

/-- The standard box is a ball: a homeomorphism of the ambient space onto itself carries it onto
the closed unit ball, and its interior onto the open unit ball. -/
theorem exists_homeomorph_image_stdBox :
    ∃ e : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), e '' stdBox = closedBall 0 1 ∧ e '' interior stdBox = ball 0 1 := by
  obtain ⟨e, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_stdBox ⟨0, zero_mem_interior_stdBox⟩ isCompact_stdBox.isBounded
  exact ⟨e, by rwa [isCompact_stdBox.isClosed.closure_eq] at h2, h1⟩

/-- The chart sends the centre of the standard box to the point `(c, h)`. -/
theorem boxChart_zero (c : ℂ) (h r : ℝ) : boxChart c h r 0 = (c, h) := by
  simp [boxChart]

/-- The chart with centre `0`, height `0` and ratio `1` is the identity. -/
theorem boxChart_zero_zero_one : boxChart 0 0 1 = id := by
  funext p
  simp [boxChart]

/-- The composite of two charts is the chart whose centre is the image of the inner centre and
whose ratio is the product of the ratios. -/
theorem boxChart_boxChart (c c' : ℂ) (h h' r r' : ℝ) (p : ℂ × ℝ) :
    boxChart c h r (boxChart c' h' r' p) = boxChart (c + r * c') (h + r * h') (r * r') p := by
  simp only [boxChart, Complex.ofReal_mul, Prod.mk.injEq]
  constructor <;> ring

/-- The chart is the homothety of ratio `r` followed by a translation: it multiplies the
difference of two points by `r`, in the plane and in the height alike. -/
theorem boxChart_sub (c : ℂ) (h r : ℝ) (p q : ℂ × ℝ) :
    boxChart c h r p - boxChart c h r q = r • (p - q) := by
  refine Prod.ext ?_ ?_
  · simp only [boxChart, Prod.fst_sub, Prod.smul_fst, Complex.real_smul]
    ring
  · simp only [boxChart, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    ring

/-- The chart multiplies distances by `|r|`. -/
theorem dist_boxChart (c : ℂ) (h r : ℝ) (p q : ℂ × ℝ) :
    dist (boxChart c h r p) (boxChart c h r q) = |r| * dist p q := by
  rw [dist_eq_norm, boxChart_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]

/-- A chart of ratio `r ≠ 0` is injective. -/
theorem injective_boxChart (c : ℂ) (h : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (boxChart c h r) := fun p q hpq => by
  have h0 : r • (p - q) = 0 := by rw [← boxChart_sub c h, hpq, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hr)

/-- A chart of ratio `0` collapses the box to its centre, which is why a local family asks for
a positive ratio. -/
theorem boxChart_ratio_zero (c : ℂ) (h : ℝ) (p : ℂ × ℝ) : boxChart c h 0 p = (c, h) := by
  simp [boxChart]

/-- A chart of ratio `r > 0` carries the standard box onto the cube of centre `(c, h)` and
half-side `r`. -/
theorem image_boxChart_stdBox (c : ℂ) (h : ℝ) {r : ℝ} (hr : 0 < r) :
    boxChart c h r '' stdBox =
      {q : ℂ × ℝ | |q.1.re - c.re| ≤ r ∧ |q.1.im - c.im| ≤ r ∧ |q.2 - h| ≤ r} := by
  have key : ∀ x : ℝ, |r * x| ≤ r ↔ |x| ≤ 1 := fun x => by
    rw [abs_mul, abs_of_pos hr]
    exact ⟨fun hx => le_of_mul_le_mul_left (by linarith) hr, fun hx => by nlinarith⟩
  ext q
  constructor
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    simp only [boxChart, mem_ofPred_eq, Complex.add_re, Complex.re_ofReal_mul, add_sub_cancel_left,
      Complex.add_im, Complex.im_ofReal_mul]
    exact ⟨(key _).2 h1, (key _).2 h2, (key _).2 h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(⟨(q.1.re - c.re) / r, (q.1.im - c.im) / r⟩, (q.2 - h) / r), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (key _).1 (by rwa [mul_div_cancel₀ _ hr.ne'])
    · exact (key _).1 (by rwa [mul_div_cancel₀ _ hr.ne'])
    · exact (key _).1 (by rwa [mul_div_cancel₀ _ hr.ne'])
    · refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp only [boxChart, Complex.add_re, Complex.re_ofReal_mul]
        field_simp
        ring
      · simp only [boxChart, Complex.add_im, Complex.im_ofReal_mul]
        field_simp
        ring
      · simp only [boxChart]
        field_simp
        ring

/-- Two values: the chart of centre `(1/2, 1/2)` and ratio `1/4` sends the point `(1, 1)` to
`(3/4, 3/4)`, and the chart of centre `(i, 2)` and ratio `3` sends `(1 + i, -1)` to
`(3 + 4i, -1)`. -/
theorem boxChart_values :
    boxChart (1 / 2) (1 / 2) (1 / 4) (1, 1) = (3 / 4, 3 / 4) ∧
      boxChart Complex.I 2 3 (1 + Complex.I, -1) = (3 + 4 * Complex.I, -1) := by
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · simp only [boxChart]
    push_cast
    ring
  · simp only [boxChart]
    norm_num
  · simp only [boxChart]
    push_cast
    ring
  · simp only [boxChart]
    norm_num

/-- The bottom edges of the bands of a braid picture are the `m` standard slots of the real
axis at the height `lo`, whatever the braid: the band `j` starts on the segment from
`(4j + 1) / 4m - 1/2` to `(4j + 2) / 4m - 1/2`, run from left to right. -/
theorem bottomEdge_mem_braidPicture {m : ℕ} (β : GeometricBraid m) (lo hi : ℝ) (j : Fin m) :
    ((fun u : I => ((((4 * (j : ℝ) + 1 + u) / (4 * m) - 1 / 2 : ℝ) : ℂ), lo)), false) ∈
      braidPicture β lo hi := by
  refine mem_iUnion.2 ⟨j, ContinuousMap.const I 0, ContinuousMap.id I, fun _ _ _ => le_rfl,
    monotone_id, ?_⟩
  refine Prod.ext (funext fun u => Prod.ext (Complex.ext ?_ ?_) ?_) rfl
  · simp only [Complex.ofReal_re, ContinuousMap.const_apply, Path.source, ContinuousMap.id_apply]
    rfl
  · simp only [Complex.ofReal_im, ContinuousMap.const_apply, Path.source]
    exact (zero_div _).symm
  · simp only [ContinuousMap.const_apply, Icc.coe_zero, mul_zero, add_zero]

/-- The top edges of the bands of a braid picture are standard slots at the height `hi`: the
band `j` ends in the slot of the place to which the braid carries the strand `j`. -/
theorem topEdge_mem_braidPicture {m : ℕ} (β : GeometricBraid m) (lo hi : ℝ) (j : Fin m) :
    ((fun u : I => ((((4 * ((β.perm j : Fin m) : ℝ) + 1 + u) / (4 * m) - 1 / 2 : ℝ) : ℂ), hi)),
      false) ∈ braidPicture β lo hi := by
  refine mem_iUnion.2 ⟨j, ContinuousMap.const I 1, ContinuousMap.id I, fun _ _ _ => le_rfl,
    monotone_id, ?_⟩
  refine Prod.ext (funext fun u => Prod.ext (Complex.ext ?_ ?_) ?_) rfl
  · simp only [Complex.ofReal_re, ContinuousMap.const_apply, Path.target, ContinuousMap.id_apply]
    rfl
  · simp only [Complex.ofReal_im, ContinuousMap.const_apply, Path.target]
    exact (zero_div _).symm
  · simp only [ContinuousMap.const_apply, Icc.coe_one, mul_one, add_sub_cancel]

/-- In the picture of the trivial braid the core of the band `j` is the vertical segment over
the middle of its slot, run upwards from the height `lo` to the height `hi`. -/
theorem core_mem_braidPicture_refl (m : ℕ) (lo hi : ℝ) (j : Fin m) :
    ((fun u : I => ((((4 * (j : ℝ) + 3 / 2) / (4 * m) - 1 / 2 : ℝ) : ℂ), lo + (hi - lo) * u)),
      false) ∈ braidPicture (.refl m) lo hi := by
  refine mem_iUnion.2 ⟨j, ContinuousMap.id I, ContinuousMap.const I ⟨1 / 2, by norm_num⟩,
    monotone_id, fun _ _ _ => le_rfl, ?_⟩
  refine Prod.ext (funext fun u => Prod.ext (Complex.ext ?_ ?_) ?_) rfl
  · simp only [Complex.ofReal_re, GeometricBraid.refl, ContinuousMap.const_apply]
    show _ = (4 * (j : ℝ) + 1 + 1 / 2) / (4 * m) - 1 / 2
    ring
  · simp only [Complex.ofReal_im, GeometricBraid.refl]
    exact (zero_div _).symm
  · simp only [ContinuousMap.id_apply]

/-- A braid picture lies between the heights `lo` and `hi`, and it has no coupon. -/
theorem height_mem_of_mem_braidPicture {m : ℕ} (β : GeometricBraid m) {lo hi : ℝ} (h : lo ≤ hi)
    {q : (I → ℂ × ℝ) × Bool} (hq : q ∈ braidPicture β lo hi) :
    (∀ u, (q.1 u).2 ∈ Icc lo hi) ∧ q.2 = false := by
  obtain ⟨j, t, s, -, -, rfl⟩ := mem_iUnion.1 hq
  refine ⟨fun u => ⟨?_, ?_⟩, rfl⟩
  · have := (t u).2.1
    show lo ≤ lo + (hi - lo) * (t u : ℝ)
    nlinarith
  · have := (t u).2.2
    show lo + (hi - lo) * (t u : ℝ) ≤ hi
    nlinarith

/-- The picture of the trivial braid lies in the real plane, every point in one of the `m`
slots `[(4j + 1) / 4m - 1/2, (4j + 2) / 4m - 1/2]`. -/
theorem re_mem_of_mem_braidPicture_refl {m : ℕ} {lo hi : ℝ} {q : (I → ℂ × ℝ) × Bool}
    (hq : q ∈ braidPicture (.refl m) lo hi) (u : I) :
    (q.1 u).1.im = 0 ∧ ∃ j : Fin m, (q.1 u).1.re ∈
      Icc ((4 * (j : ℝ) + 1) / (4 * m) - 1 / 2) ((4 * (j : ℝ) + 2) / (4 * m) - 1 / 2) := by
  obtain ⟨j, t, s, -, -, rfl⟩ := mem_iUnion.1 hq
  have hm : (0 : ℝ) < 4 * m := by
    have : 0 < m := j.pos
    positivity
  refine ⟨zero_div _, j, ?_, ?_⟩
  · have h0 := (s u).2.1
    show _ ≤ (4 * (j : ℝ) + 1 + (s u : ℝ)) / (4 * m) - 1 / 2
    have := div_le_div_of_nonneg_right
      (show 4 * (j : ℝ) + 1 ≤ 4 * (j : ℝ) + 1 + (s u : ℝ) by linarith) hm.le
    linarith
  · have h1 := (s u).2.2
    show (4 * (j : ℝ) + 1 + (s u : ℝ)) / (4 * m) - 1 / 2 ≤ _
    have := div_le_div_of_nonneg_right
      (show 4 * (j : ℝ) + 1 + (s u : ℝ) ≤ 4 * (j : ℝ) + 2 by linarith) hm.le
    linarith

/-- The picture of the trivial braid between the heights `-1` and `1` lies in the standard
box. -/
theorem mem_stdBox_of_mem_braidPicture_refl {m : ℕ} {q : (I → ℂ × ℝ) × Bool}
    (hq : q ∈ braidPicture (.refl m) (-1) 1) (u : I) : q.1 u ∈ stdBox := by
  obtain ⟨h0, j, h1, h2⟩ := re_mem_of_mem_braidPicture_refl hq u
  have h3 := (height_mem_of_mem_braidPicture _ (by norm_num) hq).1 u
  have hm : (0 : ℝ) < 4 * m := by
    have : 0 < m := j.pos
    positivity
  have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  refine ⟨abs_le.2 ⟨?_, ?_⟩, by rw [h0, abs_zero]; exact zero_le_one, abs_le.2 ⟨h3.1, h3.2⟩⟩
  · have : (0 : ℝ) ≤ (4 * (j : ℝ) + 1) / (4 * m) := by positivity
    linarith
  · have : (4 * (j : ℝ) + 2) / (4 * m) ≤ 1 := by
      rw [div_le_one hm]
      linarith
    linarith

/-- The picture of the braid without strands is empty. -/
theorem braidPicture_refl_zero (lo hi : ℝ) : braidPicture (.refl 0) lo hi = ∅ :=
  eq_empty_of_forall_notMem fun _ hq => (mem_iUnion.1 hq).elim fun j _ => j.elim0

/-- In the picture of the positive crossing of two bands, the band that moves from the left slot
to the right slot passes on the side of the negative imaginary parts: its core is the arc
`u ↦ ((4u + 3/2) / 8 - 1/2 - (u (1 - u) / 2) i, lo + (hi - lo) u)`. -/
theorem core_mem_braidPicture_generator (lo hi : ℝ) :
    ((fun u : I => ((⟨(4 * (u : ℝ) + 3 / 2) / 8 - 1 / 2, -((u : ℝ) * (1 - u)) / 2⟩ : ℂ),
      lo + (hi - lo) * u)), false) ∈
      braidPicture (.generator (n := 2) ⟨0, by decide⟩ true) lo hi := by
  refine mem_iUnion.2 ⟨0, ContinuousMap.id I, ContinuousMap.const I ⟨1 / 2, by norm_num⟩,
    monotone_id, fun _ _ _ => le_rfl, ?_⟩
  have hs : ∀ t : I, (GeometricBraid.generator (n := 2) ⟨0, by decide⟩ true).strand 0 t =
      ((t : ℝ), -((t : ℝ) * (1 - t))) := fun t => by
    refine (GeometricBraid.generatorStrand_apply _ _ _ _).trans (Prod.ext ?_ ?_)
    · simp [GeometricBraid.generatorShift]
    · simp [GeometricBraid.generatorShift]
  refine Prod.ext (funext fun u => Prod.ext (Complex.ext ?_ ?_) rfl) rfl
  · simp only [hs, ContinuousMap.id_apply, ContinuousMap.const_apply]
    norm_num
    ring
  · simp only [hs, ContinuousMap.id_apply]
    norm_num

/-- In the picture of the negative crossing the band that moves from the left slot to the right
slot does not pass on the side of the negative imaginary parts: the core arc of the positive
crossing is not a flag of the negative one. -/
theorem core_notMem_braidPicture_generator {lo hi : ℝ} (h : lo ≠ hi) :
    ((fun u : I => ((⟨(4 * (u : ℝ) + 3 / 2) / 8 - 1 / 2, -((u : ℝ) * (1 - u)) / 2⟩ : ℂ),
      lo + (hi - lo) * u)), false) ∉
      braidPicture (.generator (n := 2) ⟨0, by decide⟩ false) lo hi := by
  intro hq
  obtain ⟨j, t, s, -, -, heq⟩ := mem_iUnion.1 hq
  have hpt : ∀ u : I, ((⟨(4 * (u : ℝ) + 3 / 2) / 8 - 1 / 2, -((u : ℝ) * (1 - u)) / 2⟩ : ℂ),
      lo + (hi - lo) * (u : ℝ)) = _ := fun u => congrFun (congrArg Prod.fst heq) u
  have ht : ∀ u : I, (t u : ℝ) = u := fun u => by
    have h2 : lo + (hi - lo) * (u : ℝ) = lo + (hi - lo) * (t u : ℝ) := congrArg Prod.snd (hpt u)
    have h3 : (hi - lo) * ((t u : ℝ) - u) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (sub_eq_zero.1 h4).symm h
    · linarith
  have hs : ∀ (j : Fin 2) (t : I),
      (GeometricBraid.generator (n := 2) ⟨0, by decide⟩ false).strand j t =
        ((j : ℝ) + t * GeometricBraid.generatorShift 0 j,
          1 * ((t : ℝ) * (1 - t)) * GeometricBraid.generatorShift 0 j) := fun j t =>
    GeometricBraid.generatorStrand_apply _ _ _ _
  fin_cases j
  · have h2 := congrArg (fun z : ℂ × ℝ => z.1.im) (hpt ⟨1 / 2, by norm_num⟩)
    simp only [hs, ht, GeometricBraid.generatorShift] at h2
    norm_num at h2
  · have h2 := congrArg (fun z : ℂ × ℝ => z.1.re) (hpt 0)
    have h3 := (s 0).2.1
    simp only [hs, ht, GeometricBraid.generatorShift] at h2
    norm_num at h2
    linarith

/-- The untwisted band is the picture of one straight strand: the twist picture with no turn
is the picture of the trivial braid on one strand between the heights `-1` and `1`. -/
theorem twistPicture_zero : twistPicture 0 = braidPicture (.refl 1) (-1) 1 := by
  have hf : ∀ p : I × I,
      ((-1 / 8 + ((((p.2 : ℝ) - 1 / 2) / 4 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * ((0 : ℤ) : ℂ) * (p.1 : ℝ) * Complex.I), 2 * (p.1 : ℝ) - 1) :
          ℂ × ℝ) =
      ((⟨(4 * (((GeometricBraid.refl 1).strand 0) p.1).1 + 1 + p.2) / (4 * (1 : ℕ)) - 1 / 2,
        (((GeometricBraid.refl 1).strand 0) p.1).2 / (1 : ℕ)⟩ : ℂ),
          -1 + (1 - (-1)) * (p.1 : ℝ)) := by
    intro p
    have hr : ((GeometricBraid.refl 1).strand 0) p.1 = (0, 0) :=
      Prod.ext (by show (((0 : Fin 1) : ℕ) : ℝ) = 0; norm_num) rfl
    rw [hr]
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp
      ring
    · simp
    · simp only
      ring
  rw [braidPicture, ← iSup_eq_iUnion, iSup_unique, twistPicture]
  exact congrArg (fun f => pieceFlags f false) (funext hf)

/-- The core of the twisted band is the vertical segment over the point `-1/8`, run upwards from
the height `-1` to the height `1`, whatever the number of turns. -/
theorem core_mem_twistPicture (ε : ℤ) :
    ((fun u : I => ((-1 / 8 : ℂ), 2 * (u : ℝ) - 1)), false) ∈ twistPicture ε := by
  refine ⟨ContinuousMap.id I, ContinuousMap.const I ⟨1 / 2, by norm_num⟩, monotone_id,
    fun _ _ _ => le_rfl, ?_⟩
  refine Prod.ext (funext fun u => Prod.ext ?_ rfl) rfl
  simp

/-- The twisted band starts on the slot of the straight strand: its bottom edge is the segment
from `-1/4` to `0` of the real axis at the height `-1`, run from left to right. -/
theorem bottomEdge_mem_twistPicture (ε : ℤ) :
    ((fun u : I => (((((u : ℝ) - 1) / 4 : ℝ) : ℂ), (-1 : ℝ))), false) ∈ twistPicture ε := by
  refine ⟨ContinuousMap.const I 0, ContinuousMap.id I, fun _ _ _ => le_rfl, monotone_id, ?_⟩
  refine Prod.ext (funext fun u => Prod.ext ?_ ?_) rfl
  · simp only [ContinuousMap.const_apply, Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, ContinuousMap.id_apply]
    push_cast
    ring
  · simp

/-- After a whole number of turns the twisted band ends on the slot of the straight strand:
its top edge is the segment from `-1/4` to `0` of the real axis at the height `1`, run from left
to right. -/
theorem topEdge_mem_twistPicture (ε : ℤ) :
    ((fun u : I => (((((u : ℝ) - 1) / 4 : ℝ) : ℂ), (1 : ℝ))), false) ∈ twistPicture ε := by
  refine ⟨ContinuousMap.const I 1, ContinuousMap.id I, fun _ _ _ => le_rfl, monotone_id, ?_⟩
  have he : Complex.exp (2 * Real.pi * (ε : ℂ) * ((1 : I) : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I ε]
    congr 1
    push_cast
    ring
  refine Prod.ext (funext fun u => Prod.ext ?_ ?_) rfl
  · simp only [ContinuousMap.const_apply, he, mul_one, ContinuousMap.id_apply]
    push_cast
    ring
  · simp only [ContinuousMap.const_apply, Icc.coe_one]
    norm_num

/-- The positive twist turns the band counterclockwise as the height grows: a quarter of the way
up, at the height `-1/2`, its cross-section is the vertical segment through `-1/8` from
`-1/8 - i/8` to `-1/8 + i/8`, run in the direction of `i`. -/
theorem quarter_mem_twistPicture_one :
    ((fun u : I => (-1 / 8 + ((((u : ℝ) - 1 / 2) / 4 : ℝ) : ℂ) * Complex.I, (-1 / 2 : ℝ))),
      false) ∈ twistPicture 1 := by
  refine ⟨ContinuousMap.const I ⟨1 / 4, by norm_num⟩, ContinuousMap.id I, fun _ _ _ => le_rfl,
    monotone_id, ?_⟩
  have he : Complex.exp (2 * Real.pi * ((1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) * Complex.I) =
      Complex.I := by
    have h : (2 * Real.pi * ((1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) * Complex.I : ℂ) =
        Real.pi / 2 * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  refine Prod.ext (funext fun u => Prod.ext ?_ ?_) rfl
  · simp only [ContinuousMap.const_apply, he, ContinuousMap.id_apply]
  · simp only [ContinuousMap.const_apply]
    norm_num

/-- The negative twist turns the band the other way: the cross-section of the positive twist at
the height `-1/2`, run in the direction of `i`, is not a flag of the negative twist. -/
theorem quarter_notMem_twistPicture_neg_one :
    ((fun u : I => (-1 / 8 + ((((u : ℝ) - 1 / 2) / 4 : ℝ) : ℂ) * Complex.I, (-1 / 2 : ℝ))),
      false) ∉ twistPicture (-1) := by
  rintro ⟨t, s, -, hs, heq⟩
  have hpt : ∀ u : I, ((-1 / 8 + ((((u : ℝ) - 1 / 2) / 4 : ℝ) : ℂ) * Complex.I, (-1 / 2 : ℝ)) :
      ℂ × ℝ) = _ := fun u => congrFun (congrArg Prod.fst heq) u
  have ht : ∀ u : I, (t u : ℝ) = 1 / 4 := fun u => by
    have h2 : (-1 / 2 : ℝ) = 2 * (t u : ℝ) - 1 := congrArg Prod.snd (hpt u)
    linarith
  have he : Complex.exp (2 * Real.pi * ((-1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) * Complex.I) =
      -Complex.I := by
    have h : (2 * Real.pi * ((-1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) * Complex.I : ℂ) =
        -Real.pi / 2 * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_neg_pi_div_two_mul_I]
  have key : ∀ u : I, (s u : ℝ) = 1 - u := fun u => by
    have h2 := congrArg (fun z : ℂ × ℝ => z.1.im) (hpt u)
    simp only [ht, he] at h2
    simp at h2
    linarith
  have h01 := hs (show (0 : I) ≤ 1 from zero_le_one)
  have h0 := key 0
  have h1 := key 1
  have h01' : (s 0 : ℝ) ≤ s 1 := h01
  rw [h0, h1] at h01'
  norm_num at h01'

/-- Half-way up, the positive twist has turned the band over: its cross-section at the height
`0` is the segment from `0` to `-1/4` of the real axis, run from right to left. -/
theorem half_mem_twistPicture_one :
    ((fun u : I => (((-(u : ℝ) / 4 : ℝ) : ℂ), (0 : ℝ))), false) ∈ twistPicture 1 := by
  refine ⟨ContinuousMap.const I ⟨1 / 2, by norm_num⟩, ContinuousMap.id I, fun _ _ _ => le_rfl,
    monotone_id, ?_⟩
  have he : Complex.exp (2 * Real.pi * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
    have h : (2 * Real.pi * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I : ℂ) =
        Real.pi * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_pi_mul_I]
  refine Prod.ext (funext fun u => Prod.ext ?_ ?_) rfl
  · simp only [ContinuousMap.const_apply, he, ContinuousMap.id_apply]
    push_cast
    ring
  · simp only [ContinuousMap.const_apply]
    norm_num

/-- The twisted band stays within the distance `1/8` of its core, between the heights `-1` and
`1`, and it has no coupon. -/
theorem dist_le_of_mem_twistPicture {ε : ℤ} {q : (I → ℂ × ℝ) × Bool} (hq : q ∈ twistPicture ε)
    (u : I) : ‖(q.1 u).1 + 1 / 8‖ ≤ 1 / 8 ∧ (q.1 u).2 ∈ Icc (-1 : ℝ) 1 ∧ q.2 = false := by
  obtain ⟨t, s, -, -, rfl⟩ := hq
  refine ⟨?_, ⟨?_, ?_⟩, rfl⟩
  · have he : ‖Complex.exp (2 * Real.pi * (ε : ℂ) * ((t u : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      have := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ε * (t u : ℝ))
      push_cast at this
      exact this
    have h0 := (s u).2.1
    have h1 := (s u).2.2
    show ‖(-1 / 8 + ((((s u : ℝ) - 1 / 2) / 4 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * (ε : ℂ) * ((t u : ℝ) : ℂ) * Complex.I) : ℂ) + 1 / 8‖ ≤ 1 / 8
    rw [neg_div, neg_add_cancel_comm, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith
  · have h0 := (t u).2.1
    show (-1 : ℝ) ≤ 2 * (t u : ℝ) - 1
    linarith
  · have h1 := (t u).2.2
    show 2 * (t u : ℝ) - 1 ≤ 1
    linarith

/-- The twist picture lies in the standard box. -/
theorem mem_stdBox_of_mem_twistPicture {ε : ℤ} {q : (I → ℂ × ℝ) × Bool} (hq : q ∈ twistPicture ε)
    (u : I) : q.1 u ∈ stdBox := by
  obtain ⟨h1, h2, -⟩ := dist_le_of_mem_twistPicture hq u
  have h3 : ‖(q.1 u).1‖ ≤ 1 / 4 := by
    have h4 := norm_sub_le ((q.1 u).1 + 1 / 8) (1 / 8 : ℂ)
    rw [add_sub_cancel_right] at h4
    have h8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
    linarith
  exact ⟨(Complex.abs_re_le_norm _).trans (by linarith),
    (Complex.abs_im_le_norm _).trans (by linarith), abs_le.2 ⟨h2.1, h2.2⟩⟩

/-- The core of the circle picture is the circle of radius `3/8` about the origin at the height
`0`, run once counterclockwise. -/
theorem core_mem_circlePicture :
    ((fun u : I => ((3 / 8 : ℂ) * Complex.exp (2 * Real.pi * (u : ℝ) * Complex.I), (0 : ℝ))),
      false) ∈ circlePicture := by
  refine ⟨⟨fun u : I => 2 * Real.pi * (u : ℝ), by fun_prop⟩,
    ContinuousMap.const I ⟨1 / 2, by norm_num⟩, fun a b hab => ?_, fun _ _ _ => le_rfl, ?_⟩
  · exact mul_le_mul_of_nonneg_left hab (by positivity)
  · refine Prod.ext (funext fun u => Prod.ext ?_ rfl) rfl
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply]
    push_cast
    ring_nf

/-- The band of the circle picture is the flat annulus between the radii `1/4` and `1/2`: the
radial segment of the real axis from `1/4` to `1/2`, run outwards, is one of its flags. -/
theorem radius_mem_circlePicture :
    ((fun u : I => ((((1 + (u : ℝ)) / 4 : ℝ) : ℂ), (0 : ℝ))), false) ∈ circlePicture := by
  refine ⟨ContinuousMap.const I 0, ContinuousMap.id I, fun _ _ _ => le_rfl, monotone_id, ?_⟩
  refine Prod.ext (funext fun u => Prod.ext ?_ rfl) rfl
  simp only [ContinuousMap.const_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    ContinuousMap.id_apply]

/-- The circle picture lies at the height `0`, between the circles of radii `1/4` and `1/2`
about the origin, and it has no coupon. -/
theorem norm_mem_of_mem_circlePicture {q : (I → ℂ × ℝ) × Bool} (hq : q ∈ circlePicture) (u : I) :
    (q.1 u).2 = 0 ∧ ‖(q.1 u).1‖ ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ q.2 = false := by
  obtain ⟨θ, s, -, -, rfl⟩ := hq
  have h0 := (s u).2.1
  have h1 := (s u).2.2
  refine ⟨rfl, ?_, rfl⟩
  show ‖((((1 + (s u : ℝ)) / 4 : ℝ) : ℂ) * Complex.exp ((θ u : ℝ) * Complex.I) : ℂ)‖ ∈ _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
  constructor <;> linarith

/-- The circle picture lies in the standard box. -/
theorem mem_stdBox_of_mem_circlePicture {q : (I → ℂ × ℝ) × Bool} (hq : q ∈ circlePicture)
    (u : I) : q.1 u ∈ stdBox := by
  obtain ⟨h1, h2, -⟩ := norm_mem_of_mem_circlePicture hq u
  exact ⟨(Complex.abs_re_le_norm _).trans (by linarith [h2.2]),
    (Complex.abs_im_le_norm _).trans (by linarith [h2.2]), by rw [h1, abs_zero]; exact zero_le_one⟩

/-- The circle of the picture is oriented: its core run clockwise is not one of its flags. -/
theorem clockwise_notMem_circlePicture :
    ((fun u : I => ((3 / 8 : ℂ) * Complex.exp (-(2 * Real.pi * (u : ℝ)) * Complex.I), (0 : ℝ))),
      false) ∉ circlePicture := by
  rintro ⟨θ, s, hθ, -, heq⟩
  have hpt : ∀ u : I, (3 / 8 : ℂ) * Complex.exp (-(2 * Real.pi * (u : ℝ)) * Complex.I) =
      ((((1 + (s u : ℝ)) / 4 : ℝ) : ℂ) * Complex.exp ((θ u : ℝ) * Complex.I) : ℂ) := fun u =>
    congrArg Prod.fst (congrFun (congrArg Prod.fst heq) u)
  have hs : ∀ u : I, ((1 + (s u : ℝ)) / 4 : ℝ) = 3 / 8 := fun u => by
    have h2 := congrArg norm (hpt u)
    have h0 := (s u).2.1
    have h3 : ‖Complex.exp (-(2 * Real.pi * (u : ℝ)) * Complex.I)‖ = 1 := by
      have := Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * (u : ℝ)))
      push_cast at this
      exact this
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, h3, mul_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h2
    rw [← h2]
    norm_num
  have hexp : ∀ u : I, Complex.exp (((θ u + 2 * Real.pi * (u : ℝ) : ℝ) : ℂ) * Complex.I) = 1 :=
    fun u => by
    have h2 := hpt u
    rw [hs u] at h2
    have h3 : Complex.exp (-(2 * Real.pi * (u : ℝ)) * Complex.I) =
        Complex.exp ((θ u : ℝ) * Complex.I) := by
      have h4 : ((3 / 8 : ℝ) : ℂ) ≠ 0 := by norm_num
      refine mul_left_cancel₀ h4 ?_
      rw [← h2]
      push_cast
      ring
    have h5 : (((θ u + 2 * Real.pi * (u : ℝ) : ℝ) : ℂ) * Complex.I) =
        (θ u : ℝ) * Complex.I - -(2 * Real.pi * (u : ℝ)) * Complex.I := by
      push_cast
      ring
    rw [h5, Complex.exp_sub, h3, div_self (Complex.exp_ne_zero _)]
  have hcont : Continuous fun u : I => θ u + 2 * Real.pi * (u : ℝ) := by fun_prop
  have hle : θ 0 + 2 * Real.pi * ((0 : I) : ℝ) + Real.pi ≤ θ 1 + 2 * Real.pi * ((1 : I) : ℝ) := by
    have := hθ (show (0 : I) ≤ 1 from zero_le_one)
    have hpi := Real.pi_pos
    simp only [Icc.coe_zero, Icc.coe_one]
    linarith
  obtain ⟨u, hu⟩ := intermediate_value_univ (0 : I) 1 hcont
    ⟨le_add_of_nonneg_right Real.pi_pos.le, hle⟩
  have h6 := hexp u
  have h7 := hexp 0
  simp only at hu
  rw [hu] at h6
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, h7, Complex.exp_pi_mul_I] at h6
  norm_num at h6

/-- The side of the lower coupon of the cut picture on which the bands from below end is the
segment from `-1/2` to `1/2` of the real axis at the height `-1/4`, run from left to right. -/
theorem lowerSide_mem_couponCutPicture (N : ℕ) :
    ((fun u : I => ((((u : ℝ) - 1 / 2 : ℝ) : ℂ), (-1 / 4 : ℝ))), true) ∈ couponCutPicture N := by
  refine Or.inl (Or.inl (Or.inl ⟨ContinuousMap.id I, ContinuousMap.const I 0, monotone_id,
    fun _ _ _ => le_rfl, ?_⟩))
  refine Prod.ext (funext fun u => Prod.ext rfl ?_) rfl
  simp only [ContinuousMap.const_apply, Icc.coe_zero, zero_div, add_zero]

/-- The side of the upper coupon of the cut picture from which the bands above start is the
segment from `-1/2` to `1/2` of the real axis at the height `1/4`, run from left to right. -/
theorem upperSide_mem_couponCutPicture (N : ℕ) :
    ((fun u : I => ((((u : ℝ) - 1 / 2 : ℝ) : ℂ), (1 / 4 : ℝ))), true) ∈ couponCutPicture N := by
  refine Or.inl (Or.inl (Or.inr ⟨ContinuousMap.id I, ContinuousMap.const I 0, monotone_id,
    fun _ _ _ => le_rfl, ?_⟩))
  refine Prod.ext (funext fun u => Prod.ext rfl ?_) rfl
  simp only [ContinuousMap.const_apply, Icc.coe_zero, zero_div, sub_zero]

/-- The lower coupon of the cut picture rises from its side of attachment: the vertical segment
over the origin from the height `-1/4` to the height `-1/8`, run upwards, is one of its
flags. -/
theorem lowerAxis_mem_couponCutPicture (N : ℕ) :
    ((fun u : I => ((0 : ℂ), -1 / 4 + (u : ℝ) / 8)), true) ∈ couponCutPicture N := by
  refine Or.inl (Or.inl (Or.inl ⟨ContinuousMap.const I ⟨1 / 2, by norm_num⟩, ContinuousMap.id I,
    fun _ _ _ => le_rfl, monotone_id, ?_⟩))
  refine Prod.ext (funext fun u => Prod.ext ?_ rfl) rfl
  simp only [ContinuousMap.const_apply, sub_self, Complex.ofReal_zero]

/-- The upper coupon of the cut picture is the lower one turned over: it descends from its side
of attachment, the vertical segment over the origin from the height `1/4` to the height `1/8`,
run downwards, being one of its flags. -/
theorem upperAxis_mem_couponCutPicture (N : ℕ) :
    ((fun u : I => ((0 : ℂ), 1 / 4 - (u : ℝ) / 8)), true) ∈ couponCutPicture N := by
  refine Or.inl (Or.inl (Or.inr ⟨ContinuousMap.const I ⟨1 / 2, by norm_num⟩, ContinuousMap.id I,
    fun _ _ _ => le_rfl, monotone_id, ?_⟩))
  refine Prod.ext (funext fun u => Prod.ext ?_ rfl) rfl
  simp only [ContinuousMap.const_apply, sub_self, Complex.ofReal_zero]

/-- The heights of the cut picture: a coupon flag lies between the heights `-1/4` and `-1/8` or
between `1/8` and `1/4`, a band flag between `-1` and `-1/4` or between `1/4` and `1`. -/
theorem height_mem_of_mem_couponCutPicture {N : ℕ} {q : (I → ℂ × ℝ) × Bool}
    (hq : q ∈ couponCutPicture N) :
    (q.2 = true ∧ ((∀ u, (q.1 u).2 ∈ Icc (-1 / 4 : ℝ) (-1 / 8)) ∨
        ∀ u, (q.1 u).2 ∈ Icc (1 / 8 : ℝ) (1 / 4))) ∨
      (q.2 = false ∧ ((∀ u, (q.1 u).2 ∈ Icc (-1 : ℝ) (-1 / 4)) ∨
        ∀ u, (q.1 u).2 ∈ Icc (1 / 4 : ℝ) 1)) := by
  rcases hq with ((⟨t, s, -, -, rfl⟩ | ⟨t, s, -, -, rfl⟩) | hq) | hq
  · refine Or.inl ⟨rfl, Or.inl fun u => ?_⟩
    have h0 := (s u).2.1
    have h1 := (s u).2.2
    constructor
    · show (-1 / 4 : ℝ) ≤ -1 / 4 + (s u : ℝ) / 8
      linarith
    · show (-1 / 4 : ℝ) + (s u : ℝ) / 8 ≤ -1 / 8
      linarith
  · refine Or.inl ⟨rfl, Or.inr fun u => ?_⟩
    have h0 := (s u).2.1
    have h1 := (s u).2.2
    constructor
    · show (1 / 8 : ℝ) ≤ 1 / 4 - (s u : ℝ) / 8
      linarith
    · show (1 / 4 : ℝ) - (s u : ℝ) / 8 ≤ 1 / 4
      linarith
  · obtain ⟨j, t, s, -, -, rfl⟩ := mem_iUnion.1 hq
    refine Or.inr ⟨rfl, Or.inl fun u => ?_⟩
    have h0 := (t u).2.1
    have h1 := (t u).2.2
    constructor
    · show (-1 : ℝ) ≤ -1 + (-1 / 4 - -1) * (t u : ℝ)
      linarith
    · show (-1 : ℝ) + (-1 / 4 - -1) * (t u : ℝ) ≤ -1 / 4
      linarith
  · obtain ⟨j, t, s, -, -, rfl⟩ := mem_iUnion.1 hq
    refine Or.inr ⟨rfl, Or.inr fun u => ?_⟩
    have h0 := (t u).2.1
    have h1 := (t u).2.2
    constructor
    · show (1 / 4 : ℝ) ≤ 1 / 4 + (1 - 1 / 4) * (t u : ℝ)
      linarith
    · show (1 / 4 : ℝ) + (1 - 1 / 4) * (t u : ℝ) ≤ 1
      linarith

/-- The strands are cut between the two coupons: no point of the cut picture has its height
strictly between `-1/8` and `1/8`. -/
theorem height_notMem_of_mem_couponCutPicture {N : ℕ} {q : (I → ℂ × ℝ) × Bool}
    (hq : q ∈ couponCutPicture N) (u : I) : (q.1 u).2 ∉ Ioo (-1 / 8 : ℝ) (1 / 8) := by
  intro ⟨h1, h2⟩
  rcases height_mem_of_mem_couponCutPicture hq with ⟨-, h | h⟩ | ⟨-, h | h⟩
  · linarith [(h u).2]
  · linarith [(h u).1]
  · linarith [(h u).2]
  · linarith [(h u).1]

/-- The upward vertical segment over the origin from the height `1/8` to the height `1/4` is
not a flag of the cut picture: the upper coupon is run downwards from its side of
attachment. -/
theorem upward_notMem_couponCutPicture (N : ℕ) :
    ((fun u : I => ((0 : ℂ), 1 / 8 + (u : ℝ) / 8)), true) ∉ couponCutPicture N := by
  rintro (((⟨t, s, -, hs, heq⟩ | ⟨t, s, -, hs, heq⟩) | hq) | hq)
  · have h2 : (1 / 8 : ℝ) + ((0 : I) : ℝ) / 8 = -1 / 4 + (s 0 : ℝ) / 8 :=
      congrArg Prod.snd (congrFun (congrArg Prod.fst heq) 0)
    have h0 := (s 0).2.2
    rw [Icc.coe_zero] at h2
    linarith
  · have key : ∀ u : I, (s u : ℝ) = 1 - u := fun u => by
      have h2 : (1 / 8 : ℝ) + (u : ℝ) / 8 = 1 / 4 - (s u : ℝ) / 8 :=
        congrArg Prod.snd (congrFun (congrArg Prod.fst heq) u)
      linarith
    have h01 : (s 0 : ℝ) ≤ s 1 := hs (show (0 : I) ≤ 1 from zero_le_one)
    rw [key 0, key 1] at h01
    norm_num at h01
  · obtain ⟨j, t, s, -, -, heq⟩ := mem_iUnion.1 hq
    exact Bool.noConfusion (congrArg Prod.snd heq)
  · obtain ⟨j, t, s, -, -, heq⟩ := mem_iUnion.1 hq
    exact Bool.noConfusion (congrArg Prod.snd heq)

/-- Without strands the cut picture consists of the two coupons alone. -/
theorem eq_true_of_mem_couponCutPicture_zero {q : (I → ℂ × ℝ) × Bool}
    (hq : q ∈ couponCutPicture 0) : q.2 = true := by
  rcases hq with ((⟨t, s, -, -, rfl⟩ | ⟨t, s, -, -, rfl⟩) | hq) | hq
  · rfl
  · rfl
  · obtain ⟨j, -⟩ := mem_iUnion.1 hq
    exact j.elim0
  · obtain ⟨j, -⟩ := mem_iUnion.1 hq
    exact j.elim0

/-- The slot `j` of a coupon with `N` slots is the part from `(4j + 1) / 4N` to `(4j + 2) / 4N`
of its side of attachment. -/
theorem coe_couponSlot {N : ℕ} (j : Fin N) (u : I) :
    (couponSlot N j u : ℝ) = (4 * (j : ℝ) + 1 + u) / (4 * N) := by
  have hN : (0 : ℝ) < 4 * N := by
    have : 0 < N := j.pos
    positivity
  have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have h0 := u.2.1
  have h1 := u.2.2
  have hmem : (4 * (j : ℝ) + 1 + u) / (4 * N) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hN]; linarith⟩
  rw [couponSlot, projIcc_of_mem zero_le_one hmem]

/-- The lower bands of the cut picture end on the lower coupon in its slots: the segment of the
slot `j` at the height `-1/4` is the upper edge of the lower band `j` and a part of the side of
attachment of the lower coupon. -/
theorem lowerSlot_mem_couponCutPicture {N : ℕ} (j : Fin N) :
    ((fun u : I => ((((4 * (j : ℝ) + 1 + u) / (4 * N) - 1 / 2 : ℝ) : ℂ), (-1 / 4 : ℝ))), false) ∈
        couponCutPicture N ∧
      ((fun u : I => ((((couponSlot N j u : ℝ) - 1 / 2 : ℝ) : ℂ), (-1 / 4 : ℝ))), true) ∈
        couponCutPicture N := by
  refine ⟨Or.inl (Or.inr (topEdge_mem_braidPicture (.refl N) (-1) (-1 / 4) j)), ?_⟩
  refine Or.inl (Or.inl (Or.inl ⟨⟨fun u => couponSlot N j u, ?_⟩, ContinuousMap.const I 0, ?_,
    fun _ _ _ => le_rfl, ?_⟩))
  · exact continuous_projIcc.comp (by fun_prop)
  · intro a b hab
    refine monotone_projIcc zero_le_one ?_
    have : (0 : ℝ) ≤ 4 * N := by positivity
    exact div_le_div_of_nonneg_right (by simpa using hab) this
  · refine Prod.ext (funext fun u => Prod.ext rfl ?_) rfl
    simp only [ContinuousMap.const_apply, Icc.coe_zero, zero_div, add_zero]

/-- The upper bands of the cut picture start on the upper coupon in its slots: the segment of
the slot `j` at the height `1/4` is the lower edge of the upper band `j` and a part of the side
of attachment of the upper coupon. -/
theorem upperSlot_mem_couponCutPicture {N : ℕ} (j : Fin N) :
    ((fun u : I => ((((4 * (j : ℝ) + 1 + u) / (4 * N) - 1 / 2 : ℝ) : ℂ), (1 / 4 : ℝ))), false) ∈
        couponCutPicture N ∧
      ((fun u : I => ((((couponSlot N j u : ℝ) - 1 / 2 : ℝ) : ℂ), (1 / 4 : ℝ))), true) ∈
        couponCutPicture N := by
  refine ⟨Or.inr (bottomEdge_mem_braidPicture (.refl N) (1 / 4) 1 j), ?_⟩
  refine Or.inl (Or.inl (Or.inr ⟨⟨fun u => couponSlot N j u, ?_⟩, ContinuousMap.const I 0, ?_,
    fun _ _ _ => le_rfl, ?_⟩))
  · exact continuous_projIcc.comp (by fun_prop)
  · intro a b hab
    refine monotone_projIcc zero_le_one ?_
    have : (0 : ℝ) ≤ 4 * N := by positivity
    exact div_le_div_of_nonneg_right (by simpa using hab) this
  · refine Prod.ext (funext fun u => Prod.ext rfl ?_) rfl
    simp only [ContinuousMap.const_apply, Icc.coe_zero, zero_div, sub_zero]

/-- The cut picture lies in the standard box. -/
theorem mem_stdBox_of_mem_couponCutPicture {N : ℕ} {q : (I → ℂ × ℝ) × Bool}
    (hq : q ∈ couponCutPicture N) (u : I) : q.1 u ∈ stdBox := by
  have hh : |(q.1 u).2| ≤ 1 := by
    rcases height_mem_of_mem_couponCutPicture hq with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;>
      exact abs_le.2 ⟨by linarith [(h u).1], by linarith [(h u).2]⟩
  have hband : ∀ {lo hi : ℝ}, q ∈ braidPicture (.refl N) lo hi →
      |(q.1 u).1.re| ≤ 1 ∧ |(q.1 u).1.im| ≤ 1 := fun {lo hi} hq' => by
    obtain ⟨h0, j, h1, h2⟩ := re_mem_of_mem_braidPicture_refl hq' u
    have hN : (0 : ℝ) < 4 * N := by
      have : 0 < N := j.pos
      positivity
    have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
    have h3 : (0 : ℝ) ≤ (4 * (j : ℝ) + 1) / (4 * N) := by positivity
    have h4 : (4 * (j : ℝ) + 2) / (4 * N) ≤ 1 := by
      rw [div_le_one hN]
      linarith
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by rw [h0, abs_zero]; exact zero_le_one⟩
  have hcoupon : ∀ t : I, |(((t : ℝ) - 1 / 2 : ℝ) : ℂ).re| ≤ 1 ∧
      |(((t : ℝ) - 1 / 2 : ℝ) : ℂ).im| ≤ 1 := fun t => by
    rw [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, zero_le_one⟩
  rcases hq with ((⟨t, s, -, -, rfl⟩ | ⟨t, s, -, -, rfl⟩) | hq) | hq
  · exact ⟨(hcoupon (t u)).1, (hcoupon (t u)).2, hh⟩
  · exact ⟨(hcoupon (t u)).1, (hcoupon (t u)).2, hh⟩
  · exact ⟨(hband hq).1, (hband hq).2, hh⟩
  · exact ⟨(hband hq).1, (hband hq).2, hh⟩

end PictureSanity

/-!
## Special ribbon graphs

The empty graph, the circle at a given height and the vertical band over the object `1`, with
the flags, isotopies, stackings and local families they form.
-/

namespace GraphSanity

open Homfly Homfly.SpecialRibbonGraph FramedPointsSanity Set unitInterval

/-- The parameter space of one annulus. -/
abbrev OneAnnulus : Type := (Fin 0 × I × I) ⊕ (Fin 1 × Circle × I) ⊕ (Fin 0 × I × I)

/-- The parameter space of one band. -/
abbrev OneBand : Type := (Fin 1 × I × I) ⊕ (Fin 0 × Circle × I) ⊕ (Fin 0 × I × I)

/-- The flat annulus between the radii `1/12` and `1/6` at the height `h`, thickened in the
height by `δ`. -/
noncomputable def circleChart (h δ : ℝ) : C(Circle × ℝ × ℝ, ℂ × ℝ) :=
  ⟨fun p => ((((1 + p.2.1) / 12 : ℝ) : ℂ) * (p.1 : ℂ), h + δ * p.2.2), by fun_prop⟩

theorem circleChart_injOn (h : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    InjOn (circleChart h δ) (univ ×ˢ Icc (-1 / 2) (3 / 2) ×ˢ Icc (-1) 1) := by
  rintro ⟨z, s, r⟩ ⟨-, hs, -⟩ ⟨z', s', r'⟩ ⟨-, hs', -⟩ he
  have hr : r = r' := mul_left_cancel₀ hδ (add_left_cancel (congrArg Prod.snd he))
  have h1 : (((1 + s) / 12 : ℝ) : ℂ) * (z : ℂ) = (((1 + s') / 12 : ℝ) : ℂ) * (z' : ℂ) :=
    congrArg Prod.fst he
  have h2 := congrArg norm h1
  simp only [norm_mul, Circle.norm_coe, Complex.norm_real, mul_one, Real.norm_eq_abs] at h2
  rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith [hs'.1])] at h2
  have hs'' : s = s' := by linarith
  subst hs''
  have h3 : (((1 + s) / 12 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hs.1])
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ h3 h1)) (Prod.ext rfl hr)

/-- The angle and the radial parameter of a point of one annulus. -/
def annulusCoord : C(OneAnnulus, Circle × I) :=
  ⟨Sum.elim (fun b => b.1.elim0) (Sum.elim (fun a => a.2) fun c => c.1.elim0), by fun_prop⟩

/-- One annulus and nothing else: the circle at the height `h`. -/
noncomputable def circle (N : ℕ) (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) :
    SpecialRibbonGraph N .empty .empty where
  bands := 0
  annuli := 1
  coupons := 0
  toFun := ⟨fun z => circleChart h 1 ((annulusCoord z).1, (annulusCoord z).2, 0), by fun_prop⟩
  attach :=
    { toFun := fun q => q.1.elim0
      invFun := fun
        | .inl (.inl p) => absurd p.2 (Finset.notMem_empty _)
        | .inl (.inr p) => absurd p.2 (Finset.notMem_empty _)
        | .inr q => q.1.elim0
      left_inv := fun q => q.1.elim0
      right_inv := fun
        | .inl (.inl p) => absurd p.2 (Finset.notMem_empty _)
        | .inl (.inr p) => absurd p.2 (Finset.notMem_empty _)
        | .inr q => q.1.elim0 }
  attach_spec := fun b => b.elim0
  coupon_uniform := fun b => b.elim0
  injOn := by
    rintro (⟨b, -⟩ | ⟨a, z, s⟩ | ⟨c, -⟩) - (⟨b', -⟩ | ⟨a', z', s'⟩ | ⟨c', -⟩) - he
    all_goals first | exact b.elim0 | exact b'.elim0 | exact c.elim0 | exact c'.elim0 | skip
    have hm : ∀ (z : Circle) (s : I), (z, (s : ℝ), (0 : ℝ)) ∈
        (univ : Set Circle) ×ˢ Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Icc (-1 : ℝ) 1 := fun z s =>
      ⟨trivial, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, by norm_num, by norm_num⟩
    have h1 := circleChart_injOn h one_ne_zero (hm z s) (hm z' s') he
    simp only [Prod.mk.injEq, and_true] at h1
    rw [Subsingleton.elim a a', h1.1, Subtype.ext h1.2]
  mem := by
    rintro (⟨b, -⟩ | ⟨a, z, s⟩ | ⟨c, -⟩)
    · exact b.elim0
    · refine ⟨?_, Or.inl (by simpa [circleChart] using hh)⟩
      show ‖((((1 + (s : ℝ)) / 12 : ℝ) : ℂ) * (z : ℂ) : ℂ)‖ < 1
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [s.2.1])]
      linarith [s.2.2]
    · exact c.elim0
  tame := by
    refine ⟨⟨⟨fun y => circleChart h 1 ((annulusCoord y.1).1, (annulusCoord y.1).2, y.2),
        by fun_prop⟩, ?_, ?_⟩, fun b => b.elim0,
      fun a => ⟨circleChart h 1, fun z s => rfl, circleChart_injOn h one_ne_zero⟩,
      fun c => c.elim0⟩
    · rintro (⟨b, -⟩ | ⟨a, z, s⟩ | ⟨c, -⟩)
      · exact b.elim0
      · rfl
      · exact c.elim0
    · rintro ⟨⟨b, -⟩ | ⟨a, z, s⟩ | ⟨c, -⟩, r⟩ - ⟨⟨b', -⟩ | ⟨a', z', s'⟩ | ⟨c', -⟩, r'⟩ - he
      all_goals first | exact b.elim0 | exact b'.elim0 | exact c.elim0 | exact c'.elim0 | skip
      have hm : ∀ (z : Circle) (s : I) (r : Icc (-1 : ℝ) 1), (z, (s : ℝ), (r : ℝ)) ∈
          (univ : Set Circle) ×ˢ Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Icc (-1 : ℝ) 1 := fun z s r =>
        ⟨trivial, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, r.2⟩
      have h1 := circleChart_injOn h one_ne_zero (hm z s r) (hm z' s' r') he
      simp only [Prod.mk.injEq] at h1
      rw [Subsingleton.elim a a', h1.1, Subtype.ext h1.2.1, Subtype.ext h1.2.2]

/-- The vertical band of width `1/2` over the origin, thickened along the imaginary axis. -/
noncomputable def bandChart : C(ℝ × ℝ × ℝ, ℂ × ℝ) :=
  ⟨fun p => ((((p.2.1 - 1 / 2) * (1 / 2) : ℝ) : ℂ) + ((p.2.2 / 4 : ℝ) : ℂ) * Complex.I, p.1),
    by fun_prop⟩

theorem bandChart_injective : Function.Injective bandChart := by
  rintro ⟨t, s, r⟩ ⟨t', s', r'⟩ he
  have h1 := congrArg (fun q : ℂ × ℝ => q.1.re) he
  have h2 := congrArg (fun q : ℂ × ℝ => q.1.im) he
  have h3 : t = t' := congrArg Prod.snd he
  simp [bandChart] at h1 h2
  exact Prod.ext h3 (Prod.ext (by linarith) (by linarith))

/-- The parameters of a point of one band. -/
def bandCoord : C(OneBand, I × I) :=
  ⟨Sum.elim (fun b => b.2) (Sum.elim (fun a => a.1.elim0) fun c => c.1.elim0), by fun_prop⟩

/-- The identity of the object `1`: one vertical band running up from the origin at the
height `0` to the origin at the height `1`. -/
noncomputable def vertical (N : ℕ) : SpecialRibbonGraph N one one where
  bands := 1
  annuli := 0
  coupons := 0
  toFun := ⟨fun z => bandChart ((bandCoord z).1, (bandCoord z).2, 0), by fun_prop⟩
  attach :=
    { toFun := fun q => .inl (if q.2 then .inr ⟨0, Finset.mem_singleton_self 0⟩
        else .inl ⟨0, Finset.mem_singleton_self 0⟩)
      invFun := fun
        | .inl (.inl _) => (0, false)
        | .inl (.inr _) => (0, true)
        | .inr q => q.1.elim0
      left_inv := fun ⟨b, e⟩ => by cases e <;> simp [Subsingleton.elim b 0]
      right_inv := fun
        | .inl (.inl p) => by
          simp only [Bool.false_eq_true, if_false]
          exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Finset.mem_singleton.1 p.2).symm)
        | .inl (.inr p) => by
          simp only [if_true]
          exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Finset.mem_singleton.1 p.2).symm)
        | .inr q => q.1.elim0 }
  attach_spec := by
    intro b e
    cases e <;> refine ⟨by simp [one], 1 / 2, by norm_num, fun s => ?_⟩ <;>
      simp [bandChart, bandCoord, one]
  coupon_uniform := fun b b' e e' c => c.elim0
  injOn := by
    rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩) - (⟨b', t', s'⟩ | ⟨a', -⟩ | ⟨c', -⟩) - he
    all_goals first | exact a.elim0 | exact a'.elim0 | exact c.elim0 | exact c'.elim0 | skip
    have h1 := bandChart_injective he
    simp only [bandCoord, ContinuousMap.coe_mk, Sum.elim_inl, Prod.mk.injEq, and_true] at h1
    rw [Subsingleton.elim b b', Subtype.ext h1.1, Subtype.ext h1.2]
  mem := by
    rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩)
    · refine ⟨?_, ?_⟩
      · show ‖(((((s : ℝ) - 1 / 2) * (1 / 2) : ℝ) : ℂ) + ((0 / 4 : ℝ) : ℂ) * Complex.I)‖ < 1
        rw [zero_div, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
          Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [s.2.1, s.2.2]
      · rcases eq_or_lt_of_le t.2.1 with h0 | h0
        · exact Or.inr ⟨b, false, s, by rw [show t = 0 from Subtype.ext h0.symm]; rfl, rfl⟩
        rcases eq_or_lt_of_le t.2.2 with h1 | h1
        · exact Or.inr ⟨b, true, s, by rw [show t = 1 from Subtype.ext h1]; rfl, rfl⟩
        · exact Or.inl ⟨h0, h1⟩
    · exact a.elim0
    · exact c.elim0
  tame := by
    refine ⟨⟨⟨fun y => bandChart ((bandCoord y.1).1, (bandCoord y.1).2, y.2), by fun_prop⟩,
      fun _ => rfl, ?_⟩, fun b => ⟨bandChart, fun _ _ => rfl, bandChart_injective.injOn⟩,
      fun a => a.elim0, fun c => c.elim0⟩
    rintro ⟨⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩, r⟩ - ⟨⟨b', t', s'⟩ | ⟨a', -⟩ | ⟨c', -⟩, r'⟩ - he
    all_goals first | exact a.elim0 | exact a'.elim0 | exact c.elim0 | exact c'.elim0 | skip
    have h1 := bandChart_injective he
    simp only [bandCoord, ContinuousMap.coe_mk, Sum.elim_inl, Prod.mk.injEq] at h1
    rw [Subsingleton.elim b b', Subtype.ext h1.1, Subtype.ext h1.2.1, Subtype.ext h1.2.2]

/-- The identity of the negative of the object `1`: one vertical band running down from the
origin at the height `1` to the origin at the height `0`. -/
noncomputable def verticalDown (N : ℕ) : SpecialRibbonGraph N (-one) (-one) where
  bands := 1
  annuli := 0
  coupons := 0
  toFun := ⟨fun z => bandChart (1 - (bandCoord z).1, (bandCoord z).2, 0), by fun_prop⟩
  attach :=
    { toFun := fun q => .inl (if q.2 then .inl ⟨0, Finset.mem_singleton_self 0⟩
        else .inr ⟨0, Finset.mem_singleton_self 0⟩)
      invFun := fun
        | .inl (.inl _) => (0, true)
        | .inl (.inr _) => (0, false)
        | .inr q => q.1.elim0
      left_inv := fun ⟨b, e⟩ => by cases e <;> simp [Subsingleton.elim b 0]
      right_inv := fun
        | .inl (.inl p) => by
          simp only [if_true]
          exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Finset.mem_singleton.1 p.2).symm)
        | .inl (.inr p) => by
          simp only [Bool.false_eq_true, if_false]
          exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Finset.mem_singleton.1 p.2).symm)
        | .inr q => q.1.elim0 }
  attach_spec := by
    intro b e
    have hs : ∀ p, (-one).sign p = -1 := neg_one_spec.2.2
    have hd : ∀ p, (((-one).direction p : Circle) : ℂ) = 1 := neg_one_spec.2.1
    cases e <;> refine ⟨by simp [hs], 1 / 2, by norm_num, fun s => ?_⟩ <;>
      simp [bandChart, bandCoord, hd]
  coupon_uniform := fun b b' e e' c => c.elim0
  injOn := by
    rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩) - (⟨b', t', s'⟩ | ⟨a', -⟩ | ⟨c', -⟩) - he
    all_goals first | exact a.elim0 | exact a'.elim0 | exact c.elim0 | exact c'.elim0 | skip
    have h1 := bandChart_injective he
    simp only [bandCoord, ContinuousMap.coe_mk, Sum.elim_inl, Prod.mk.injEq, and_true,
      sub_right_inj] at h1
    rw [Subsingleton.elim b b', Subtype.ext h1.1, Subtype.ext h1.2]
  mem := by
    rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩)
    · refine ⟨?_, ?_⟩
      · show ‖(((((s : ℝ) - 1 / 2) * (1 / 2) : ℝ) : ℂ) + ((0 / 4 : ℝ) : ℂ) * Complex.I)‖ < 1
        rw [zero_div, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
          Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [s.2.1, s.2.2]
      · rcases eq_or_lt_of_le t.2.1 with h0 | h0
        · exact Or.inr ⟨b, false, s, by rw [show t = 0 from Subtype.ext h0.symm]; rfl, rfl⟩
        rcases eq_or_lt_of_le t.2.2 with h1 | h1
        · exact Or.inr ⟨b, true, s, by rw [show t = 1 from Subtype.ext h1]; rfl, rfl⟩
        · exact Or.inl ⟨sub_pos.2 h1, sub_lt_self 1 h0⟩
    · exact a.elim0
    · exact c.elim0
  tame := by
    refine ⟨⟨⟨fun y => bandChart (1 - (bandCoord y.1).1, (bandCoord y.1).2, y.2), by fun_prop⟩,
      fun _ => rfl, ?_⟩, fun b => ⟨⟨fun p => bandChart (1 - p.1, p.2.1, p.2.2), by fun_prop⟩,
        fun _ _ => rfl, (bandChart_injective.comp fun p q h => by
          simp only [Prod.mk.injEq, sub_right_inj] at h
          exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)).injOn⟩,
      fun a => a.elim0, fun c => c.elim0⟩
    rintro ⟨⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩, r⟩ - ⟨⟨b', t', s'⟩ | ⟨a', -⟩ | ⟨c', -⟩, r'⟩ - he
    all_goals first | exact a.elim0 | exact a'.elim0 | exact c.elim0 | exact c'.elim0 | skip
    have h1 := bandChart_injective he
    simp only [bandCoord, ContinuousMap.coe_mk, Sum.elim_inl, Prod.mk.injEq, sub_right_inj] at h1
    rw [Subsingleton.elim b b', Subtype.ext h1.1, Subtype.ext h1.2.1, Subtype.ext h1.2.2]

/-- The empty graph between empty sets of points. -/
noncomputable def emptyGraph (N : ℕ) : SpecialRibbonGraph N .empty .empty where
  bands := 0
  annuli := 0
  coupons := 0
  toFun := ⟨fun _ => 0, continuous_const⟩
  attach :=
    { toFun := fun q => q.1.elim0
      invFun := fun
        | .inl (.inl p) => absurd p.2 (Finset.notMem_empty _)
        | .inl (.inr p) => absurd p.2 (Finset.notMem_empty _)
        | .inr q => q.1.elim0
      left_inv := fun q => q.1.elim0
      right_inv := fun
        | .inl (.inl p) => absurd p.2 (Finset.notMem_empty _)
        | .inl (.inr p) => absurd p.2 (Finset.notMem_empty _)
        | .inr q => q.1.elim0 }
  attach_spec := fun b => b.elim0
  coupon_uniform := fun b => b.elim0
  injOn := fun z => by rcases z with ⟨b, -⟩ | ⟨a, -⟩ | ⟨c, -⟩ <;> exact Fin.elim0 ‹Fin 0›
  mem := fun z => by rcases z with ⟨b, -⟩ | ⟨a, -⟩ | ⟨c, -⟩ <;> exact Fin.elim0 ‹Fin 0›
  tame := ⟨⟨⟨fun _ => 0, continuous_const⟩,
      fun z => by rcases z with ⟨b, -⟩ | ⟨a, -⟩ | ⟨c, -⟩ <;> exact Fin.elim0 ‹Fin 0›,
      fun z => by rcases z.1 with ⟨b, -⟩ | ⟨a, -⟩ | ⟨c, -⟩ <;> exact Fin.elim0 ‹Fin 0›⟩,
    fun b => b.elim0, fun a => a.elim0, fun c => c.elim0⟩

theorem half_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem nine_tenths_mem : (9 / 10 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem nine_twentieths_mem : (9 / 20 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- A special ribbon graph between empty sets of points with one annulus exists, and one with a
band from the origin to the origin; the annulus is not the band. -/
theorem specialRibbonGraph_examples (N : ℕ) :
    (∃ R : SpecialRibbonGraph N .empty .empty, R.bands = 0 ∧ R.annuli = 1 ∧ R.coupons = 0) ∧
      ∃ R : SpecialRibbonGraph N one one, R.bands = 1 ∧ R.annuli = 0 ∧ R.coupons = 0 :=
  ⟨⟨circle N (1 / 2) half_mem, rfl, rfl, rfl⟩, vertical N, rfl, rfl, rfl⟩

/-- A band that ends on a point of `ℓ₀` of sign `+1` starts there. -/
theorem specialRibbonGraph_start (R : SpecialRibbonGraph 1 one one) (b : Fin R.bands) (e : Bool)
    (p : one.points) (h : R.attach (b, e) = .inl (.inl p)) : e = false := by
  have h1 := R.attach_spec b e
  rw [h] at h1
  exact h1.1.2 rfl

/-- No special ribbon graph has a band between two empty sets of points and no coupon. -/
theorem bands_eq_zero (N : ℕ) (R : SpecialRibbonGraph N .empty .empty) (h : R.coupons = 0) :
    R.bands = 0 := by
  by_contra hb
  rcases R.attach (⟨0, Nat.pos_of_ne_zero hb⟩, false) with (p | p) | ⟨c, -⟩
  · exact absurd p.2 (Finset.notMem_empty _)
  · exact absurd p.2 (Finset.notMem_empty _)
  · exact (h ▸ c).elim0

/-- The vertical band over the origin is vertical, and no graph with an annulus is. -/
theorem isVertical_examples :
    (∃ R : SpecialRibbonGraph 1 one one, R.IsVertical ∧ R.bands = 1) ∧
      ¬ (circle 1 (1 / 2) half_mem).IsVertical := by
  refine ⟨⟨vertical 1, ⟨rfl, rfl, fun b => ⟨⟨0, Finset.mem_singleton_self 0⟩, 1 / 2, by norm_num,
    fun t s => ?_⟩⟩, rfl⟩, fun h => absurd h.1 (by simp [circle])⟩
  refine Prod.ext ?_ ?_
  · show (((((s : ℝ) - 1 / 2) * (1 / 2) : ℝ) : ℂ) + ((0 / 4 : ℝ) : ℂ) * Complex.I) = _
    simp [one]
  · show (t : ℝ) = _
    simp [one]

/-- Some vertical graph over the object `1` has a band. -/
theorem exists_isVertical : ∃ R : SpecialRibbonGraph 1 one one, R.IsVertical ∧ R.bands = 1 :=
  isVertical_examples.1

/-- Over a point of sign `-1` a vertical band runs down: the band of the identity of `-1` is
vertical, it starts at the height `1`, and no vertical graph over `-1` has a band that starts at
the height `0`. -/
theorem isVertical_down :
    (∃ R : SpecialRibbonGraph 1 (-one) (-one), R.IsVertical ∧ R.bands = 1) ∧
      ∀ R : SpecialRibbonGraph 1 (-one) (-one), R.IsVertical →
        ∀ b t s, (R.toFun (.inl (b, t, s))).2 = 1 - (t : ℝ) := by
  have hs : ∀ p, (-one).sign p = -1 := neg_one_spec.2.2
  have hd : ∀ p, (((-one).direction p : Circle) : ℂ) = 1 := neg_one_spec.2.1
  refine ⟨⟨verticalDown 1, ⟨rfl, rfl, fun b => ⟨⟨0, Finset.mem_singleton_self 0⟩, 1 / 2,
    by norm_num, fun t s => ?_⟩⟩, rfl⟩, fun R hR b t s => ?_⟩
  · refine Prod.ext ?_ ?_
    · show (((((s : ℝ) - 1 / 2) * (1 / 2) : ℝ) : ℂ) + ((0 / 4 : ℝ) : ℂ) * Complex.I) = _
      simp [hd]
    · show 1 - (t : ℝ) = _
      simp [hs]
  · obtain ⟨p, w, -, hpw⟩ := hR.2.2 b
    rw [hpw t s]
    simp [hs p]

/-- A vertical graph exists over `-1`, where the signs are negative. -/
theorem exists_isVertical_neg :
    ∃ R : SpecialRibbonGraph 1 (-one) (-one), R.IsVertical ∧ R.bands = 1 :=
  isVertical_down.1

/-- The flags of the empty graph: there are none. -/
theorem flags_emptyGraph (N : ℕ) : (emptyGraph N).flags = ∅ := by
  ext q
  simp only [flags, mem_union, mem_iUnion, mem_empty_iff_false, iff_false]
  rintro ((⟨b, -⟩ | ⟨a, -⟩) | ⟨c, -⟩) <;> exact Fin.elim0 ‹Fin 0›

/-- The flags of the circle at the height `h` are the flags of its one annulus, and none is
marked as a coupon. -/
theorem flags_circle (N : ℕ) (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) :
    (circle N h hh).flags =
      annulusFlags (fun p => ((((1 + p.2) / 12 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I), h)) := by
  have key : ∀ a : Fin 1,
      (fun p : ℝ × I => (circle N h hh).toFun (.inr (.inl (a, Circle.exp p.1, p.2)))) =
        fun p => ((((1 + p.2) / 12 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I), h) := fun a =>
    funext fun p => Prod.ext rfl (show h + 1 * 0 = h by ring)
  ext q
  simp only [flags, mem_union, mem_iUnion]
  constructor
  · rintro ((⟨b, -⟩ | ⟨a, hq⟩) | ⟨c, -⟩)
    · exact b.elim0
    · rwa [key a] at hq
    · exact c.elim0
  · intro hq
    refine Or.inl (Or.inr ⟨(0 : Fin 1), ?_⟩)
    rwa [key]

/-- The core of the vertical band, run upwards, is a flag, and marked as a coupon it is not. -/
theorem flags_vertical (N : ℕ) :
    ((fun u : I => ((0 : ℂ), (u : ℝ))), false) ∈ (vertical N).flags ∧
      ((fun u : I => ((0 : ℂ), (u : ℝ))), true) ∉ (vertical N).flags := by
  constructor
  · refine Or.inl (Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), ContinuousMap.id I,
      ContinuousMap.const I ⟨1 / 2, by norm_num⟩, monotone_id, fun _ _ _ => le_rfl, ?_⟩))
    refine Prod.ext (funext fun u => Prod.ext ?_ rfl) rfl
    show (0 : ℂ) = ((((1 / 2 : ℝ) - 1 / 2) * (1 / 2) : ℝ) : ℂ) + ((0 / 4 : ℝ) : ℂ) * Complex.I
    simp
  · simp only [flags, mem_union, mem_iUnion]
    rintro ((⟨b, t, s, -, -, he⟩ | ⟨a, -⟩) | ⟨c, -⟩)
    · exact Bool.noConfusion (congrArg Prod.snd he)
    · exact a.elim0
    · exact c.elim0

/-- A graph is isotopic to itself, and a circle is not isotopic to the empty graph. -/
theorem isotopic_examples (N : ℕ) (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) :
    Isotopic (circle N h hh) (circle N h hh) ∧ ¬ Isotopic (circle N h hh) (emptyGraph N) := by
  refine ⟨⟨⟨Prod.snd, continuous_snd⟩, fun _ => ⟨Homeomorph.refl _, rfl⟩, fun _ => rfl,
    fun _ => ⟨circle N h hh, by simp⟩, by simp⟩, ?_⟩
  rintro ⟨φ, -, -, -, he⟩
  rw [flags_emptyGraph, eq_comm, image_eq_empty, flags_circle] at he
  exact notMem_empty _ (he ▸ PictureSanity.crossSection_mem_annulusFlags _ 0)

/-- Stacking the empty graph on the circle at the height `9/10` gives the circle at the height
`9/20`. -/
theorem isStacking_examples (N : ℕ) :
    (circle N (9 / 10) nine_tenths_mem).IsStacking (emptyGraph N)
        (circle N (9 / 20) nine_twentieths_mem) ∧
      ¬ (circle N (9 / 10) nine_tenths_mem).IsStacking (emptyGraph N)
        (emptyGraph N) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [flags_circle, flags_circle]
    ext q
    constructor
    · rintro ⟨⟨θ, s, hθ, hs, rfl⟩, -⟩
      refine ⟨_, ⟨θ, s, hθ, hs, rfl⟩, Prod.ext (funext fun u => Prod.ext rfl ?_) rfl⟩
      norm_num
    · rintro ⟨_, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩
      refine ⟨⟨θ, s, hθ, hs, Prod.ext (funext fun u => Prod.ext rfl ?_) rfl⟩, fun u => ?_⟩ <;>
        norm_num
  · rw [flags_circle, flags_emptyGraph, image_empty, eq_empty_iff_forall_notMem]
    rintro q ⟨⟨θ, s, -, -, rfl⟩, hq⟩
    exact absurd (hq 0) (by norm_num)
  · rintro ⟨h, -⟩
    rw [flags_emptyGraph, flags_circle, eq_comm] at h
    simp only [mem_empty_iff_false, false_and, ofPred_false, image_eq_empty] at h
    exact notMem_empty _ (h ▸ PictureSanity.crossSection_mem_annulusFlags _ 0)

/-- A horizontal flag at the height `9/10` of the lower graph of a stacking is halved in
height, so some stacking has one. -/
theorem exists_isStacking (N : ℕ) :
    ∃ R₁ R₂ R : SpecialRibbonGraph N .empty .empty, R₁.IsStacking R₂ R ∧ R₂.flags = ∅ ∧
      ∃ q ∈ R₁.flags, ∀ u, (q.1 u).2 = 9 / 10 :=
  ⟨circle N (9 / 10) nine_tenths_mem, emptyGraph N, circle N (9 / 20) nine_twentieths_mem,
    (isStacking_examples N).1, flags_emptyGraph N, _,
    (flags_circle N (9 / 10) nine_tenths_mem).symm ▸ PictureSanity.crossSection_mem_annulusFlags _ 0,
    fun _ => rfl⟩

/-- The circle at the height `1/2` and the empty graph agree outside a box in the cylinder,
inside which they are copies of the circle picture and of the empty picture. -/
theorem isLocalFamily_examples (N : ℕ) :
    ∃ R : Fin 2 → SpecialRibbonGraph N .empty .empty, IsLocalFamily R ![circlePicture, ∅] ∧
      (R 0).flags ≠ ∅ ∧ (R 1).flags = ∅ := by
  refine ⟨![circle N (1 / 2) half_mem, emptyGraph N], ?_, ?_,
    flags_emptyGraph N⟩
  · refine ⟨0, 1 / 2, 1 / 3, by norm_num, fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hp
      refine ⟨?_, ?_, ?_⟩
      · show ‖(0 : ℂ) + ((1 / 3 : ℝ) : ℂ) * p.1‖ < 1
        rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := Complex.norm_le_abs_re_add_abs_im p.1
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
        linarith
      · show (0 : ℝ) < 1 / 2 + 1 / 3 * p.2
        linarith [(abs_le.1 h3).1]
      · show (1 / 2 + 1 / 3 * p.2 : ℝ) < 1
        linarith [(abs_le.1 h3).2]
    · have key : ∀ i, {q ∈ (![circle N (1 / 2) half_mem, emptyGraph N] i).flags |
          ∀ u, q.1 u ∉ boxChart 0 (1 / 2) (1 / 3) '' interior stdBox} = ∅ := by
        intro i
        fin_cases i
        · refine eq_empty_iff_forall_notMem.2 fun q ⟨hq, hout⟩ => ?_
          simp only [Fin.zero_eta, Matrix.cons_val_zero, flags_circle] at hq
          obtain ⟨θ, s, -, -, rfl⟩ := hq
          refine hout 0 ⟨((((1 + (s 0 : ℝ)) / 4 : ℝ) : ℂ) * Complex.exp (θ 0 * Complex.I), 0),
            ?_, ?_⟩
          · rw [PictureSanity.interior_stdBox]
            have hn : ‖((((1 + (s 0 : ℝ)) / 4 : ℝ) : ℂ) * Complex.exp (θ 0 * Complex.I))‖ < 1 := by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (by linarith [(s 0).2.1])]
              linarith [(s 0).2.2]
            exact ⟨(Complex.abs_re_le_norm _).trans_lt hn, (Complex.abs_im_le_norm _).trans_lt hn,
              by norm_num⟩
          · refine Prod.ext ?_ (by simp [boxChart])
            simp only [boxChart]
            push_cast
            ring
        · simp [flags_emptyGraph]
      intro i j
      rw [key i, key j]
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, flags_circle]
        ext q
        constructor
        · rintro ⟨⟨θ, s, hθ, hs, rfl⟩, -⟩
          refine ⟨_, ⟨θ, s, hθ, hs, rfl⟩, Prod.ext (funext fun u => Prod.ext ?_ ?_) rfl⟩
          · simp only [boxChart, Function.comp_apply]
            push_cast
            ring
          · simp [boxChart]
        · rintro ⟨_, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩
          refine ⟨⟨θ, s, hθ, hs, Prod.ext (funext fun u => Prod.ext ?_ ?_) rfl⟩, fun u =>
            ⟨_, PictureSanity.mem_stdBox_of_mem_circlePicture
              (q := ((fun u => ((((1 + (s u : ℝ)) / 4 : ℝ) : ℂ) *
                Complex.exp (θ u * Complex.I), (0 : ℝ))), false)) ⟨θ, s, hθ, hs, rfl⟩ u, rfl⟩⟩
          · simp only [boxChart, Function.comp_apply]
            push_cast
            ring
          · simp [boxChart]
      · simp [flags_emptyGraph]
  · simp only [Matrix.cons_val_zero, flags_circle]
    exact fun h => notMem_empty _ (h ▸ PictureSanity.crossSection_mem_annulusFlags _ 0)

/-- The chart of a box keeps the order of the heights: where a flag of a picture climbs, the flag
of the graph that it gives climbs. -/
theorem isLocalFamily_height {ι : Type} {N : ℕ} {ℓ₀ ℓ₁ : FramedPoints}
    (R : ι → SpecialRibbonGraph N ℓ₀ ℓ₁) (P : ι → Set ((I → ℂ × ℝ) × Bool))
    (hR : IsLocalFamily R P) (i : ι) (q : (I → ℂ × ℝ) × Bool) (hq : q ∈ P i) :
    ∃ q' ∈ (R i).flags, ∀ u v, (q.1 u).2 < (q.1 v).2 → (q'.1 u).2 < (q'.1 v).2 := by
  obtain ⟨c, h, r, hr, -, -, hin⟩ := hR
  have hmono : ∀ a b : ℂ × ℝ, a.2 < b.2 → (boxChart c h r a).2 < (boxChart c h r b).2 :=
    fun a b hab => by simp only [boxChart]; gcongr
  have hmem : (boxChart c h r ∘ q.1, q.2) ∈ {q ∈ (R i).flags |
      ∀ u, q.1 u ∈ boxChart c h r '' stdBox} := by
    rw [hin i]; exact ⟨q, hq, rfl⟩
  exact ⟨_, hmem.1, fun u v huv => hmono _ _ huv⟩

/-! ### Graphs with a coupon, and isotopy -/

/-- The parameters of `n` annuli and nothing else. -/
abbrev AnnuliOnly (n : ℕ) : Type := (Fin 0 × I × I) ⊕ (Fin n × Circle × I) ⊕ (Fin 0 × I × I)

/-- The index, the angle and the radial parameter of a point of `n` annuli. -/
def annuliCoord (n : ℕ) : C(AnnuliOnly n, Fin n × Circle × I) :=
  ⟨Sum.elim (fun b => b.1.elim0) (Sum.elim id fun c => c.1.elim0), by fun_prop⟩

/-- Several unlinked circles over one another, one at each height `h a`, thickened by `δ`. -/
noncomputable def circles (N : ℕ) {n : ℕ} (h : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun a a' => 2 * δ < |h a - h a'|) (hh : ∀ a, h a ∈ Ioo (0 : ℝ) 1) :
    SpecialRibbonGraph N .empty .empty where
  bands := 0
  annuli := n
  coupons := 0
  toFun := ⟨fun z => circleChart (h (annuliCoord n z).1) δ
    ((annuliCoord n z).2.1, ((annuliCoord n z).2.2 : ℝ), 0), by
      have hc : Continuous h := continuous_of_discreteTopology
      simp only [circleChart, ContinuousMap.coe_mk]
      fun_prop⟩
  attach :=
    { toFun := fun q => q.1.elim0
      invFun := fun
        | .inl (.inl p) => absurd p.2 (Finset.notMem_empty _)
        | .inl (.inr p) => absurd p.2 (Finset.notMem_empty _)
        | .inr q => q.1.elim0
      left_inv := fun q => q.1.elim0
      right_inv := fun
        | .inl (.inl p) => absurd p.2 (Finset.notMem_empty _)
        | .inl (.inr p) => absurd p.2 (Finset.notMem_empty _)
        | .inr q => q.1.elim0 }
  attach_spec := fun b => b.elim0
  coupon_uniform := fun b => b.elim0
  injOn := by
    rintro (⟨b, -⟩ | ⟨a, z, s⟩ | ⟨c, -⟩) - (⟨b', -⟩ | ⟨a', z', s'⟩ | ⟨c', -⟩) - he
    all_goals first | exact b.elim0 | exact b'.elim0 | exact c.elim0 | exact c'.elim0 | skip
    have hm : ∀ (z : Circle) (s : I), (z, (s : ℝ), (0 : ℝ)) ∈
        (univ : Set Circle) ×ˢ Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Icc (-1 : ℝ) 1 := fun z s =>
      ⟨trivial, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, by norm_num, by norm_num⟩
    obtain rfl : a = a' := by
      by_contra hne
      have h2 : h a + δ * 0 = h a' + δ * 0 := congrArg Prod.snd he
      have h3 : 2 * δ < |h a - h a'| := hsep hne
      rw [show h a - h a' = 0 by linarith, abs_zero] at h3
      linarith
    have h1 := circleChart_injOn (h a) hδ.ne' (hm z s) (hm z' s') he
    simp only [Prod.mk.injEq, and_true] at h1
    rw [h1.1, Subtype.ext h1.2]
  mem := by
    rintro (⟨b, -⟩ | ⟨a, z, s⟩ | ⟨c, -⟩)
    · exact b.elim0
    · refine ⟨?_, Or.inl (by simpa [circleChart, annuliCoord] using hh a)⟩
      show ‖((((1 + (s : ℝ)) / 12 : ℝ) : ℂ) * (z : ℂ) : ℂ)‖ < 1
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [s.2.1])]
      linarith [s.2.2]
    · exact c.elim0
  tame := by
    refine ⟨⟨⟨fun y => circleChart (h (annuliCoord n y.1).1) δ
        ((annuliCoord n y.1).2.1, ((annuliCoord n y.1).2.2 : ℝ), (y.2 : ℝ)), by
          have hc : Continuous h := continuous_of_discreteTopology
          simp only [circleChart, ContinuousMap.coe_mk]
          fun_prop⟩, ?_, ?_⟩, fun b => b.elim0,
      fun a => ⟨circleChart (h a) δ, fun z s => rfl, circleChart_injOn (h a) hδ.ne'⟩,
      fun c => c.elim0⟩
    · rintro (⟨b, -⟩ | ⟨a, z, s⟩ | ⟨c, -⟩)
      · exact b.elim0
      · rfl
      · exact c.elim0
    · rintro ⟨⟨b, -⟩ | ⟨a, z, s⟩ | ⟨c, -⟩, r⟩ - ⟨⟨b', -⟩ | ⟨a', z', s'⟩ | ⟨c', -⟩, r'⟩ - he
      all_goals first | exact b.elim0 | exact b'.elim0 | exact c.elim0 | exact c'.elim0 | skip
      have hm : ∀ (z : Circle) (s : I) (r : Icc (-1 : ℝ) 1), (z, (s : ℝ), (r : ℝ)) ∈
          (univ : Set Circle) ×ˢ Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Icc (-1 : ℝ) 1 := fun z s r =>
        ⟨trivial, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, r.2⟩
      obtain rfl : a = a' := by
        by_contra hne
        have h2 : h a + δ * r = h a' + δ * r' := congrArg Prod.snd he
        have h3 : 2 * δ < |h a - h a'| := hsep hne
        rw [show h a - h a' = δ * ((r' : ℝ) - r) by linarith, abs_mul, abs_of_pos hδ] at h3
        have h4 : |(r' : ℝ) - r| ≤ 2 :=
          abs_le.2 ⟨by linarith [r.2.2, r'.2.1], by linarith [r.2.1, r'.2.2]⟩
        nlinarith
      have h1 := circleChart_injOn (h a) hδ.ne' (hm z s r) (hm z' s' r') he
      simp only [Prod.mk.injEq] at h1
      rw [h1.1, Subtype.ext h1.2.1, Subtype.ext h1.2.2]

/-- The middle of the slot `j` on the side of attachment of a coupon with two slots that lies
over `[-1/2, 1/2]`. -/
noncomputable def slotPoint (j : Fin 2) : ℂ := (((4 * (j : ℝ) + 3 / 2) / 8 - 1 / 2 : ℝ) : ℂ)

theorem abs_slotPoint_lt (j : Fin 2) : ‖slotPoint j‖ < 1 := by
  fin_cases j <;>
    simp only [slotPoint, Complex.norm_real, Real.norm_eq_abs] <;> norm_num [abs_lt]

theorem slotPoint_injective : Function.Injective slotPoint := fun i j h => by
  have h1 := Complex.ofReal_injective h
  exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

/-- The points under the two slots, framed along the real axis, with sign `-1` under a band that
runs down. -/
noncomputable def slotPoints (down : Fin 2 → Bool) : FramedPoints where
  points := Finset.univ.image slotPoint
  norm_lt_one := fun p hp => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact abs_slotPoint_lt j
  direction := fun _ => 1
  sign := fun p => if down (if (p : ℂ).re < 0 then 0 else 1) then -1 else 1

/-- The slots correspond to the points under them. -/
noncomputable def slotEquiv (down : Fin 2 → Bool) : Fin 2 ≃ (slotPoints down).points where
  toFun j := ⟨slotPoint j, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩
  invFun p := if (p : ℂ).re < 0 then 0 else 1
  left_inv j := by fin_cases j <;> norm_num [slotPoint]
  right_inv := fun ⟨p, hp⟩ => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    fin_cases j <;> norm_num [slotPoint]

theorem sign_slotEquiv (down : Fin 2 → Bool) (j : Fin 2) :
    (slotPoints down).sign (slotEquiv down j) = if down j then -1 else 1 := by
  have h := (slotEquiv down).left_inv j
  exact congrArg (fun i => if down i then (-1 : ℤˣ) else 1) h

/-- The parameters of two bands and one coupon. -/
abbrev TwoBandsCoupon : Type := (Fin 2 × I × I) ⊕ (Fin 0 × Circle × I) ⊕ (Fin 1 × I × I)

/-- The height on the band `b` at the parameter `t`: up from `0` to `1/2`, or down from `1/2`. -/
noncomputable def bandHeight (down : Fin 2 → Bool) (b : Fin 2) (t : ℝ) : ℝ :=
  (if down b then 1 / 2 else 0) + (if down b then -(1 / 2) else 1 / 2) * t

theorem continuous_bandHeight (down : Fin 2 → Bool) :
    Continuous fun p : Fin 2 × ℝ => bandHeight down p.1 p.2 := by
  have h1 : Continuous fun b : Fin 2 => if down b then (1 / 2 : ℝ) else 0 :=
    continuous_of_discreteTopology
  have h2 : Continuous fun b : Fin 2 => if down b then (-(1 / 2) : ℝ) else 1 / 2 :=
    continuous_of_discreteTopology
  exact (h1.comp continuous_fst).add ((h2.comp continuous_fst).mul continuous_snd)

/-- The abscissa and the height of a point of the two bands or of the coupon. -/
noncomputable def couponCoord (down : Fin 2 → Bool) : C(TwoBandsCoupon, ℝ × ℝ) :=
  ⟨Sum.elim (fun z => ((4 * (z.1 : ℝ) + 1 + z.2.2) / 8 - 1 / 2, bandHeight down z.1 z.2.1))
    (Sum.elim (fun z => z.1.elim0) fun z => ((z.2.1 : ℝ) - 1 / 2, 1 / 2 + (z.2.2 : ℝ) / 4)), by
    refine continuous_sum_dom.2 ⟨?_, continuous_sum_dom.2 ⟨?_, ?_⟩⟩
    · have hb : Continuous fun b : Fin 2 => (b : ℝ) := continuous_of_discreteTopology
      refine Continuous.prodMk ?_ ((continuous_bandHeight down).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp
          (continuous_fst.comp continuous_snd))))
      fun_prop
    · exact continuous_of_const fun z => z.1.elim0
    · show Continuous fun z : Fin 1 × I × I => ((z.2.1 : ℝ) - 1 / 2, 1 / 2 + (z.2.2 : ℝ) / 4)
      fun_prop⟩

/-- The thickening of a point of the plane of abscissa and height along the imaginary axis. -/
noncomputable def planeChart (p : ℝ × ℝ) (r : ℝ) : ℂ × ℝ :=
  ((p.1 : ℂ) + ((r / 8 : ℝ) : ℂ) * Complex.I, p.2)

theorem planeChart_inj {p p' : ℝ × ℝ} {r r' : ℝ} (h : planeChart p r = planeChart p' r') :
    p = p' ∧ r = r' := by
  have h1 := congrArg (fun q : ℂ × ℝ => q.1.re) h
  have h2 := congrArg (fun q : ℂ × ℝ => q.1.im) h
  have h3 : p.2 = p'.2 := (congrArg Prod.snd h :)
  simp [planeChart] at h1 h2
  exact ⟨Prod.ext h1 h3, h2⟩

theorem couponCoord_injOn (down : Fin 2 → Bool) :
    InjOn (couponCoord down)
      {z | ∀ b e s, z = .inl (b, if e then 1 else 0, s) → e = down b} := by
  have sep : ∀ (b b' : Fin 2) (s s' : I),
      (4 * (b : ℝ) + 1 + s) / 8 = (4 * (b' : ℝ) + 1 + s') / 8 → b = b' ∧ s = s' := by
    intro b b' s s' h
    have := s.2.1; have := s.2.2; have := s'.2.1; have := s'.2.2
    fin_cases b <;> fin_cases b' <;>
      first
        | exact ⟨rfl, Subtype.ext (by linarith)⟩
        | (exfalso; simp at h; linarith)
  have low : ∀ (b : Fin 2) (t s : I),
      (∀ b' e s', (Sum.inl (b, t, s) : TwoBandsCoupon) = .inl (b', if e then 1 else 0, s') →
        e = down b') → bandHeight down b t < 1 / 2 := by
    intro b t s h
    cases hd : down b
    · rcases eq_or_lt_of_le t.2.2 with h1 | h1
      · exact absurd ((h b true s (by rw [show t = 1 from Subtype.ext h1]; rfl)).trans hd) (by simp)
      · simp only [bandHeight, hd, Bool.false_eq_true, if_false]; linarith
    · rcases eq_or_lt_of_le t.2.1 with h1 | h1
      · exact absurd ((h b false s (by rw [show t = 0 from Subtype.ext h1.symm]; rfl)).trans hd)
          (by simp)
      · simp only [bandHeight, hd, if_true]; linarith
  rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, u, v⟩) hz (⟨b', t', s'⟩ | ⟨a', -⟩ | ⟨c', u', v'⟩) hz' he
  all_goals first | exact a.elim0 | exact a'.elim0 | skip
  all_goals simp only [couponCoord, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr,
    Prod.mk.injEq] at he
  · obtain ⟨rfl, rfl⟩ := sep b b' s s' (by linarith [he.1])
    have h2 := he.2
    simp only [bandHeight] at h2
    rw [show t = t' from Subtype.ext (by cases hb : down b <;> simp [hb] at h2 <;> linarith)]
  · exact absurd he.2 (by linarith [low b t s hz, v'.2.1])
  · exact absurd he.2 (by linarith [low b' t' s' hz', v.2.1])
  · rw [Subsingleton.elim c c', show u = u' from Subtype.ext (by linarith [he.1]),
      show v = v' from Subtype.ext (by linarith [he.2])]

/-- Two bands joining the points under the slots to the slots of one coupon: both run up into
the coupon, or both run down out of it. -/
noncomputable def couponGraph (down : Fin 2 → Bool) (hd : ∀ j j', down j = down j') :
    SpecialRibbonGraph 2 (slotPoints down) .empty where
  bands := 2
  annuli := 0
  coupons := 1
  toFun := ⟨fun z => planeChart (couponCoord down z) 0, by simp only [planeChart]; fun_prop⟩
  attach :=
    { toFun := fun q => if q.2 = down q.1 then .inl (.inl (slotEquiv down q.1)) else .inr (0, q.1)
      invFun := fun
        | .inl (.inl p) => ((slotEquiv down).symm p, down ((slotEquiv down).symm p))
        | .inl (.inr p) => absurd p.2 (Finset.notMem_empty _)
        | .inr q => (q.2, !down q.2)
      left_inv := fun ⟨b, e⟩ => by
        by_cases h : e = down b
        · simp [h]
        · simp only [h, if_false]
          cases e <;> cases hb : down b <;> simp_all
      right_inv := fun
        | .inl (.inl p) => by simp
        | .inl (.inr p) => absurd p.2 (Finset.notMem_empty _)
        | .inr q => by simp [Subsingleton.elim q.1 0, Prod.ext_iff] }
  attach_spec := by
    intro b e
    by_cases h : e = down b
    · simp only [Equiv.coe_fn_mk, h, if_true]
      refine ⟨by rw [sign_slotEquiv]; cases down b <;> simp, 1 / 8, by norm_num, fun s => ?_⟩
      refine Prod.ext ?_ ?_
      · rw [show ((slotEquiv down b : (slotPoints down).points) : ℂ) = slotPoint b from rfl]
        simp [planeChart, couponCoord, slotPoints, slotPoint]
        ring
      · simp [planeChart, couponCoord, bandHeight]
        cases down b <;> simp
    · simp only [Equiv.coe_fn_mk, h, if_false]
      intro s
      have hslot : (couponSlot 2 (b : ℕ) s : ℝ) = (4 * (b : ℝ) + 1 + s) / 8 := by
        rw [PictureSanity.coe_couponSlot b s]; norm_num
      refine Prod.ext ?_ ?_
      · simp [planeChart, couponCoord, hslot]
      · simp only [planeChart, couponCoord, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr,
          bandHeight]
        cases e <;> cases hb : down b <;> simp_all
  coupon_uniform := by
    intro b b' e e' c j j' h h'
    simp only [Equiv.coe_fn_mk] at h h'
    split_ifs at h h' with h1 h2
    have := hd b b'
    cases e <;> cases e' <;> simp_all
  injOn := by
    intro z hz z' hz' he
    refine couponCoord_injOn down (fun b e s h => ?_) (fun b e s h => ?_) (planeChart_inj he).1
    · by_contra hne; simpa [hne] using hz b e s h
    · by_contra hne; simpa [hne] using hz' b e s h
  mem := by
    rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, u, v⟩)
    · refine ⟨?_, ?_⟩
      · have := s.2.1; have := s.2.2
        fin_cases b <;>
          simp only [planeChart, couponCoord, ContinuousMap.coe_mk, Sum.elim_inl, zero_div,
            Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs] <;>
          rw [abs_lt] <;> constructor <;> norm_num <;> linarith
      · show bandHeight down b t ∈ _ ∨ _
        cases hb : down b
        · rcases eq_or_lt_of_le t.2.1 with h0 | h0
          · exact Or.inr ⟨b, false, s, by rw [show t = 0 from Subtype.ext h0.symm]; rfl,
              by simp [hb]⟩
          · refine Or.inl ⟨?_, ?_⟩ <;> simp only [bandHeight, hb, Bool.false_eq_true, if_false] <;>
              linarith [t.2.2]
        · rcases eq_or_lt_of_le t.2.2 with h0 | h0
          · exact Or.inr ⟨b, true, s, by rw [show t = 1 from Subtype.ext h0]; rfl, by simp [hb]⟩
          · refine Or.inl ⟨?_, ?_⟩ <;> simp only [bandHeight, hb, if_true] <;>
              linarith [t.2.1]
    · exact a.elim0
    · refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
      · simp only [planeChart, couponCoord, ContinuousMap.coe_mk, Sum.elim_inr, zero_div,
          Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [u.2.1, u.2.2]
      · show (0 : ℝ) < 1 / 2 + (v : ℝ) / 4; linarith [v.2.1]
      · show (1 / 2 + (v : ℝ) / 4 : ℝ) < 1; linarith [v.2.2]
  tame := by
    refine ⟨⟨⟨fun y => planeChart (couponCoord down y.1) y.2, by simp only [planeChart]; fun_prop⟩,
      fun _ => rfl, ?_⟩, fun b => ?_, fun a => a.elim0, fun c => ?_⟩
    · intro y hy y' hy' he
      refine Prod.ext (couponCoord_injOn down (fun b e s h => ?_) (fun b e s h => ?_)
        (planeChart_inj he).1) (Subtype.ext (planeChart_inj he).2)
      · by_contra hne; simpa [hne] using hy b e s h
      · by_contra hne; simpa [hne] using hy' b e s h
    · refine ⟨⟨fun p => planeChart ((4 * (b : ℝ) + 1 + p.2.1) / 8 - 1 / 2,
        bandHeight down b p.1) p.2.2, by simp only [planeChart, bandHeight]; fun_prop⟩,
        fun t s => rfl, ?_⟩
      rintro ⟨t, s, r⟩ - ⟨t', s', r'⟩ - he
      obtain ⟨h1, h2⟩ := planeChart_inj he
      simp only [Prod.mk.injEq, bandHeight] at h1
      refine Prod.ext ?_ (Prod.ext (by linarith [h1.1]) h2)
      cases hb : down b <;> simp [hb] at h1 <;> linarith [h1.2]
    · refine ⟨⟨fun p => planeChart (p.1 - 1 / 2, 1 / 2 + p.2.1 / 4) p.2.2,
        by simp only [planeChart]; fun_prop⟩, fun t s => rfl, ?_⟩
      rintro ⟨t, s, r⟩ - ⟨t', s', r'⟩ - he
      obtain ⟨h1, h2⟩ := planeChart_inj he
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext (by linarith [h1.1]) (Prod.ext (by linarith [h1.2]) h2)

/-- A special ribbon graph with `N = 2`, two bands and one coupon: the side of the coupon away
from the bands, run from left to right, is a flag marked as a coupon, and not as a band. -/
theorem exists_couponGraph :
    ∃ (ℓ₀ : FramedPoints) (R : SpecialRibbonGraph 2 ℓ₀ .empty),
      R.bands = 2 ∧ R.annuli = 0 ∧ R.coupons = 1 ∧ ℓ₀.points.card = 2 ∧
        ((fun u : I => ((((u : ℝ) - 1 / 2 : ℝ) : ℂ), (3 / 4 : ℝ))), true) ∈ R.flags ∧
        ((fun u : I => ((((u : ℝ) - 1 / 2 : ℝ) : ℂ), (3 / 4 : ℝ))), false) ∉ R.flags := by
  refine ⟨_, couponGraph (fun _ => false) (fun _ _ => rfl), rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact (Finset.card_image_of_injective _ slotPoint_injective).trans (Finset.card_fin 2)
  · refine Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), ContinuousMap.id I, ContinuousMap.const I 1,
      monotone_id, fun _ _ _ => le_rfl, ?_⟩)
    refine Prod.ext (funext fun u => ?_) rfl
    show _ = planeChart ((u : ℝ) - 1 / 2, 1 / 2 + ((1 : I) : ℝ) / 4) 0
    simp [planeChart]
    norm_num
  · rintro ((h | h) | h)
    · obtain ⟨b, t, s, -, -, he⟩ := mem_iUnion.1 h
      have h1 : (3 / 4 : ℝ) = bandHeight (fun _ => false) b (t 0) :=
        congrArg Prod.snd (congrFun (congrArg Prod.fst he) 0)
      simp only [bandHeight, Bool.false_eq_true, if_false] at h1
      linarith [(t 0).2.2]
    · obtain ⟨a, -⟩ := mem_iUnion.1 h
      exact a.elim0
    · obtain ⟨c, t, s, -, -, he⟩ := mem_iUnion.1 h
      exact Bool.noConfusion (congrArg Prod.snd he)

/-- The two orientations of the bands at the coupon both occur: all into it, or all out of it. -/
theorem exists_couponGraph_sign (ε : ℤˣ) :
    ∃ (ℓ₀ : FramedPoints) (R : SpecialRibbonGraph 2 ℓ₀ .empty),
      R.coupons = 1 ∧ ℓ₀.points.card = 2 ∧ ∀ p, ℓ₀.sign p = ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨_, couponGraph (fun _ => false) (fun _ _ => rfl), rfl,
      (Finset.card_image_of_injective _ slotPoint_injective).trans (Finset.card_fin 2),
      fun _ => rfl⟩
  · exact ⟨_, couponGraph (fun _ => true) (fun _ _ => rfl), rfl,
      (Finset.card_image_of_injective _ slotPoint_injective).trans (Finset.card_fin 2),
      fun _ => rfl⟩

/-- A coupon is of one type: points of the bottom disc whose bands end on one coupon have one
sign, so a coupon with one band coming in and one going out does not occur. -/
theorem sign_eq_of_attach_coupon {N : ℕ} {ℓ₀ ℓ₁ : FramedPoints}
    (R : SpecialRibbonGraph N ℓ₀ ℓ₁) {p p' : ℓ₀.points} {b b' : Fin R.bands} {e e' : Bool}
    {c : Fin R.coupons} {j j' : Fin N} (hp : R.attach (b, e) = .inl (.inl p))
    (hp' : R.attach (b', e') = .inl (.inl p')) (hc : R.attach (b, !e) = .inr (c, j))
    (hc' : R.attach (b', !e') = .inr (c, j')) : ℓ₀.sign p = ℓ₀.sign p' := by
  obtain rfl : e = e' := Bool.not_inj (R.coupon_uniform b b' _ _ c j j' hc hc')
  have h := R.attach_spec b e
  have h' := R.attach_spec b' e
  rw [hp] at h
  rw [hp'] at h'
  rcases Int.units_eq_one_or (ℓ₀.sign p) with hs | hs
  · rw [hs, h'.1.1 (h.1.2 hs)]
  · rcases Int.units_eq_one_or (ℓ₀.sign p') with hs' | hs'
    · exact absurd (h.1.1 (h'.1.2 hs')) (by rw [hs]; decide)
    · rw [hs, hs']

/-- The slots of a coupon lie strictly inside its side of attachment, in the order of their
numbers, and do not meet. -/
theorem couponSlot_separated {N : ℕ} (j : Fin N) :
    0 < (couponSlot N j 0 : ℝ) ∧ (couponSlot N j 1 : ℝ) < 1 ∧
      ∀ j' : Fin N, j < j' → (couponSlot N j 1 : ℝ) < couponSlot N j' 0 := by
  have hN : (0 : ℝ) < 4 * N := by
    have : 0 < N := j.pos
    positivity
  have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  refine ⟨?_, ?_, fun j' h => ?_⟩
  · rw [PictureSanity.coe_couponSlot]
    exact div_pos (by simp; positivity) hN
  · rw [PictureSanity.coe_couponSlot, div_lt_one hN]
    simp
    linarith
  · rw [PictureSanity.coe_couponSlot, PictureSanity.coe_couponSlot]
    have h1 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    rw [div_lt_div_iff_of_pos_right hN]
    simp
    linarith

/-- Isotopy is symmetric: run backwards and undo the last map. -/
theorem isotopic_symm {N : ℕ} {ℓ₀ ℓ₁ : FramedPoints} {R R' : SpecialRibbonGraph N ℓ₀ ℓ₁}
    (h : Isotopic R R') : Isotopic R' R := by
  obtain ⟨φ, hhom, h0, hR, h1⟩ := h
  obtain ⟨e, he⟩ := hhom 1
  refine ⟨⟨fun x => φ (σ x.1, e.symm x.2), by fun_prop⟩, fun t => ?_, fun p => ?_,
    fun t => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hhom (σ t)
    exact ⟨e.symm.trans g, funext fun p => congrFun hg (e.symm p)⟩
  · show φ (σ 0, e.symm p) = p
    rw [symm_zero]
    exact (congrFun he (e.symm p)).symm.trans (e.apply_symm_apply p)
  · obtain ⟨R'', hR''⟩ := hR (σ t)
    refine ⟨R'', ?_⟩
    rw [hR'', h1, image_image]
    refine image_congr fun q _ => Prod.ext (funext fun u => ?_) rfl
    show φ (σ t, q.1 u) = φ (σ t, e.symm (φ (1, q.1 u)))
    rw [← congrFun he (q.1 u), e.symm_apply_apply]
  · rw [h1, image_image]
    refine Eq.trans (image_id _).symm (image_congr fun q _ => Prod.ext (funext fun u => ?_) rfl)
    show q.1 u = φ (σ 1, e.symm (φ (1, q.1 u)))
    rw [symm_one, h0, ← congrFun he (q.1 u), e.symm_apply_apply]

/-- Isotopy is transitive: run one isotopy after the other. -/
theorem isotopic_trans {N : ℕ} {ℓ₀ ℓ₁ : FramedPoints} {R R' R'' : SpecialRibbonGraph N ℓ₀ ℓ₁}
    (h : Isotopic R R') (h' : Isotopic R' R'') : Isotopic R R'' := by
  obtain ⟨φ, hhom, h0, hR, h1⟩ := h
  obtain ⟨ψ, hhom', h0', hR', h1'⟩ := h'
  let fst : C(I, I) := ⟨fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ)), by fun_prop⟩
  let snd : C(I, I) := ⟨fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), by fun_prop⟩
  have hfs : ∀ t : I, snd t = 0 ∨ fst t = 1 := fun t => by
    rcases le_total (2 * (t : ℝ)) 1 with h | h
    · exact Or.inl (projIcc_of_le_left zero_le_one (by linarith))
    · exact Or.inr (projIcc_of_right_le zero_le_one h)
  refine ⟨⟨fun x => ψ (snd x.1, φ (fst x.1, x.2)), by fun_prop⟩, fun t => ?_, fun p => ?_,
    fun t => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hhom (fst t)
    obtain ⟨g', hg'⟩ := hhom' (snd t)
    refine ⟨g.trans g', funext fun p => ?_⟩
    show g' (g p) = ψ (snd t, φ (fst t, p))
    rw [congrFun hg p, congrFun hg']
  · show ψ (snd 0, φ (fst 0, p)) = p
    rw [show snd 0 = 0 from projIcc_of_le_left zero_le_one (by simp),
      show fst 0 = 0 from projIcc_of_le_left zero_le_one (by simp), h0, h0']
  · rcases hfs t with ht | ht
    · obtain ⟨S, hS⟩ := hR (fst t)
      refine ⟨S, hS.trans (image_congr fun q _ => Prod.ext (funext fun u => ?_) rfl)⟩
      show φ (fst t, q.1 u) = ψ (snd t, φ (fst t, q.1 u))
      rw [ht, h0']
    · obtain ⟨S, hS⟩ := hR' (snd t)
      refine ⟨S, hS.trans ?_⟩
      rw [h1, image_image]
      refine image_congr fun q _ => Prod.ext (funext fun u => ?_) rfl
      show ψ (snd t, φ (1, q.1 u)) = ψ (snd t, φ (fst t, q.1 u))
      rw [ht]
  · rw [h1', h1, image_image]
    refine image_congr fun q _ => Prod.ext (funext fun u => ?_) rfl
    show ψ (1, φ (1, q.1 u)) = ψ (snd 1, φ (fst 1, q.1 u))
    rw [show snd 1 = 1 from projIcc_of_right_le zero_le_one (by norm_num),
      show fst 1 = 1 from projIcc_of_right_le zero_le_one (by norm_num)]

/-- Isotopy keeps coupons and bands apart: a graph with a flag of a coupon is isotopic only to
graphs with one, and a graph without flags only to graphs without. -/
theorem isotopic_marks {N : ℕ} {ℓ₀ ℓ₁ : FramedPoints} {R R' : SpecialRibbonGraph N ℓ₀ ℓ₁}
    (h : Isotopic R R') (c : Bool) :
    (∃ q ∈ R.flags, q.2 = c) ↔ ∃ q ∈ R'.flags, q.2 = c := by
  obtain ⟨φ, -, -, -, h1⟩ := h
  rw [h1]
  constructor
  · rintro ⟨q, hq, hc⟩
    exact ⟨_, mem_image_of_mem _ hq, hc⟩
  · rintro ⟨-, ⟨q, hq, rfl⟩, hc⟩
    exact ⟨q, hq, hc⟩

/-- The flags of circles over one another are those of their annuli. -/
theorem flags_circles (N : ℕ) {n : ℕ} (h : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun a a' => 2 * δ < |h a - h a'|) (hh : ∀ a, h a ∈ Ioo (0 : ℝ) 1) :
    (circles N h hδ hsep hh).flags = ⋃ a, annulusFlags
      (fun p => ((((1 + p.2) / 12 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I), h a)) := by
  have key : ∀ a : Fin n,
      (fun p : ℝ × I => (circles N h hδ hsep hh).toFun (.inr (.inl (a, Circle.exp p.1, p.2)))) =
        fun p => ((((1 + p.2) / 12 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I), h a) := fun a =>
    funext fun p => Prod.ext rfl (show h a + δ * 0 = h a by ring)
  ext q
  simp only [flags, mem_union, mem_iUnion]
  constructor
  · rintro ((⟨b, -⟩ | ⟨a, hq⟩) | ⟨c, -⟩)
    · exact b.elim0
    · rw [key a] at hq
      exact ⟨a, hq⟩
    · exact c.elim0
  · rintro ⟨a, hq⟩
    exact Or.inl (Or.inr ⟨a, by rwa [key a]⟩)

/-- Circles over one another may be raised and lowered together. -/
theorem isotopic_circles_shift (N : ℕ) {n : ℕ} (h : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) (c : ℝ)
    (hsep : Pairwise fun a a' => 2 * δ < |h a - h a'|) (hh : ∀ a, h a ∈ Ioo (0 : ℝ) 1)
    (hsep' : Pairwise fun a a' => 2 * δ < |(h a + c) - (h a' + c)|)
    (hh' : ∀ a, h a + c ∈ Ioo (0 : ℝ) 1) :
    Isotopic (circles N h hδ hsep hh) (circles N (fun a => h a + c) hδ hsep' hh') := by
  have hflag : ∀ (v : ℝ) (hs : Pairwise fun a a' => 2 * δ < |(h a + v) - (h a' + v)|)
      (hv : ∀ a, h a + v ∈ Ioo (0 : ℝ) 1), (circles N (fun a => h a + v) hδ hs hv).flags =
        (fun q : (I → ℂ × ℝ) × Bool => (fun u => ((q.1 u).1, (q.1 u).2 + v), q.2)) ''
          (circles N h hδ hsep hh).flags := fun v hs hv => by
    rw [flags_circles, flags_circles, image_iUnion]
    refine iUnion_congr fun a => ?_
    ext q
    constructor
    · rintro ⟨θ, s, hθ, hs, rfl⟩
      exact ⟨_, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩
      exact ⟨θ, s, hθ, hs, rfl⟩
  refine ⟨⟨fun x => (x.2.1, x.2.2 + x.1 * c), by fun_prop⟩,
    fun t => ⟨(Homeomorph.refl ℂ).prodCongr (Homeomorph.addRight ((t : ℝ) * c)), rfl⟩,
    fun p => by simp, fun t => ?_, ?_⟩
  · refine ⟨circles N (fun a => h a + t * c) hδ (fun a a' hne => ?_) (fun a => ?_),
      hflag _ _ _⟩
    · show 2 * δ < |(h a + t * c) - (h a' + t * c)|
      rw [add_sub_add_right_eq_sub]
      exact hsep hne
    · have h1 := hh a; have h2 := hh' a
      constructor <;> rcases le_total 0 c with hc | hc <;>
        nlinarith [t.2.1, t.2.2, h1.1, h1.2, h2.1, h2.2]
  · rw [hflag c hsep' hh']
    simp

/-- An isotopy is ambient: it cannot separate a connected graph, so graphs isotopic to a graph
with connected underlying set have one. -/
theorem isPreconnected_support_of_isotopic {N : ℕ} {ℓ₀ ℓ₁ : FramedPoints}
    {R R' : SpecialRibbonGraph N ℓ₀ ℓ₁} (h : Isotopic R R')
    (hc : IsPreconnected (⋃ q ∈ R'.flags, range q.1)) :
    IsPreconnected (⋃ q ∈ R.flags, range q.1) := by
  obtain ⟨φ, hhom, -, -, h1⟩ := h
  obtain ⟨e, he⟩ := hhom 1
  have hU : (⋃ q ∈ R'.flags, range q.1) = e '' ⋃ q ∈ R.flags, range q.1 := by
    rw [h1, biUnion_image, image_iUnion₂]
    refine iUnion₂_congr fun q _ => ?_
    rw [← range_comp, he]
    rfl
  rw [hU] at hc
  exact e.isInducing.isPreconnected_image.1 hc

/-- One circle is not isotopic to two. -/
theorem not_isotopic_two_circles (N : ℕ) :
    ∃ R R' : SpecialRibbonGraph N .empty .empty, R.annuli = 2 ∧ R'.annuli = 1 ∧
      ¬ Isotopic R R' := by
  have hsep2 : Pairwise fun a a' : Fin 2 =>
      2 * (1 / 10 : ℝ) < |(![1 / 4, 3 / 4] : Fin 2 → ℝ) a - ![1 / 4, 3 / 4] a'| := by
    intro a a' hne
    fin_cases a <;> fin_cases a' <;> first | exact absurd rfl hne | norm_num
  let R := circles N (![1 / 4, 3 / 4] : Fin 2 → ℝ) (by norm_num : (0 : ℝ) < 1 / 10) hsep2
    (fun a => by fin_cases a <;> norm_num)
  let R' := circles N (fun _ : Fin 1 => (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 10)
    (fun a a' hne => absurd (Subsingleton.elim a a') hne) (fun _ => by norm_num)
  refine ⟨R, R', rfl, rfl, fun hiso => ?_⟩
  have hr : (⋃ q ∈ R'.flags, range q.1) =
      range fun p : ℝ × I => ((((1 + p.2) / 12 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I),
        (1 / 2 : ℝ)) := by
    have hf : R'.flags = ⋃ _a : Fin 1, annulusFlags (fun p =>
        ((((1 + p.2) / 12 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I), (1 / 2 : ℝ))) :=
      flags_circles N _ _ _ _
    rw [hf]
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨q, ⟨-, θ, s, -, -, rfl⟩, u, rfl⟩
      exact ⟨(θ u, s u), rfl⟩
    · rintro ⟨⟨θ, s⟩, rfl⟩
      exact ⟨_, ⟨0, PictureSanity.crossSection_mem_annulusFlags _ θ⟩, s, rfl⟩
  have hc : IsPreconnected (⋃ q ∈ R.flags, range q.1) :=
    isPreconnected_support_of_isotopic hiso (by rw [hr]; exact isPreconnected_range (by fun_prop))
  have hf : R.flags = ⋃ a : Fin 2, annulusFlags (fun p =>
      ((((1 + p.2) / 12 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I),
        (![1 / 4, 3 / 4] : Fin 2 → ℝ) a)) := flags_circles N _ _ _ _
  have hlev : ∀ x ∈ ⋃ q ∈ R.flags, range q.1, x.2 = 1 / 4 ∨ x.2 = 3 / 4 := by
    rintro x hx
    simp only [hf, mem_iUnion, exists_prop] at hx
    obtain ⟨q, ⟨a, θ, s, -, -, rfl⟩, u, rfl⟩ := hx
    fin_cases a <;> simp
  have hmem : ∀ a : Fin 2, ∃ x ∈ ⋃ q ∈ R.flags, range q.1,
      x.2 = (![1 / 4, 3 / 4] : Fin 2 → ℝ) a := fun a => by
    refine ⟨((((1 + ((0 : I) : ℝ)) / 12 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I),
      (![1 / 4, 3 / 4] : Fin 2 → ℝ) a), ?_, rfl⟩
    simp only [hf, mem_iUnion, exists_prop]
    exact ⟨_, ⟨a, PictureSanity.crossSection_mem_annulusFlags _ 0⟩, 0, rfl⟩
  obtain ⟨x, hx, hx2⟩ := hmem 0
  obtain ⟨y, hy, hy2⟩ := hmem 1
  have hI := (hc.image Prod.snd continuous_snd.continuousOn).Icc_subset
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rw [hx2, hy2] at hI
  obtain ⟨z, hz, hz2⟩ := hI (show (1 / 2 : ℝ) ∈ _ by norm_num)
  rcases hlev z hz with h | h <;> rw [hz2] at h <;> norm_num at h

end GraphSanity

/-!
## The coefficients, the relations and the skein module

The coefficients of the coupon relation have the values of the idempotent on two strands; the
classes satisfy the six families of relations; for `N = 1` no class vanishes; two facing coupons
without bands realise both coupon relations for `N = 0`.
-/

namespace RelationsSanity

open Homfly Homfly.SpecialRibbonGraph HeckeAlgebra FramedPointsSanity GraphSanity Set unitInterval

variable {k : Type*} [Field k] (x : kˣ)

/-! ### The coefficients of the coupon relation -/

/-- The quantum integers `[0] = 0`, `[1] = 1`, `[2] = x ^ N + x ^ (-N)` and
`[3] = x ^ 2N + 1 + x ^ (-2N)`. -/
theorem quantumInt_values (N : ℕ) :
    quantumInt x N 0 = 0 ∧ quantumInt x N 1 = 1 ∧
      quantumInt x N 2 = (x : k) ^ N + ((x : k) ^ N)⁻¹ ∧
      quantumInt x N 3 = (x : k) ^ (2 * N) + 1 + ((x : k) ^ (2 * N))⁻¹ := by
  refine ⟨by simp [quantumInt], by simp [quantumInt], by simp [quantumInt, Finset.sum_range_succ],
    ?_⟩
  simp only [quantumInt, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e2 : (N : ℤ) * 2 = ((2 * N : ℕ) : ℤ) := by push_cast; ring
  norm_num
  rw [e2, zpow_natCast]

/-- The quantum factorial: `[0]! = 1`, `[1]! = 1`, `[2]! = x ^ N + x ^ (-N)`. -/
theorem quantumFactorial_values (N : ℕ) :
    quantumFactorial x N 0 = 1 ∧ quantumFactorial x N 1 = 1 ∧
      quantumFactorial x N 2 = (x : k) ^ N + ((x : k) ^ N)⁻¹ := by
  refine ⟨by simp [quantumFactorial], ?_, ?_⟩ <;>
    simp [quantumFactorial, quantumInt, Finset.prod_range_succ, Finset.sum_range_succ]

/-- A word of generators gives the product of the transpositions; the identity has length `0` and
the transposition of two neighbours has length `1`. -/
theorem permLength_values :
    wordPerm (n := 2) [0] = Equiv.swap 0 1 ∧ wordPerm (n := 2) [0, 0] = 1 ∧
      permLength (1 : Equiv.Perm (Fin 2)) = 0 ∧ permLength (Equiv.swap (0 : Fin 2) 1) = 1 := by
  refine ⟨?_, ?_, permLength_one, permLength_swap_adj (n := 2) 0 0 1 rfl rfl⟩
  · simp [wordPerm]
  · simp [wordPerm, Equiv.swap_mul_self]

/-- On two strands the two coefficients are `x ^ N / [2]` and `-x / [2]`. -/
theorem jonesWenzlCoeff_two (N : ℕ) :
    jonesWenzlCoeff x N 2 1 = (x : k) ^ N / ((x : k) ^ N + ((x : k) ^ N)⁻¹) ∧
      jonesWenzlCoeff x N 2 (Equiv.swap 0 1) =
        -(x : k) / ((x : k) ^ N + ((x : k) ^ N)⁻¹) := by
  obtain ⟨-, -, h1, h2⟩ := permLength_values
  refine ⟨?_, ?_⟩
  · rw [jonesWenzlCoeff, h1, (quantumFactorial_values x N).2.2]
    simp
  · have hx : (x : k) ≠ 0 := x.ne_zero
    rw [jonesWenzlCoeff, h2, (quantumFactorial_values x N).2.2, Units.val_zpow_eq_zpow_val,
      zpow_sub₀ hx, zpow_one, zpow_natCast, show (2 : ℕ).choose 2 = 1 from rfl, mul_one, pow_one]
    field_simp

/-- The element `g₂` of the coupon relation is the idempotent
`e = (x ^ 2N + 1)⁻¹ (x ^ 2N - x ^ (N + 1) σ)` of the Hecke algebra on two strands. -/
theorem jonesWenzl_two_eq_idempotent (N : ℕ) :
    jonesWenzl x N 2 = idempotent x N 2 (0 : Fin 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [jonesWenzl, idempotent, huniv, Finset.sum_pair (by decide), (jonesWenzlCoeff_two x N).1,
    (jonesWenzlCoeff_two x N).2, permBraid_one,
    permBraid_swap_adj x N (n := 2) (0 : Fin 1) 0 1 rfl rfl, smul_sub, smul_smul, smul_smul]
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ x.ne_zero
  have key : (x : k) ^ N + ((x : k) ^ N)⁻¹ = ((x : k) ^ (2 * N) + 1) * ((x : k) ^ N)⁻¹ := by
    rw [two_mul, pow_add]; field_simp
  have e1 : (x : k) ^ N / ((x : k) ^ N + ((x : k) ^ N)⁻¹) =
      ((x : k) ^ (2 * N) + 1)⁻¹ * (x : k) ^ (2 * N) := by
    rw [key, div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc, ← pow_add, ← two_mul, mul_comm]
  have e2 : -(x : k) / ((x : k) ^ N + ((x : k) ^ N)⁻¹) =
      -(((x : k) ^ (2 * N) + 1)⁻¹ * (x : k) ^ (N + 1)) := by
    rw [key, div_eq_mul_inv, mul_inv_rev, inv_inv, pow_succ]
    ring
  rw [e1, e2, neg_smul]
  exact (sub_eq_add_neg _ _).symm

/-! ### The turned pictures of the second coupon relation -/

/-- Turning twice gives the picture back. -/
theorem turnPicture_turnPicture (P : Set ((I → ℂ × ℝ) × Bool)) :
    turnPicture (turnPicture P) = P := by
  simp [turnPicture, image_image]

/-- The upward core of a single straight band is turned into the downward core over `0 + 0i`
mirrored in the real coordinate, and the picture of the straight band has no such flag. -/
theorem turnPicture_refl :
    ((fun u : I => (((1 / 8 : ℝ) : ℂ), 1 - 2 * (u : ℝ))), false) ∈
        turnPicture (braidPicture (.refl 1) (-1) 1) ∧
      ∀ q ∈ braidPicture (.refl 1) (-1) 1, (q.1 0).2 ≤ (q.1 1).2 := by
  refine ⟨⟨((fun u : I => (((-1 / 8 : ℝ) : ℂ), 2 * (u : ℝ) - 1)), false), ?_, ?_⟩, fun q hq => ?_⟩
  · convert PictureSanity.core_mem_braidPicture_refl 1 (-1) 1 0 using 4
    all_goals norm_num
    all_goals ring
  · refine Prod.ext (funext fun u => Prod.ext ?_ ?_) rfl
    · show -starRingEnd ℂ ((-1 / 8 : ℝ) : ℂ) = _
      rw [Complex.conj_ofReal]
      push_cast
      ring
    · show -(2 * (u : ℝ) - 1) = _
      ring
  · obtain ⟨j, t, s, ht, -, rfl⟩ := mem_iUnion.1 hq
    show -1 + (1 - -1) * (t 0 : ℝ) ≤ -1 + (1 - -1) * (t 1 : ℝ)
    have : (t 0 : ℝ) ≤ t 1 := ht zero_le_one
    linarith

/-! ### The classes -/

variable {N : ℕ} {ℓ₀ ℓ₁ : FramedPoints}

/-- Isotopic graphs have the same class. -/
theorem skeinClass_eq_of_isotopic {R R' : SpecialRibbonGraph N ℓ₀ ℓ₁} (h : Isotopic R R') :
    skeinClass x R = skeinClass x R' :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨R, R', h, rfl⟩))))))

/-- The skein relation between the classes of three graphs with a positive crossing, a negative
crossing and two parallel bands in a box. -/
theorem skeinClass_crossing {R : Fin 3 → SpecialRibbonGraph N ℓ₀ ℓ₁} (h : IsLocalFamily R
    ![braidPicture (.generator (n := 2) ⟨0, by decide⟩ true) (-1) 1,
      braidPicture (.generator (n := 2) ⟨0, by decide⟩ false) (-1) 1,
      braidPicture (.refl 2) (-1) 1]) :
    (x : k) • skeinClass x (R 0) - (x : k)⁻¹ • skeinClass x (R 1) =
      ((x : k) ^ N - ((x : k) ^ N)⁻¹) • skeinClass x (R 2) := by
  simp only [skeinClass, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨R, h, rfl⟩))))))

/-- A positive kink multiplies the class by `x ^ (N² - 1)` and a negative one by its inverse. -/
theorem skeinClass_twist {R : Fin 2 → SpecialRibbonGraph N ℓ₀ ℓ₁} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1)
    (h : IsLocalFamily R ![twistPicture ε, braidPicture (.refl 1) (-1) 1]) :
    skeinClass x (R 0) = ((x ^ (ε * ((N : ℤ) ^ 2 - 1)) : kˣ) : k) • skeinClass x (R 1) := by
  simp only [skeinClass, ← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨R, ε, hε, h, rfl⟩)))))

/-- A small circle multiplies the class by `[N]`. -/
theorem skeinClass_circle {R : Fin 2 → SpecialRibbonGraph N ℓ₀ ℓ₁}
    (h : IsLocalFamily R ![circlePicture, ∅]) :
    skeinClass x (R 0) = quantumInt x N N • skeinClass x (R 1) := by
  simp only [skeinClass, ← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span
    (Or.inl (Or.inl (Or.inr ⟨R, h, rfl⟩))))

/-- The chosen word of every permutation is one of least length. -/
theorem reducedWord_reduced {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wordPerm (reducedWord π) = π ∧ (reducedWord π).length = permLength π := by
  rcases n with _ | p
  · exact (reducedWord_spec π [] (Subsingleton.elim _ _)).symm
  · obtain ⟨u, hu, -⟩ := Garside.Perm.exists_isReduced π
    exact (reducedWord_spec π u hu).symm

/-- All words of least length of a permutation give one positive braid in the Hecke algebra. -/
theorem prod_eq_of_reducedWords {π : Equiv.Perm (Fin N)} {u v : List (Fin (N - 1))}
    (hu : wordPerm u = π ∧ u.length = permLength π)
    (hv : wordPerm v = π ∧ v.length = permLength π) :
    (u.map (generator x N N)).prod = (v.map (generator x N N)).prod :=
  (permBraid_eq_prod x N hu.1 hu.2).symm.trans (permBraid_eq_prod x N hv.1 hv.2)

/-- Two facing coupons are `g_N`, whatever reduced word is drawn for each permutation, and so they
are with all orientations reversed. -/
theorem skeinClass_coupons {R : Option (Equiv.Perm (Fin N)) → SpecialRibbonGraph N ℓ₀ ℓ₁}
    {w : Equiv.Perm (Fin N) → List (Fin (N - 1))}
    (hw : ∀ π, wordPerm (w π) = π ∧ (w π).length = permLength π)
    (h : IsLocalFamily R (fun o => o.elim (couponCutPicture N) fun π => braidPicture
        (GeometricBraid.ofWord (n := N) ((w π).map fun i => (i, true))) (-1) 1) ∨
      IsLocalFamily R (fun o => turnPicture (o.elim (couponCutPicture N) fun π => braidPicture
        (GeometricBraid.ofWord (n := N) ((w π).map fun i => (i, true))) (-1) 1))) :
    skeinClass x (R none) = ∑ π, jonesWenzlCoeff x N N π • skeinClass x (R (some π)) := by
  have hsum : (∑ π, jonesWenzlCoeff x N N π • skeinClass x (R (some π))) =
      Submodule.Quotient.mk (∑ π, jonesWenzlCoeff x N N π • Finsupp.single (R (some π)) (1 : k)) :=
    by simp only [skeinClass, ← Submodule.mkQ_apply, map_sum, map_smul]
  rw [hsum, skeinClass, Submodule.Quotient.eq]
  exact Submodule.subset_span (h.elim (fun h => Or.inl (Or.inr ⟨R, w, hw, h, rfl⟩))
    fun h => Or.inr ⟨R, w, hw, h, rfl⟩)

/-- At the source's parameter of `N = 2`, `K = 1`, where `q` is a primitive cube root of unity, a
small circle counts as `[2] = 1`. -/
theorem quantumInt_andersenUeno : quantumInt (andersenUenoParameter 2 1) 2 2 = (1 : ℂ) := by
  rw [(quantumInt_values _ 2).2.2.1, HeckeSlNSanity.andersenUenoParameter_pow two_ne_zero,
    ← Complex.exp_neg]
  have h : 2 * (Real.pi : ℂ) * Complex.I / (2 * ((1 : ℕ) + (2 : ℕ))) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos, Real.cos_pi_div_three]
  norm_num

/-- At the source's parameters, `K ≥ 1`, the quantum factorial `[N]!` that `g_N` divides by is not
zero. -/
theorem quantumFactorial_andersenUeno_ne_zero (N : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    quantumFactorial (andersenUenoParameter N K) N N ≠ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [quantumFactorial]
  set x := andersenUenoParameter N K
  have hprim := HeckeSlNSanity.isPrimitiveRoot_andersenUenoParameter_pow hN.ne' K
  set y : ℂ := (x : ℂ) ^ N with hy
  have hy0 : y ≠ 0 := pow_ne_zero _ x.ne_zero
  rw [quantumFactorial, Finset.prod_ne_zero_iff]
  intro j hj h0
  rw [Finset.mem_range] at hj
  have hterm : ∀ i : ℕ, ((x ^ ((N : ℤ) * ((((j + 1 : ℕ) : ℤ)) - 1 - 2 * i)) : ℂˣ) : ℂ) =
      y ^ j * ((y ^ 2)⁻¹) ^ i := fun i => by
    rw [Units.val_zpow_eq_zpow_val, zpow_mul, zpow_natCast, ← hy,
      show ((j + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℤ) = (j : ℤ) - ((2 * i : ℕ) : ℤ) by push_cast; ring,
      zpow_sub₀ hy0, zpow_natCast, zpow_natCast, pow_mul, inv_pow, div_eq_mul_inv]
  simp only [quantumInt, hterm, ← Finset.mul_sum, mul_eq_zero, pow_eq_zero_iff', hy0, false_and,
    false_or] at h0
  have h1 : ((y ^ 2)⁻¹) ^ (j + 1) = 1 := by
    have := geom_sum_mul ((y ^ 2)⁻¹) (j + 1)
    rw [h0, zero_mul] at this
    exact (sub_eq_zero.1 this.symm)
  rw [inv_pow, inv_eq_one, hy, ← pow_mul, ← pow_mul, ← mul_assoc, mul_comm N 2, pow_mul] at h1
  have := Nat.le_of_dvd (by omega) (hprim.dvd_of_pow_eq_one _ h1)
  omega

/-! ### One value of `N`: nothing collapses -/

/-- For `N = 1` all the coefficients are those of a function that is `1` on every graph: the sum of
the coefficients of every relation is zero. -/
theorem sum_eq_zero_of_mem_relations_one {ℓ₀ ℓ₁ : FramedPoints}
    (v : SpecialRibbonGraph 1 ℓ₀ ℓ₁ →₀ k) (hv : v ∈ relations x 1 ℓ₀ ℓ₁) :
    Finsupp.linearCombination k (fun _ => (1 : k)) v = 0 := by
  obtain ⟨-, hq1, -⟩ := quantumFactorial_values x 1
  rcases hv with ((((⟨R, R', -, rfl⟩ | ⟨R, -, rfl⟩) | ⟨R, ε, -, -, rfl⟩) | ⟨R, -, rfl⟩) |
    ⟨R, w, -, -, rfl⟩) | ⟨R, w, -, -, rfl⟩
  · simp
  · simp
  · simp
  · simp [quantumInt]
  · simp [jonesWenzlCoeff, hq1, Subsingleton.elim _ (1 : Equiv.Perm (Fin 1)), permLength_one]
  · simp [jonesWenzlCoeff, hq1, Subsingleton.elim _ (1 : Equiv.Perm (Fin 1)), permLength_one]

/-- So for `N = 1` no class of a graph vanishes, whatever the parameter. -/
theorem skeinClass_ne_zero_one {ℓ₀ ℓ₁ : FramedPoints} (R : SpecialRibbonGraph 1 ℓ₀ ℓ₁) :
    skeinClass x R ≠ 0 := by
  intro h
  rw [skeinClass, Submodule.Quotient.mk_eq_zero] at h
  have h1 : Finsupp.linearCombination k (fun _ => (1 : k)) (Finsupp.single R (1 : k)) = 0 :=
    (Submodule.span_le.2 fun v hv => LinearMap.mem_ker.2
      (sum_eq_zero_of_mem_relations_one x v hv)) h
  simp at h1

/-- The skein modules of the object `1` and of the empty object are not zero. -/
theorem skeinModule_nontrivial :
    Nontrivial (skeinModule x 1 one one) ∧ Nontrivial (skeinModule x 1 .empty .empty) :=
  ⟨nontrivial_of_ne _ _ (skeinClass_ne_zero_one x (vertical 1)),
    nontrivial_of_ne _ _ (skeinClass_ne_zero_one x (emptyGraph 1))⟩

/-! ### Stacking of vertical graphs, and a trace -/

/-- The vertical band stacked on itself is itself, so both halves of a stacking carry flags; over
a point of sign `-1` too. -/
theorem isStacking_vertical (N : ℕ) (ℓ : FramedPoints) :
    ∃ R : SpecialRibbonGraph N ℓ ℓ, R.IsVertical ∧ R.IsStacking R R := by
  obtain ⟨R, hR⟩ := SpecialRibbonGraph.exists_isVertical N ℓ
  exact ⟨R, hR, hR.isStacking⟩

/-- A stacking is determined by its factors: two stackings of one pair have the same flags, are
isotopic and have one class. -/
theorem isStacking_unique {N : ℕ} {ℓ₀ ℓ₁ ℓ₂ : FramedPoints} {R₁ : SpecialRibbonGraph N ℓ₀ ℓ₁}
    {R₂ : SpecialRibbonGraph N ℓ₁ ℓ₂} {R R' : SpecialRibbonGraph N ℓ₀ ℓ₂}
    (h : R₁.IsStacking R₂ R) (h' : R₁.IsStacking R₂ R') :
    R.flags = R'.flags ∧ Isotopic R R' ∧ skeinClass x R = skeinClass x R' :=
  ⟨h.flags_eq h', isotopic_of_flags_eq (h.flags_eq h'), skeinClass_eq_of_isStacking x h h'⟩

/-- Graphs of separated braids on the slots, at the source's `N = 2` too, can be stacked, and their
composition is associative: however the four stackings are chosen, the two composites of three have
one class. -/
theorem isStacking_braids (N : ℕ) {n : ℕ} {β γ ε : GeometricBraid n} (hβ : β.IsSeparated)
    (hγ : γ.IsSeparated) (hε : ε.IsSeparated) :
    (∃ A, (braidGraph N β hβ).IsStacking (braidGraph N γ hγ) A) ∧
      (∃ A T, (braidGraph N β hβ).IsStacking (braidGraph N γ hγ) A ∧
        A.IsStacking (braidGraph N ε hε) T) ∧
      ∀ A B T T', (braidGraph N β hβ).IsStacking (braidGraph N γ hγ) A →
        A.IsStacking (braidGraph N ε hε) T → (braidGraph N γ hγ).IsStacking (braidGraph N ε hε) B →
        (braidGraph N β hβ).IsStacking B T' → skeinClass x T = skeinClass x T' := by
  obtain ⟨A, B, T, T', hA, hT, hB, hT', hi⟩ := isStacking_assoc_braidGraph (N := N) hβ hγ hε
  refine ⟨exists_isStacking_braidGraph hβ hγ, ⟨A, T, hA, hT⟩,
    fun A₁ B₁ T₁ T₁' hA₁ hT₁ hB₁ hT₁' => ?_⟩
  have e₁ := hT₁.of_flags_eq (hA₁.flags_eq hA) rfl rfl
  have e₂ := hT₁'.of_flags_eq rfl (hB₁.flags_eq hB) rfl
  exact (skeinClass_eq_of_isStacking x e₁ hT).trans
    ((skeinClass_eq_of_isotopic x hi).trans (skeinClass_eq_of_isStacking x hT' e₂))

/-- The graph of the trivial braid is a unit for the stacking of graphs of braids, from below and
from above. -/
theorem isStacking_trivial_braid (N : ℕ) {n : ℕ} {β : GeometricBraid n} (hβ : β.IsSeparated) :
    (∃ T, (braidGraph N (.refl n) GeometricBraid.isSeparated_refl).IsStacking
        (braidGraph N β hβ) T ∧ skeinClass x T = skeinClass x (braidGraph N β hβ)) ∧
      ∃ T, (braidGraph N β hβ).IsStacking
        (braidGraph N (.refl n) GeometricBraid.isSeparated_refl) T ∧
          skeinClass x T = skeinClass x (braidGraph N β hβ) := by
  obtain ⟨⟨T, hT, hi⟩, T', hT', hi'⟩ := isStacking_unit_braidGraph (N := N) hβ
  exact ⟨⟨T, hT, (skeinClass_eq_of_isotopic x hi).symm⟩, T', hT',
    (skeinClass_eq_of_isotopic x hi').symm⟩

/-- For `N = 1` the function `1` on graphs is a trace: it is `1` on the empty graph and does not
change under closing. -/
theorem exists_markovTrace_one (ℓ : FramedPoints) :
    ∃ T : MarkovTrace x 1 ℓ, ∀ R : SpecialRibbonGraph 1 ℓ ℓ, T.toFun (skeinClass x R) = 1 := by
  refine ⟨⟨Submodule.liftQ _ (Finsupp.linearCombination k fun _ => (1 : k))
      (Submodule.span_le.2 fun v hv => LinearMap.mem_ker.2
        (sum_eq_zero_of_mem_relations_one x v hv)),
    Submodule.liftQ _ (Finsupp.linearCombination k fun _ => (1 : k))
      (Submodule.span_le.2 fun v hv => LinearMap.mem_ker.2
        (sum_eq_zero_of_mem_relations_one x v hv)),
    fun R _ _ _ => ?_, fun R R' _ => ?_⟩, fun R => ?_⟩
  all_goals simp [skeinClass]

/-! ### Two facing coupons, in both orientations -/

/-- The parameters of two coupons and nothing else. -/
abbrev TwoCoupons : Type := (Fin 0 × I × I) ⊕ (Fin 0 × Circle × I) ⊕ (Fin 2 × I × I)

/-- The index and the parameters of a point of two coupons. -/
def twoCouponsCoord : C(TwoCoupons, Fin 2 × I × I) :=
  ⟨Sum.elim (fun b => b.1.elim0) (Sum.elim (fun a => a.1.elim0) id), by fun_prop⟩

/-- The direction of the coupon `c`: the lower one is turned up, the upper one down. -/
def facing (c : Fin 2) : ℝ := if c = 0 then 1 else -1

/-- The thickened coupon `c` of the cut picture scaled by `1/3` round the middle of the cylinder,
for `a = 1`, and of that picture turned half round, for `a = -1`. -/
noncomputable def couponChart (a e : ℝ) : C(ℝ × ℝ × ℝ, ℂ × ℝ) :=
  ⟨fun p => (((a * (p.1 - 1 / 2) / 3 : ℝ) : ℂ) + ((p.2.2 / 12 : ℝ) : ℂ) * Complex.I,
    1 / 2 + a * e * (p.2.1 / 8 - 1 / 4) / 3), by fun_prop⟩

/-- The charts of the two coupons have disjoint images and each is injective. -/
theorem couponChart_eq {a : ℝ} (ha : a = 1 ∨ a = -1) {c c' : Fin 2} {p p' : ℝ × ℝ × ℝ}
    (hp : p.2.1 ∈ Icc (-1 / 2 : ℝ) (3 / 2)) (hp' : p'.2.1 ∈ Icc (-1 / 2 : ℝ) (3 / 2))
    (h : couponChart a (facing c) p = couponChart a (facing c') p') : c = c' ∧ p = p' := by
  have h1 := congrArg (fun q : ℂ × ℝ => q.1.re) h
  have h2 := congrArg (fun q : ℂ × ℝ => q.1.im) h
  have h3 := congrArg Prod.snd h
  simp [couponChart] at h1 h2 h3
  have hne : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have ht : p.1 = p'.1 := by simpa [hne] using h1
  have hs : facing c * (p.2.1 / 8 - 1 / 4) = facing c' * (p'.2.1 / 8 - 1 / 4) := by
    rcases ha with rfl | rfl <;> linarith
  have hc : c = c' := by
    fin_cases c <;> fin_cases c' <;> simp [facing] at hs <;>
      first | rfl | linarith [hp.2, hp'.2]
  subst hc
  refine ⟨rfl, Prod.ext ht (Prod.ext ?_ (by linarith))⟩
  fin_cases c <;> simp [facing] at hs <;> linarith

/-- Two facing coupons without bands, the graph of the cut picture for `N = 0`. -/
noncomputable def twoCoupons (a : ℝ) (ha : a = 1 ∨ a = -1) :
    SpecialRibbonGraph 0 .empty .empty where
  bands := 0
  annuli := 0
  coupons := 2
  toFun := ⟨fun z => couponChart a (facing (twoCouponsCoord z).1)
    ((twoCouponsCoord z).2.1, (twoCouponsCoord z).2.2, 0), by
      have hc : Continuous facing := continuous_of_discreteTopology
      simp only [couponChart, ContinuousMap.coe_mk]
      fun_prop⟩
  attach :=
    { toFun := fun q => q.1.elim0
      invFun := fun
        | .inl (.inl p) => absurd p.2 (Finset.notMem_empty _)
        | .inl (.inr p) => absurd p.2 (Finset.notMem_empty _)
        | .inr q => q.2.elim0
      left_inv := fun q => q.1.elim0
      right_inv := fun
        | .inl (.inl p) => absurd p.2 (Finset.notMem_empty _)
        | .inl (.inr p) => absurd p.2 (Finset.notMem_empty _)
        | .inr q => q.2.elim0 }
  attach_spec := fun b => b.elim0
  coupon_uniform := fun b => b.elim0
  injOn := by
    rintro (⟨b, -⟩ | ⟨a', -⟩ | ⟨c, t, s⟩) - (⟨b', -⟩ | ⟨a'', -⟩ | ⟨c', t', s'⟩) - he
    all_goals first | exact b.elim0 | exact b'.elim0 | exact a'.elim0 | exact a''.elim0 | skip
    obtain ⟨rfl, h1⟩ := couponChart_eq ha (c := c) (c' := c')
      (p := ((t : ℝ), (s : ℝ), 0)) (p' := ((t' : ℝ), (s' : ℝ), 0))
      ⟨by linarith [s.2.1], by linarith [s.2.2]⟩ ⟨by linarith [s'.2.1], by linarith [s'.2.2]⟩ he
    simp only [Prod.mk.injEq, and_true] at h1
    rw [Subtype.ext h1.1, Subtype.ext h1.2]
  mem := by
    rintro (⟨b, -⟩ | ⟨a', -⟩ | ⟨c, t, s⟩)
    · exact b.elim0
    · exact a'.elim0
    refine ⟨?_, Or.inl ?_⟩
    · show ‖(((a * ((t : ℝ) - 1 / 2) / 3 : ℝ) : ℂ) + ((0 / 12 : ℝ) : ℂ) * Complex.I)‖ < 1
      rw [zero_div, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      rcases ha with rfl | rfl <;> constructor <;> linarith [t.2.1, t.2.2]
    · show (1 / 2 + a * facing c * ((s : ℝ) / 8 - 1 / 4) / 3 : ℝ) ∈ Ioo (0 : ℝ) 1
      rcases ha with rfl | rfl <;> fin_cases c <;> simp [facing] <;> constructor <;>
        linarith [s.2.1, s.2.2]
  tame := by
    refine ⟨⟨⟨fun y => couponChart a (facing (twoCouponsCoord y.1).1)
        ((twoCouponsCoord y.1).2.1, (twoCouponsCoord y.1).2.2, y.2), by
          have hc : Continuous facing := continuous_of_discreteTopology
          simp only [couponChart, ContinuousMap.coe_mk]
          fun_prop⟩, fun z => rfl, ?_⟩, fun b => b.elim0, fun a' => a'.elim0,
      fun c => ⟨couponChart a (facing c), fun t s => rfl, fun p hp p' hp' he =>
        (couponChart_eq ha hp.2.1 hp'.2.1 he).2⟩⟩
    rintro ⟨⟨b, -⟩ | ⟨a', -⟩ | ⟨c, t, s⟩, r⟩ - ⟨⟨b', -⟩ | ⟨a'', -⟩ | ⟨c', t', s'⟩, r'⟩ - he
    all_goals first | exact b.elim0 | exact b'.elim0 | exact a'.elim0 | exact a''.elim0 | skip
    obtain ⟨rfl, h1⟩ := couponChart_eq ha (c := c) (c' := c')
      (p := ((t : ℝ), (s : ℝ), (r : ℝ))) (p' := ((t' : ℝ), (s' : ℝ), (r' : ℝ)))
      ⟨by linarith [s.2.1], by linarith [s.2.2]⟩ ⟨by linarith [s'.2.1], by linarith [s'.2.2]⟩ he
    simp only [Prod.mk.injEq] at h1
    rw [Subtype.ext h1.1, Subtype.ext h1.2.1, Subtype.ext h1.2.2]

/-- The map of the standard box that carries the cut picture to `twoCoupons a`. -/
noncomputable def couponBox (a : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  boxChart 0 (1 / 2) (1 / 3) (((a * p.1.re : ℝ) : ℂ), a * p.2)

/-- The flags of the two coupons are the scaled flags of the cut picture without bands. -/
theorem flags_twoCoupons (a : ℝ) (ha : a = 1 ∨ a = -1) :
    (twoCoupons a ha).flags =
      (fun q : (I → ℂ × ℝ) × Bool => (couponBox a ∘ q.1, q.2)) '' couponCutPicture 0 := by
  have hrefl : ∀ lo hi : ℝ, braidPicture (.refl 0) lo hi = (∅ : Set _) :=
    PictureSanity.braidPicture_refl_zero
  rw [couponCutPicture, hrefl, hrefl, union_empty, union_empty, image_union,
    ← PictureSanity.pieceFlags_comp, ← PictureSanity.pieceFlags_comp]
  have key : ∀ c : Fin 2, (fun p : I × I => (twoCoupons a ha).toFun (.inr (.inr (c, p)))) =
      couponBox a ∘ fun p : I × I => ((((p.1 : ℝ) - 1 / 2 : ℝ) : ℂ),
        if c = 0 then -1 / 4 + (p.2 : ℝ) / 8 else 1 / 4 - (p.2 : ℝ) / 8) := fun c => by
    funext p
    refine Prod.ext ?_ ?_
    · show (((a * ((p.1 : ℝ) - 1 / 2) / 3 : ℝ) : ℂ) + ((0 / 12 : ℝ) : ℂ) * Complex.I) = _
      simp [couponBox, boxChart]
      ring
    · show (1 / 2 + a * facing c * ((p.2 : ℝ) / 8 - 1 / 4) / 3 : ℝ) = _
      fin_cases c <;> simp [facing, couponBox, boxChart] <;> ring
  ext q
  simp only [flags, mem_union, mem_iUnion]
  constructor
  · rintro ((⟨b, -⟩ | ⟨a', -⟩) | ⟨c, hq⟩)
    · exact b.elim0
    · exact a'.elim0
    · rw [key c] at hq
      revert c
      show ∀ c : Fin 2, _
      intro c hq
      fin_cases c
      · exact Or.inl hq
      · exact Or.inr hq
  · rintro (hq | hq)
    · exact Or.inr ⟨(0 : Fin 2), by rw [key (0 : Fin 2)]; exact hq⟩
    · exact Or.inr ⟨(1 : Fin 2), by rw [key (1 : Fin 2)]; exact hq⟩

/-- Two facing coupons and the empty graph form a local family of a coupon relation for `N = 0`;
turned half round, of the other one. -/
theorem isLocalFamily_coupons :
    IsLocalFamily (fun o : Option (Equiv.Perm (Fin 0)) =>
      o.elim (twoCoupons 1 (Or.inl rfl)) fun _ => emptyGraph 0)
      (fun o => o.elim (couponCutPicture 0) fun π => braidPicture
        (GeometricBraid.ofWord (n := 0) ((reducedWord π).map fun i => (i, true))) (-1) 1) ∧
    IsLocalFamily (fun o : Option (Equiv.Perm (Fin 0)) =>
      o.elim (twoCoupons (-1) (Or.inr rfl)) fun _ => emptyGraph 0)
      (fun o => turnPicture (o.elim (couponCutPicture 0) fun π => braidPicture
        (GeometricBraid.ofWord (n := 0) ((reducedWord π).map fun i => (i, true))) (-1) 1)) := by
  have hbox : ∀ p ∈ stdBox, ‖(boxChart 0 (1 / 2) (1 / 3) p).1‖ < 1 ∧
      (boxChart 0 (1 / 2) (1 / 3) p).2 ∈ Ioo 0 1 := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨?_, ?_, ?_⟩
    · show ‖(0 : ℂ) + ((1 / 3 : ℝ) : ℂ) * p.1‖ < 1
      rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      linarith [Complex.norm_le_abs_re_add_abs_im p.1]
    · show (0 : ℝ) < 1 / 2 + 1 / 3 * p.2
      linarith [(abs_le.1 h3).1]
    · show (1 / 2 + 1 / 3 * p.2 : ℝ) < 1
      linarith [(abs_le.1 h3).2]
  have hbraid : ∀ β : GeometricBraid 0, braidPicture β (-1) 1 = (∅ : Set _) := fun β =>
    iUnion_of_empty _
  have hin : ∀ (a : ℝ), a = 1 ∨ a = -1 → ∀ q ∈ couponCutPicture 0, ∀ u,
      (((a * (q.1 u).1.re : ℝ) : ℂ), a * (q.1 u).2) ∈ interior stdBox := by
    intro a ha q hq u
    rw [PictureSanity.interior_stdBox]
    rcases hq with ((⟨t, s, -, -, rfl⟩ | ⟨t, s, -, -, rfl⟩) | h) | h
    rotate_left 2
    iterate 2
      · obtain ⟨j, -⟩ := mem_iUnion.1 h
        exact j.elim0
    all_goals
      have ht := (t u).2
      have hs := (s u).2
      rcases ha with rfl | rfl <;> simp [abs_lt] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        linarith [ht.1, ht.2, hs.1, hs.2]
  have family : ∀ (a : ℝ) (ha : a = 1 ∨ a = -1) (g : ℂ × ℝ → ℂ × ℝ),
      (∀ q ∈ couponCutPicture 0, ∀ u, g (q.1 u) = (((a * (q.1 u).1.re : ℝ) : ℂ), a * (q.1 u).2)) →
      IsLocalFamily (fun o : Option (Equiv.Perm (Fin 0)) =>
        o.elim (twoCoupons a ha) fun _ => emptyGraph 0)
        (fun o => o.elim ((fun q : (I → ℂ × ℝ) × Bool => (g ∘ q.1, q.2)) '' couponCutPicture 0)
          fun _ => ∅) := by
    intro a ha g hg
    have hflags : ∀ q ∈ (twoCoupons a ha).flags, ∀ u,
        q.1 u ∈ boxChart 0 (1 / 2) (1 / 3) '' interior stdBox := by
      rw [flags_twoCoupons]
      rintro _ ⟨q, hq, rfl⟩ u
      exact ⟨_, hin a ha q hq u, rfl⟩
    refine ⟨0, 1 / 2, 1 / 3, by norm_num, hbox, ?_, ?_⟩
    · have hout : ∀ o : Option (Equiv.Perm (Fin 0)),
          {q ∈ (o.elim (twoCoupons a ha) fun _ => emptyGraph 0).flags |
            ∀ u, q.1 u ∉ boxChart 0 (1 / 2) (1 / 3) '' interior stdBox} = ∅ := by
        rintro (_ | π)
        · exact eq_empty_iff_forall_notMem.2 fun q ⟨hq, h⟩ => h 0 (hflags q hq 0)
        · simp [flags_emptyGraph]
      intro i j
      rw [hout i, hout j]
    · rintro (_ | π)
      · simp only [Option.elim_none]
        have e : (fun q : (I → ℂ × ℝ) × Bool => (boxChart 0 (1 / 2) (1 / 3) ∘ q.1, q.2)) ''
            ((fun q : (I → ℂ × ℝ) × Bool => (g ∘ q.1, q.2)) '' couponCutPicture 0) =
            (twoCoupons a ha).flags := by
          rw [flags_twoCoupons, image_image]
          refine image_congr fun q hq => Prod.ext (funext fun u => ?_) rfl
          simp [couponBox, hg q hq u]
        rw [e]
        exact Subset.antisymm (fun q h => h.1) fun q h =>
          ⟨h, fun u => image_mono interior_subset (hflags q h u)⟩
      · simp [flags_emptyGraph]
  have hreal : ∀ q ∈ couponCutPicture 0, ∀ u, ((q.1 u).1.re : ℂ) = (q.1 u).1 := by
    intro q hq u
    rcases hq with ((⟨t, s, -, -, rfl⟩ | ⟨t, s, -, -, rfl⟩) | h) | h
    rotate_left 2
    iterate 2
      · obtain ⟨j, -⟩ := mem_iUnion.1 h
        exact j.elim0
    all_goals exact congrArg _ (Complex.ofReal_re _)
  refine ⟨?_, ?_⟩
  · have h := family 1 (Or.inl rfl) id fun q hq u => by simp [hreal q hq u]
    convert h using 1
    funext o
    rcases o with _ | π <;> simp [hbraid]
  · have h := family (-1) (Or.inr rfl) (fun p => (-starRingEnd ℂ p.1, -p.2)) fun q hq u => by
      rw [← hreal q hq u]
      simp
    convert h using 1
    funext o
    rcases o with _ | π <;> simp [hbraid, turnPicture, Function.comp_def]

/-- For `N = 0` two facing coupons have the class of the empty graph, in either orientation. -/
theorem skeinClass_zero_examples :
    skeinClass x (twoCoupons 1 (Or.inl rfl)) = skeinClass x (emptyGraph 0) ∧
      skeinClass x (twoCoupons (-1) (Or.inr rfl)) = skeinClass x (emptyGraph 0) := by
  have hc : ∀ π : Equiv.Perm (Fin 0), jonesWenzlCoeff x 0 0 π = 1 := fun π => by
    simp [jonesWenzlCoeff, quantumFactorial, Subsingleton.elim π 1, permLength_one]
  obtain ⟨h1, h2⟩ := isLocalFamily_coupons
  exact ⟨(skeinClass_coupons x reducedWord_reduced (Or.inl h1)).trans (by simp [hc]),
    (skeinClass_coupons x reducedWord_reduced (Or.inr h2)).trans (by simp [hc])⟩

/-- A circle between empty sets of points is `[N]` times the empty graph. -/
theorem exists_circle_class (N : ℕ) :
    ∃ R R₀ : SpecialRibbonGraph N .empty .empty, R.flags ≠ ∅ ∧ R₀.flags = ∅ ∧
      skeinClass x R = quantumInt x N N • skeinClass x R₀ := by
  obtain ⟨R, h, h0, h1⟩ := isLocalFamily_examples N
  exact ⟨R 0, R 1, h0, h1, skeinClass_circle x h⟩

/-- Over `ℚ` at `x = 2`, `N = 2` some relation, that of the circle, has coefficients of sum
`1 - [2] = -13/4`. -/
theorem exists_relation_sum :
    ∃ v ∈ relations (Units.mk0 (2 : ℚ) two_ne_zero) 2 FramedPoints.empty FramedPoints.empty,
      Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) v = -13 / 4 := by
  obtain ⟨R, h, -, -⟩ := isLocalFamily_examples 2
  refine ⟨_, Or.inl (Or.inl (Or.inr ⟨R, h, rfl⟩)), ?_⟩
  simp [(quantumInt_values (Units.mk0 (2 : ℚ) two_ne_zero) 2).2.2.1]
  norm_num

/-- The second coupon relation occurs: over `ℚ` at `x = 2`, `N = 0` a graph of facing coupons that
all run from right to left is congruent to a graph without flags. -/
theorem exists_turned_coupon_relation :
    ∃ R R' : SpecialRibbonGraph 0 FramedPoints.empty FramedPoints.empty,
      (∃ q ∈ R.flags, q.2 = true) ∧ R'.flags = ∅ ∧
        (∀ q ∈ R.flags, (q.1 1).1.re ≤ (q.1 0).1.re) ∧
        Finsupp.single R 1 - Finsupp.single R' 1 ∈
          relations (Units.mk0 (2 : ℚ) two_ne_zero) 0 FramedPoints.empty FramedPoints.empty := by
  refine ⟨twoCoupons (-1) (Or.inr rfl), emptyGraph 0, ?_, flags_emptyGraph 0, ?_, ?_⟩
  · rw [flags_twoCoupons]
    exact ⟨_, mem_image_of_mem _ (PictureSanity.lowerSide_mem_couponCutPicture 0),
      rfl⟩
  · rw [flags_twoCoupons]
    rintro _ ⟨q, hq, rfl⟩
    have hre : (q.1 0).1.re ≤ (q.1 1).1.re := by
      rcases hq with ((⟨t, s, ht, -, rfl⟩ | ⟨t, s, ht, -, rfl⟩) | hq) | hq
      rotate_left 2
      iterate 2
        · obtain ⟨j, -⟩ := mem_iUnion.1 hq
          exact j.elim0
      all_goals
        have h : (t 0 : ℝ) ≤ t 1 := ht zero_le_one
        simpa using h
    simp [couponBox, boxChart]
    linarith
  · refine Or.inr ⟨_, _, reducedWord_reduced, isLocalFamily_coupons.2, ?_⟩
    have hc : ∀ π : Equiv.Perm (Fin 0),
        jonesWenzlCoeff (Units.mk0 (2 : ℚ) two_ne_zero) 0 0 π = 1 := fun π => by
      simp [jonesWenzlCoeff, quantumFactorial, Subsingleton.elim π 1, permLength_one]
    simp [hc]

/-- Values at `x = 2` over `ℚ`: `[2] = 5/2` and `[2]! = 5/2` for `N = 1`. -/
theorem quantum_values_two :
    quantumInt (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 = 5 / 2 ∧
      quantumFactorial (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 = 5 / 2 := by
  rw [(quantumInt_values _ 1).2.2.1, (quantumFactorial_values _ 1).2.2]
  norm_num

/-- At `x = 2`, `N = 1` the coefficient of the identity permutation of two strands is `4/5`. -/
theorem jonesWenzlCoeff_value :
    jonesWenzlCoeff (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 1 = 4 / 5 := by
  rw [(jonesWenzlCoeff_two _ 1).1]
  norm_num

/-- The skein relation occurs: over `ℚ` at `x = 2`, `N = 0`, between graphs with two bands that
climb at unit speed the relation `2 R₊ - R₋/2` holds. -/
theorem exists_crossing_relation :
    ∃ (ℓ : FramedPoints) (R : Fin 2 → SpecialRibbonGraph 0 ℓ ℓ),
      (∀ i, (R i).bands = 2 ∧ (R i).annuli = 0 ∧ (R i).coupons = 0 ∧
        ∀ b t s, ((R i).toFun (.inl (b, t, s))).2 = (t : ℝ)) ∧
      Finsupp.single (R 0) 2 - Finsupp.single (R 1) (1 / 2 : ℚ) ∈
        relations (Units.mk0 (2 : ℚ) two_ne_zero) 0 ℓ ℓ := by
  let B : Fin 3 → GeometricBraid 2 :=
    ![.generator ⟨0, by decide⟩ true, .generator ⟨0, by decide⟩ false, .refl 2]
  have hB : ∀ i, (B i).IsSeparated := fun i => by
    fin_cases i
    · exact GeometricBraid.isSeparated_generator _ _
    · exact GeometricBraid.isSeparated_generator _ _
    · exact GeometricBraid.isSeparated_refl
  refine ⟨slots 2, fun i => braidGraph 0 (B (Fin.castSucc i)) (hB _),
    fun i => ⟨rfl, rfl, rfl, fun b t s => rfl⟩,
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨fun i => braidGraph 0 (B i) (hB i), ?_, ?_⟩))))⟩
  · convert isLocalFamily_braidGraph 0 B hB using 1
    funext i
    fin_cases i <;> rfl
  · simp [Finsupp.smul_single]

/-- The skein relation at `N = 2`, where the smoothing counts: over `ℚ` at `x = 2` the relation
`2 R₊ - R₋/2 - 15/4 R₀` holds between three different graphs over two points. -/
theorem exists_crossing_relation_two :
    ∃ (ℓ : FramedPoints) (R : Fin 3 → SpecialRibbonGraph 2 ℓ ℓ),
      ℓ.points.card = 2 ∧ Function.Injective R ∧ (∀ i, (R i).coupons = 0) ∧
      Finsupp.single (R 0) 2 - Finsupp.single (R 1) (1 / 2) - Finsupp.single (R 2) (15 / 4 : ℚ) ∈
        relations (Units.mk0 (2 : ℚ) two_ne_zero) 2 ℓ ℓ := by
  obtain ⟨ℓ, R, hc, hR, hi, h⟩ := exists_crossingFamily 2
  refine ⟨ℓ, R, hc, hi, fun i => (hR i).1,
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨R, h, ?_⟩))))⟩
  simp [Finsupp.smul_single]
  rw [← Finsupp.single_sub]
  norm_num

/-- In the module of the source, `N ≥ 2` and `x = q ^ (1/2N)`, three different classes over two
points obey the skein relation, with the coefficient `q ^ (1/2) - q ^ (-1/2)` of the smoothing. -/
theorem skeinClass_crossing_andersenUeno {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    ∃ (ℓ : FramedPoints) (R : Fin 3 → SpecialRibbonGraph N ℓ ℓ),
      ℓ.points.card = 2 ∧ Function.Injective R ∧
      (andersenUenoParameter N K : ℂ) • skeinClass (andersenUenoParameter N K) (R 0) -
          (andersenUenoParameter N K : ℂ)⁻¹ • skeinClass (andersenUenoParameter N K) (R 1) =
        (Complex.exp (2 * Real.pi * Complex.I / (2 * (K + N))) -
          (Complex.exp (2 * Real.pi * Complex.I / (2 * (K + N))))⁻¹) •
          skeinClass (andersenUenoParameter N K) (R 2) := by
  obtain ⟨ℓ, R, hc, -, hi, h⟩ := exists_crossingFamily N
  refine ⟨ℓ, R, hc, hi, ?_⟩
  rw [← HeckeSlNSanity.andersenUenoParameter_pow (by omega : N ≠ 0) K]
  exact skeinClass_crossing _ h

/-- In the module of the source at `N = 2`, `K = 1`, where `[2] = 1`, a circle has the class of
the empty graph. -/
theorem skeinClass_circle_andersenUeno :
    ∃ R R₀ : SpecialRibbonGraph 2 .empty .empty, R.flags ≠ ∅ ∧ R₀.flags = ∅ ∧
      skeinClass (andersenUenoParameter 2 1) R = skeinClass (andersenUenoParameter 2 1) R₀ := by
  obtain ⟨R, R₀, h, h₀, he⟩ := exists_circle_class (andersenUenoParameter 2 1) 2
  exact ⟨R, R₀, h, h₀, by rw [he, quantumInt_andersenUeno, one_smul]⟩

/-- For `N = 3` and a primitive eighth root of unity `x`, so that `q = x ^ 6` has the order
`K + N = 4` of the level `K = 1`, the sum of the coefficients of every relation is zero. -/
theorem sum_eq_zero_of_mem_relations_three {x : kˣ} (hx : (x : k) ^ 4 = -1) (h2 : (2 : k) ≠ 0)
    {ℓ₀ ℓ₁ : FramedPoints} (v : SpecialRibbonGraph 3 ℓ₀ ℓ₁ →₀ k)
    (hv : v ∈ relations x 3 ℓ₀ ℓ₁) :
    Finsupp.linearCombination k (fun _ => (1 : k)) v = 0 := by
  have hne : (x : k) ≠ 0 := x.ne_zero
  have h8 : (x : k) ^ 8 = 1 := by linear_combination ((x : k) ^ 4 - 1) * hx
  have h3 : ((x : k) ^ 3)⁻¹ = -(x : k) :=
    inv_eq_of_mul_eq_one_right (by linear_combination -hx)
  have hcirc : quantumInt x 3 3 = 1 := by
    rw [(quantumInt_values x 3).2.2.2, show ((x : k) ^ (2 * 3))⁻¹ = (x : k) ^ 2 from
      inv_eq_of_mul_eq_one_right (by linear_combination h8)]
    linear_combination (x : k) ^ 2 * hx
  have hfac : quantumFactorial x 3 3 = (x : k) ^ 3 - x := by
    rw [quantumFactorial, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, hcirc, (quantumInt_values x 3).2.1, (quantumInt_values x 3).2.2.1,
      h3]
    ring
  have hfne : (x : k) ^ 3 - x ≠ 0 := by
    intro h
    apply h2
    have h' : (x : k) ^ 2 = 1 := mul_left_cancel₀ hne (by linear_combination h)
    linear_combination hx - ((x : k) ^ 2 + 1) * h'
  have hcoupons : ∑ π, jonesWenzlCoeff x 3 3 π = 1 := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by
      decide
    have hinv : Garside.Perm.invCount (1 : Equiv.Perm (Fin 3)) = 0 ∧
        Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 1) = 1 ∧
        Garside.Perm.invCount (Equiv.swap (1 : Fin 3) 2) = 1 ∧
        Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 2 ∧
        Garside.Perm.invCount (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 2 ∧
        Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 2) = 3 := by decide
    obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆⟩ := hinv
    have hneg : -((x ^ (1 - (3 : ℤ)) : kˣ) : k) = (x : k) ^ 2 := by
      rw [show (1 : ℤ) - 3 = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, neg_eq_iff_eq_neg]
      exact inv_eq_of_mul_eq_one_right (by linear_combination -hx)
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [jonesWenzlCoeff, permLength_eq_invCount, i₁, i₂, i₃, i₄, i₅, i₆, hfac,
      show (3 : ℕ).choose 2 = 3 from rfl, Nat.cast_ofNat, hneg]
    refine mul_right_cancel₀ hfne ?_
    have hd : ∀ a b : k, a / ((x : k) ^ 3 - x) * b * ((x : k) ^ 3 - x) = a * b := fun a b => by
      rw [mul_right_comm, div_mul_cancel₀ _ hfne]
    simp only [add_mul, hd]
    linear_combination ((x : k) ^ 11 + 2 * (x : k) ^ 9 + (x : k) ^ 7 - (x : k) ^ 5 - (x : k) ^ 3 +
      (x : k)) * hx
  rcases hv with ((((⟨R, R', -, rfl⟩ | ⟨R, -, rfl⟩) | ⟨R, ε, hε, -, rfl⟩) | ⟨R, -, rfl⟩) |
    ⟨R, w, -, -, rfl⟩) | ⟨R, w, -, -, rfl⟩
  · simp
  · simp only [map_sub, map_smul, Finsupp.linearCombination_single, smul_eq_mul, h3,
      mul_one]
    rw [inv_eq_of_mul_eq_one_right (show (x : k) * -((x : k) ^ 3) = 1 by linear_combination -hx)]
    ring
  · have he : ((x ^ (ε * (((3 : ℕ) : ℤ) ^ 2 - 1)) : kˣ) : k) = 1 := by
      rw [mul_comm, zpow_mul, show (((3 : ℕ) : ℤ) ^ 2 - 1) = ((8 : ℕ) : ℤ) by norm_num,
        zpow_natCast, show x ^ 8 = 1 from Units.ext (by simpa using h8), one_zpow, Units.val_one]
    rw [map_sub, map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single, he]
    simp
  · simp [hcirc]
  · simp [map_sum, hcoupons]
  · simp [map_sum, hcoupons]

/-- So the module is not zero at an `N ≥ 2`: over `k` with such an `x` no graph has the class
zero. -/
theorem skeinClass_ne_zero_three {x : kˣ} (hx : (x : k) ^ 4 = -1) (h2 : (2 : k) ≠ 0)
    {ℓ₀ ℓ₁ : FramedPoints} (R : SpecialRibbonGraph 3 ℓ₀ ℓ₁) : skeinClass x R ≠ 0 := by
  intro h
  rw [skeinClass, Submodule.Quotient.mk_eq_zero] at h
  have h1 : Finsupp.linearCombination k (fun _ => (1 : k)) (Finsupp.single R (1 : k)) = 0 :=
    (Submodule.span_le.2 fun v hv => LinearMap.mem_ker.2
      (sum_eq_zero_of_mem_relations_three hx h2 v hv)) h
  simp at h1

/-- Over `ℂ` such an `x` exists, so there the module of one upward point is not zero. -/
theorem exists_skeinModule_three_nontrivial :
    ∃ x : ℂˣ, (x : ℂ) ^ (2 * 3) ≠ 1 ∧ Nontrivial (skeinModule x 3 one one) := by
  have h : Complex.exp (Real.pi * Complex.I / 4) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  refine ⟨Units.mk0 _ (Complex.exp_ne_zero ((Real.pi : ℂ) * Complex.I / 4)), fun h6 => ?_,
    nontrivial_of_ne _ _ (skeinClass_ne_zero_three
      (x := Units.mk0 _ (Complex.exp_ne_zero ((Real.pi : ℂ) * Complex.I / 4))) h two_ne_zero
      (vertical 3))⟩
  rw [Units.val_mk0] at h6
  have h2 : Complex.exp (Real.pi * Complex.I / 4) ^ 2 = -1 := by
    linear_combination -h6 + Complex.exp (Real.pi * Complex.I / 4) ^ 2 * h
  have h4 : (1 : ℂ) = -1 := by
    linear_combination h - (Complex.exp (Real.pi * Complex.I / 4) ^ 2 - 1) * h2
  norm_num at h4

/-- Members that have nothing in the box agree outside it: a graph with a flag and one without
are no family for two empty pictures. -/
theorem not_isLocalFamily_of_flags {N : ℕ} {ℓ₀ ℓ₁ : FramedPoints}
    {R₀ R₁ : SpecialRibbonGraph N ℓ₀ ℓ₁} (h₀ : ∃ p b, ((fun _ => p), b) ∈ R₀.flags)
    (h₁ : R₁.flags = ∅) : ¬ IsLocalFamily ![R₀, R₁] ![∅, ∅] := by
  rintro ⟨c, h, r, -, -, hagree, hin⟩
  obtain ⟨p, b, hq⟩ := h₀
  by_cases hp : p ∈ boxChart c h r '' interior stdBox
  · have hmem : ((fun _ : I => p), b) ∈
        {q ∈ R₀.flags | ∀ u, q.1 u ∈ boxChart c h r '' stdBox} :=
      ⟨hq, fun _ => image_mono interior_subset hp⟩
    have e := hin 0
    simp only [Matrix.cons_val_zero, image_empty] at e
    exact notMem_empty _ (e ▸ hmem)
  · have e := hagree 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h₁] at e
    have hmem : ((fun _ : I => p), b) ∈
        {q ∈ R₀.flags | ∀ u, q.1 u ∉ boxChart c h r '' interior stdBox} := ⟨hq, fun _ => hp⟩
    rw [e] at hmem
    exact hmem.1

/-- In particular a circle and the empty graph are no family with two empty pictures, wherever the
box is put. -/
theorem not_isLocalFamily_circle_empty (N : ℕ) :
    ¬ IsLocalFamily ![circle N (1 / 2) half_mem, emptyGraph N] ![∅, ∅] := by
  refine not_isLocalFamily_of_flags ⟨((((1 + ((0 : I) : ℝ)) / 12 : ℝ) : ℂ) *
    Complex.exp (((0 : ℝ) : ℂ) * Complex.I), 1 / 2), false, ?_⟩ (flags_emptyGraph N)
  rw [flags_circle]
  exact ⟨ContinuousMap.const I 0, ContinuousMap.const I 0, monotone_const, monotone_const, rfl⟩

/-- Closing sends the middle of the bottom and of the top to `1/2`, at the height `1/2`, and the
middle of the cylinder to the opposite point `-1/2`. -/
theorem closingMap_values :
    closingMap (0, 0) = (((1 / 2 : ℝ) : ℂ), 1 / 2) ∧ closingMap (0, 1) = closingMap (0, 0) ∧
      closingMap (0, 1 / 2) = (((-1 / 2 : ℝ) : ℂ), 1 / 2) := by
  refine ⟨by simp [closingMap], by simp [closingMap], ?_⟩
  have h : 2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast; ring
  simp only [closingMap, h, Complex.exp_pi_mul_I]
  simp
  norm_num

/-- A positive kink occurs and counts as `x ^ (N² - 1)`: over `ℚ` at `x = 2`, `N = 2` a band that
climbs at unit speed and turns once counterclockwise is `8` times a band over the same points. -/
theorem exists_twist_relation :
    ∃ (ℓ : FramedPoints) (R : Fin 2 → SpecialRibbonGraph 2 ℓ ℓ),
      (R 0).annuli = 0 ∧ (R 0).coupons = 0 ∧
      (∀ b (t s : I), (R 0).toFun (.inl (b, t, s)) = (((-1 / 24 : ℝ) : ℂ) +
        ((((s : ℝ) - 1 / 2) / 12 : ℝ) : ℂ) * Complex.exp (2 * Real.pi *
          (((max 0 (min 1 (((t : ℝ) - 1 / 6) * (3 / 2)))) : ℝ) : ℂ) * Complex.I), (t : ℝ))) ∧
      Finsupp.single (R 0) (1 : ℚ) - Finsupp.single (R 1) 8 ∈
        relations (Units.mk0 (2 : ℚ) two_ne_zero) 2 ℓ ℓ := by
  refine ⟨twistPoint, fun i => twistBand 2 (![1, 0] i), rfl, rfl, fun b t s => ?_,
    Or.inl (Or.inl (Or.inl (Or.inr ⟨fun i => twistBand 2 (![1, 0] i), 1, Or.inl rfl, ?_, ?_⟩)))⟩
  · show twistChart 1 ((t : ℝ), (s : ℝ), 0) = _
    simp [twistChart, twistShare, coe_projIcc]
  · convert isLocalFamily_twistBand 2 (![1, 0] : Fin 2 → ℤ) using 1
    funext i
    fin_cases i
    · rfl
    · exact PictureSanity.twistPicture_zero.symm
  · simp [zpow_ofNat]
    norm_num

/-- A band that turns once is not vertical. -/
theorem not_isVertical_twistBand : ¬ (twistBand 1 1).IsVertical := by
  rintro ⟨-, -, h⟩
  obtain ⟨p, w, hw, hf⟩ := h (0 : Fin 1)
  have hd : (twistPoint.direction p : ℂ) = 1 := rfl
  have h1 := congrArg (fun z : ℂ × ℝ => z.1.im) (hf ⟨1 / 3, by norm_num, by norm_num⟩ 1)
  have hp : (p : ℂ) = ((-1 / 24 : ℝ) : ℂ) := Finset.mem_singleton.1 p.2
  change (twistChart 1 (1 / 3, ((1 : I) : ℝ), 0)).1.im = _ at h1
  simp [twistChart, twistShare, coe_projIcc, hd, hp, Complex.exp_im] at h1
  norm_num at h1
  rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h1
  norm_num at h1

/-- The coupon relation at `N = 2`: over `ℚ` at `x = 2` two facing coupons over two points are
`16/17` times the two straight bands minus `8/17` times the crossing in which the band moving
from the left slot to the right one passes on the side of the negative imaginary parts. -/
theorem exists_coupon_relation_two :
    ∃ (ℓ : FramedPoints) (R : Fin 3 → SpecialRibbonGraph 2 ℓ ℓ), ℓ.points.card = 2 ∧
      (R 0).coupons = 2 ∧ (R 1).coupons = 0 ∧ (R 2).coupons = 0 ∧
      ((fun u : I => ((⟨(u : ℝ) / 16 - 5 / 64, -((u : ℝ) * (2 - u)) / 32⟩ : ℂ),
        1 / 4 + (u : ℝ) / 8)), false) ∈ (R 2).flags ∧
      Finsupp.single (R 0) 1 -
          (Finsupp.single (R 1) (16 / 17) + Finsupp.single (R 2) (-8 / 17 : ℚ)) ∈
        relations (Units.mk0 (2 : ℚ) two_ne_zero) 2 ℓ ℓ := by
  let x : ℚˣ := Units.mk0 2 two_ne_zero
  let B : Equiv.Perm (Fin 2) → GeometricBraid 2 := fun π =>
    GeometricBraid.ofWord ((reducedWord π).map fun i => (i, true))
  have hB : ∀ π, (B π).IsSeparated := fun π => GeometricBraid.isSeparated_ofWord _
  let G : Option (Equiv.Perm (Fin 2)) → SpecialRibbonGraph 2 (slots 2) (slots 2) :=
    fun o => o.elim (cutGraph 2) fun π => braidGraph 2 (B π) (hB π)
  obtain ⟨hswap, -, -, hlen⟩ := permLength_values
  obtain ⟨hl, -⟩ := reducedWord_spec (Equiv.swap (0 : Fin 2) 1) [0] hswap
  rw [hlen, List.length_eq_one_iff] at hl
  obtain ⟨i, hi⟩ := hl
  obtain rfl : i = 0 := Fin.ext (by omega)
  refine ⟨slots 2, ![G none, G (some 1), G (some (Equiv.swap 0 1))], card_slots 2, rfl, rfl, rfl,
    ?_, Or.inl (Or.inr ⟨G, _, reducedWord_reduced, isLocalFamily_cutGraph B hB, ?_⟩)⟩
  · show _ ∈ (braidGraph 2 (B (Equiv.swap 0 1)) (hB _)).flags
    rw [flags_braidGraph]
    let τ : C(I, I) := ⟨fun u => ⟨1 / 4 + (u : ℝ) / 8, by linarith [u.2.1],
      by linarith [u.2.2]⟩, by fun_prop⟩
    refine mem_iUnion.2 ⟨0, τ, ContinuousMap.const I ⟨1 / 2, by norm_num⟩,
      fun a b hab => Subtype.mk_le_mk.2 (by linarith [Subtype.coe_le_coe.2 hab]),
      fun _ _ _ => le_rfl, Prod.ext (funext fun u => ?_) rfl⟩
    have hu : (boxTime ((τ u : I) : ℝ) : ℝ) = (u : ℝ) / 4 := by
      show (projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 4 + (u : ℝ) / 8) - 1 / 2) : ℝ) = _
      rw [projIcc_of_mem _ ⟨by linarith [u.2.1], by linarith [u.2.2]⟩]
      ring
    have hs : (B (Equiv.swap 0 1)).strand 0 (boxTime ((τ u : I) : ℝ)) =
        ((u : ℝ) / 2, -((u : ℝ) / 2 * (1 - (u : ℝ) / 2))) := by
      show (GeometricBraid.ofWord ((reducedWord (Equiv.swap (0 : Fin 2) 1)).map fun i =>
        (i, true))).strand 0 _ = _
      rw [hi]
      refine (Path.trans_apply ((GeometricBraid.generator (n := 2) 0 true).strand 0)
        ((GeometricBraid.ofWord (n := 2) []).strand _) _).trans ?_
      rw [dif_pos (by rw [hu]; linarith [u.2.2])]
      refine (GeometricBraid.generatorStrand_apply _ _ _ _).trans (Prod.ext ?_ ?_)
      · simp [GeometricBraid.generatorShift, hu]
        ring
      · simp [GeometricBraid.generatorShift, hu]
        ring
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    · simp [braidChart, braidPoint, hs]
      ring
    · simp [braidChart, braidPoint, hs]
      ring
  · have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide), (jonesWenzlCoeff_two x 2).1,
      (jonesWenzlCoeff_two x 2).2]
    simp [x]
    norm_num

end RelationsSanity
