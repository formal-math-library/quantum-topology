import Canon.Topology.MappingClassGroup.StandardCurves
import Canon.Lemmas.Topology.TorusChain.Genus
import Canon.Lemmas.Topology.TorusChain.TorusOne
import Canon.Models.ChainSurface.SphereZero
import Canon.Surface.Basic.Witnesses.Genus

open Set Real Complex StandardSurface StandardSurface.TorusChain

noncomputable section

namespace StandardCurvesSanity

lemma arg_exp_pi : arg ((Circle.exp π : Circle) : ℂ) = π :=
  Circle.arg_exp (by linarith [pi_pos]) le_rfl

lemma arg_exp_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : arg ((Circle.exp x : Circle) : ℂ) = x := by
  have := abs_le.1 hx
  exact Circle.arg_exp (by linarith [two_le_pi]) (by linarith [two_le_pi])

/-- Near `-1`: `|arg e^{i(π + a)}| = π - |a|` for `|a| ≤ 1`. -/
lemma abs_arg_exp_pi_add {a : ℝ} (ha : |a| ≤ 1) :
    |arg ((Circle.exp (π + a) : Circle) : ℂ)| = π - |a| := by
  have := abs_le.1 ha
  rcases le_or_gt a 0 with h | h
  · rw [Circle.arg_exp (by linarith [two_le_pi]) (by linarith), abs_of_nonpos h,
      abs_of_nonneg (by linarith [two_le_pi])]
    ring
  · have e : Circle.exp (π + a) = Circle.exp (a - π) :=
      Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
    rw [e, Circle.arg_exp (by linarith) (by linarith [two_le_pi]), abs_of_pos h,
      abs_of_nonpos (by linarith [two_le_pi])]
    ring

lemma neg_coe_exp (x : ℝ) :
    -((Circle.exp x : Circle) : ℂ) = ((Circle.exp (π + x) : Circle) : ℂ) := by
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, exp_pi_mul_I]
  ring

/-- A point `x` of `S¹` at angle distance `≤ 1` from `1` is at angle distance `≥ π - 1` from
`-1`. -/
lemma sq_le_arg_neg_exp {x : ℝ} (hx : |x| ≤ 1) :
    (π - |x|) ^ 2 ≤ arg (-((Circle.exp x : Circle) : ℂ)) ^ 2 := by
  rw [neg_coe_exp, ← sq_abs (arg _), abs_arg_exp_pi_add hx]

lemma longitude_dist (θ t : ℝ) (ht : |t| ≤ 1) :
    (π - 1 / 8) ^ 2 ≤ distSqOne (Circle.exp θ, Circle.exp (π + t / 8)) ∧
      (π - 1 / 8) ^ 2 ≤ distSqNegOne (Circle.exp θ, Circle.exp (π + t / 8)) := by
  have ha : |t / 8| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hw : (π - 1 / 8) ^ 2 ≤ arg ((Circle.exp (π + t / 8) : Circle) : ℂ) ^ 2 := by
    rw [← sq_abs (arg _), abs_arg_exp_pi_add (by linarith)]
    exact pow_le_pow_left₀ (by linarith [two_le_pi]) (by linarith) 2
  simp only [distSqOne, distSqNegOne]
  constructor <;> nlinarith [sq_nonneg (arg ((Circle.exp θ : Circle) : ℂ)),
    sq_nonneg (arg (-((Circle.exp θ : Circle) : ℂ)))]

lemma one_div_sixteen_lt : (1 : ℝ) / 16 < (π - 1 / 8) ^ 2 := by
  nlinarith [two_le_pi]

lemma mem_longitude (g : ℕ) (k : Fin (chainLength (g + 1))) (θ t : ℝ) (ht : |t| ≤ 1) :
    (Circle.exp θ, Circle.exp (π + t / 8)) ∈ chainRegion (g + 1) k :=
  ⟨fun _ => one_div_sixteen_lt.trans_le (longitude_dist θ t ht).1,
    fun _ => one_div_sixteen_lt.trans_le (longitude_dist θ t ht).2⟩

/-- Points of the first piece at angle distance `≥ 1` from `(1, 1)` lie on no neck, so they are
identified in `Σ_g` only with themselves. -/
lemma quot_mk_ne {g : ℕ} (a b : ChainPiece g) (ha : a.1.1.val = 0) (hb : b.1.1.val = 0)
    (ha1 : 1 ≤ distSqOne a.1.2) (hb1 : 1 ≤ distSqOne b.1.2) (hab : a.1.2 ≠ b.1.2) :
    (Quot.mk _ a : ChainSpace g) ≠ Quot.mk _ b := by
  let F : ChainPiece g → Option (Circle × Circle) := fun q =>
    if q.1.1.val = 0 ∧ 1 ≤ distSqOne q.1.2 then some q.1.2 else none
  have hF : ∀ x y : ChainPiece g, Neck g x y → F x = F y := by
    rintro x y ⟨hxy, -, hx1, -⟩
    have hx : ¬ (x.1.1.val = 0 ∧ 1 ≤ distSqOne x.1.2) := fun h => (not_le.2 hx1) h.2
    have hy : ¬ (y.1.1.val = 0 ∧ 1 ≤ distSqOne y.1.2) := fun h => by omega
    simp only [F, if_neg hx, if_neg hy]
  intro h
  have := congrArg (Quot.lift F hF) h
  simp only [F, if_pos (And.intro ha ha1), if_pos (And.intro hb hb1),
    Option.some.injEq] at this
  exact hab this

attribute [local simp] StandardSurface.distSqNegOne

/-- The disc removed from summand `k + 1` is centred at `p = (-1, 1)`, where the neck from
`(1, 1)_k` lands and `m_0 = ({-1} × S¹)_1` passes: `p` is at angle distance `0`.
Catches a disc centred elsewhere, e.g. at `(-1, -1)` (sign slip on the second angle). -/
theorem distSqNegOne_neck_centre : distSqNegOne (Circle.exp π, 1) = 0 := by
  simp

/-- The point `(-1, -1)` of the longitude `l = S¹ × {-1}` is not the centre of the disc removed
from summand `k + 1` (it is at angle distance `π` from it), so `l_{k+1}` is not cut there.
Catches a disc centred at `(-1, -1)`, on the longitude. -/
theorem distSqNegOne_longitude_ne_zero : distSqNegOne (Circle.exp π, Circle.exp π) ≠ 0 := by
  simp

/-- `|1/2| ≤ 1`. -/
lemma abs_half_le_one : |(1 / 2 : ℝ)| ≤ 1 := by
  rw [abs_of_pos (by norm_num)]; norm_num

/-- `(e^{i/2}, 1)` is at squared angle distance `ε² = 1/4` from `(1, 1)` (not the junk `0`). -/
theorem distSqOne_exp_half_one : distSqOne (Circle.exp (1 / 2), 1) = 1 / 4 := by
  rw [distSqOne, arg_exp_of_abs_le abs_half_le_one, Circle.coe_one, arg_one]
  norm_num

/-- The neck gluing sends the point `(e^{i/2}, 1)` of the neck circle `ρ = ε` to
`(e^{i(π - 1/2)}, 1)`: it is not the identity (which would fix `(e^{i/2}, 1)`) nor a constant map. -/
theorem neckMap_exp_half_one :
    neckMap (Circle.exp (1 / 2), 1) = (Circle.exp (π - 1 / 2), 1) := by
  rw [neckMap, distSqOne_exp_half_one]
  simp only [arg_exp_of_abs_le abs_half_le_one, Circle.coe_one, arg_one, zero_div,
    Circle.exp_zero]
  norm_num

/-- `Σ₀` has two pieces (the caps) and `Σ₃` three (the tori): not the junk `0`, and not the
identity at `g = 0`. -/
theorem chainLength_zero_three : chainLength 0 = 2 ∧ chainLength 3 = 3 :=
  ⟨rfl, rfl⟩

/-- The point `(-e^{i/2}, 1)` is at squared angle distance `1/4` from `(-1, 1)`. -/
theorem distSqNegOne_exp_pi_sub_half_one :
    distSqNegOne (Circle.exp (π - 1 / 2), 1) = 1 / 4 := by
  have e : -((Circle.exp (π - 1 / 2) : Circle) : ℂ) = ((Circle.exp (-(1 / 2)) : Circle) : ℂ) := by
    rw [show π - 1 / 2 = π + -(1 / 2) by ring, ← neg_coe_exp, neg_neg]
  rw [distSqNegOne, e, arg_exp_of_abs_le (by rw [abs_neg]; exact abs_half_le_one),
    Circle.coe_one, arg_one]
  norm_num

/-- `distSqOne (e^{iπ}, 1) = π²`: the point `(-1, 1)` is far from `(1, 1)`. -/
theorem distSqOne_exp_pi_one : distSqOne (Circle.exp π, 1) = π ^ 2 := by
  rw [distSqOne, arg_exp_pi, Circle.coe_one, arg_one]
  ring

/-- `distSqOne (e^{iπ}, e^{iπ}) = 2π²`: the point `(-1, -1)` is far from `(1, 1)`. -/
theorem distSqOne_exp_pi_exp_pi : distSqOne (Circle.exp π, Circle.exp π) = 2 * π ^ 2 := by
  rw [distSqOne, arg_exp_pi]
  ring

/-- The point `(e^{i/2}, 1)` of the first torus of `Σ₂`, on the neck circle `ρ = ε` about
`(1, 1)`. -/
def neckSource : ChainPiece 2 :=
  ⟨(⟨0, Nat.zero_lt_two⟩, (Circle.exp (1 / 2), 1)),
    ⟨fun _ => by
      show (1 : ℝ) / 16 < distSqOne (Circle.exp (1 / 2), 1)
      rw [distSqOne_exp_half_one]; norm_num,
    fun h => absurd h (lt_irrefl 0)⟩⟩

/-- The point `(e^{i(π - 1/2)}, 1)` of the second torus of `Σ₂`, the image of `neckSource` under
the neck gluing. -/
def neckTarget : ChainPiece 2 :=
  ⟨(⟨1, Nat.one_lt_two⟩, (Circle.exp (π - 1 / 2), 1)),
    ⟨fun h => absurd h (lt_irrefl 1), fun _ => by
      show (1 : ℝ) / 16 < distSqNegOne (Circle.exp (π - 1 / 2), 1)
      rw [distSqNegOne_exp_pi_sub_half_one]; norm_num⟩⟩

/-- The point `(-1, 1)` of the first torus of `Σ₂` (where `m_0` passes). -/
def chainPointMeridian : ChainPiece 2 :=
  ⟨(⟨0, Nat.zero_lt_two⟩, (Circle.exp π, 1)),
    ⟨fun _ => by
      show (1 : ℝ) / 16 < distSqOne (Circle.exp π, 1)
      rw [distSqOne_exp_pi_one]; nlinarith [two_le_pi],
    fun h => absurd h (lt_irrefl 0)⟩⟩

/-- The point `(-1, -1)` of the first torus of `Σ₂` (where `l_1` passes). -/
def chainPointAntipode : ChainPiece 2 :=
  ⟨(⟨0, Nat.zero_lt_two⟩, (Circle.exp π, Circle.exp π)),
    ⟨fun _ => by
      show (1 : ℝ) / 16 < distSqOne (Circle.exp π, Circle.exp π)
      rw [distSqOne_exp_pi_exp_pi]; nlinarith [two_le_pi],
    fun h => absurd h (lt_irrefl 0)⟩⟩

/-- The first torus of `Σ₂` contains `(e^{i/2}, 1)` but not `(1, 1)`, the centre of the removed
connected-sum disc: the carrier is neither empty, nor one point, nor the full product. -/
theorem chainPiece_two_first_torus :
    (∃ a : ChainPiece 2, a.1.1.val = 0 ∧ a.1.2 = (Circle.exp (1 / 2), 1)) ∧
      ¬ ∃ a : ChainPiece 2, a.1.1.val = 0 ∧ a.1.2 = (1, 1) := by
  refine ⟨⟨neckSource, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨⟨k, p⟩, hk⟩, h0, hp⟩
  simp only at h0 hp
  subst hp
  have h1 : (1 : ℝ) / 16 < distSqOne ((1 : Circle), (1 : Circle)) :=
    hk.1 (by show k.val < 1; omega)
  norm_num [distSqOne] at h1

/-- The neck relation of `Σ₂` glues `neckSource` (torus 1) to `neckTarget` (torus 2), and does not
relate `neckSource` to itself: `Neck` is neither always false nor always true. -/
theorem neck_neckSource_neckTarget :
    Neck 2 neckSource neckTarget ∧ ¬ Neck 2 neckSource neckSource := by
  refine ⟨⟨rfl, ?_, ?_, neckMap_exp_half_one.symm⟩, fun h => Nat.succ_ne_self _ h.1.symm⟩
  · show (1 : ℝ) / 16 < distSqOne (Circle.exp (1 / 2), 1)
    rw [distSqOne_exp_half_one]; norm_num
  · show distSqOne (Circle.exp (1 / 2), 1) < 1
    rw [distSqOne_exp_half_one]; norm_num

/-- `Σ₂` has two distinct points, `(-1, 1)_1` and `(-1, -1)_1`: `ChainSpace 2` is neither the empty
nor the one-point type. -/
theorem torusChain_two_distinct :
    (Quot.mk (Neck 2) chainPointMeridian : ChainSpace 2) ≠ Quot.mk (Neck 2) chainPointAntipode := by
  refine quot_mk_ne _ _ rfl rfl ?_ ?_ ?_
  · show 1 ≤ distSqOne (Circle.exp π, 1)
    rw [distSqOne_exp_pi_one]; nlinarith [two_le_pi]
  · show 1 ≤ distSqOne (Circle.exp π, Circle.exp π)
    rw [distSqOne_exp_pi_exp_pi]; nlinarith [two_le_pi]
  · show (Circle.exp π, (1 : Circle)) ≠ (Circle.exp π, Circle.exp π)
    intro hp
    have := congrArg (fun p : Circle × Circle => arg (p.2 : ℂ)) hp
    simp only [Circle.coe_one, arg_one, arg_exp_pi] at this
    exact pi_ne_zero this.symm

/-- The point `(-1, 1)_1` of `Σ₂`. -/
def chainPointP : ChainSpace 2 := Quot.mk _ chainPointMeridian

/-- The point `(-1, -1)_1` of `Σ₂`. -/
def chainPointQ : ChainSpace 2 := Quot.mk _ chainPointAntipode

/-- An angle `φ ∈ [y, 2π - y]` is at angle distance `≥ y` from `0`. -/
theorem sq_le_arg_exp_of_mem {y φ : ℝ} (hy : 0 ≤ y) (h₁ : y ≤ φ) (h₂ : φ ≤ 2 * π - y) :
    y ^ 2 ≤ arg ((Circle.exp φ : Circle) : ℂ) ^ 2 := by
  rcases le_or_gt φ π with h | h
  · rw [Circle.arg_exp (by linarith [pi_pos]) h]
    nlinarith
  · have e : Circle.exp φ = Circle.exp (φ - 2 * π) :=
      Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
    rw [e, Circle.arg_exp (by linarith) (by linarith [pi_pos])]
    nlinarith

/-- An angle `ψ ∈ [-(2π - y), -y]` is at angle distance `≥ y` from `0`. -/
theorem sq_le_arg_exp_of_mem_neg {y ψ : ℝ} (hy : 0 ≤ y) (h₁ : -(2 * π - y) ≤ ψ) (h₂ : ψ ≤ -y) :
    y ^ 2 ≤ arg ((Circle.exp ψ : Circle) : ℂ) ^ 2 := by
  rcases le_or_gt ψ (-π) with h | h
  · have e : Circle.exp ψ = Circle.exp (ψ + 2 * π) :=
      Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    rw [e, Circle.arg_exp (by linarith [pi_pos]) (by linarith)]
    nlinarith
  · rw [Circle.arg_exp h (by linarith [pi_pos])]
    nlinarith

/-- `-e^{i(π + x)} = e^{ix}`. -/
theorem neg_coe_exp_pi_add (x : ℝ) :
    -((Circle.exp (π + x) : Circle) : ℂ) = ((Circle.exp x : Circle) : ℂ) := by
  rw [← neg_coe_exp x, neg_neg]

/-- The framing offset `t / 8` of `|t| ≤ 1` has `|t / 8| ≤ 1 / 8`. -/
theorem abs_div_eight_le {t : ℝ} (ht : |t| ≤ 1) : |t / 8| ≤ 1 / 8 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith

/-- On piece `k`, `mk` is the class of the chart point (a lemma, not a counted row). -/
theorem mk_of_mem {g : ℕ} (k : Fin (chainLength g)) (p : Circle × Circle)
    (h : p ∈ chainRegion g k) : TorusChain.mk k p = Quot.mk _ ⟨(k, p), h⟩ :=
  dif_pos h

/-- `|1/4| ≤ 1`. -/
lemma abs_quarter_le_one : |(1 / 4 : ℝ)| ≤ 1 := by
  rw [abs_of_pos (by norm_num)]; norm_num

/-- `(e^{i/4}, 1)` is at squared angle distance `1/16` from `(1, 1)`: it lies on the boundary
circle of the disc removed from each summand. -/
theorem distSqOne_exp_quarter_one : distSqOne (Circle.exp (1 / 4), 1) = 1 / 16 := by
  rw [distSqOne, arg_exp_of_abs_le abs_quarter_le_one, Circle.coe_one, arg_one]
  norm_num

/-- The neck gluing is an inversion, not a reflection: the point `(e^{i/4}, 1)` at angle distance
`1/4` from `(1, 1)` (the inner end of the neck) goes to `(e^{i(π - 1)}, 1)`, at angle distance `1`
from `(-1, 1)` (the outer end of the neck in the next summand). -/
theorem neckMap_exp_quarter_one :
    neckMap (Circle.exp (1 / 4), 1) = (Circle.exp (π - 1), 1) := by
  rw [neckMap, distSqOne_exp_quarter_one]
  simp only [arg_exp_of_abs_le abs_quarter_le_one, Circle.coe_one, arg_one, zero_div,
    Circle.exp_zero]
  norm_num

/-- On the neck annulus `1/16 < d < 1` about `(1, 1)` the gluing inverts the squared angle
distance: the image is at squared distance `1 / (16 d)` from `(-1, 1)`. So the annulus is carried
into the annulus `1/16 < d' < 1` about `(-1, 1)` of the next summand with its two ends swapped. -/
theorem distSqNegOne_neckMap (p : Circle × Circle) (h : 1 / 16 < distSqOne p) :
    distSqNegOne (neckMap p) = 1 / (16 * distSqOne p) := by
  have hd : 0 < distSqOne p := lt_trans (by norm_num) h
  have hx : arg (p.1 : ℂ) ^ 2 ≤ distSqOne p := by
    rw [distSqOne]; nlinarith [sq_nonneg (arg (p.2 : ℂ))]
  have hy : arg (p.2 : ℂ) ^ 2 ≤ distSqOne p := by
    rw [distSqOne]; nlinarith [sq_nonneg (arg (p.1 : ℂ))]
  have key : ∀ z : ℝ, z ^ 2 ≤ distSqOne p → |z / (4 * distSqOne p)| ≤ 1 := by
    intro z hz
    rw [abs_le_one_iff_mul_self_le_one, ← sq, div_pow, div_le_one (by positivity)]
    nlinarith
  have e : -((Circle.exp (π - arg (p.1 : ℂ) / (4 * distSqOne p)) : Circle) : ℂ) =
      ((Circle.exp (-(arg (p.1 : ℂ) / (4 * distSqOne p))) : Circle) : ℂ) := by
    rw [show π - arg (p.1 : ℂ) / (4 * distSqOne p) =
      π + -(arg (p.1 : ℂ) / (4 * distSqOne p)) by ring, ← neg_coe_exp, neg_neg]
  rw [distSqNegOne, neckMap]
  simp only
  rw [e, arg_exp_of_abs_le (by rw [abs_neg]; exact key _ hx), arg_exp_of_abs_le (key _ hy)]
  have hne : distSqOne p ≠ 0 := hd.ne'
  field_simp
  rw [distSqOne]
  ring

/-- The neck gluing carries the neck annulus about `(1, 1)` into the neck annulus about `(-1, 1)`:
`1/16 < d < 1` gives `1/16 < d' < 1` for the image. -/
theorem neckMap_mem_annulus (p : Circle × Circle) (h₁ : 1 / 16 < distSqOne p)
    (h₂ : distSqOne p < 1) :
    1 / 16 < distSqNegOne (neckMap p) ∧ distSqNegOne (neckMap p) < 1 := by
  have hd : 0 < distSqOne p := lt_trans (by norm_num) h₁
  rw [distSqNegOne_neckMap p h₁]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [div_lt_one (by positivity)]
    linarith

/-- The boundary circle of the removed disc is not part of a summand, and points just outside it
are: in the first torus of `Σ₂` there is no point `(e^{i/4}, 1)` (squared angle distance `1/16`
from `(1, 1)`), while `(e^{i 3/10}, 1)` (squared distance `9/100`) is there. The hole is the closed
disc whose boundary is the inner circle of the neck. -/
theorem chainPiece_two_hole_radius :
    (∃ a : ChainPiece 2, a.1.1.val = 0 ∧ a.1.2 = (Circle.exp (3 / 10), 1)) ∧
      ¬ ∃ a : ChainPiece 2, a.1.1.val = 0 ∧ a.1.2 = (Circle.exp (1 / 4), 1) := by
  have h3 : distSqOne (Circle.exp (3 / 10), 1) = 9 / 100 := by
    rw [distSqOne, arg_exp_of_abs_le (by rw [abs_of_pos (by norm_num)]; norm_num),
      Circle.coe_one, arg_one]
    norm_num
  refine ⟨⟨⟨(⟨0, Nat.zero_lt_two⟩, (Circle.exp (3 / 10), 1)),
    ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 0)⟩⟩, rfl, rfl⟩, ?_⟩
  · show (1 : ℝ) / 16 < distSqOne (Circle.exp (3 / 10), 1)
    rw [h3]; norm_num
  · rintro ⟨⟨⟨k, p⟩, hk⟩, h0, hp⟩
    simp only at h0 hp
    subst hp
    have h1 : (1 : ℝ) / 16 < distSqOne (Circle.exp (1 / 4), (1 : Circle)) :=
      hk.1 (by show k.val < 1; omega)
    rw [distSqOne_exp_quarter_one] at h1
    exact lt_irrefl _ h1

/-- The two caps of `Σ₀` are the open discs of angle radius `1` about `(1, 1)` and `(-1, 1)`:
`(1, 1)` is in the first cap and `(-1, 1)` is not, while `(-1, 1)` is in the second. -/
theorem chainRegion_zero_caps :
    ((1 : Circle), (1 : Circle)) ∈ chainRegion 0 ⟨0, Nat.zero_lt_two⟩ ∧
      (Circle.exp π, (1 : Circle)) ∉ chainRegion 0 ⟨0, Nat.zero_lt_two⟩ ∧
      (Circle.exp π, (1 : Circle)) ∈ chainRegion 0 ⟨1, Nat.one_lt_two⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · show distSqOne ((1 : Circle), (1 : Circle)) < 1
    norm_num [distSqOne]
  · show ¬ distSqOne (Circle.exp π, (1 : Circle)) < 1
    rw [distSqOne_exp_pi_one]
    nlinarith [two_le_pi]
  · show distSqNegOne (Circle.exp π, (1 : Circle)) < 1
    rw [distSqNegOne_neck_centre]
    norm_num

/-- The sphere `Σ₀` is closed up by its second cap: every point of the rim `1/16 < d < 1` of the
first cap is glued to a point of the second cap, its image under the neck inversion. With a
single cap the rim of the disc would stay open. -/
theorem neck_zero_rim (a : ChainPiece 0) (h₀ : a.1.1.val = 0) (h₁ : 1 / 16 < distSqOne a.1.2) :
    ∃ b : ChainPiece 0, Neck 0 a b := by
  obtain ⟨⟨k, p⟩, hp⟩ := a
  have h₂ : distSqOne p < 1 := by
    have := hp
    simp only [chainRegion, if_pos h₀] at this
    exact this
  refine ⟨⟨(⟨1, Nat.one_lt_two⟩, neckMap p), ?_⟩, ?_, h₁, h₂, rfl⟩
  · show distSqNegOne (neckMap p) < 1
    exact (neckMap_mem_annulus p h₁ h₂).2
  · show (1 : ℕ) = k.val + 1
    rw [show k.val = 0 from h₀]

/-- The second (and last) torus of `Σ₂` has its disc removed at `(-1, 1)`, where the neck from
the first torus arrives, and nowhere else: it contains the point `(1, -1)` of its longitude and
does not contain `(-1, 1)`. -/
theorem chainPiece_two_second_torus :
    (∃ a : ChainPiece 2, a.1.1.val = 1 ∧ a.1.2 = (1, Circle.exp π)) ∧
      ¬ ∃ a : ChainPiece 2, a.1.1.val = 1 ∧ a.1.2 = (Circle.exp π, 1) := by
  refine ⟨⟨⟨(⟨1, Nat.one_lt_two⟩, (1, Circle.exp π)),
    ⟨fun h => absurd h (lt_irrefl 1), fun _ => ?_⟩⟩, rfl, rfl⟩, ?_⟩
  · show (1 : ℝ) / 16 < distSqNegOne ((1 : Circle), Circle.exp π)
    rw [distSqNegOne, Circle.coe_one, arg_neg_one, arg_exp_pi]
    nlinarith [two_le_pi]
  · rintro ⟨⟨⟨k, p⟩, hk⟩, h1, hp⟩
    simp only at h1 hp
    subst hp
    have h2 : (1 : ℝ) / 16 < distSqNegOne (Circle.exp π, (1 : Circle)) :=
      hk.2 (by show 0 < k.val; omega)
    rw [distSqNegOne_neck_centre] at h2
    norm_num at h2

/-- In `Σ₂` the copy of the point `(e^{i/2}, 1)` of the first torus is the copy of
`(e^{i(π - 1/2)}, 1)` of the second torus: the two tori are joined along the neck, where the
copies of points of the two summands agree. -/
theorem mk_two_neck :
    (TorusChain.mk (⟨0, Nat.zero_lt_two⟩ : Fin (chainLength 2)) (Circle.exp (1 / 2), 1) :
        ChainSpace 2) =
      TorusChain.mk (⟨1, Nat.one_lt_two⟩ : Fin (chainLength 2)) (Circle.exp (π - 1 / 2), 1) :=
  (mk_of_mem (g := 2) ⟨0, Nat.zero_lt_two⟩ (Circle.exp (1 / 2), 1) neckSource.2).trans
    ((Quot.sound neck_neckSource_neckTarget.1).trans
      (mk_of_mem (g := 2) ⟨1, Nat.one_lt_two⟩ (Circle.exp (π - 1 / 2), 1) neckTarget.2).symm)

/-- The two caps of the sphere `Σ₀` are glued along a neck: some point of the first cap is
identified with a point of the second. The pieces contain both ends of the neck. -/
theorem sphere_caps_glued : ∃ a b : ChainPiece 0, Neck 0 a b := by
  have hd : distSqOne (Circle.exp (1 / 2), (1 : Circle)) = 1 / 4 := distSqOne_exp_half_one
  have hmem : (Circle.exp (1 / 2), (1 : Circle)) ∈ chainRegion 0 ⟨0, Nat.zero_lt_two⟩ := by
    show distSqOne (Circle.exp (1 / 2), (1 : Circle)) < 1
    rw [hd]; norm_num
  obtain ⟨b, hb⟩ := neck_zero_rim ⟨(⟨0, Nat.zero_lt_two⟩, (Circle.exp (1 / 2), 1)), hmem⟩ rfl
    (by show (1 : ℝ) / 16 < distSqOne (Circle.exp (1 / 2), (1 : Circle)); rw [hd]; norm_num)
  exact ⟨_, b, hb⟩

/-- `(e^{i(π - 1/4)}, 1)` is at squared angle distance `1/16` from `(-1, 1)`: it lies on the
boundary circle of the disc removed from each later summand. -/
theorem distSqNegOne_exp_pi_sub_quarter_one :
    distSqNegOne (Circle.exp (π - 1 / 4), 1) = 1 / 16 := by
  have e : -((Circle.exp (π - 1 / 4) : Circle) : ℂ) = ((Circle.exp (-(1 / 4)) : Circle) : ℂ) := by
    rw [show π - 1 / 4 = π + -(1 / 4) by ring, ← neg_coe_exp, neg_neg]
  rw [distSqNegOne, e, arg_exp_of_abs_le (by rw [abs_neg]; exact abs_quarter_le_one),
    Circle.coe_one, arg_one]
  norm_num

/-- The hole of the second torus of `Σ₂` about `(-1, 1)` has the angle radius `1/4` of the hole
about `(1, 1)` in the first: the boundary point `(e^{i(π - 1/4)}, 1)` (squared angle distance
`1/16` from `(-1, 1)`) is not in the second torus, while `(e^{i(π - 3/10)}, 1)` (squared distance
`9/100`) is. The neck from the first torus, whose image is `1/16 < d' < 1`, reaches the whole
collar of this hole; with a smaller hole a ring around it would be glued to nothing. -/
theorem chainPiece_two_second_hole_radius :
    (∃ a : ChainPiece 2, a.1.1.val = 1 ∧ a.1.2 = (Circle.exp (π - 3 / 10), 1)) ∧
      ¬ ∃ a : ChainPiece 2, a.1.1.val = 1 ∧ a.1.2 = (Circle.exp (π - 1 / 4), 1) := by
  have h3 : distSqNegOne (Circle.exp (π - 3 / 10), 1) = 9 / 100 := by
    have e : -((Circle.exp (π - 3 / 10) : Circle) : ℂ) =
        ((Circle.exp (-(3 / 10)) : Circle) : ℂ) := by
      rw [show π - 3 / 10 = π + -(3 / 10) by ring, ← neg_coe_exp, neg_neg]
    rw [distSqNegOne, e, arg_exp_of_abs_le (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num),
      Circle.coe_one, arg_one]
    norm_num
  refine ⟨⟨⟨(⟨1, Nat.one_lt_two⟩, (Circle.exp (π - 3 / 10), 1)),
    ⟨fun h => absurd h (lt_irrefl 1), fun _ => ?_⟩⟩, rfl, rfl⟩, ?_⟩
  · show (1 : ℝ) / 16 < distSqNegOne (Circle.exp (π - 3 / 10), 1)
    rw [h3]; norm_num
  · rintro ⟨⟨⟨k, p⟩, hk⟩, h1, hp⟩
    simp only at h1 hp
    subst hp
    have h2 : (1 : ℝ) / 16 < distSqNegOne (Circle.exp (π - 1 / 4), (1 : Circle)) :=
      hk.2 (by show 0 < k.val; omega)
    rw [distSqNegOne_exp_pi_sub_quarter_one] at h2
    exact lt_irrefl _ h2

/-- In every genus `g ≥ 1` and every summand after the first, the removed disc about `(-1, 1)`
is the closed disc of squared angle radius `1/16`: the point `(e^{i(π - 1/4)}, 1)` on its boundary
is not in the region of summand `k + 1`, and the centre `(-1, 1)` is not either. -/
theorem chainRegion_succ_not_mem_boundary (g : ℕ) (k : Fin (chainLength (g + 1)))
    (hk : 0 < k.val) :
    (Circle.exp (π - 1 / 4), (1 : Circle)) ∉ chainRegion (g + 1) k ∧
      (Circle.exp π, (1 : Circle)) ∉ chainRegion (g + 1) k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 : (1 : ℝ) / 16 < distSqNegOne (Circle.exp (π - 1 / 4), (1 : Circle)) := h.2 hk
    rw [distSqNegOne_exp_pi_sub_quarter_one] at h2
    exact lt_irrefl _ h2
  · have h2 : (1 : ℝ) / 16 < distSqNegOne (Circle.exp π, (1 : Circle)) := h.2 hk
    rw [distSqNegOne_neck_centre] at h2
    norm_num at h2

/-- `(e^{i(π - 1)}, 1)` is at squared angle distance `1` from `(-1, 1)`: it lies on the boundary
circle of the second cap of the sphere. -/
theorem distSqNegOne_exp_pi_sub_one_one : distSqNegOne (Circle.exp (π - 1), 1) = 1 := by
  have e : -((Circle.exp (π - 1) : Circle) : ℂ) = ((Circle.exp (-1) : Circle) : ℂ) := by
    rw [show π - 1 = π + -1 by ring, ← neg_coe_exp, neg_neg]
  rw [distSqNegOne, e, arg_exp_of_abs_le (by rw [abs_neg, abs_one]), Circle.coe_one, arg_one]
  norm_num

/-- The two caps of the sphere `Σ₀` have angle radius exactly `1`: the points `(e^{i}, 1)` and
`(e^{i(π - 1)}, 1)`, at squared angle distance `1` from the centres `(1, 1)` and `(-1, 1)`, lie on
the boundary circles and belong to neither cap, while `(e^{i(π - 1/2)}, 1)` is in the second cap.
The neck carries the rim `1/16 < d < 1` of the first cap onto `1/16 < d' < 1`; with a larger
second cap the ring `d' ≥ 1` would be glued to nothing. -/
theorem chainRegion_zero_cap_rims :
    (Circle.exp 1, (1 : Circle)) ∉ chainRegion 0 ⟨0, Nat.zero_lt_two⟩ ∧
      (Circle.exp (π - 1), (1 : Circle)) ∉ chainRegion 0 ⟨1, Nat.one_lt_two⟩ ∧
      (Circle.exp (π - 1 / 2), (1 : Circle)) ∈ chainRegion 0 ⟨1, Nat.one_lt_two⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · show ¬ distSqOne (Circle.exp 1, (1 : Circle)) < 1
    rw [distSqOne, arg_exp_of_abs_le (by rw [abs_one]), Circle.coe_one, arg_one]
    norm_num
  · show ¬ distSqNegOne (Circle.exp (π - 1), (1 : Circle)) < 1
    rw [distSqNegOne_exp_pi_sub_one_one]
    exact lt_irrefl 1
  · show distSqNegOne (Circle.exp (π - 1 / 2), (1 : Circle)) < 1
    rw [distSqNegOne_exp_pi_sub_half_one]
    norm_num

/-- The neck fills the collar of the hole about `(-1, 1)`: every point `q` of the annulus
`1/16 < d' < 1` about `(-1, 1)` is the image under the neck inversion of a point of the annulus
`1/16 < d < 1` about `(1, 1)`. -/
theorem exists_neckMap_eq (q : Circle × Circle) (h₁ : 1 / 16 < distSqNegOne q)
    (h₂ : distSqNegOne q < 1) :
    ∃ p : Circle × Circle, 1 / 16 < distSqOne p ∧ distSqOne p < 1 ∧ neckMap p = q := by
  set u : ℝ := arg (-(q.1 : ℂ)) with hu
  set v : ℝ := arg (q.2 : ℂ) with hv
  set d : ℝ := distSqNegOne q with hd
  have hduv : d = u ^ 2 + v ^ 2 := rfl
  have hd0 : 0 < d := lt_trans (by norm_num) h₁
  have key : ∀ z : ℝ, z ^ 2 ≤ d → |z / (4 * d)| ≤ 1 := by
    intro z hz
    rw [abs_le_one_iff_mul_self_le_one, ← sq, div_pow, div_le_one (by positivity)]
    nlinarith
  have hu2 : u ^ 2 ≤ d := by rw [hduv]; nlinarith [sq_nonneg v]
  have hv2 : v ^ 2 ≤ d := by rw [hduv]; nlinarith [sq_nonneg u]
  have hp : distSqOne (Circle.exp (-(u / (4 * d))), Circle.exp (v / (4 * d))) = 1 / (16 * d) := by
    rw [distSqOne]
    simp only
    rw [arg_exp_of_abs_le (by rw [abs_neg]; exact key u hu2), arg_exp_of_abs_le (key v hv2)]
    have hne : d ≠ 0 := hd0.ne'
    field_simp
    rw [hduv]
    ring
  refine ⟨(Circle.exp (-(u / (4 * d))), Circle.exp (v / (4 * d))), ?_, ?_, ?_⟩
  · rw [hp, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [hp, div_lt_one (by positivity)]
    linarith
  · rw [neckMap, hp]
    simp only
    rw [arg_exp_of_abs_le (by rw [abs_neg]; exact key u hu2), arg_exp_of_abs_le (key v hv2)]
    have hne : d ≠ 0 := hd0.ne'
    have e₁ : π - -(u / (4 * d)) / (4 * (1 / (16 * d))) = π + u := by
      field_simp
      ring
    have e₂ : v / (4 * d) / (4 * (1 / (16 * d))) = v := by
      field_simp
      ring
    rw [e₁, e₂]
    refine Prod.ext (Circle.ext ?_) (Circle.exp_arg q.2)
    show ((Circle.exp (π + u) : Circle) : ℂ) = (q.1 : ℂ)
    rw [← neg_coe_exp, Circle.coe_exp, hu]
    have hn : ‖-(q.1 : ℂ)‖ = 1 := by rw [norm_neg, Circle.norm_coe]
    have := norm_mul_exp_arg_mul_I (-(q.1 : ℂ))
    rw [hn, ofReal_one, one_mul] at this
    rw [this, neg_neg]

/-- The second cap of the sphere `Σ₀` is closed up by the first: every point of the second cap
outside the closed disc of angle radius `1/4` about `(-1, 1)` is glued to a point of the first
cap. Together with `neck_zero_rim` the two caps overlap exactly along the neck; a larger second
cap would leave a ring glued to nothing. -/
theorem neck_zero_collar (b : ChainPiece 0) (h₀ : b.1.1.val = 1)
    (h₁ : 1 / 16 < distSqNegOne b.1.2) : ∃ a : ChainPiece 0, Neck 0 a b := by
  obtain ⟨⟨k, q⟩, hq⟩ := b
  have h₂ : distSqNegOne q < 1 := by
    have := hq
    simp only [chainRegion,
      if_neg (show ¬ k.val = 0 by rw [show k.val = 1 from h₀]; exact one_ne_zero)] at this
    exact this
  obtain ⟨p, hp₁, hp₂, hpq⟩ := exists_neckMap_eq q h₁ h₂
  refine ⟨⟨(⟨0, Nat.zero_lt_two⟩, p), ?_⟩, ?_, hp₁, hp₂, hpq.symm⟩
  · show distSqOne p < 1
    exact hp₂
  · show k.val = 0 + 1
    rw [show k.val = 1 from h₀]

/-- In `Σ₂` the collar `d' < 1` of the hole of the second torus is filled by the neck from the
first torus: every point of the second torus at squared angle distance `< 1` from `(-1, 1)` is
glued to a point of the first torus. With a smaller hole about `(-1, 1)` the points between the
two radii would be glued to nothing, and the quotient would be no closed surface. -/
theorem neck_two_collar (b : ChainPiece 2) (h₀ : b.1.1.val = 1)
    (h₂ : distSqNegOne b.1.2 < 1) : ∃ a : ChainPiece 2, Neck 2 a b := by
  obtain ⟨⟨k, q⟩, hq⟩ := b
  have h₁ : 1 / 16 < distSqNegOne q :=
    hq.2 (by show 0 < k.val; rw [show k.val = 1 from h₀]; exact one_pos)
  obtain ⟨p, hp₁, hp₂, hpq⟩ := exists_neckMap_eq q h₁ h₂
  refine ⟨⟨(⟨0, Nat.zero_lt_two⟩, p), ⟨fun _ => hp₁, fun h => absurd h (lt_irrefl 0)⟩⟩, ?_, hp₁,
    hp₂, hpq.symm⟩
  show k.val = 0 + 1
  rw [show k.val = 1 from h₀]

/-- The neck gluing keeps the sense of the second angle while it reverses the first, so it is
orientation preserving, `w = -1 / (4 z)` in the angle coordinate `z` about `(1, 1)`: the point
`(1, e^{i/2})` of the neck circle `ρ = ε` goes to `(-1, e^{i/2})`, not to `(-1, e^{-i/2})` as under
`w = -1 / (4 z̄)`. -/
theorem neckMap_one_exp_half :
    neckMap (1, Circle.exp (1 / 2)) = (Circle.exp π, Circle.exp (1 / 2)) := by
  have hd : distSqOne ((1 : Circle), Circle.exp (1 / 2)) = 1 / 4 := by
    rw [distSqOne]
    simp only [Circle.coe_one, arg_one]
    rw [arg_exp_of_abs_le abs_half_le_one]
    norm_num
  rw [neckMap, hd]
  simp only [arg_exp_of_abs_le abs_half_le_one, Circle.coe_one, arg_one, zero_div, sub_zero]
  norm_num

/-- No disc is removed at the free ends: the point `(1, 1)` lies in the last torus and `(-1, 1)`
in the first, and for `g = 1` the only piece is the whole torus. -/
theorem chainRegion_free_ends (g : ℕ) :
    ((1 : Circle), (1 : Circle)) ∈ chainRegion (g + 1) (Fin.last g) ∧
      (Circle.exp π, (1 : Circle)) ∈ chainRegion (g + 1) (0 : Fin (g + 1)) ∧
      chainRegion 1 (0 : Fin 1) = Set.univ := by
  refine ⟨⟨fun h => absurd h (lt_irrefl g), fun _ => ?_⟩,
    ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 0)⟩, ?_⟩
  · simp only [distSqNegOne, Circle.coe_one, arg_one, arg_neg_one]
    nlinarith [two_le_pi]
  · rw [distSqOne_exp_pi_one]
    nlinarith [two_le_pi]
  · exact Set.eq_univ_of_forall fun p =>
      ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩

/-- The centres `(1, 1)` and `(-1, 1)` of the two caps of `Σ₀` are not glued: they are two points
of the sphere. -/
theorem cap_centres_distinct (a b : ChainPiece 0) (ha : a.1.1.val = 0) (hb : b.1.1.val = 1)
    (ha' : a.1.2 = (1, 1)) (hb' : b.1.2 = (Circle.exp π, 1)) :
    ¬ Neck 0 a b ∧ (Quot.mk _ a : ChainSpace 0) ≠ Quot.mk _ b := by
  have key : ¬ (1 / 16 < distSqOne a.1.2) := by
    rw [ha', distSqOne]
    simp only [Circle.coe_one, arg_one]
    norm_num
  let F : ChainPiece 0 → Prop := fun q => q.1.1.val = 0 ∧ q.1.2 = (1, 1)
  have hF : ∀ x y : ChainPiece 0, Neck 0 x y → F x = F y := by
    rintro x y ⟨hxy, hx1, -, -⟩
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · exfalso
      rw [h.2, distSqOne] at hx1
      simp only [Circle.coe_one, arg_one] at hx1
      norm_num at hx1
    · have := h.1
      omega
  refine ⟨fun h => key h.2.1, fun h => ?_⟩
  have hab : F a = F b := congrArg (Quot.lift F hF) h
  have := (hab ▸ (⟨ha, ha'⟩ : F a) : F b).1
  omega

/-! ### The connected sum -/

/-- The space `ChainSpace g` is a closed surface of genus `g`, for every `g`. -/
theorem isOfType_chainSpace : ∀ g : ℕ, Surface.IsOfType (ChainSpace g) g 0 0
  | 0 => TorusChain.Zero.isOfType_zero
  | g + 1 => TorusChain.Genus.isOfType_succ g

/-- With one torus there is nothing to join: `ChainSpace 1` is the torus. -/
theorem nonempty_homeomorph_torus : Nonempty (Circle × Circle ≃ₜ ChainSpace 1) :=
  ⟨TorusChain.One.torusOneHomeo⟩

/-- Two points of the pieces are one point of the connected sum only if they are the same or the
gluing map of a neck carries one to the other. -/
theorem quot_mk_eq_iff {g : ℕ} {a b : ChainPiece g} :
    (Quot.mk _ a : ChainSpace g) = Quot.mk _ b ↔ a = b ∨ Neck g a b ∨ Neck g b a :=
  TorusChain.Topo.mk_eq_mk_iff

/-- The connected sum of two tori is not a torus: the genus tells them apart. -/
theorem isEmpty_homeomorph_two_one : IsEmpty (ChainSpace 2 ≃ₜ ChainSpace 1) :=
  ⟨fun e => absurd (((isOfType_chainSpace 2).of_homeomorph e).genus_eq (isOfType_chainSpace 1))
    (by norm_num)⟩

end StandardCurvesSanity
