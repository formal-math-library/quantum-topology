import Canon.Topology.Instances.ProjectiveSpace
import Mathlib.Analysis.Complex.Circle

open WithLp ComplexConjugate
open scoped Quaternion LinearAlgebra.Projectivization

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

noncomputable section

namespace ProjectiveSpaceSanity

namespace Octonion'

open Octonion

/-- The first component of `mk a b`. -/
@[simp] lemma fst_mk (a b : ℍ[ℝ]) : (mk a b).fst = a := rfl

/-- The second component of `mk a b`. -/
@[simp] lemma snd_mk (a b : ℍ[ℝ]) : (mk a b).snd = b := rfl

/-- `‖(a, b)‖² = N(a)² + N(b)²`. -/
lemma norm_sq (p : Octonion) :
    ‖p‖ ^ 2 = Quaternion.normSq p.fst + Quaternion.normSq p.snd := by
  rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq, ← sq]
  exact WithLp.prod_norm_sq_eq_of_L2 (p : WithLp 2 (ℍ[ℝ] × ℍ[ℝ]))

/-- The quaternion `a + bi + cj + dk`. -/
def quat (a b c d : ℝ) : ℍ[ℝ] := ⟨a, b, c, d⟩

/-- Real part of `quat`. -/
@[simp] lemma quat_re (a b c d : ℝ) : (quat a b c d).re = a := rfl

/-- `i`-part of `quat`. -/
@[simp] lemma quat_imI (a b c d : ℝ) : (quat a b c d).imI = b := rfl

/-- `j`-part of `quat`. -/
@[simp] lemma quat_imJ (a b c d : ℝ) : (quat a b c d).imJ = c := rfl

/-- `k`-part of `quat`. -/
@[simp] lemma quat_imK (a b c d : ℝ) : (quat a b c d).imK = d := rfl

end Octonion'

open Octonion Octonion'

/-- The octonion norm is multiplicative: `N(pq) = N(p) N(q)`. Catches a Cayley–Dickson product
with the conjugation bars dropped or misplaced (e.g. `(a, b)(c, d) = (ac - db, bc + da)`: `N((i, 1)²) = √8 ≠ 2`).
Catalogue: ht-con-octonion. -/
theorem octonion_norm_mul (p q : Octonion) : ‖p * q‖ = ‖p‖ * ‖q‖ := by
  have h : ‖p * q‖ ^ 2 = (‖p‖ * ‖q‖) ^ 2 := by
    rw [mul_pow, norm_sq, norm_sq, norm_sq]
    show Quaternion.normSq (p.fst * q.fst - star q.snd * p.snd) +
      Quaternion.normSq (q.snd * p.fst + p.snd * star q.fst) = _
    simp only [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub,
      Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- `p p̄ = N(p)²` (as the real octonion `(N(p)², 0)`), so `N(p) = √(p p̄)`. Catches a conjugation
that does not conjugate the first component (`(a, b)‾ = (a, -b)`) and a barless product.
Catalogue: ht-con-octonion. -/
theorem octonion_mul_star_self (p : Octonion) :
    p * star p = mk ((‖p‖ ^ 2 : ℝ) : ℍ[ℝ]) 0 := by
  rw [norm_sq]
  show mk (p.fst * star p.fst - star (-p.snd) * p.snd)
      (-p.snd * p.fst + p.snd * star (star p.fst)) =
    mk ((Quaternion.normSq p.fst + Quaternion.normSq p.snd : ℝ) : ℍ[ℝ]) 0
  congr 1
  · refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
      simp only [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub,
        Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg,
        Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_coe, Quaternion.imI_coe,
        Quaternion.imJ_coe, Quaternion.imK_coe] <;> ring
  · refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
      simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] <;> ring

/-- `1 = (1, 0)` is a left unit: `1 · p = p`. Catches the unit placed on the wrong summand
(`1 = (0, 1)`) and a product whose first-factor terms are in the wrong slot.
Catalogue: ht-con-octonion. -/
theorem octonion_one_mul (p : Octonion) : 1 * p = p := by
  show mk (1 * p.fst - star p.snd * 0) (p.snd * 1 + 0 * star p.fst) = mk p.fst p.snd
  rw [one_mul, mul_zero, sub_zero, mul_one, zero_mul, add_zero]

/-- The octonions are not associative: `((i, 0)(j, 0))(0, 1) = (0, k)` but
`(i, 0)((j, 0)(0, 1)) = (0, -k)`. Catches a product that is secretly associative (the
componentwise product of `ℍ × ℍ`, or a doubling of a commutative algebra).
Catalogue: ht-con-octonion. -/
theorem octonion_not_assoc : ∃ p q r : Octonion, p * q * r ≠ p * (q * r) := by
  refine ⟨mk (quat 0 1 0 0) 0, mk (quat 0 0 1 0) 0, mk 0 1, fun h => ?_⟩
  have h1 : (mk (quat 0 1 0 0) 0 * mk (quat 0 0 1 0) 0 * mk 0 1).snd =
      quat 0 1 0 0 * quat 0 0 1 0 := by
    show 1 * (quat 0 1 0 0 * quat 0 0 1 0 - star 0 * 0) +
      (0 * quat 0 1 0 0 + 0 * star (quat 0 0 1 0)) * star 0 = _
    simp only [star_zero, mul_zero, sub_zero, one_mul, zero_mul, add_zero]
  have h2 : (mk (quat 0 1 0 0) 0 * (mk (quat 0 0 1 0) 0 * mk 0 1)).snd =
      quat 0 0 1 0 * quat 0 1 0 0 := by
    show (1 * quat 0 0 1 0 + 0 * star 0) * quat 0 1 0 0 +
      0 * star (quat 0 0 1 0 * 0 - star 1 * 0) = _
    simp only [one_mul, star_zero, mul_zero, add_zero, zero_mul]
  have := congrArg (fun o : Octonion => o.snd.imK) h
  simp only [h1, h2, Quaternion.imK_mul, quat_re, quat_imI, quat_imJ, quat_imK] at this
  norm_num at this

open DivisionAlgebra

/-- `G_ℝ = {1, -1} = S⁰`. Catches `G_K` as the closed (or open) unit ball instead of the unit
sphere, or a sphere of the wrong radius.
Catalogue: ht-con-the-spaces-e-k-and-g-k-for-a-normed-division-algebra-k. -/
theorem unitSphere_real : unitSphere ℝ = {1, -1} := by
  ext x
  simp only [unitSphere, mem_sphere_zero_iff_norm, Real.norm_eq_abs, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact abs_eq zero_le_one

/-- `(3/5, 4/5) ∈ E_ℝ`. Catches `E_K` with unsquared norms (`N(x) + N(y) = 1`) or with the sup
norm of `K × K` (`max (N x) (N y) = 1`).
Catalogue: ht-con-the-spaces-e-k-and-g-k-for-a-normed-division-algebra-k. -/
theorem mem_pairSphere_real : toLp 2 ((3 / 5 : ℝ), (4 / 5 : ℝ)) ∈ pairSphere ℝ := by
  show ‖(3 / 5 : ℝ)‖ ^ 2 + ‖(4 / 5 : ℝ)‖ ^ 2 = 1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  norm_num

/-- `(1, 1) ∉ E_ℝ` and `(0, 0) ∉ E_ℝ`. Catches the sup-norm sphere of `K × K` (which contains
`(1, 1)`) and the closed ball (which contains `(0, 0)`).
Catalogue: ht-con-the-spaces-e-k-and-g-k-for-a-normed-division-algebra-k. -/
theorem not_mem_pairSphere_real :
    toLp 2 ((1 : ℝ), (1 : ℝ)) ∉ pairSphere ℝ ∧ toLp 2 ((0 : ℝ), (0 : ℝ)) ∉ pairSphere ℝ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change ‖(1 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 = 1 at h
    norm_num at h
  · change ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1 at h
    norm_num at h

/-- `(3/5, 4/5) ∈ E_ℝ`. -/
def e₁ : pairSphere ℝ := ⟨toLp 2 (3 / 5, 4 / 5), by
  show ‖(3 / 5 : ℝ)‖ ^ 2 + ‖(4 / 5 : ℝ)‖ ^ 2 = 1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  norm_num⟩

/-- `(-3/5, -4/5) ∈ E_ℝ`. -/
def e₁' : pairSphere ℝ := ⟨toLp 2 (-3 / 5, -4 / 5), by
  show ‖(-3 / 5 : ℝ)‖ ^ 2 + ‖(-4 / 5 : ℝ)‖ ^ 2 = 1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  norm_num⟩

/-- `(1, 0) ∈ E_ℝ`. -/
def f₁ : pairSphere ℝ := ⟨toLp 2 (1, 0), by show ‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1; norm_num⟩

/-- `(0, 1) ∈ E_ℝ`. -/
def f₂ : pairSphere ℝ := ⟨toLp 2 (0, 1), by show ‖(0 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 = 1; norm_num⟩

/-- `(-1) • (3/5, 4/5) = (-3/5, -4/5)` for the action of `G_ℝ` on `E_ℝ`. Catches an action on
one coordinate only (`g • (x, y) = (gx, y)`) or the trivial action.
Catalogue: ht-con-action-of-g-k-on-e-k-and-the-octonionic-equivalence-relation. -/
theorem pairSmul_real_neg_one :
    pairSmul (fun x y : ℝ => norm_mul x y) (-1) (by norm_num) e₁ = e₁' := by
  apply Subtype.ext
  show toLp 2 ((-1 : ℝ) * (3 / 5), (-1 : ℝ) * (4 / 5)) = toLp 2 ((-3 / 5 : ℝ), (-4 / 5 : ℝ))
  congr 1
  norm_num

/-- Over `ℝ`, `(3/5, 4/5) ∼ (-3/5, -4/5)` (`g = -1` acts on both coordinates; `N(x)` and `x̄y`
agree). Catches the equality relation (no identification) and a relation acting on one coordinate
only.
Catalogue: ht-con-action-of-g-k-on-e-k-and-the-octonionic-equivalence-relation. -/
theorem pairSetoid_real_neg : (pairSetoid (V := ℝ)).r e₁ e₁' := by
  show ‖(3 / 5 : ℝ)‖ = ‖(-3 / 5 : ℝ)‖ ∧
    star (3 / 5 : ℝ) * (4 / 5) = star (-3 / 5 : ℝ) * (-4 / 5)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, star_trivial, star_trivial]
  norm_num

/-- Over `ℝ`, `(1, 0) ≁ (0, 1)`: `N(x)` is invariant under `(x, y) ↦ (gx, gy)`, `g = ±1`. Catches
the total relation (the quotient `E_K / ∼` a point) and a relation with `g` ranging over the
unit ball (`g = 0` would identify everything with `(0, 0)`-type points).
Catalogue: ht-con-action-of-g-k-on-e-k-and-the-octonionic-equivalence-relation. -/
theorem not_pairSetoid_real : ¬ (pairSetoid (V := ℝ)).r f₁ f₂ := by
  intro h
  have := h.1
  change ‖(1 : ℝ)‖ = ‖(0 : ℝ)‖ at this
  norm_num at this

/-- `‖a‖² = N(a)²` for quaternions. -/
lemma quat_sq_norm (a : ℍ[ℝ]) : ‖a‖ ^ 2 = Quaternion.normSq a := by
  rw [sq, Quaternion.normSq_eq_norm_mul_self]

/-- `‖i‖ = 1`. -/
lemma norm_quat_i : ‖quat 0 1 0 0‖ = 1 := by
  have h : ‖quat 0 1 0 0‖ ^ 2 = 1 ^ 2 := by
    rw [quat_sq_norm, Quaternion.normSq_def']
    norm_num
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h

/-- `(3/5, 4/5 j) ∈ E_ℍ`. -/
def h₁ : pairSphere ℍ[ℝ] := ⟨toLp 2 ((quat (3 / 5) 0 0 0), (quat 0 0 (4 / 5) 0)), by
  show ‖(quat (3 / 5) 0 0 0)‖ ^ 2 + ‖(quat 0 0 (4 / 5) 0)‖ ^ 2 = 1
  rw [quat_sq_norm, quat_sq_norm, Quaternion.normSq_def', Quaternion.normSq_def']
  norm_num⟩

/-- `(3/5 i, 4/5 k) ∈ E_ℍ`. -/
def h₂ : pairSphere ℍ[ℝ] := ⟨toLp 2 ((quat 0 (3 / 5) 0 0), (quat 0 0 0 (4 / 5))), by
  show ‖(quat 0 (3 / 5) 0 0)‖ ^ 2 + ‖(quat 0 0 0 (4 / 5))‖ ^ 2 = 1
  rw [quat_sq_norm, quat_sq_norm, Quaternion.normSq_def', Quaternion.normSq_def']
  norm_num⟩

/-- Over `ℍ` the Hopf relation is the `G_ℍ`-orbit relation: `(x, y) ∼ (x', y')` (`N(x) = N(x')`,
`x̄y = x̄'y'`) iff `(x', y') = (gx, gy)` for some `g` with `N(g) = 1`. Catches an action by right
multiplication `(x, y) ↦ (xg, yg)` (whose orbits are not the classes of `x̄y`), a relation that
drops the condition `N(x) = N(x')` (which merges `(x, y)` with `(-x, -y)`-type points of other
norms), and one that keeps only `N(x) = N(x')`.
Catalogue: ht-con-action-of-g-k-on-e-k-and-the-octonionic-equivalence-relation. -/
theorem pairSetoid_quaternion_iff (p q : pairSphere ℍ[ℝ]) :
    (pairSetoid (V := ℍ[ℝ])).r p q ↔ PairRel p q := by
  obtain ⟨⟨⟨x, y⟩⟩, hp⟩ := p
  obtain ⟨⟨⟨x', y'⟩⟩, hq⟩ := q
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 at hp
  change ‖x'‖ ^ 2 + ‖y'‖ ^ 2 = 1 at hq
  show ‖x‖ = ‖x'‖ ∧ star x * y = star x' * y' ↔
    ∃ g ∈ unitSphere ℍ[ℝ], (x', y') = (g * x, g * y)
  constructor
  · rintro ⟨hn, hxy⟩
    by_cases hx : x = 0
    · have hx' : x' = 0 := norm_eq_zero.1 (by rw [← hn, hx, norm_zero])
      have hy : ‖y‖ = 1 := by
        rw [hx, norm_zero] at hp
        exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by linarith)
      have hy' : ‖y'‖ = 1 := by
        rw [hx', norm_zero] at hq
        exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by linarith)
      have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy]; exact one_ne_zero)
      refine ⟨y' * y⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_mul, norm_inv, hy, hy',
        inv_one, one_mul]), ?_⟩
      rw [hx, hx', mul_zero, inv_mul_cancel_right₀ hy0]
    · have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      refine ⟨x' * x⁻¹, mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, norm_inv, ← hn, mul_inv_cancel₀ hx0]), ?_⟩
      rw [inv_mul_cancel_right₀ hx]
      congr 1
      have hr : Quaternion.normSq x' = Quaternion.normSq x := by
        rw [← quat_sq_norm, ← quat_sq_norm, hn]
      have hr0 : Quaternion.normSq x ≠ 0 := by rw [← quat_sq_norm]; positivity
      symm
      rw [Quaternion.inv_def, mul_smul_comm, smul_mul_assoc, mul_assoc, hxy, ← mul_assoc,
        Quaternion.self_mul_star, hr, Quaternion.coe_mul_eq_smul, smul_smul, inv_mul_cancel₀ hr0,
        one_smul]
  · rintro ⟨g, hg, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    have hg1 : ‖g‖ = 1 := mem_sphere_zero_iff_norm.1 hg
    refine ⟨by rw [norm_mul, hg1, one_mul], ?_⟩
    rw [star_mul, mul_assoc, ← mul_assoc (star g), Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, hg1, mul_one, Quaternion.coe_one, one_mul]

/-- Over `ℍ`, `(3/5, 4/5 j) ∼ (3/5 i, 4/5 k)` via `g = i` acting on the left (`ij = k`); under
right multiplication the image is `(3/5 i, -4/5 k)`. Catches `(x, y) ∼ (xg, yg)`, which is a
different relation for non-commutative `K`.
Catalogue: ht-con-action-of-g-k-on-e-k-and-the-octonionic-equivalence-relation. -/
theorem pairSetoid_quaternion : (pairSetoid (V := ℍ[ℝ])).r h₁ h₂ :=
  (pairSetoid_quaternion_iff h₁ h₂).2 ⟨(quat 0 1 0 0), mem_sphere_zero_iff_norm.2 norm_quat_i, by
    show ((quat 0 (3 / 5) 0 0), (quat 0 0 0 (4 / 5))) =
      ((quat 0 1 0 0) * (quat (3 / 5) 0 0 0), (quat 0 1 0 0) * (quat 0 0 (4 / 5) 0))
    refine Prod.ext ?_ ?_ <;> refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
      norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul]⟩

/-- The first component of an octonion product. -/
lemma mul_fst' (p q : Octonion) : (p * q).fst = p.fst * q.fst - star q.snd * p.snd := rfl

/-- The second component of an octonion product. -/
lemma mul_snd' (p q : Octonion) : (p * q).snd = q.snd * p.fst + p.snd * star q.fst := rfl

/-- The first component of an octonion conjugate. -/
lemma star_fst' (p : Octonion) : (star p).fst = star p.fst := rfl

/-- The second component of an octonion conjugate. -/
lemma star_snd' (p : Octonion) : (star p).snd = -p.snd := rfl

/-- `‖(q, 0)‖ = 1` for a unit quaternion `q = i, j`. -/
lemma norm_mk_quat {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    ‖mk (quat a b c d) 0‖ = 1 := by
  have h' : ‖mk (quat a b c d) 0‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq]
    show Quaternion.normSq (quat a b c d) + Quaternion.normSq 0 = _
    rw [map_zero, Quaternion.normSq_def', quat_re, quat_imI, quat_imJ, quat_imK]
    linear_combination h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h'

/-- `p₀ = (3/5, (4/5)ℓ) ∈ E_𝕆`, `ℓ = (0, 1)`. -/
def o₀ : pairSphere Octonion :=
  ⟨toLp 2 (mk (quat (3 / 5) 0 0 0) 0, mk 0 (quat (4 / 5) 0 0 0)), by
    show ‖mk (quat (3 / 5) 0 0 0) 0‖ ^ 2 + ‖mk 0 (quat (4 / 5) 0 0 0)‖ ^ 2 = 1
    rw [norm_sq, norm_sq]
    show Quaternion.normSq (quat (3 / 5) 0 0 0) + Quaternion.normSq 0 +
      (Quaternion.normSq 0 + Quaternion.normSq (quat (4 / 5) 0 0 0)) = 1
    rw [Quaternion.normSq_def' (quat (3 / 5) 0 0 0), Quaternion.normSq_def' (quat (4 / 5) 0 0 0),
      map_zero, quat_re, quat_imI, quat_imJ, quat_imK, quat_re, quat_imI, quat_imJ, quat_imK]
    norm_num⟩

/-- `(i, 0) • ((j, 0) • p₀) ∈ E_𝕆`. -/
def o₂ : pairSphere Octonion :=
  pairSmul octonion_norm_mul (mk (quat 0 1 0 0) 0) (norm_mk_quat (by norm_num))
    (pairSmul octonion_norm_mul (mk (quat 0 0 1 0) 0) (norm_mk_quat (by norm_num)) o₀)

/-- Over `𝕆`, `p₀ = (3/5, (4/5)ℓ)` and `p₂ = (i, 0) • ((j, 0) • p₀)` are joined by two steps of
`(x, y) ∼ (gx, gy)` but are not related by the Hopf relation: `x̄y` is `(12/25)ℓ` at `p₀` and
`-(12/25)ℓ` at `p₂` (the associator `[i, j, ℓ] ≠ 0`), so they lie in different fibres
`{(u, um)}` of the octonionic Hopf map. Catches the relation generated by `(x, y) ∼ (gx, gy)`, which
merges Hopf fibres for `K = 𝕆`.
Catalogue: ht-con-action-of-g-k-on-e-k-and-the-octonionic-equivalence-relation. -/
theorem pairSetoid_octonion_hopf :
    Relation.EqvGen PairRel o₀ o₂ ∧ ¬ (pairSetoid (V := Octonion)).r o₀ o₂ := by
  refine ⟨Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ ⟨_, mem_sphere_zero_iff_norm.2 (norm_mk_quat (by norm_num)), rfl⟩)
    (Relation.EqvGen.rel _ _ ⟨_, mem_sphere_zero_iff_norm.2 (norm_mk_quat (by norm_num)), rfl⟩),
    fun h => ?_⟩
  have := congrArg (fun o : Octonion => o.snd.re) h.2
  simp only [o₂, o₀, pairSmul] at this
  simp only [mul_fst', mul_snd', star_fst', star_snd', fst_mk, snd_mk, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_zero,
    Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, Quaternion.re_neg,
    Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, quat_re, quat_imI, quat_imJ,
    quat_imK] at this
  norm_num at this

/-- `q₀ = ((3/5) i, (4/5)ℓ) ∈ E_𝕆`, `ℓ = (0, 1)`. -/
def q₀ : pairSphere Octonion :=
  ⟨toLp 2 (mk (quat 0 (3 / 5) 0 0) 0, mk 0 (quat (4 / 5) 0 0 0)), by
    show ‖mk (quat 0 (3 / 5) 0 0) 0‖ ^ 2 + ‖mk 0 (quat (4 / 5) 0 0 0)‖ ^ 2 = 1
    rw [norm_sq, norm_sq]
    show Quaternion.normSq (quat 0 (3 / 5) 0 0) + Quaternion.normSq 0 +
      (Quaternion.normSq 0 + Quaternion.normSq (quat (4 / 5) 0 0 0)) = 1
    rw [Quaternion.normSq_def' (quat 0 (3 / 5) 0 0), Quaternion.normSq_def' (quat (4 / 5) 0 0 0),
      map_zero, quat_re, quat_imI, quat_imJ, quat_imK, quat_re, quat_imI, quat_imJ, quat_imK]
    norm_num⟩

/-- `q₁ = (j, 0) • q₀ ∈ E_𝕆`. -/
def q₁ : pairSphere Octonion :=
  pairSmul octonion_norm_mul (mk (quat 0 0 1 0) 0) (norm_mk_quat (by norm_num)) q₀

/-- Over `𝕆`, ONE step of Davis–Kirk's `(x, y) ∼ (gx, gy)` leaves the Hopf class:
`q₀ = ((3/5) i, (4/5)ℓ)` and `q₁ = (j, 0) • q₀` satisfy `PairRel q₀ q₁`, but `pairSetoid` does not
relate them (`x̄y` is `-(12/25) iℓ` at `q₀` and `(12/25) iℓ` at `q₁`; the associator
`[i, j, ℓ] ≠ 0`). So for `K = 𝕆` the Hopf relation does not contain the source's literal relation.
Catches a relation containing `(x, y) ∼ (gx, gy)` for `K = 𝕆` (the generated relation
`Relation.EqvGen.setoid PairRel`, or the total relation).
Catalogue: ht-con-action-of-g-k-on-e-k-and-the-octonionic-equivalence-relation. -/
theorem pairRel_not_le_pairSetoid_octonion :
    PairRel q₀ q₁ ∧ ¬ (pairSetoid (V := Octonion)).r q₀ q₁ := by
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 (norm_mk_quat (by norm_num)), rfl⟩, fun h => ?_⟩
  have := congrArg (fun o : Octonion => o.snd.imI) h.2
  simp only [q₁, q₀, pairSmul] at this
  simp only [mul_fst', mul_snd', star_fst', star_snd', fst_mk, snd_mk, Quaternion.imK_mul,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_zero,
    Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, Quaternion.re_neg,
    Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, quat_re, quat_imI, quat_imJ,
    quat_imK] at this
  norm_num at this

/-- A point of `RPⁿ` is the line of a nonzero vector. -/
lemma exists_mk {n : ℕ} (x : FinRealProjectiveSpace n) :
    ∃ (v : 𝔼 (n + 1)) (hv : v ≠ 0), x = Projectivization.mk ℝ v hv :=
  ⟨Projectivization.rep x, Projectivization.rep_nonzero x, (Projectivization.mk_rep x).symm⟩

/-- The normalisation `ℝⁿ⁺¹ ∖ 0 → Sⁿ`, `v ↦ v / ‖v‖`. -/
def normalize (n : ℕ) (v : { v : 𝔼 (n + 1) // v ≠ 0 }) : 𝕊 n :=
  ⟨‖(v : 𝔼 (n + 1))‖⁻¹ • v.1, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)])⟩

/-- `proj : Sⁿ → RPⁿ` is a quotient map for the topology of `ℙ ℝ ℝⁿ⁺¹` (the quotient of
`ℝⁿ⁺¹ ∖ 0`), so `RPⁿ` is `Sⁿ` with antipodal points identified (Milnor–Stasheff, May, Davis–Kirk)
as well as Hatcher's quotient of `ℝⁿ⁺¹ ∖ 0`. Catches a topology on `RPⁿ` finer or coarser than the
quotient one (discrete, indiscrete) and a `proj` that is not onto.
Catalogue: ht-def-real-projective-space. -/
theorem finRealProjectiveSpace_isQuotientMap_proj (n : ℕ) :
    Topology.IsQuotientMap (FinRealProjectiveSpace.proj n) := by
  have hp : Continuous (FinRealProjectiveSpace.proj n) :=
    continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
  have hr : Continuous (normalize n) :=
    ((continuous_subtype_val.norm.inv₀ fun v => norm_ne_zero_iff.2 v.2).smul
      continuous_subtype_val).subtype_mk _
  refine Topology.IsQuotientMap.of_comp hr hp ?_
  have e : FinRealProjectiveSpace.proj n ∘ normalize n =
      fun v : { v : 𝔼 (n + 1) // v ≠ 0 } => Projectivization.mk ℝ v.1 v.2 := by
    funext v
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨‖(v : 𝔼 (n + 1))‖⁻¹, rfl⟩
  rw [e]
  exact isQuotientMap_quotient_mk'

/-- The topology of `RPⁿ` is that of `ℙ ℝ ℝⁿ⁺¹` from `Canon.Topology.VectorBundle.Constructions`
(the base of the tautological bundle) and equals the topology coinduced from `Sⁿ` by `proj`.
Catches a second topology on the carrier `ℙ ℝ ℝⁿ⁺¹` (a diamond with the tautological bundle's
base) and one that is not the antipodal quotient of `Sⁿ`.
Catalogue: ht-def-real-projective-space. -/
theorem finRealProjectiveSpace_topology_eq (n : ℕ) :
    (inferInstance : TopologicalSpace (FinRealProjectiveSpace n)) =
        Projectivization.quotientTopologicalSpace ℝ (𝔼 (n + 1)) ∧
      (inferInstance : TopologicalSpace (FinRealProjectiveSpace n)) =
        TopologicalSpace.coinduced (FinRealProjectiveSpace.proj n) inferInstance :=
  ⟨rfl, (finRealProjectiveSpace_isQuotientMap_proj n).eq_coinduced⟩

/-- `RP⁰` is a single point. Catches an index shift (`ℙ ℝ ℝⁿ⁺²`, making `RP⁰` a circle) and a
carrier of vectors or unit vectors instead of lines (`S⁰` has two points).
Catalogue: ht-def-real-projective-space. -/
theorem finRealProjectiveSpace_zero : Subsingleton (FinRealProjectiveSpace 0) ∧
    Nonempty (FinRealProjectiveSpace 0) := by
  refine ⟨⟨fun x y => ?_⟩, ⟨FinRealProjectiveSpace.proj 0 ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.2 (by rw [EuclideanSpace.single, PiLp.norm_single, norm_one])⟩⟩⟩
  obtain ⟨v, hv, rfl⟩ := exists_mk x
  obtain ⟨w, hw, rfl⟩ := exists_mk y
  have h0 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  have hw0 : w 0 ≠ 0 := fun h => hw (by ext i; rw [h0 i, PiLp.zero_apply]; exact h)
  refine (Projectivization.mk_eq_mk_iff' ℝ v w hv hw).2 ⟨v 0 / w 0, ?_⟩
  ext i
  rw [h0 i, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hw0]

/-- `ℝ² ≅ ℂ`, `(x, y) ↦ x + iy`. -/
abbrev toC : 𝔼 2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- `toC` does not vanish off `0`. -/
lemma toC_ne {v : 𝔼 2} (hv : v ≠ 0) : toC v ≠ 0 :=
  fun h => hv (toC.injective (h.trans (map_zero toC).symm))

/-- The map `RP¹ → S¹`, `[v] ↦ z̄ / z` with `z = toC v`. -/
def rp1ToCircle : FinRealProjectiveSpace 1 → Circle :=
  Projectivization.lift (fun v => Circle.ofConjDivSelf (toC v) (toC_ne v.2)) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t (hab : a = t • b)
    apply Circle.ext
    show conj (toC a) / toC a = conj (toC b) / toC b
    have ht : (t : ℂ) ≠ 0 := fun h => ha (by rw [hab, Complex.ofReal_eq_zero.1 h, zero_smul])
    rw [hab, map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_div_mul_left _ _ ht])

/-- `rp1ToCircle` is continuous (for the quotient topology of `RP¹`). -/
lemma continuous_rp1ToCircle : Continuous rp1ToCircle := by
  have hc : Continuous fun x : 𝕊 1 => toC (x : 𝔼 2) := toC.continuous.comp continuous_subtype_val
  have hne : ∀ x : 𝕊 1, toC (x : 𝔼 2) ≠ 0 := fun x => toC_ne (ne_zero_of_mem_unit_sphere x)
  have h2 : Continuous fun x : 𝕊 1 => Circle.ofConjDivSelf (toC (x : 𝔼 2)) (hne x) :=
    Continuous.subtype_mk ((Complex.continuous_conj.comp hc).div hc hne) _
  exact (finRealProjectiveSpace_isQuotientMap_proj 1).continuous_iff.2 h2

/-- `rp1ToCircle` is injective. -/
lemma rp1ToCircle_injective : Function.Injective rp1ToCircle := by
  intro x y hxy
  obtain ⟨v, hv, rfl⟩ := exists_mk x
  obtain ⟨w, hw, rfl⟩ := exists_mk y
  have h := congrArg (fun c : Circle => (c : ℂ)) hxy
  change conj (toC v) / toC v = conj (toC w) / toC w at h
  rw [div_eq_div_iff (toC_ne hv) (toC_ne hw)] at h
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him
  have key : (toC v).re * (toC w).im = (toC v).im * (toC w).re := by linear_combination him / 2
  have hn : Complex.normSq (toC w) ≠ 0 := (Complex.normSq_pos.2 (toC_ne hw)).ne'
  rw [Complex.normSq_apply] at hn
  refine (Projectivization.mk_eq_mk_iff' ℝ v w hv hw).2
    ⟨((toC v).re * (toC w).re + (toC v).im * (toC w).im) /
      ((toC w).re * (toC w).re + (toC w).im * (toC w).im), toC.injective ?_⟩
  rw [map_smul]
  apply Complex.ext
  · rw [Complex.smul_re, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hn]
    linear_combination (-(toC w).im) * key
  · rw [Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hn]
    linear_combination (toC w).re * key

/-- `rp1ToCircle` is surjective. -/
lemma rp1ToCircle_surjective : Function.Surjective rp1ToCircle := by
  intro c
  obtain ⟨z, hz, hzc⟩ : ∃ z : ℂ, z ≠ 0 ∧ conj z / z = c := by
    by_cases h : (c : ℂ) = -1
    · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
      rw [h, Complex.conj_I, neg_div, div_self Complex.I_ne_zero]
    · have hne : 1 + conj (c : ℂ) ≠ 0 := fun h0 => h (by
        have h1 := congrArg conj h0
        rw [map_add, map_one, Complex.conj_conj, map_zero] at h1
        linear_combination h1)
      refine ⟨1 + conj (c : ℂ), hne, ?_⟩
      have hn : (c : ℂ) * conj (c : ℂ) = 1 := by
        rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
      rw [map_add, map_one, Complex.conj_conj, div_eq_iff hne]
      linear_combination (-1 : ℂ) * hn
  have hz' : toC.symm z ≠ 0 := fun h0 => hz (by simpa using congrArg toC h0)
  refine ⟨Projectivization.mk ℝ (toC.symm z) hz', Circle.ext ?_⟩
  show conj (toC (toC.symm z)) / toC (toC.symm z) = c
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hzc

/-- `RP¹` is homeomorphic to the circle `S¹`. Catches the discrete topology (not
compact) and the indiscrete topology (not Hausdorff) in place of the quotient topology of `Sⁿ`,
and an index shift (`ℙ ℝ ℝ¹`, a point).
Catalogue: ht-def-real-projective-space. -/
theorem finRealProjectiveSpace_one_homeomorph_circle :
    Nonempty (FinRealProjectiveSpace 1 ≃ₜ Circle) := by
  have hp : Continuous (FinRealProjectiveSpace.proj 1) :=
    continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
  have hs : Function.Surjective (FinRealProjectiveSpace.proj 1) := by
    intro x
    obtain ⟨v, hv, rfl⟩ := exists_mk x
    refine ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)])⟩, ?_⟩
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨‖v‖⁻¹, rfl⟩
  have : CompactSpace (FinRealProjectiveSpace 1) := hs.compactSpace hp
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨rp1ToCircle_injective, rp1ToCircle_surjective⟩)
    continuous_rp1ToCircle⟩

/-- The antipodal map `-id : Sⁿ → Sⁿ`. -/
def negMap (n : ℕ) : C(𝕊 n, 𝕊 n) := ⟨fun x => -x, continuous_neg⟩

/-- `-id : Sⁿ → Sⁿ` is antipodal. Catches an antipodality predicate with the sign on the wrong
side (`g (-x) = g x`, even maps), which `-id` fails.
Catalogue: ht-def-antipodal-map. -/
theorem odd_negMap (n : ℕ) : Function.Odd (negMap n) := fun _ => rfl

/-- `-id` induces the identity of `RPⁿ`. Catches an induced map that forgets `g`
(constant at a fixed line) or uses `proj (-g x)` inconsistently with the covering.
Catalogue: ht-def-antipodal-map. -/
theorem map_negMap (n : ℕ) :
    FinRealProjectiveSpace.map (negMap n) (odd_negMap n) = ContinuousMap.id _ := by
  ext x
  obtain ⟨v, hv, rfl⟩ := exists_mk x
  show FinRealProjectiveSpace.proj n (-⟨‖v‖⁻¹ • v, _⟩) = Projectivization.mk ℝ v hv
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-‖v‖⁻¹, by rw [coe_neg_sphere, neg_smul]⟩

/-- A constant map `Sⁿ → Sⁿ` is not antipodal (non-instance). Catches a vacuous antipodality
predicate (e.g. `g (-x) = ± g x`, which every constant map satisfies).
Catalogue: ht-def-antipodal-map. -/
theorem not_odd_const (n : ℕ) (y : 𝕊 n) : ¬ Function.Odd (ContinuousMap.const (𝕊 n) y) := by
  intro h
  have h1 : (y : 𝔼 (n + 1)) = -(y : 𝔼 (n + 1)) := by
    have := congrArg Subtype.val (h y)
    rw [coe_neg_sphere] at this
    exact this
  have h2 : (2 : ℝ) • (y : 𝔼 (n + 1)) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  have h3 := congrArg norm h2
  rw [norm_smul, norm_eq_of_mem_sphere, norm_zero] at h3
  norm_num at h3

/-- The induced map satisfies `f ∘ p_m = p_n ∘ g` (May's defining square). Catches an induced map
that is not the one through the covering (constant, or `[v] ↦ p_n (g e₀)`).
Catalogue: ht-def-antipodal-map. -/
theorem map_proj {m n : ℕ} (g : C(𝕊 m, 𝕊 n)) (hg : Function.Odd g) (x : 𝕊 m) :
    FinRealProjectiveSpace.map g hg (FinRealProjectiveSpace.proj m x) =
      FinRealProjectiveSpace.proj n (g x) := by
  show FinRealProjectiveSpace.proj n (g ⟨‖(x : 𝔼 (m + 1))‖⁻¹ • (x : 𝔼 (m + 1)), _⟩) = _
  exact congrArg (fun y => FinRealProjectiveSpace.proj n (g y)) (Subtype.ext (by
    show ‖(x : 𝔼 (m + 1))‖⁻¹ • (x : 𝔼 (m + 1)) = x
    rw [norm_eq_of_mem_sphere, inv_one, one_smul]))

end ProjectiveSpaceSanity

end
