import Canon.Models.DoubledTetrahedron
import Canon.Topology.ThreeManifold.TuraevViro.Basic
import Canon.Topology.ThreeManifold.TuraevViro.Basic.Widening.Agreement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the Turaev–Viro normalising constants

The constants `η_r = (q - q⁻¹) / (i √(2r))` and `η'_r = (q - q⁻¹) / (i √r)` are computed at
`q = e^{iθ}`, where they are the real numbers `2 sin θ / √(2r)` and `2 sin θ / √r`; at the root
`q = e^{2πi/r}` the second is the real constant `2 sin (2π/r) / √r`, which is `1` for `r = 3`.

The faces of a gluing of `n` tetrahedra are its `4n` sides glued in pairs: there are `2n` of them,
each with two sides of equal weight, and the doubled tetrahedron has four.
-/

namespace TuraevViro.BasicSanity

open Real

/-- The unit `e^{iθ}` of the complex numbers. -/
noncomputable def expUnit (θ : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _)

/-- `e^{iθ} - e^{-iθ} = 2 i sin θ`. -/
theorem expUnit_sub_inv (θ : ℝ) :
    ((expUnit θ : ℂˣ) : ℂ) - ((expUnit θ)⁻¹ : ℂˣ) = 2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [Units.val_inv_eq_inv_val]
  show Complex.exp (θ * Complex.I) - (Complex.exp (θ * Complex.I))⁻¹ = _
  rw [← Complex.exp_neg, Complex.exp_mul_I, show -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- The value of `η_r` at `q = e^{iθ}` is the real number `2 sin θ / √(2r)`: the square root of
`-2r` is taken to be `i √(2r)`. -/
theorem eta_expUnit (r : ℕ) (θ : ℝ) :
    eta r (expUnit θ) = ((2 * Real.sin θ / Real.sqrt (2 * r) : ℝ) : ℂ) := by
  rw [eta, expUnit_sub_inv]
  push_cast
  rw [show (2 : ℂ) * Complex.I * Complex.sin ↑θ = Complex.I * (2 * Complex.sin ↑θ) by ring,
    mul_div_mul_left _ _ Complex.I_ne_zero]

/-- The value of `η'_r` at `q = e^{iθ}` is the real number `2 sin θ / √r`: the square root of
`-r` is taken to be `i √r`. -/
theorem so3Eta_expUnit (r : ℕ) (θ : ℝ) :
    so3Eta r (expUnit θ) = ((2 * Real.sin θ / Real.sqrt r : ℝ) : ℂ) := by
  rw [so3Eta, expUnit_sub_inv]
  push_cast
  rw [show (2 : ℂ) * Complex.I * Complex.sin ↑θ = Complex.I * (2 * Complex.sin ↑θ) by ring,
    mul_div_mul_left _ _ Complex.I_ne_zero]

/-- At the root `q = e^{2πi/r}` the constant `η'_r` is the real number `2 sin (2π/r) / √r`. -/
theorem so3Eta_turaevViroRoot (r : ℕ) :
    so3Eta r (QuantumGroup.turaevViroRoot r) = (rootEta r : ℂ) := by
  have h : QuantumGroup.turaevViroRoot r = expUnit (2 * π / r) := by
    apply Units.ext
    show Complex.exp (2 * π * Complex.I / r) = Complex.exp (((2 * π / r : ℝ) : ℂ) * Complex.I)
    congr 1
    push_cast
    ring
  rw [h, so3Eta_expUnit, rootEta]

/-- The real constant `η_r = 2 sin (2π/r) / √r` at `r = 3`, the first case of the source: it
is `1`. -/
theorem rootEta_three : rootEta 3 = 1 := by
  have h : (2 : ℝ) * π / (3 : ℕ) = π - π / 3 := by push_cast; ring
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [rootEta, h, Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast
  field_simp

/-- At `r = 4` the constant `2 sin (2π/r) / √r` is `2 sin (π/2) / 2 = 1`. -/
theorem rootEta_four : rootEta 4 = 1 := by
  have h : (2 : ℝ) * π / (4 : ℕ) = π / 2 := by push_cast; ring
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [rootEta, h, Real.sin_pi_div_two, h4]
  norm_num

/-- For `r ≥ 3` the constant `2 sin (2π/r) / √r` is positive. -/
theorem rootEta_pos {r : ℕ} (hr : 3 ≤ r) : 0 < rootEta r := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := by linarith
  have h1 : 0 < 2 * π / r := div_pos (by positivity) hpos
  have h2 : 2 * π / r < π := by
    rw [div_lt_iff₀ hpos]
    nlinarith [Real.pi_pos]
  exact div_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)) (Real.sqrt_pos.2 hpos)

/-- Outside the range of the source, at `r = 2`, the constant vanishes: `sin π = 0`. -/
theorem rootEta_two : rootEta 2 = 0 := by
  have h : (2 : ℝ) * π / (2 : ℕ) = π := by push_cast; ring
  rw [rootEta, h, Real.sin_pi, mul_zero, zero_div]

/-- In the first case of the source, `r = 3` and `q = e^{2πi/3}`, the constant `η'_3` is `1`. -/
theorem so3Eta_three : so3Eta 3 (QuantumGroup.turaevViroRoot 3) = 1 := by
  rw [so3Eta_turaevViroRoot, rootEta_three, Complex.ofReal_one]

/-- At `q = i` and `r = 4` the constant `(q - q⁻¹) / (i √r)` is `2i / 2i = 1`. -/
theorem so3Eta_four_I : so3Eta 4 (Units.mk0 Complex.I Complex.I_ne_zero) = 1 := by
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [so3Eta, h4, Units.val_inv_eq_inv_val]
  show (Complex.I - Complex.I⁻¹) / (Complex.I * ((2 : ℝ) : ℂ)) = 1
  rw [Complex.inv_I]
  push_cast
  rw [sub_neg_eq_add, ← two_mul, mul_comm Complex.I]
  exact div_self (mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-- At `q = i` and `r = 2` the constant `(q - q⁻¹) / (i √(2r))` is `2i / 2i = 1`. -/
theorem eta_two_I : eta 2 (Units.mk0 Complex.I Complex.I_ne_zero) = 1 := by
  have h4 : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [eta, h4, Units.val_inv_eq_inv_val]
  show (Complex.I - Complex.I⁻¹) / (Complex.I * ((2 : ℝ) : ℂ)) = 1
  rw [Complex.inv_I]
  push_cast
  rw [sub_neg_eq_add, ← two_mul, mul_comm Complex.I]
  exact div_self (mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-- Replacing `q` by `q⁻¹` changes the sign of `η'_r`. -/
theorem so3Eta_inv (r : ℕ) (q : ℂˣ) : so3Eta r q⁻¹ = -so3Eta r q := by
  rw [so3Eta, so3Eta, inv_inv, ← neg_div, neg_sub]

/-- At `q = 1` the constant `η'_r` vanishes. -/
theorem so3Eta_one (r : ℕ) : so3Eta r 1 = 0 := by
  rw [so3Eta, inv_one, sub_self, zero_div]

/-- The square of `η'_r` is `(q - q⁻¹)² / (-r)`, so that `η'_r` is `(q - q⁻¹)` divided by a
square root of `-r`. -/
theorem so3Eta_sq (r : ℕ) (hr : r ≠ 0) (q : ℂˣ) :
    so3Eta r q ^ 2 * (-(r : ℂ)) = ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2 := by
  have hr' : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr']
    norm_cast
  have hs0 : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero hr']
    exact_mod_cast hr
  rw [so3Eta, div_pow, mul_pow, Complex.I_sq, hs, div_mul_eq_mul_div, neg_one_mul]
  have hr0 : -(r : ℂ) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast hr)
  rw [mul_div_assoc, div_self hr0, mul_one]

/-- The square of `η_r` is `(q - q⁻¹)² / (-2r)`. -/
theorem eta_sq (r : ℕ) (hr : r ≠ 0) (q : ℂˣ) :
    eta r q ^ 2 * (-(2 * (r : ℂ))) = ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2 := by
  have hr' : (0 : ℝ) ≤ 2 * r := by positivity
  have hs : ((Real.sqrt (2 * r) : ℝ) : ℂ) ^ 2 = 2 * (r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr']
    norm_cast
  rw [eta, div_pow, mul_pow, Complex.I_sq, hs, div_mul_eq_mul_div, neg_one_mul]
  have hr0 : -(2 * (r : ℂ)) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero two_ne_zero (by exact_mod_cast hr))
  rw [mul_div_assoc, div_self hr0, mul_one]

/-- The two constants differ by the factor `√2`: `η'_r = √2 · η_r` at the same `q`. -/
theorem so3Eta_eq_sqrt_two_mul_eta (r : ℕ) (q : ℂˣ) :
    so3Eta r q = (Real.sqrt 2 : ℂ) * eta r q := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 two_pos).ne'
  rw [so3Eta, eta, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  field_simp

/-! ### The faces of a gluing of tetrahedra -/

section Face

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- Two sides of tetrahedra are the same face of the glued complex exactly when they are equal or
glued to each other. -/
theorem face_mk_eq_mk_iff (x y : τ × Fin 4) :
    (Quot.mk _ x : g.Face) = Quot.mk _ y ↔ y = x ∨ y = g.partner x :=
  g.face_mk_eq_mk_iff x y

/-- A side and the side it is glued to are one face. -/
theorem face_mk_partner (x : τ × Fin 4) : (Quot.mk _ (g.partner x) : g.Face) = Quot.mk _ x :=
  ((face_mk_eq_mk_iff g x (g.partner x)).2 (Or.inr rfl)).symm

/-- Every face is a side of some tetrahedron. -/
theorem face_exists_mk (f : g.Face) : ∃ x : τ × Fin 4, (Quot.mk _ x : g.Face) = f :=
  Quot.exists_rep f

/-- Every face has exactly two sides. -/
theorem ncard_face_sides (f : g.Face) :
    {x : τ × Fin 4 | (Quot.mk _ x : g.Face) = f}.ncard = 2 := by
  induction f using Quot.ind with
  | mk x =>
    have h : {y : τ × Fin 4 | (Quot.mk _ y : g.Face) = Quot.mk _ x} = {x, g.partner x} := by
      ext y
      rw [Set.mem_ofPred_eq, eq_comm, face_mk_eq_mk_iff]
      simp
    rw [h, Set.ncard_pair (g.partner_ne x).symm]

/-- A gluing of `n` tetrahedra has `2n` faces: the `4n` sides are glued in pairs. -/
theorem natCard_face [Finite τ] : Nat.card g.Face = 2 * Nat.card τ := by
  classical
  have : Fintype τ := Fintype.ofFinite τ
  have : Finite g.Face := by unfold TetrahedralGluing.Face; infer_instance
  have : Fintype g.Face := Fintype.ofFinite _
  let p : τ × Fin 4 → g.Face := fun x => Quot.mk _ x
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv p)
  have h2 : ∀ f : g.Face, Fintype.card {x : τ × Fin 4 // p x = f} = 2 := by
    intro f
    rw [← Nat.card_eq_fintype_card]
    exact ncard_face_sides g f
  rw [Fintype.card_sigma] at h
  simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
    Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- A singular triangulation with `n` tetrahedra has `2n` faces. -/
theorem natCard_face_gluing {M : Type u} [TopologicalSpace M] (T : SingularTriangulation M) :
    Nat.card T.gluing.Face = 2 * T.n := by
  rw [natCard_face, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Without tetrahedra there are no faces. -/
theorem isEmpty_face [IsEmpty τ] : IsEmpty g.Face :=
  ⟨fun f => by
    obtain ⟨x, -⟩ := face_exists_mk g f
    exact isEmptyElim x.1⟩

/-- The weight of a face in the state sum does not depend on the side chosen to compute it. -/
theorem faceWeight_face_out (q : ℂˣ) (c : g.Edge → ℕ) (x : τ × Fin 4) :
    g.faceWeight q c (Quot.mk _ x : g.Face).out.1 (Quot.mk _ x : g.Face).out.2 =
      g.faceWeight q c x.1 x.2 :=
  g.faceWeight_out_mk q c x

/-- The product of the face weights over all `4n` sides is the square of their product over the
`2n` faces: a face is counted once in the state sum, not once for each of its two sides. -/
theorem prod_faceWeight_sides [Fintype τ] (q : ℂˣ) (c : g.Edge → ℕ) :
    ∏ x : τ × Fin 4, g.faceWeight q c x.1 x.2 =
      (∏ᶠ f : g.Face, g.faceWeight q c f.out.1 f.out.2) ^ 2 := by
  classical
  have : Finite g.Face := by unfold TetrahedralGluing.Face; infer_instance
  have : Fintype g.Face := Fintype.ofFinite _
  let p : τ × Fin 4 → g.Face := fun x => Quot.mk _ x
  rw [finprod_eq_prod_of_fintype, ← Finset.prod_pow, ← Finset.prod_fiberwise Finset.univ p]
  refine Finset.prod_congr rfl fun f _ => ?_
  induction f using Quot.ind with
  | mk x =>
    have h : Finset.univ.filter (fun y : τ × Fin 4 => p y = p x) = {x, g.partner x} := by
      ext y
      have hy : p y = p x ↔ y = x ∨ y = g.partner x :=
        eq_comm.trans (face_mk_eq_mk_iff g x y)
      simp [hy]
    change ∏ y ∈ Finset.univ.filter (fun y : τ × Fin 4 => p y = p x), _ = _
    rw [h, Finset.prod_pair (g.partner_ne x).symm, faceWeight_face_out,
      ← g.faceWeight_eq_faceWeight_partner q c x.1 x.2, sq]

/-! The doubled tetrahedron. -/

/-- Two tetrahedra with side `j` of each glued to side `j` of the other by the identity of the
vertex labels. -/
def double : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner f := by simp
  partner_ne f := by
    obtain ⟨t, j⟩ := f
    intro h
    have := congrArg Prod.fst h
    fin_cases t <;> simp at this
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- It is the gluing of the doubled tetrahedron, whose space is the three-sphere. -/
theorem double_eq_doubleGluing : double = Canon.Models.DoubledTetrahedron.doubleGluing :=
  rfl

/-- The two sides numbered `0` of the doubled tetrahedron are one face. -/
theorem face_double_zero : (Quot.mk _ (0, 0) : double.Face) = Quot.mk _ (1, 0) :=
  face_mk_partner double (1, 0)

/-- In the doubled tetrahedron sides with different numbers are different faces. -/
theorem face_double_ne : (Quot.mk _ (0, 0) : double.Face) ≠ Quot.mk _ (1, 1) := by
  rw [Ne, face_mk_eq_mk_iff]
  decide

/-- The faces of the doubled tetrahedron are the four sides of either tetrahedron. -/
theorem face_double_mk_eq_mk_iff (t t' : Fin 2) (j j' : Fin 4) :
    (Quot.mk _ (t, j) : double.Face) = Quot.mk _ (t', j') ↔ j = j' := by
  rw [face_mk_eq_mk_iff]
  revert t t' j j'
  decide

/-- The doubled tetrahedron has four faces. -/
theorem natCard_face_double : Nat.card double.Face = 4 := by
  rw [natCard_face, Nat.card_eq_fintype_card, Fintype.card_fin]

end Face

end TuraevViro.BasicSanity
