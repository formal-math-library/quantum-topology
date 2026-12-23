import Canon.Soergel.Bimodule
import Canon.Lemmas.Soergel.Demazure
import Canon.Lemmas.Soergel.Basic
import Canon.Published3.Soergel.CrossingAbsorption

/-!
# Tests for the bimodules `B_i`

* The strands of a crossing, the transposition of the two variables and its invariants: the sum
  and the product of the two variables are invariant, the variables themselves are not.
* The actions of the variables on `B_i`, its differential and its degrees: `1 ⊗ 1` has degree
  `-1` and spans the part of that degree, and there is nothing below.
* Invariant polynomials pass through the tensor product, so that symmetric expressions in the two
  variables act in the same way from both sides, while `x ⊗ 1 ≠ 1 ⊗ x`.
* `B_i` is free of rank two as a left module over the polynomial ring, on `1 ⊗ 1` and `1 ⊗ x`;
  the coordinates are given by the divided difference operator.
* The square `B_i ⊗ B_i` is the sum of `B_i(-1)` and `B_i(1)`.
-/

namespace Soergel

namespace BimoduleTests

open TensorProduct

/-! ### The strands and the invariant polynomials -/

/-- On three strands the first generator crosses the strands `0` and `1`. -/
theorem lo_three_zero : (lo 3 0).1 = 0 := by decide

/-- On three strands the first generator crosses the strands `0` and `1`. -/
theorem hi_three_zero : (hi 3 0).1 = 1 := by decide

/-- On three strands the second generator crosses the strands `1` and `2`. -/
theorem lo_three_one : (lo 3 1).1 = 1 := by decide

/-- On three strands the second generator crosses the strands `1` and `2`. -/
theorem hi_three_one : (hi 3 1).1 = 2 := by decide

/-- The two strands of a crossing are adjacent. -/
theorem hi_val_eq {n : ℕ} (i : Fin (n - 1)) : (hi n i).1 = (lo n i).1 + 1 :=
  rfl

/-- The two strands of a crossing are different. -/
theorem lo_ne_hi {n : ℕ} (i : Fin (n - 1)) : lo n i ≠ hi n i := by
  intro h
  have h' := congrArg Fin.val h
  rw [hi_val_eq] at h'
  omega

/-- The transposition exchanges the two variables. -/
theorem swapVar_X_lo (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    swapVar k n i (MvPolynomial.X (lo n i)) = MvPolynomial.X (hi n i) := by
  rw [swapVar, MvPolynomial.rename_X, Equiv.swap_apply_left]

/-- The transposition exchanges the two variables. -/
theorem swapVar_X_hi (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    swapVar k n i (MvPolynomial.X (hi n i)) = MvPolynomial.X (lo n i) := by
  rw [swapVar, MvPolynomial.rename_X, Equiv.swap_apply_right]

/-- The transposition fixes the other variables. -/
theorem swapVar_X_of_ne (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (j : Fin n)
    (h1 : j ≠ lo n i) (h2 : j ≠ hi n i) :
    swapVar k n i (MvPolynomial.X j) = MvPolynomial.X j := by
  rw [swapVar, MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The sum of the two variables is invariant. -/
theorem X_lo_add_X_hi_mem_invariants (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    (MvPolynomial.X (lo n i) + MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) ∈
      invariants k n i := by
  rw [mem_invariants, map_add, swapVar_X_lo, swapVar_X_hi, add_comm]

/-- The product of the two variables is invariant. -/
theorem X_lo_mul_X_hi_mem_invariants (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    (MvPolynomial.X (lo n i) * MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) ∈
      invariants k n i := by
  rw [mem_invariants, map_mul, swapVar_X_lo, swapVar_X_hi, mul_comm]

/-- The other variables are invariant. -/
theorem X_mem_invariants_of_ne (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (j : Fin n)
    (h1 : j ≠ lo n i) (h2 : j ≠ hi n i) :
    (MvPolynomial.X j : MvPolynomial (Fin n) k) ∈ invariants k n i := by
  rw [mem_invariants, swapVar_X_of_ne k n i j h1 h2]

/-- Neither of the two variables is invariant. -/
theorem X_lo_not_mem_invariants (k : Type) [CommRing k] [Nontrivial k] (n : ℕ)
    (i : Fin (n - 1)) : (MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) ∉ invariants k n i := by
  rw [mem_invariants, swapVar_X_lo]
  intro h
  exact lo_ne_hi i (MvPolynomial.X_injective h).symm

/-! ### The bimodule `B_i` -/

/-- The left action of a variable on `B_i` multiplies the left factor. -/
theorem soergel_xl_tmul (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (j : Fin n)
    (f g : MvPolynomial (Fin n) k) :
    (soergel k n i).xl j (f ⊗ₜ[invariants k n i] g) =
      (MvPolynomial.X j * f) ⊗ₜ[invariants k n i] g := by
  change (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * (f ⊗ₜ[invariants k n i] g) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The right action of a variable on `B_i` multiplies the right factor. -/
theorem soergel_xr_tmul (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (j : Fin n)
    (f g : MvPolynomial (Fin n) k) :
    (soergel k n i).xr j (f ⊗ₜ[invariants k n i] g) =
      f ⊗ₜ[invariants k n i] (MvPolynomial.X j * g) := by
  change (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * (f ⊗ₜ[invariants k n i] g) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The differential of `B_i` is zero. -/
theorem soergel_d (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) : (soergel k n i).d = 0 :=
  rfl

/-- `B_i` is concentrated in homological degree zero. -/
theorem soergel_piece_of_ne (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (a : ℤ) {b : ℤ}
    (hb : b ≠ 0) : (soergel k n i).piece a b = ⊥ := by
  change (if b = 0 then soergelPiece k n i (a + 1) else ⊥) = _
  exact if_neg hb

/-- The tensor `f ⊗ g` of homogeneous polynomials of degrees `p` and `q` has degree `p + q - 1`
in `B_i`. -/
theorem tmul_mem_soergel_piece (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) {p q : ℤ}
    {f g : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n p) (hg : g ∈ polyPiece k n q) :
    f ⊗ₜ[invariants k n i] g ∈ (soergel k n i).piece (p + q - 1) 0 := by
  change f ⊗ₜ[invariants k n i] g ∈ (if (0 : ℤ) = 0 then soergelPiece k n i (p + q - 1 + 1) else ⊥)
  rw [if_pos rfl]
  refine Submodule.subset_span ⟨p, f, g, hf, ?_, rfl⟩
  rwa [show p + q - 1 + 1 - p = q by ring]

/-- The generator `1 ⊗ 1` of `B_i` has degree `-1`. -/
theorem one_tmul_one_mem_soergel_piece (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) ∈
      (soergel k n i).piece (-1) 0 := by
  have h := tmul_mem_soergel_piece k n i (one_mem_polyPiece k n) (one_mem_polyPiece k n)
  rwa [show (0 : ℤ) + 0 - 1 = -1 by norm_num] at h

/-- The same on two strands over the rational numbers. -/
theorem one_tmul_one_mem_soergel_piece_rat :
    (1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[invariants ℚ 2 0] (1 : MvPolynomial (Fin 2) ℚ) ∈
      (soergel ℚ 2 0).piece (-1) 0 :=
  one_tmul_one_mem_soergel_piece ℚ 2 0

/-- Invariant polynomials pass through the tensor product. -/
theorem invariant_mul_tmul (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    {s : MvPolynomial (Fin n) k} (hs : s ∈ invariants k n i) (f g : MvPolynomial (Fin n) k) :
    (s * f) ⊗ₜ[invariants k n i] g = f ⊗ₜ[invariants k n i] (s * g) := by
  have h1 : s * f = (⟨s, hs⟩ : invariants k n i) • f := rfl
  have h2 : s * g = (⟨s, hs⟩ : invariants k n i) • g := rfl
  rw [h1, h2, TensorProduct.smul_tmul]

/-- The sum of the two variables acts on `B_i` in the same way from the left and from the
right. -/
theorem soergel_xl_add_xl (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (soergel k n i).xl (lo n i) t + (soergel k n i).xl (hi n i) t =
      (soergel k n i).xr (lo n i) t + (soergel k n i).xr (hi n i) t := by
  change (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1) * t +
      (MvPolynomial.X (hi n i) ⊗ₜ[invariants k n i] 1) * t =
    (1 ⊗ₜ[invariants k n i] MvPolynomial.X (lo n i)) * t +
      (1 ⊗ₜ[invariants k n i] MvPolynomial.X (hi n i)) * t
  have h := invariant_mul_tmul k n i (X_lo_add_X_hi_mem_invariants k n i) 1 1
  rw [mul_one] at h
  rw [← add_mul, ← add_mul, ← add_tmul, ← tmul_add, h]

/-- The product of the two variables acts on `B_i` in the same way from the left and from the
right. -/
theorem soergel_xl_xl (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (soergel k n i).xl (lo n i) ((soergel k n i).xl (hi n i) t) =
      (soergel k n i).xr (lo n i) ((soergel k n i).xr (hi n i) t) := by
  change (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1) *
      ((MvPolynomial.X (hi n i) ⊗ₜ[invariants k n i] 1) * t) =
    (1 ⊗ₜ[invariants k n i] MvPolynomial.X (lo n i)) *
      ((1 ⊗ₜ[invariants k n i] MvPolynomial.X (hi n i)) * t)
  have h := invariant_mul_tmul k n i (X_lo_mul_X_hi_mem_invariants k n i) 1 1
  rw [mul_one] at h
  rw [← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, h]

/-- The variables of the other strands act on `B_i` in the same way from the left and from the
right. -/
theorem soergel_xl_eq_xr_of_ne (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (j : Fin n)
    (h1 : j ≠ lo n i) (h2 : j ≠ hi n i)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (soergel k n i).xl j t = (soergel k n i).xr j t := by
  change (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * t =
    (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * t
  have h := invariant_mul_tmul k n i (X_mem_invariants_of_ne k n i j h1 h2) 1 1
  rw [mul_one] at h
  rw [h]

/-- The coordinates of an element of `B_i` on `1 ⊗ 1` and `1 ⊗ x`, where `x` is the variable of the
lower strand: the additive map sending `f ⊗ g` to `(f (g - ∂g x), f ∂g)`, where `∂` is the
divided difference operator of the two variables. -/
noncomputable def coordinates (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →+
      MvPolynomial (Fin n) k × MvPolynomial (Fin n) k :=
  TensorProduct.liftAddHom
    { toFun := fun f =>
        { toFun := fun g => (f * (g - demazure (lo n i) (hi n i) g * MvPolynomial.X (lo n i)),
            f * demazure (lo n i) (hi n i) g)
          map_zero' := by simp
          map_add' := fun g g' => by
            rw [map_add]
            exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring) }
      map_zero' := by
        refine AddMonoidHom.ext fun g => ?_
        simp
      map_add' := fun f f' => by
        refine AddMonoidHom.ext fun g => ?_
        exact Prod.ext (add_mul _ _ _) (add_mul _ _ _) }
    (fun r f g => by
      have hr : MvPolynomial.rename (Equiv.swap (lo n i) (hi n i)) r.1 = r.1 :=
        (mem_invariants k n i r.1).mp r.2
      have h1 : r • f = r.1 * f := rfl
      have h2 : r • g = r.1 * g := rfl
      change ((r • f) * (g - demazure (lo n i) (hi n i) g * MvPolynomial.X (lo n i)),
          (r • f) * demazure (lo n i) (hi n i) g) =
        (f * (r • g - demazure (lo n i) (hi n i) (r • g) * MvPolynomial.X (lo n i)),
          f * demazure (lo n i) (hi n i) (r • g))
      rw [h1, h2, demazure_invariant_mul (lo_ne_hi i) hr]
      exact Prod.ext (by ring) (by ring))

/-- The coordinates of a pure tensor. -/
theorem coordinates_tmul (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (f g : MvPolynomial (Fin n) k) :
    coordinates k n i (f ⊗ₜ[invariants k n i] g) =
      (f * (g - demazure (lo n i) (hi n i) g * MvPolynomial.X (lo n i)),
        f * demazure (lo n i) (hi n i) g) :=
  rfl

/-- Every element of `B_i` is the combination of `1 ⊗ 1` and `1 ⊗ x` given by its coordinates. -/
theorem tmul_one_add_tmul_X_coordinates (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (coordinates k n i t).1 ⊗ₜ[invariants k n i] 1 +
      (coordinates k n i t).2 ⊗ₜ[invariants k n i] MvPolynomial.X (lo n i) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [coordinates_tmul]
    have h0 : g - demazure (lo n i) (hi n i) g * MvPolynomial.X (lo n i) ∈ invariants k n i :=
      (mem_invariants k n i _).mpr (rename_swap_sub_demazure_mul_X (lo_ne_hi i) g)
    have h1 : demazure (lo n i) (hi n i) g ∈ invariants k n i :=
      (mem_invariants k n i _).mpr (rename_swap_demazure (lo_ne_hi i) g)
    have e0 := invariant_mul_tmul k n i h0 f 1
    have e1 := invariant_mul_tmul k n i h1 f (MvPolynomial.X (lo n i))
    rw [mul_comm, mul_one] at e0
    rw [mul_comm] at e1
    change (f * (g - demazure (lo n i) (hi n i) g * MvPolynomial.X (lo n i))) ⊗ₜ[invariants k n i] 1
      + (f * demazure (lo n i) (hi n i) g) ⊗ₜ[invariants k n i] MvPolynomial.X (lo n i) = _
    rw [e0, e1, ← tmul_add, sub_add_cancel]
  | add x y hx hy =>
    rw [map_add, Prod.fst_add, Prod.snd_add, add_tmul, add_tmul, add_add_add_comm, hx, hy]

/-- `B_i` is free of rank two as a left module over the polynomial ring, on `1 ⊗ 1` and `1 ⊗ x`,
where `x` is the variable of the lower strand: every element is `p ⊗ 1 + q ⊗ x` for unique
polynomials `p` and `q`. -/
theorem existsUnique_tmul_one_add_tmul_X (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (t : (soergel k n i).carrier) :
    ∃! pq : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k,
      pq.1 ⊗ₜ[invariants k n i] 1 + pq.2 ⊗ₜ[invariants k n i] MvPolynomial.X (lo n i) = t := by
  refine ⟨coordinates k n i t, tmul_one_add_tmul_X_coordinates k n i t, ?_⟩
  rintro ⟨p, q⟩ rfl
  change (p, q) = coordinates k n i (p ⊗ₜ[invariants k n i] 1 +
    q ⊗ₜ[invariants k n i] MvPolynomial.X (lo n i))
  rw [map_add, coordinates_tmul, coordinates_tmul, demazure_one (lo_ne_hi i),
    demazure_X_left (lo_ne_hi i)]
  exact Prod.ext (by simp) (by simp)

/-- The generator `1 ⊗ 1` of `B_i` is not zero. -/
theorem one_tmul_one_ne_zero (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) (i : Fin (n - 1)) :
    (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) ≠ 0 := by
  intro h
  have h' := congrArg (coordinates k n i) h
  rw [coordinates_tmul, map_zero, demazure_one (lo_ne_hi i)] at h'
  have h1 := congrArg Prod.fst h'
  simp at h1

/-- The left and the right action of the variable of the lower strand on `B_i` are different:
`x ⊗ 1 ≠ 1 ⊗ x`. So `B_i` is not the tensor product over the whole polynomial ring. -/
theorem X_lo_tmul_one_ne (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) (i : Fin (n - 1)) :
    (MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (1 : MvPolynomial (Fin n) k) ≠
      (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] MvPolynomial.X (lo n i) := by
  intro h
  have h' := congrArg (coordinates k n i) h
  rw [coordinates_tmul, coordinates_tmul, demazure_one (lo_ne_hi i),
    demazure_X_left (lo_ne_hi i)] at h'
  have h2 := congrArg Prod.snd h'
  simp at h2

/-- On two strands over the rational numbers, the left and the right action of the first variable
on the generator `1 ⊗ 1` of `B_1` are different. -/
theorem soergel_xl_ne_xr_rat :
    (soergel ℚ 2 0).xl 0 ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[invariants ℚ 2 0] 1) ≠
      (soergel ℚ 2 0).xr 0 ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[invariants ℚ 2 0] 1) := by
  rw [soergel_xl_tmul, soergel_xr_tmul, mul_one]
  exact X_lo_tmul_one_ne ℚ 2 0

/-- A polynomial of degree zero is constant. -/
theorem eq_C_of_mem_polyPiece_zero (k : Type) [CommRing k] (n : ℕ) {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n 0) : f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
  refine MvPolynomial.ext _ _ fun d => ?_
  by_cases hd : d = 0
  · rw [hd, MvPolynomial.coeff_zero_C]
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
    by_contra hne
    have h := (mem_polyPiece_iff k n).mp hf d hne
    have h0 : d.degree = 0 := by omega
    exact hd ((Finsupp.degree_eq_zero_iff d).mp h0)

/-- The part of `B_i` of bidegree `(a, 0)` is the part of degree `a + 1` of `R ⊗ R`. -/
theorem soergel_piece_zero (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (a : ℤ) :
    (soergel k n i).piece a 0 = soergelPiece k n i (a + 1) := by
  change (if (0 : ℤ) = 0 then soergelPiece k n i (a + 1) else ⊥) = _
  exact if_pos rfl

/-- `R ⊗ R` vanishes in negative degrees. -/
theorem soergelPiece_eq_bot_of_neg (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) {a : ℤ}
    (ha : a < 0) : soergelPiece k n i a = ⊥ := by
  rw [soergelPiece, Submodule.span_eq_bot]
  rintro _ ⟨p, f, g, hf, hg, rfl⟩
  by_cases hp : p < 0
  · rw [polyPiece_eq_bot_of_neg k n hp, Submodule.mem_bot] at hf
    rw [hf, zero_tmul]
  · rw [polyPiece_eq_bot_of_neg k n (by omega), Submodule.mem_bot] at hg
    rw [hg, tmul_zero]

/-- `R ⊗ R` vanishes in odd degrees. -/
theorem soergelPiece_eq_bot_of_odd (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) {a : ℤ}
    (ha : Odd a) : soergelPiece k n i a = ⊥ := by
  rw [soergelPiece, Submodule.span_eq_bot]
  rintro _ ⟨p, f, g, hf, hg, rfl⟩
  rcases Int.even_or_odd p with hp | hp
  · have hq : Odd (a - p) := by
      rcases ha with ⟨u, rfl⟩
      rcases hp with ⟨v, rfl⟩
      exact ⟨u - v, by ring⟩
    rw [polyPiece_eq_bot_of_odd k n hq, Submodule.mem_bot] at hg
    rw [hg, tmul_zero]
  · rw [polyPiece_eq_bot_of_odd k n hp, Submodule.mem_bot] at hf
    rw [hf, zero_tmul]

/-- The part of degree zero of `R ⊗ R` is spanned by `1 ⊗ 1`. -/
theorem soergelPiece_zero (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    soergelPiece k n i 0 = Submodule.span k {(1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
      (1 : MvPolynomial (Fin n) k)} := by
  refine le_antisymm ?_ ?_
  · rw [soergelPiece, Submodule.span_le]
    rintro _ ⟨p, f, g, hf, hg, rfl⟩
    rcases lt_trichotomy p 0 with hp | hp | hp
    · rw [polyPiece_eq_bot_of_neg k n hp, Submodule.mem_bot] at hf
      rw [hf, zero_tmul]
      exact zero_mem _
    · rw [hp] at hf hg
      rw [sub_zero] at hg
      rw [eq_C_of_mem_polyPiece_zero k n hf, eq_C_of_mem_polyPiece_zero k n hg]
      have h1 : (MvPolynomial.C (MvPolynomial.coeff 0 f) : MvPolynomial (Fin n) k) =
          MvPolynomial.coeff 0 f • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
      have h2 : (MvPolynomial.C (MvPolynomial.coeff 0 g) : MvPolynomial (Fin n) k) =
          MvPolynomial.coeff 0 g • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
      rw [h1, h2, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · rw [polyPiece_eq_bot_of_neg k n (by omega), Submodule.mem_bot] at hg
      rw [hg, tmul_zero]
      exact zero_mem _
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span ⟨0, 1, 1, one_mem_polyPiece k n, ?_, rfl⟩
    rw [sub_zero]
    exact one_mem_polyPiece k n

/-- `B_i` vanishes in degrees below `-1`. -/
theorem soergel_piece_eq_bot_of_lt (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) {a : ℤ}
    (ha : a < -1) : (soergel k n i).piece a 0 = ⊥ := by
  rw [soergel_piece_zero, soergelPiece_eq_bot_of_neg k n i (by omega)]
  rfl

/-- `B_i` vanishes in even degrees. -/
theorem soergel_piece_eq_bot_of_even (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) {a : ℤ}
    (ha : Even a) : (soergel k n i).piece a 0 = ⊥ := by
  rw [soergel_piece_zero, soergelPiece_eq_bot_of_odd k n i ha.add_one]
  rfl

/-- The part of `B_i` of degree `-1` is spanned by `1 ⊗ 1`. -/
theorem soergel_piece_neg_one (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    (soergel k n i).piece (-1) 0 =
      Submodule.span k {(1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (1 : MvPolynomial (Fin n) k)} := by
  rw [soergel_piece_zero, show (-1 : ℤ) + 1 = 0 by norm_num, soergelPiece_zero]

open BimoduleComplex Published3.CrossingAbsorption in
/-- **`B_i ⊗ B_i` is `B_i(-1) ⊕ B_i(1)`**, by two maps of graded bimodules from `B_i` to it, of the
degrees `1` and `-1`. -/
theorem exists_soergel_tensor_soergel (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    ∃ f g : (soergel k n i).carrier →ₗ[k] ((soergel k n i).tensor (soergel k n i)).carrier,
      IsBimodHom _ _ 1 0 f ∧ IsBimodHom _ _ (-1) 0 g ∧ Function.Bijective (f.coprod g) := by
  have h (b) : mergeMap k n i (splitMap k n i b) = 0 := by
    induction b using soergel_induction with
    | mk f h =>
      rw [splitMap_mk, mergeMap_tmul, mul_one, demazure_one (lo_ne_hi i), zero_mul, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  refine ⟨inclusionMap k n i, splitMap k n i, isBimodHom_inclusionMap k n i,
    isBimodHom_splitMap k n i, (injective_iff_map_eq_zero _).2 fun p hp => ?_,
    fun t => ⟨(_, _), inclusionMap_mergeMap_add k n i t⟩⟩
  have h1 := congrArg (mergeMap k n i) hp
  have h2 := congrArg (fun t => leftUnitInv _ (firstMul k n i (soergel k n i) t)) hp
  simp only [LinearMap.coprod_apply, map_add, mergeMap_inclusionMap, h, add_zero, map_zero,
    firstMul_inclusionMap, firstMul_splitMap, zero_add] at h1 h2
  exact Prod.ext h1 (((leftUnitEquiv (soergel k n i)).symm_apply_apply p.2).symm.trans h2)

end BimoduleTests

end Soergel
