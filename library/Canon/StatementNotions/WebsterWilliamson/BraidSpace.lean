import Canon.Soergel.Bimodule
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Sets.Closeds

/-!
# The spaces of a braid word

Every letter of a braid word on `n` strands has a matrix in `SL₂(ℂ)`, up to upper unipotent matrices
from the left, and every strand between two letters has an invertible number that acts on the
matrices above and below it. The matrices form a toric variety. Its homotopy quotient by the torus
of these numbers is the space of the braid with open ends. Its points are the chains of flags in a
sum of `n` Hilbert spaces that end with a sum of lines, one in each of them, and change one subspace
at each letter. The closed braid has one more coordinate for each strand, on which the numbers at
the two ends of the strand act. Both spaces have a Frobenius map, which raises all coordinates to
the second power.

## Main definitions

* `WebsterWilliamson.OpenBraid w`: the homotopy quotient for a braid word `w` with open ends.
* `WebsterWilliamson.ClosedBraid w`: the homotopy quotient for the closure of `w`.
* `WebsterWilliamson.OpenBraid.wall a`: the closed subset where the matrix of the letter `a` is
  triangular.
-/

open scoped lp
open Soergel

noncomputable section

namespace WebsterWilliamson

/-- The coordinatewise square of a square-summable sequence. -/
def square (z : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) :=
  ⟨fun i ↦ z i ^ 2, ((lp.memℓp z).const_mul (‖z‖ : ℂ)).mono' fun i ↦ by
    rw [norm_pow, norm_mul, Complex.norm_real, norm_norm, sq]
    gcongr
    exact lp.norm_apply_le_norm two_ne_zero z i⟩

theorem square_apply (z : ℓ²(ℕ, ℂ)) (i : ℕ) : square z i = z i ^ 2 := rfl

theorem continuous_square : Continuous square := by
  refine continuous_iff_continuousAt.2 fun y ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h (z : ℓ²(ℕ, ℂ)) : ‖square z - square y‖ ≤ ‖z + y‖ * ‖z - y‖ := by
    have h : ‖square z - square y‖ ≤ ‖(‖z + y‖ : ℂ) • (z - y)‖ := by
      refine lp.norm_mono two_ne_zero fun i ↦ ?_
      have : (square z - square y) i = (z + y) i * (z - y) i := by
        simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, square_apply]
        ring
      rw [this, lp.coeFn_smul, Pi.smul_apply, norm_mul, norm_smul, Complex.norm_real, norm_norm]
      gcongr
      exact lp.norm_apply_le_norm two_ne_zero _ i
    rwa [norm_smul, Complex.norm_real, norm_norm] at h
  refine squeeze_zero (fun _ ↦ norm_nonneg _) h ?_
  have : Filter.Tendsto (fun z : ℓ²(ℕ, ℂ) ↦ ‖z + y‖ * ‖z - y‖) (nhds y)
      (nhds (‖y + y‖ * ‖y - y‖)) := Continuous.tendsto (by fun_prop) y
  simpa using this

theorem square_smul (c : ℂ) (z : ℓ²(ℕ, ℂ)) : square (c • z) = c ^ 2 • square z :=
  lp.ext (funext fun i ↦ mul_pow c (z i) 2)

theorem square_ne_zero {z : ℓ²(ℕ, ℂ)} (hz : z ≠ 0) : square z ≠ 0 := fun h ↦
  hz (lp.ext (funext fun i ↦ pow_eq_zero_iff two_ne_zero |>.1
    (congrArg (fun z : ℓ²(ℕ, ℂ) ↦ z i) h)))

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The torus of a braid word with `m` letters: the `m + 1` tuples of `n` invertible numbers for
which the tuples above and below a letter agree outside its two strands and have the same product on
these two strands. -/
def torus : Subgroup (Fin (w.length + 1) → Fin n → ℂˣ) where
  carrier := {t | ∀ a : Fin w.length,
    (∀ q, q ≠ lo n (w.get a).1 → q ≠ hi n (w.get a).1 → t a.castSucc q = t a.succ q) ∧
      t a.castSucc (lo n (w.get a).1) * t a.castSucc (hi n (w.get a).1) =
        t a.succ (lo n (w.get a).1) * t a.succ (hi n (w.get a).1)}
  mul_mem' {t s} ht hs a := ⟨fun q h h' ↦ congrArg₂ (· * ·) ((ht a).1 q h h') ((hs a).1 q h h'), by
    simp only [Pi.mul_apply, mul_mul_mul_comm _ (s _ _), (ht a).2, (hs a).2]⟩
  one_mem' a := ⟨fun _ _ _ ↦ rfl, rfl⟩
  inv_mem' {t} ht a := ⟨fun q h h' ↦ congrArg (·⁻¹) ((ht a).1 q h h'), by
    simp only [Pi.inv_apply, ← mul_inv, (ht a).2]⟩

/-- The second row of the matrix of each letter, and a vector of Hilbert space for each strand, none
of them zero. -/
def Coordinates : Type :=
  (Fin w.length → {r : ℂ × ℂ // r ≠ 0}) × (Fin n → {z : ℓ²(ℕ, ℂ) // z ≠ 0})

instance : TopologicalSpace (Coordinates w) := instTopologicalSpaceProd

variable {w}

/-- The matrix of a letter is multiplied by the numbers before it from the left and by the inverses
of those after it from the right, and the vectors are multiplied by the last numbers. -/
instance : MulAction (torus w) (Coordinates w) where
  smul t x :=
    (fun a ↦ ⟨(t.1 a.castSucc (hi n (w.get a).1) * (x.1 a).1.1 / t.1 a.succ (lo n (w.get a).1),
        t.1 a.castSucc (hi n (w.get a).1) * (x.1 a).1.2 / t.1 a.succ (hi n (w.get a).1)),
          fun h ↦ (x.1 a).2 (by simpa [Prod.ext_iff] using h)⟩,
      fun q ↦ ⟨(t.1 (Fin.last _) q : ℂ) • (x.2 q).1, smul_ne_zero (Units.ne_zero _) (x.2 q).2⟩)
  one_smul x := by
    refine Prod.ext (funext fun a ↦ Subtype.ext (Prod.ext ?_ ?_)) (funext fun q ↦ Subtype.ext ?_)
    · exact (div_one _).trans (one_mul _)
    · exact (div_one _).trans (one_mul _)
    · exact one_smul ℂ _
  mul_smul t s x := by
    refine Prod.ext (funext fun a ↦ Subtype.ext (Prod.ext ?_ ?_)) (funext fun q ↦ Subtype.ext ?_)
    · change ((_ * _ : ℂˣ) : ℂ) * _ / ((_ * _ : ℂˣ) : ℂ) = _ * (_ * _ / _) / _
      rw [Units.val_mul, Units.val_mul]
      ring
    · change ((_ * _ : ℂˣ) : ℂ) * _ / ((_ * _ : ℂˣ) : ℂ) = _ * (_ * _ / _) / _
      rw [Units.val_mul, Units.val_mul]
      ring
    · exact mul_smul _ _ _

namespace Coordinates

theorem continuous_row (a : Fin w.length) : Continuous fun x : Coordinates w ↦ (x.1 a).1 :=
  continuous_subtype_val.comp ((continuous_apply a).comp continuous_fst)

theorem continuous_vector (q : Fin n) : Continuous fun x : Coordinates w ↦ (x.2 q).1 :=
  continuous_subtype_val.comp ((continuous_apply q).comp continuous_snd)

instance : ContinuousConstSMul (torus w) (Coordinates w) where
  continuous_const_smul t :=
    .prodMk (continuous_pi fun a ↦ .subtype_mk (by have := continuous_row a; fun_prop) _)
      (continuous_pi fun q ↦ .subtype_mk (by have := continuous_vector (w := w) q; fun_prop) _)

/-- The squares of all coordinates. -/
def frobenius (x : Coordinates w) : Coordinates w :=
  (fun a ↦ ⟨((x.1 a).1.1 ^ 2, (x.1 a).1.2 ^ 2),
      fun h ↦ (x.1 a).2 (by simpa [Prod.ext_iff] using h)⟩,
    fun q ↦ ⟨square (x.2 q).1, square_ne_zero (x.2 q).2⟩)

theorem continuous_frobenius : Continuous (frobenius : Coordinates w → Coordinates w) :=
  .prodMk (continuous_pi fun a ↦ .subtype_mk (by have := continuous_row a; fun_prop) _)
    (continuous_pi fun q ↦ .subtype_mk (continuous_square.comp (continuous_vector q)) _)

theorem frobenius_smul (t : torus w) (x : Coordinates w) :
    (t • x).frobenius = t ^ 2 • x.frobenius := by
  refine Prod.ext (funext fun a ↦ Subtype.ext (Prod.ext ?_ ?_)) (funext fun q ↦ Subtype.ext ?_)
  · exact (div_pow _ _ 2).trans (congrArg₂ (· / ·) (mul_pow _ _ 2) rfl)
  · exact (div_pow _ _ 2).trans (congrArg₂ (· / ·) (mul_pow _ _ 2) rfl)
  · exact square_smul _ _

end Coordinates

variable (w) in
/-- The homotopy quotient for a braid word with open ends. -/
def OpenBraid : Type := MulAction.orbitRel.Quotient (torus w) (Coordinates w)

namespace OpenBraid

instance : TopologicalSpace (OpenBraid w) := instTopologicalSpaceQuotient

/-- The Frobenius map, which squares all coordinates. -/
def frobenius : C(OpenBraid w, OpenBraid w) where
  toFun := Quotient.map Coordinates.frobenius fun _ x ⟨t, ht⟩ ↦
    ⟨t ^ 2, (x.frobenius_smul t).symm.trans (congrArg _ ht)⟩
  continuous_toFun := Coordinates.continuous_frobenius.quotient_map' _

/-- The closed subset where the matrix of the letter `a` is triangular. -/
def wall (a : Fin w.length) : TopologicalSpace.Closeds (OpenBraid w) where
  carrier := {y | Quotient.lift (fun x : Coordinates w ↦ (x.1 a).1.1 = 0) (by
    rintro _ x ⟨t, rfl⟩
    change (_ * _ / _ = (0 : ℂ)) = _
    simp) y}
  isClosed' := isQuotientMap_quot_mk.isClosed_preimage.1
    (isClosed_eq (continuous_fst.comp (Coordinates.continuous_row a)) continuous_const)

theorem preimage_wall (a : Fin w.length) :
    frobenius ⁻¹' (wall a : Set (OpenBraid w)) = wall a := by
  ext ⟨x⟩
  exact pow_eq_zero_iff two_ne_zero

end OpenBraid

variable (w) in
/-- The coordinates of a braid word, and an invertible number for each strand of its closure. -/
def ClosedCoordinates : Type := Coordinates w × (Fin n → ℂˣ)

instance : TopologicalSpace (ClosedCoordinates w) := instTopologicalSpaceProd

/-- The number of a strand of the closure is multiplied by the last number of the strand and divided
by the first one. -/
instance : MulAction (torus w) (ClosedCoordinates w) where
  smul t x := (t • x.1, fun q ↦ t.1 (Fin.last _) q * x.2 q / t.1 0 q)
  one_smul x := Prod.ext (one_smul _ _) (funext fun q ↦ (div_one _).trans (one_mul _))
  mul_smul t s x := Prod.ext (mul_smul _ _ _) (funext fun q ↦ by
    change (t.1 (Fin.last _) q * s.1 (Fin.last _) q) * x.2 q / (t.1 0 q * s.1 0 q) =
      t.1 (Fin.last _) q * (s.1 (Fin.last _) q * x.2 q / s.1 0 q) / t.1 0 q
    rw [mul_assoc, mul_div_assoc', div_div, mul_comm (t.1 0 q)])

variable (w) in
/-- The homotopy quotient for the closure of a braid word. -/
def ClosedBraid : Type := MulAction.orbitRel.Quotient (torus w) (ClosedCoordinates w)

namespace ClosedBraid

instance : TopologicalSpace (ClosedBraid w) := instTopologicalSpaceQuotient

/-- The Frobenius map, which squares all coordinates. -/
def frobenius : C(ClosedBraid w, ClosedBraid w) where
  toFun := Quotient.map (fun x ↦ (x.1.frobenius, x.2 ^ 2)) fun _ x ⟨t, ht⟩ ↦
    ⟨t ^ 2, by
      subst ht
      exact Prod.ext (x.1.frobenius_smul t).symm (funext fun q ↦ by
        change t.1 (Fin.last _) q ^ 2 * x.2 q ^ 2 / t.1 0 q ^ 2 =
          (t.1 (Fin.last _) q * x.2 q / t.1 0 q) ^ 2
        rw [div_pow, mul_pow])⟩
  continuous_toFun := ((Coordinates.continuous_frobenius.comp continuous_fst).prodMk
    (continuous_snd.pow 2)).quotient_map' _

/-- The map that cuts the closure open. -/
def cut : C(ClosedBraid w, OpenBraid w) where
  toFun := Quotient.map Prod.fst fun _ _ ⟨t, ht⟩ ↦ ⟨t, congrArg Prod.fst ht⟩
  continuous_toFun := continuous_fst.quotient_map' _

theorem cut_frobenius (y : ClosedBraid w) : cut (frobenius y) = (cut y).frobenius := by
  obtain ⟨y⟩ := y
  rfl

end ClosedBraid

end WebsterWilliamson
