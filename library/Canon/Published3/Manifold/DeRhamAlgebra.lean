/-
The de Rham complex of a manifold as a commutative differential graded algebra.
-/
import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Canon.Lemmas.Links3.Algebra.NegativeGrading
import Canon.Lemmas.Links3.Manifold.WedgeRing
import Mathlib.Algebra.DirectSum.Algebra

/-!
# The de Rham complex as a commutative dg algebra

The smooth differential forms on a manifold `M`, with the wedge product and the exterior derivative,
form a commutative differential graded algebra over the real numbers.

## Main definitions

* `Published3.deRhamAlgebra I M`: this dg algebra.
-/

open scoped Manifold ContDiff DirectSum
open Manifold Published3.WedgeRing

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The smooth real differential forms of all degrees on `M`, with the wedge product. -/
abbrev DeRhamForms : Type _ := ⨁ q : ℕ, smoothForms I M q

namespace DeRhamForms

/-- The wedge product of a form of degree `p` and one of degree `q`. -/
def wedge (p q : ℕ) : smoothForms I M p →ₗ[ℝ] smoothForms I M q →ₗ[ℝ] smoothForms I M (p + q) :=
  LinearMap.mk₂ ℝ
    (fun α β => ⟨wedgeForms α.1 β.1, WedgeAlgebra.isSmoothForm_wedgeForms α.2 β.2⟩)
    (fun _ _ _ => Subtype.ext <| funext fun _ => WedgeAlgebra.wedgeAt_add_left (E := E) _ _ _)
    (fun _ _ _ => Subtype.ext <| funext fun _ => WedgeAlgebra.wedgeAt_smul_left (E := E) _ _ _)
    (fun _ _ _ => Subtype.ext <| funext fun _ => WedgeAlgebra.wedgeAt_add_right (E := E) _ _ _)
    (fun _ _ _ => Subtype.ext <| funext fun _ => WedgeAlgebra.wedgeAt_smul_right (E := E) _ _ _)

/-- The constant function `1`, as a form of degree zero. -/
def unit : smoothForms I M 0 := ⟨functionForm I 1, isSmoothForm_constOfIsEmpty_const 1⟩

instance instGMul : GradedMonoid.GMul fun q : ℕ => smoothForms I M q where
  mul a b := wedge I M _ _ a b

instance instGOne : GradedMonoid.GOne fun q : ℕ => smoothForms I M q where
  one := unit I M

instance instGMonoid : GradedMonoid.GMonoid fun q : ℕ => smoothForms I M q where
  one_mul a := mk_eq_mk (Nat.zero_add _) fun x v => one_wedgeAt (E := E) (a.2.1 x) v
  mul_one a := mk_eq_mk (Nat.add_zero _) fun x v => wedgeAt_one (E := E) (a.2.1 x) v
  mul_assoc a b c := mk_eq_mk (Nat.add_assoc _ _ _) fun x v =>
    WedgeAlgebra.wedgeAt_assoc (E := E) (a.2.1 x) (b.2.1 x) (c.2.1 x) _

instance instGRing : DirectSum.GRing fun q : ℕ => smoothForms I M q where
  mul_zero a := map_zero (wedge I M _ _ a)
  zero_mul b := LinearMap.map_zero₂ (wedge I M _ _) b
  mul_add a b c := map_add (wedge I M _ _ a) b c
  add_mul a b c := LinearMap.map_add₂ (wedge I M _ _) a b c
  natCast n := n • unit I M
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • unit I M
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul (unit I M) n

variable {I M} in
theorem smul_wedge (c : ℝ) (a b : GradedMonoid fun q : ℕ => smoothForms I M q) :
    c • a * b = c • (a * b) :=
  congrArg (GradedMonoid.mk (A := fun q : ℕ => smoothForms I M q) _)
    (LinearMap.map_smul₂ (wedge I M _ _) c a.2 b.2)

variable {I M} in
theorem wedge_smul (c : ℝ) (a b : GradedMonoid fun q : ℕ => smoothForms I M q) :
    a * c • b = c • (a * b) :=
  congrArg (GradedMonoid.mk (A := fun q : ℕ => smoothForms I M q) _)
    (map_smul (wedge I M _ _ a.2) c b.2)

instance instGAlgebra : DirectSum.GAlgebra ℝ fun q : ℕ => smoothForms I M q where
  toFun := (LinearMap.toSpanSingleton ℝ (smoothForms I M 0) (unit I M)).toAddMonoidHom
  map_one := one_smul ℝ (unit I M)
  map_mul r s := by
    show (r * s) • (1 : GradedMonoid fun q : ℕ => smoothForms I M q) = r • 1 * s • 1
    rw [smul_wedge, one_mul, smul_smul]
  commutes r a := by
    show r • 1 * a = a * r • 1
    rw [smul_wedge, wedge_smul, one_mul, mul_one]
  smul_def r a := by
    show r • a = r • 1 * a
    rw [smul_wedge, one_mul]

/-- The forms of degree `q` in the algebra. -/
def of (q : ℕ) : smoothForms I M q →ₗ[ℝ] DeRhamForms I M :=
  DirectSum.lof ℝ ℕ (fun q => smoothForms I M q) q

/-- The forms of degree `-n`: those whose parts of all other degrees vanish. -/
def deg (n : ℤ) : Submodule ℝ (DeRhamForms I M) where
  carrier := {η | ∀ q : ℕ, (q : ℤ) ≠ -n → η q = 0}
  add_mem' h h' q hq := by rw [DirectSum.add_apply, h q hq, h' q hq, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c η h q hq := by rw [DirectSum.smul_apply, h q hq, smul_zero]

/-- The exterior derivative of a form of degree `q`. -/
def diff (q : ℕ) : smoothForms I M q →ₗ[ℝ] smoothForms I M (q + 1) :=
  (extDerivLinear I M q).codRestrict _ fun η => η.2.extDeriv

/-- The exterior derivative on the forms of all degrees. -/
def d : DeRhamForms I M →ₗ[ℝ] DeRhamForms I M :=
  DirectSum.toModule ℝ ℕ _ fun q => of I M (q + 1) ∘ₗ diff I M q

variable {I M} {p q : ℕ}

theorem of_mul_of (α : smoothForms I M p) (β : smoothForms I M q) :
    of I M p α * of I M q β = of I M (p + q) (wedge I M p q α β) :=
  DirectSum.of_mul_of (A := fun q => smoothForms I M q) α β

theorem of_eq_of {α : smoothForms I M p} {β : smoothForms I M q}
    (h : (⟨p, α⟩ : GradedMonoid fun q => smoothForms I M q) = ⟨q, β⟩) : of I M p α = of I M q β :=
  DirectSum.of_eq_of_gradedMonoid_eq h

theorem of_apply (α : smoothForms I M q) : of I M q α q = α :=
  DirectSum.of_eq_same (β := fun q => smoothForms I M q) q α

theorem of_injective : Function.Injective (of I M q) := fun α β h => by
  rw [← of_apply α, h, of_apply]

theorem d_of {q : ℕ} (η : smoothForms I M q) :
    d I M (of I M q η) = of I M (q + 1) (diff I M q η) :=
  DirectSum.toModule_lof (M := fun q => smoothForms I M q) ℝ q η

/-- A form of degree `-n` is zero or homogeneous. -/
theorem eq_zero_or_of {n : ℤ} {η : DeRhamForms I M} (hη : η ∈ deg I M n) :
    η = 0 ∨ ∃ (q : ℕ) (θ : smoothForms I M q), n = -q ∧ η = of I M q θ :=
  NegativeGrading.eq_of (fun _ _ => Iff.rfl) hη

theorem of_mem {q : ℕ} (η : smoothForms I M q) : of I M q η ∈ deg I M (-q) :=
  NegativeGrading.of_mem (A := fun q => smoothForms I M q) (fun _ _ => Iff.rfl) q η

theorem d_d (η : DeRhamForms I M) : d I M (d I M η) = 0 := by
  induction η using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add η θ hη hθ => rw [map_add, map_add, hη, hθ, add_zero]
  | of q η =>
    have h : diff I M (q + 1) (diff I M q η) = 0 := Subtype.ext (extDeriv_extDeriv η.2)
    exact (congrArg (d I M) (d_of η)).trans ((d_of _).trans (by rw [h, map_zero]))

theorem d_mem {n : ℤ} {η : DeRhamForms I M} (hη : η ∈ deg I M n) : d I M η ∈ deg I M (n - 1) := by
  obtain rfl | ⟨q, η, rfl, rfl⟩ := eq_zero_or_of hη
  · rw [map_zero]
    exact zero_mem _
  · rw [d_of, ← neg_add', ← Nat.cast_succ]
    exact of_mem _

/-- The Leibniz rule for homogeneous forms. -/
theorem d_of_mul_of {p q : ℕ} (η : smoothForms I M p) (θ : smoothForms I M q) :
    d I M (of I M p η * of I M q θ) =
      d I M (of I M p η) * of I M q θ + (-1 : ℝ) ^ p • (of I M p η * d I M (of I M q θ)) := by
  obtain ⟨κ, h, hκ⟩ := WedgeRing.extDeriv_wedge (a := η) (b := θ)
    (c := wedge I M (p + 1) q (diff I M p η) θ) rfl
  have e : diff I M (p + q) (wedge I M p q η θ) =
      κ + (-1 : ℝ) ^ p • wedge I M p (q + 1) η (diff I M q θ) :=
    Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => hκ x v)
  rw [of_mul_of, d_of, d_of, d_of, of_mul_of, of_mul_of, of_eq_of h, e, map_add, map_smul]
  rfl

theorem d_mul {n : ℤ} {η : DeRhamForms I M} (θ : DeRhamForms I M) (hη : η ∈ deg I M n) :
    d I M (η * θ) = d I M η * θ + (n.negOnePow : ℤ) • (η * d I M θ) := by
  obtain rfl | ⟨p, η, rfl, rfl⟩ := eq_zero_or_of hη
  · simp
  rw [Int.negOnePow_neg, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow_natCast]
  induction θ using DirectSum.induction_on with
  | zero => rw [mul_zero, map_zero, mul_zero, mul_zero, smul_zero, add_zero]
  | add θ κ hθ hκ => rw [mul_add, map_add, hθ, hκ, map_add, mul_add, mul_add, smul_add]; abel
  | of q θ => exact d_of_mul_of η θ

theorem mul_comm {m n : ℤ} {η θ : DeRhamForms I M} (hη : η ∈ deg I M m) (hθ : θ ∈ deg I M n) :
    η * θ = ((m * n).negOnePow : ℤ) • (θ * η) := by
  obtain rfl | ⟨p, η, rfl, rfl⟩ := eq_zero_or_of hη
  · simp
  obtain rfl | ⟨q, θ, rfl, rfl⟩ := eq_zero_or_of hθ
  · simp
  rw [neg_mul_neg, ← Nat.cast_mul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow_natCast,
    of_mul_of, of_mul_of, ← map_smul]
  exact of_eq_of (WedgeRing.wedge_comm (a := η) (b := θ) rfl rfl)

end DeRhamForms

/-- The **de Rham complex** of the manifold `M` as a commutative differential graded algebra: the
algebra `Ω^*(M)` of smooth differential forms with the exterior derivative.

Original citation: Bott, Tu, Differential Forms in Algebraic Topology.
See more: standard notion (Michor, Topics in Differential Geometry, 9.9 and 11.1)
Convention: dg algebras are graded homologically, with a differential of degree `-1`, so the forms of degree `q` have degree `-q`. -/
def deRhamAlgebra : CommDGAlgCat ℝ where
  obj :=
    { carrier := DeRhamForms I M
      deg := DeRhamForms.deg I M
      gradedAlgebra := NegativeGrading.gradedAlgebra fun _ _ => Iff.rfl
      d := DeRhamForms.d I M
      d_mem := DeRhamForms.d_mem
      d_d := DeRhamForms.d_d
      d_mul := DeRhamForms.d_mul }
  property := DeRhamForms.mul_comm

end Published3
