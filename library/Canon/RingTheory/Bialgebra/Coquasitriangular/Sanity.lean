/-
Tests for coquasitriangular forms.
-/
import Canon.Lemmas.Hopf.Sweedler
import Canon.RingTheory.Bialgebra.Coquasitriangular
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Data.Real.Basic

/-!
# Tests for `HopfAlgebra.IsCoquasitriangular`

* The trivial form `ε ⊗ ε` is one exactly on the commutative bialgebras.
* A bicharacter of a commutative monoid, with values units, gives one on the monoid bialgebra;
  so the sign bicharacter of `{±1}` gives a form that is not the trivial one.
* Sweedler's algebra, neither commutative nor cocommutative, has a form, and at it the order of
  the factors in both product rules matters.
* The zero form is none; every one is normalised in both arguments.
-/

noncomputable section

open TensorProduct Coalgebra HopfAlgebra

namespace CoquasitriangularSanity

section General

variable {k H : Type*} [CommRing k] [Ring H] [Bialgebra k H]

/-- The trivial form `(a, b) ↦ ε a * ε b`. -/
def trivialForm : H →ₗ[k] H →ₗ[k] k :=
  LinearMap.smulRight (counit (R := k) (A := H)) (counit (R := k) (A := H))

theorem trivialForm_apply (a b : H) :
    trivialForm (k := k) a b = counit (R := k) a * counit (R := k) b := by
  simp [trivialForm]

theorem contract_left (s t : H ⊗[k] H) :
    TensorProduct.lid k H (map (lift (trivialForm (k := k))) (LinearMap.mul' k H)
        (tensorTensorTensorComm k H H H H (s ⊗ₜ t))) =
      TensorProduct.lid k H ((counit (R := k)).rTensor H s) *
        TensorProduct.lid k H ((counit (R := k)).rTensor H t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [add_tmul, map_add, hu, hv, add_mul]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [tmul_add, map_add, hu, hv, mul_add]
    | tmul c d => simp [trivialForm_apply, smul_smul, mul_comm]

theorem contract_right (s t : H ⊗[k] H) :
    TensorProduct.rid k H (map (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap)
        (lift (trivialForm (k := k))) (tensorTensorTensorComm k H H H H (s ⊗ₜ t))) =
      TensorProduct.rid k H ((counit (R := k)).lTensor H t) *
        TensorProduct.rid k H ((counit (R := k)).lTensor H s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [add_tmul, map_add, hu, hv, mul_add]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [tmul_add, map_add, hu, hv, add_mul]
    | tmul c d => simp [trivialForm_apply, smul_smul]

theorem mul_map (f g : H →ₗ[k] k) (s : H ⊗[k] H) :
    LinearMap.mul' k k (map f g s) = f (TensorProduct.rid k H (g.lTensor H s)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => simp [mul_comm]

/-- The trivial form is coquasitriangular exactly when the product is commutative. -/
theorem isCoquasitriangular_trivialForm_iff :
    IsCoquasitriangular (trivialForm (k := k) (H := H)) ↔ ∀ a b : H, a * b = b * a := by
  constructor
  · intro h a b
    simpa [contract_left, contract_right] using h.comm a b
  · intro hc
    refine ⟨?_, fun h g l => ?_, fun g h l => ?_, fun a b => ?_⟩
    · have e : WithConv.toConv (lift (trivialForm (k := k) (H := H))) = 1 := by
        ext a b
        simp [trivialForm_apply, mul_comm]
      exact e ▸ isUnit_one
    · have e : ∀ x : H, (trivialForm (k := k)).flip x =
          counit (R := k) x • counit (R := k) (A := H) := fun x =>
        LinearMap.ext fun y => by simp [trivialForm_apply, mul_comm]
      rw [e, e, map_smul_left, map_smul_right]
      simp only [LinearMap.smul_apply, map_smul, mul_map, lTensor_counit_comul, rid_tmul,
        one_smul, trivialForm_apply, Bialgebra.counit_mul, smul_eq_mul]
      ring
    · have e : ∀ x : H, trivialForm (k := k) x = counit (R := k) x • counit (R := k) (A := H) :=
        fun x => LinearMap.ext fun y => by simp [trivialForm_apply]
      rw [e, e g, e h, map_smul_left, map_smul_right]
      simp only [LinearMap.smul_apply, map_smul, mul_map, lTensor_counit_comul, rid_tmul,
        one_smul, Bialgebra.counit_mul, smul_eq_mul]
      ring
    · simp [contract_left, contract_right, hc a b]

/-- The zero form is not coquasitriangular. -/
theorem not_isCoquasitriangular_zero [Nontrivial k] :
    ¬ IsCoquasitriangular (0 : H →ₗ[k] H →ₗ[k] k) := fun h => by
  obtain ⟨u, hu⟩ := h.isUnit
  have h0 : (WithConv.toConv (lift (0 : H →ₗ[k] H →ₗ[k] k))) = 0 := by
    ext a b
    simp
  have h1 : (1 : WithConv (H ⊗[k] H →ₗ[k] k)) = 0 := by
    rw [← u.inv_mul, hu, h0, mul_zero]
  have h2 := congrArg (fun f : WithConv (H ⊗[k] H →ₗ[k] k) => f.ofConv (1 ⊗ₜ 1)) h1
  simp at h2

/-- A coquasitriangular form has `r 1 = ε`. -/
theorem apply_one_left {r : H →ₗ[k] H →ₗ[k] k} (h : IsCoquasitriangular r) (x : H) :
    r 1 x = counit x := by
  obtain ⟨u, hu⟩ := h.isUnit
  let res : WithConv (H ⊗[k] H →ₗ[k] k) → WithConv (H →ₗ[k] k) := fun f =>
    WithConv.toConv (f.ofConv ∘ₗ TensorProduct.mk k H H 1)
  have hmul : ∀ f g, res (f * g) = res f * res g := by
    intro f g
    ext y
    simp only [res, LinearMap.convMul_def, LinearMap.comp_apply,
      TensorProduct.mk_apply, comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    induction comul (R := k) y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
    | tmul a b => simp
  have hone : res 1 = 1 := by
    ext y
    simp [res]
  have hr : res (u : WithConv (H ⊗[k] H →ₗ[k] k)) = WithConv.toConv (r 1) := by
    rw [hu]
    ext y
    simp [res]
  have hidem : res (u : WithConv (H ⊗[k] H →ₗ[k] k)) * res u = res u := by
    rw [hr]
    ext y
    simpa [LinearMap.convMul_def] using (h.apply_mul_left 1 1 y).symm
  have : res (u : WithConv (H ⊗[k] H →ₗ[k] k)) = 1 := by
    calc res (u : WithConv (H ⊗[k] H →ₗ[k] k))
        = res (↑u⁻¹ * u) * res u := by rw [u.inv_mul, hone, one_mul]
      _ = res ↑u⁻¹ * (res u * res u) := by rw [hmul, mul_assoc]
      _ = res (↑u⁻¹ * u) := by rw [hidem, hmul]
      _ = 1 := by rw [u.inv_mul, hone]
  have := congrArg (fun f : WithConv (H →ₗ[k] k) => f.ofConv x) (hr.symm.trans this)
  simpa using this

/-- A coquasitriangular form has `r x 1 = ε x`. -/
theorem apply_one_right {r : H →ₗ[k] H →ₗ[k] k} (h : IsCoquasitriangular r) (x : H) :
    r x 1 = counit x := by
  obtain ⟨u, hu⟩ := h.isUnit
  let res : WithConv (H ⊗[k] H →ₗ[k] k) → WithConv (H →ₗ[k] k) := fun f =>
    WithConv.toConv (f.ofConv ∘ₗ (TensorProduct.mk k H H).flip 1)
  have hmul : ∀ f g, res (f * g) = res f * res g := by
    intro f g
    ext y
    simp only [res, LinearMap.convMul_def, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    induction comul (R := k) y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
    | tmul a b => simp
  have hone : res 1 = 1 := by
    ext y
    simp [res]
  have hr : res (u : WithConv (H ⊗[k] H →ₗ[k] k)) = WithConv.toConv (r.flip 1) := by
    rw [hu]
    ext y
    simp [res]
  have hidem : res (u : WithConv (H ⊗[k] H →ₗ[k] k)) * res u = res u := by
    rw [hr]
    ext y
    simpa [LinearMap.convMul_def] using (h.apply_mul_right y 1 1).symm
  have : res (u : WithConv (H ⊗[k] H →ₗ[k] k)) = 1 := by
    calc res (u : WithConv (H ⊗[k] H →ₗ[k] k))
        = res (↑u⁻¹ * u) * res u := by rw [u.inv_mul, hone, one_mul]
      _ = res ↑u⁻¹ * (res u * res u) := by rw [hmul, mul_assoc]
      _ = res (↑u⁻¹ * u) := by rw [hidem, hmul]
      _ = 1 := by rw [u.inv_mul, hone]
  have := congrArg (fun f : WithConv (H →ₗ[k] k) => f.ofConv x) (hr.symm.trans this)
  simpa using this

end General

section Sweedler

open Hopf

variable {R : Type*} [CommRing R]

/-- The form of parameter `α` on Sweedler's algebra: `-1` at `(g, g)`, `α` at `(x, x)`, `(gx, x)`
and `(gx, gx)`, and `-α` at `(x, gx)`. -/
def sweedlerForm (α : R) : Sweedler R →ₗ[R] Sweedler R →ₗ[R] R :=
  TensorProduct.curry
    (Sweedler.tensorCoeff (Sweedler.coeffOneLin + Sweedler.coeffGLin)
        (Sweedler.coeffOneLin + Sweedler.coeffGLin)
      - (2 : R) • Sweedler.tensorCoeff Sweedler.coeffGLin Sweedler.coeffGLin
      + α • (Sweedler.tensorCoeff Sweedler.coeffXLin Sweedler.coeffXLin
        - Sweedler.tensorCoeff Sweedler.coeffXLin Sweedler.coeffGXLin
        + Sweedler.tensorCoeff Sweedler.coeffGXLin Sweedler.coeffXLin
        + Sweedler.tensorCoeff Sweedler.coeffGXLin Sweedler.coeffGXLin))

theorem sweedlerForm_apply (α : R) (a b : Sweedler R) :
    sweedlerForm α a b = (a.coeffOne + a.coeffG) * (b.coeffOne + b.coeffG)
      - 2 * (a.coeffG * b.coeffG) + α * (a.coeffX * b.coeffX - a.coeffX * b.coeffGX
        + a.coeffGX * b.coeffX + a.coeffGX * b.coeffGX) := by
  simp [sweedlerForm]
  ring

theorem comul_sweedler (a : Sweedler R) :
    comul (R := R) a = a.coeffOne • ((1 : Sweedler R) ⊗ₜ[R] (1 : Sweedler R))
      + a.coeffG • ((Sweedler.g : Sweedler R) ⊗ₜ[R] Sweedler.g)
      + a.coeffX • ((Sweedler.x : Sweedler R) ⊗ₜ[R] Sweedler.g + 1 ⊗ₜ[R] Sweedler.x)
      + a.coeffGX • ((Sweedler.gx : Sweedler R) ⊗ₜ[R] 1 + Sweedler.g ⊗ₜ[R] Sweedler.gx) :=
  rfl

/-- Sweedler's form is coquasitriangular. -/
theorem isCoquasitriangular_sweedlerForm (α : R) : IsCoquasitriangular (sweedlerForm α) := by
  refine ⟨?_, fun h g l => ?_, fun g h l => ?_, fun h g => ?_⟩
  · refine ⟨⟨_, WithConv.toConv (lift (sweedlerForm α ∘ₗ antipode R)), ?_, ?_⟩, rfl⟩ <;>
    · ext <;> simp [LinearMap.convMul_apply, sweedlerForm_apply, Algebra.TensorProduct.one_def,
        add_tmul, tmul_add] <;> ring
  · simp only [comul_sweedler, map_add, map_smul]
    simp [sweedlerForm_apply]
    ring
  · simp only [comul_sweedler, map_add, map_smul]
    simp [sweedlerForm_apply]
    ring
  · simp only [comul_sweedler, map_add, map_smul, add_tmul, tmul_add, ← smul_tmul', tmul_smul]
    simp [sweedlerForm_apply]
    ext <;> simp <;> ring

end Sweedler


section Bicharacter

variable {k G : Type*} [CommRing k] [CommMonoid G]

/-- The form with the values `χ g h` on the elements of the monoid. -/
def pairForm (χ : G → G → k) : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G →ₗ[k] k :=
  (MonoidAlgebra.coeffLinearEquiv k).arrowCongr (LinearEquiv.refl k _) |>.symm
    (Finsupp.linearCombination k fun g =>
      (MonoidAlgebra.coeffLinearEquiv k).arrowCongr (LinearEquiv.refl k k) |>.symm
        (Finsupp.linearCombination k fun h => χ g h))

omit [CommMonoid G] in
theorem pairForm_single (χ : G → G → k) (g h : G) (a b : k) :
    pairForm χ (MonoidAlgebra.single g a) (MonoidAlgebra.single h b) = a * b * χ g h := by
  simp [pairForm, mul_assoc]

/-- A bicharacter with invertible values gives a coquasitriangular form on the monoid algebra. -/
theorem isCoquasitriangular_pairForm (χ : G → G → kˣ)
    (hl : ∀ a b c, χ (a * b) c = χ a c * χ b c) (hr : ∀ a b c, χ a (b * c) = χ a b * χ a c) :
    IsCoquasitriangular (pairForm fun a b => (χ a b : k)) := by
  refine ⟨?_, fun h g l => ?_, fun g h l => ?_, fun h g => ?_⟩
  · refine ⟨⟨_, WithConv.toConv (lift (pairForm fun a b => ((χ a b)⁻¹ : kˣ))), ?_, ?_⟩, rfl⟩ <;>
    · ext g h
      simp [LinearMap.convMul_def, pairForm_single]
  · induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | single a x =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [mul_add, map_add, map_add_left, LinearMap.add_apply, hu, hv]
      | single b y =>
        induction l using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv =>
          simp only [add_mul, map_add, map_add_right, LinearMap.add_apply, hu, hv]
        | single c z => simp [pairForm_single, hr]; ring
  · induction l using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single c z =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [add_mul, map_add, map_add_left, LinearMap.add_apply, hu, hv]
      | single a x =>
        induction h using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv =>
          simp only [mul_add, map_add, map_add_right, LinearMap.add_apply, hu, hv]
        | single b y => simp [pairForm_single, hl]; ring
  · induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, add_tmul, hu, hv]
    | single a x =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [map_add, tmul_add, hu, hv]
      | single b y => simp [pairForm_single, mul_comm]

/-- The sign bicharacter of `{±1}`: `-1` at `(-1, -1)`. -/
def signBicharacter (a b : ℤˣ) : ℚˣ := if a = -1 ∧ b = -1 then -1 else 1

/-- The sign bicharacter gives a coquasitriangular form, which is `-1` at `(g, g)`. -/
theorem isCoquasitriangular_sign :
    IsCoquasitriangular (pairForm fun a b => (signBicharacter a b : ℚ)) ∧
      pairForm (fun a b => (signBicharacter a b : ℚ)) (MonoidAlgebra.single (-1 : ℤˣ) 1)
        (MonoidAlgebra.single (-1) 1) = -1 :=
  ⟨isCoquasitriangular_pairForm _
      (fun a b c => by
        rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
          <;> rcases Int.units_eq_one_or c with rfl | rfl <;> simp [signBicharacter])
      (fun a b c => by
        rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
          <;> rcases Int.units_eq_one_or c with rfl | rfl <;> simp [signBicharacter]),
    by simp [pairForm_single, signBicharacter]⟩

/-- On the group algebra of the permutations of three letters the trivial form is not one. -/
theorem not_isCoquasitriangular_perm :
    ¬ IsCoquasitriangular (trivialForm (k := ℚ) (H := MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) := by
  rw [isCoquasitriangular_trivialForm_iff]
  intro h
  have h1 := h (MonoidAlgebra.single (Equiv.swap 0 1) 1) (MonoidAlgebra.single (Equiv.swap 1 2) 1)
  simp only [MonoidAlgebra.single_mul_single, one_mul] at h1
  exact absurd ((MonoidAlgebra.single_left_inj one_ne_zero).1 h1) (by decide)

end Bicharacter

end CoquasitriangularSanity

end
