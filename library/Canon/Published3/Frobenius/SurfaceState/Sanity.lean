import Canon.Published3.Frobenius.Extended.Sanity
import Canon.Published3.Frobenius.Handle.Sanity
import Canon.Published3.Frobenius.SurfaceState

/-!
# Tests for the states of surfaces with crosscaps

Let `A` be a commutative Frobenius algebra over a commutative ring with handle element `h`.

* The states are the powers of `h` for orientable surfaces and the powers of `θ` for the others.
* In an extended Frobenius algebra the product of two states is the state of the connected sum:
  genera add, crosscaps add, and a handle next to a crosscap is worth two crosscaps.
* The involution of an extended Frobenius algebra fixes all states.
* Values: for the functions on a finite set of points with weights `(θ i)⁻²`, the closed surface
  of Euler characteristic `χ` has the value `∑ i, (θ i) ^ (-χ)`.
-/

namespace Published3.Frobenius.SurfaceStateTests

open CategoryTheory MonoidalCategory TensorProduct IsExtendedFrobenius

universe u

attribute [local instance] FrobeniusAlgebra.toFrobeniusObj isCommMonObj

section Modules

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A]

/-- The state of a disc with `j` crosscaps is the `j`-th power of `θ`. -/
theorem crosscapState_apply (θ : A) (j : ℕ) :
    (crosscapState (point k θ) j).hom (1 : k) = θ ^ j := by
  induction j with
  | zero => exact (map_one (algebraMap k A)).trans (pow_zero θ).symm
  | succ j ih =>
    rw [pow_succ, ← ih]
    change (crosscapState (point k θ) j).hom (1 : k) * ((1 : k) • θ) = _
    rw [one_smul]

variable (k) in
/-- The element of `A` that is the state of a surface of type `t`. -/
noncomputable abbrev state (θ : A) (t : ClosedSurfaceType) : A :=
  (surfaceState (point k θ) t).hom (1 : k)

/-- The states of the orientable surfaces are the powers of the handle element. -/
theorem state_orientable (θ : A) (g : ℕ) :
    state k θ (.orientable g) = FrobeniusAlgebra.handleElement k A ^ g :=
  HandleTests.genusState_apply k A g

/-- The states of the nonorientable surfaces are the powers of the crosscap element. -/
theorem state_nonorientable (θ : A) (j : ℕ+) : state k θ (.nonorientable j) = θ ^ (j : ℕ) :=
  crosscapState_apply θ j

/-- **The state of a connected sum is the product of the states**: two orientable surfaces, two
nonorientable ones, and one of each kind. -/
theorem state_mul_state {φ : A →ₗ[k] A} {θ : A}
    (h : IsExtendedFrobenius (ModuleCat.ofHom φ) (point k θ)) (g g' : ℕ) (j j' : ℕ+) :
    state k θ (.orientable g) * state k θ (.orientable g') = state k θ (.orientable (g + g')) ∧
      state k θ (.nonorientable j) * state k θ (.nonorientable j') =
        state k θ (.nonorientable (j + j')) ∧
      ∀ m : ℕ+, (m : ℕ) = j + 2 * g →
        state k θ (.nonorientable j) * state k θ (.orientable g) =
          state k θ (.nonorientable m) := by
  simp only [state_orientable, state_nonorientable, PNat.add_coe, pow_add, true_and]
  intro m hm
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero j.ne_zero
  have key (n : ℕ) : θ ^ (i + 1) * FrobeniusAlgebra.handleElement k A ^ n =
      θ ^ (i + 1 + 2 * n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (FrobeniusAlgebra.handleElement k A), ← mul_assoc, ih,
        show i + 1 + 2 * n = i + 2 * n + 1 by omega, pow_succ, mul_assoc, ← crosscap_cube h,
        show i + 1 + 2 * (n + 1) = i + 2 * n + 3 by omega, pow_add _ _ 3, pow_succ, pow_two]
  rw [hm, hi]
  exact key g

/-- The involution of an extended Frobenius algebra fixes the states of all surfaces. -/
theorem map_state {φ : A →ₗ[k] A} {θ : A}
    (h : IsExtendedFrobenius (ModuleCat.ofHom φ) (point k θ)) (t : ClosedSurfaceType) :
    φ (state k θ t) = state k θ t := by
  have hφ := h.isFrobeniusHom
  cases t with
  | orientable g =>
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
      (HandleTests.genusState_comp (ModuleCat.ofHom φ) g)) (1 : k)
  | nonorientable j =>
    obtain ⟨⟨h₁, h₂⟩, -, -, h₃, -⟩ := (isExtendedFrobenius_iff φ θ).1 h
    have hθ : φ θ = θ := by simpa using h₃ 1
    rw [state_nonorientable]
    generalize (j : ℕ) = n
    induction n with
    | zero => rw [pow_zero, h₁]
    | succ n ih => rw [pow_succ, h₂, ih, hθ]

end Modules

section Values

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [CommRing k]

/-- For the functions on a finite set of points with weights `(θ i)⁻²`, a closed surface has the
value `∑ i, (θ i) ^ (-χ)`, where `2 - χ` is its Euler genus. -/
theorem counit_surfaceState_diagonal (θ : ι → kˣ) (t : ClosedSurfaceType) :
    Frobenius.Diagonal.counit (fun i => (θ i ^ 2)⁻¹)
      ((@surfaceState _ _ _ _ (diagonal fun i => (θ i ^ 2)⁻¹) (point k fun i => (θ i : k)) t).hom
        (1 : k)) = ∑ i, ((θ i ^ ((t.eulerGenus : ℤ) - 2) : kˣ) : k) := by
  let := Frobenius.Diagonal.coalgebra fun i => (θ i ^ 2)⁻¹
  have := Frobenius.Diagonal.frobeniusAlgebra fun i => (θ i ^ 2)⁻¹
  have key : state k (fun i => (θ i : k)) t = fun i => (θ i : k) ^ t.eulerGenus := by
    cases t with
    | orientable g =>
      rw [state_orientable, show FrobeniusAlgebra.handleElement k (ι → k) = _ from
        Frobenius.Diagonal.mul'_comul_one _]
      funext i
      simp [ClosedSurfaceType.eulerGenus, pow_mul]
    | nonorientable j => exact state_nonorientable _ j
  refine (congrArg _ key).trans ((Frobenius.Diagonal.counit_apply _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_))
  rw [zpow_sub, mul_comm]
  simp

end Values

end Published3.Frobenius.SurfaceStateTests
