/-
Tests for projective unitary representations.
-/
import Canon.RepresentationTheory.ProjectiveUnitary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for projective unitary representations

* homomorphisms, and homomorphisms with a scalar error, are projective;
* the scalars are unique and form a 2-cocycle, which a unitary change of basis keeps;
* the Pauli matrices give a projective representation of the Klein four group that is not a
  homomorphism;
* unitaries which multiply up to no scalar are not projective.
-/

namespace Representation.ProjectiveUnitarySanity

variable {G R : Type*} [Monoid G] [Semiring R] [StarRing R] [Algebra ℂ R]

/-- Homomorphisms are projective. -/
theorem of_monoidHom (f : G →* unitary R) : IsProjectiveUnitary f := fun g h =>
  ⟨1, by rw [map_mul]; simp⟩

/-- Rescaling each unitary of a projective representation by a phase of its own keeps it
projective, so arbitrary scalars of modulus one occur as errors, at the unit too. -/
theorem rescale (u v : G → unitary R) (l : G → Circle) (hu : IsProjectiveUnitary u)
    (hv : ∀ g, (v g : R) = (l g : ℂ) • (u g : R)) : IsProjectiveUnitary v := fun g h => by
  obtain ⟨c, hc⟩ := hu g h
  refine ⟨l g * l h * c * (l (g * h))⁻¹, ?_⟩
  rw [hv, hv, hv, smul_mul_smul_comm, hc, smul_smul, smul_smul]
  simp

/-- A unitary element has different multiples by different scalars. -/
theorem smul_left_inj {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Nontrivial A]
    (x : unitary A) {c d : Circle} (h : (c : ℂ) • (x : A) = (d : ℂ) • (x : A)) : c = d := by
  have h' := congrArg (· * star (x : A)) h
  simp only [smul_mul_assoc, Unitary.mul_star_self_of_mem x.2,
    ← Algebra.algebraMap_eq_smul_one] at h'
  exact Circle.ext ((algebraMap ℂ A).injective h')

/-- The source's form: a projective representation is a map `u` with a 2-cocycle `σ` such that
`u g * u h = σ g h • u (g * h)`, and `u` determines `σ`. -/
theorem iff_existsUnique_cocycle {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Nontrivial A]
    (u : G → unitary A) : IsProjectiveUnitary u ↔ ∃! σ : G → G → Circle,
      (∀ g h k, σ g h * σ (g * h) k = σ h k * σ g (h * k)) ∧
        ∀ g h, (u g : A) * u h = (σ g h : ℂ) • (u (g * h) : A) := by
  refine ⟨fun hu => ?_, fun ⟨σ, hσ, _⟩ g h => ⟨σ g h, hσ.2 g h⟩⟩
  choose σ hσ using hu
  refine ⟨σ, ⟨fun g h k => smul_left_inj (u (g * h * k)) ?_, hσ⟩, fun τ hτ =>
    funext₂ fun g h => smul_left_inj (u (g * h)) ((hτ.2 g h).symm.trans (hσ g h))⟩
  have h₁ : (u g : A) * u h * u k = ((σ g h * σ (g * h) k : Circle) : ℂ) • (u (g * h * k) : A) := by
    rw [hσ, smul_mul_assoc, hσ, smul_smul, Circle.coe_mul]
  have h₂ : (u g : A) * (u h * u k) =
      ((σ h k * σ g (h * k) : Circle) : ℂ) • (u (g * h * k) : A) := by
    rw [hσ h k, mul_smul_comm, hσ, smul_smul, Circle.coe_mul, mul_assoc g h k]
  rw [← h₁, mul_assoc, h₂]

/-- Conjugation by a unitary element keeps the scalars. -/
theorem conj (u : G → unitary R) (w : unitary R) {σ : G → G → Circle}
    (hσ : ∀ g h, (u g : R) * u h = (σ g h : ℂ) • (u (g * h) : R)) (g h : G) :
    ((w * u g * star w : unitary R) : R) * (w * u h * star w : unitary R) =
      (σ g h : ℂ) • ((w * u (g * h) * star w : unitary R) : R) := by
  have e : w * u g * star w * (w * u h * star w) = w * (u g * u h) * star w := by
    rw [mul_assoc, ← mul_assoc (star w), ← mul_assoc (star w), Unitary.star_mul_self, one_mul,
      mul_assoc w, mul_assoc w, mul_assoc (u g)]
  rw [← Submonoid.coe_mul, e]
  simp only [Submonoid.coe_mul, hσ, mul_smul_comm, smul_mul_assoc]

/-- The trivial group represented by the scalar `i` is projective: the error `i` of the unit with
itself is no sign. -/
theorem scalar_I (hi : Complex.I ∈ unitary ℂ) :
    IsProjectiveUnitary fun _ : Unit => (⟨Complex.I, hi⟩ : unitary ℂ) := fun _ _ =>
  ⟨⟨Complex.I, by simp [Submonoid.unitSphere]⟩, by simp⟩

/-- The Pauli matrices `1, X, Z, XZ` indexed by pairs of bits. -/
def pauli (g : Multiplicative (ZMod 2 × ZMod 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if g.toAdd.1 = 0 then 1 else !![0, 1; 1, 0]) * (if g.toAdd.2 = 0 then 1 else !![1, 0; 0, -1])

theorem pauli_mem (g : Multiplicative (ZMod 2 × ZMod 2)) :
    pauli g ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  refine mul_mem ?_ ?_ <;> split_ifs <;>
    first
    | exact one_mem _
    | (rw [Unitary.mem_iff]; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply])

/-- The Pauli matrices form a projective representation which is no homomorphism. -/
theorem pauli_projective :
    IsProjectiveUnitary (fun g => (⟨pauli g, pauli_mem g⟩ : unitary _)) ∧
      ∃ g h, pauli g * pauli h ≠ pauli (g * h) := by
  refine ⟨fun g h => ?_, Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0), ?_⟩
  · refine ⟨if g.toAdd.2 = 1 ∧ h.toAdd.1 = 1 then Circle.exp Real.pi else 1, ?_⟩
    obtain ⟨⟨a, c⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨⟨a', c'⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
    change pauli _ * pauli _ = _ • pauli _
    simp only [pauli, ← ofAdd_add, toAdd_ofAdd, Prod.mk_add_mk]
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 c with rfl | rfl <;>
      rcases h2 a' with rfl | rfl <;> rcases h2 c' with rfl | rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 from rfl, Circle.coe_exp] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp
  · intro h
    have := congrFun₂ h 0 1
    simp [pauli, ← ofAdd_add, Matrix.mul_apply, Fin.sum_univ_two] at this
    norm_num at this

/-- The unitary matrices represent their own, non-commutative, group: the order of the factors
is that of the group law. -/
theorem id_projective : IsProjectiveUnitary (id : unitary (Matrix (Fin 2) (Fin 2) ℂ) → _) :=
  fun g h => ⟨1, by simp⟩

/-- Unitaries which multiply up to no scalar are not projective: a group of order two represented
by a rotation of order four and a reflection. -/
theorem not_projective :
    ¬ IsProjectiveUnitary (fun g : Multiplicative (ZMod 2) =>
      (⟨pauli (Multiplicative.ofAdd (0, g.toAdd)) * pauli (Multiplicative.ofAdd (1, 0)),
        mul_mem (pauli_mem _) (pauli_mem _)⟩ : unitary (Matrix (Fin 2) (Fin 2) ℂ))) := by
  intro h
  obtain ⟨c, hc⟩ := h 1 1
  have := congrFun₂ hc 0 0
  simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] at this

end Representation.ProjectiveUnitarySanity
