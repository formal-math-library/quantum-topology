import Canon.SU2Rep.LieAlgebra

/-!
# Cohomology of a group with coefficients in `su(2)` twisted by `Ad ρ`

For a homomorphism `ρ : Γ →* SU(2)` the group `Γ` acts on `su(2)` by `g • X = ρ(g) X ρ(g)⁻¹`.
This file defines the dimensions `h⁰(ρ)` and `h¹(ρ)` of the cohomology of `Γ` in degrees `0` and
`1` with coefficients in this module, through invariants and crossed homomorphisms.

In gauge theory `ρ` is the holonomy representation of a flat connection `A` on a manifold with
fundamental group `Γ`, and `h⁰(ρ)`, `h¹(ρ)` take the place of the dimensions `h⁰_A`, `h¹_A` of
the cohomology of the covariant derivative complex of `A`.
-/

namespace SU2Rep

open Matrix

noncomputable section

variable {Γ : Type*} [Group Γ]

/-- The invariants of the adjoint action: the matrices `X` in `su(2)` with
`ρ(g) X ρ(g)⁻¹ = X` for every `g`. This is `H⁰(Γ; su(2)_{Ad ρ})`. -/
def invariants (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | X ∈ su2 ∧ ∀ g : Γ, (ρ g).1 * X * (ρ g)⁻¹.1 = X}
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    refine ⟨su2.add_mem hX hY, fun g => ?_⟩
    rw [mul_add, add_mul, hX' g, hY' g]
  zero_mem' := ⟨su2.zero_mem, fun g => by simp⟩
  smul_mem' := by
    rintro c X ⟨hX, hX'⟩
    refine ⟨su2.smul_mem c hX, fun g => ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, hX' g]

/-- The crossed homomorphisms (1-cocycles) of `Γ` into `su(2)` twisted by `Ad ρ`: the functions
`f` on `Γ` with values in `su(2)` such that `f (g h) = f g + ρ(g) (f h) ρ(g)⁻¹`. -/
def cocycles (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Submodule ℝ (Γ → Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {f | (∀ g : Γ, f g ∈ su2) ∧
    ∀ g h : Γ, f (g * h) = f g + (ρ g).1 * f h * (ρ g)⁻¹.1}
  add_mem' := by
    rintro f f' ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun g => su2.add_mem (hf g) (hg g), fun g h => ?_⟩
    simp only [Pi.add_apply, hf' g h, hg' g h, mul_add, add_mul]
    abel
  zero_mem' := ⟨fun _ => su2.zero_mem, fun g h => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨fun g => su2.smul_mem c (hf g), fun g h => ?_⟩
    simp only [Pi.smul_apply, hf' g h, smul_add, mul_smul_comm, smul_mul_assoc]

/-- The linear map sending a matrix `X` to the function `g ↦ ρ(g) X ρ(g)⁻¹ - X`. -/
def coboundaryMap (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Γ → Matrix (Fin 2) (Fin 2) ℂ) where
  toFun X g := (ρ g).1 * X * (ρ g)⁻¹.1 - X
  map_add' X Y := by
    funext g
    simp only [Pi.add_apply, mul_add, add_mul]
    abel
  map_smul' c X := by
    funext g
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, mul_smul_comm, smul_mul_assoc]

/-- The principal crossed homomorphisms (1-coboundaries): the functions
`g ↦ ρ(g) X ρ(g)⁻¹ - X` for `X` in `su(2)`. -/
def coboundaries (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Submodule ℝ (Γ → Matrix (Fin 2) (Fin 2) ℂ) :=
  su2.map (coboundaryMap ρ)

/-- `h⁰(ρ)`: the real dimension of `H⁰(Γ; su(2)_{Ad ρ})`, the space of invariants of `Γ` in
`su(2)` under the adjoint action of `ρ`: the matrices of `su(2)` fixed by conjugation with every
`ρ(g)`, which form the infinitesimal centraliser of the image of `ρ`.

See more: goldman-symplectic-nature p.8
Convention: the Lie group is SU(2) and Γ is any group; the dimension is over ℝ. Where a source has a flat connection A on a manifold, ρ is its holonomy representation of the fundamental group Γ and h0 ρ stands for the dimension h⁰_A of the degree 0 cohomology of the covariant derivative complex.
-/
def h0 (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : ℕ :=
  Module.finrank ℝ (invariants ρ)

/-- `h¹(ρ)`: the real dimension of `H¹(Γ; su(2)_{Ad ρ})`, the quotient of the space of crossed
homomorphisms (1-cocycles) `Γ → su(2)` by the space of principal ones (1-coboundaries).

See more: goldman-symplectic-nature p.5
Convention: the Lie group is SU(2), Γ is any group; the real dimension is Module.finrank, which is 0 if the quotient has infinite dimension, possible only if Γ is not finitely generated. Where a source has a flat connection A, ρ is its holonomy and h1 ρ stands for h¹_A.
-/
def h1 (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : ℕ :=
  Module.finrank ℝ (cocycles ρ ⧸ (coboundaries ρ).submoduleOf (cocycles ρ))

end

end SU2Rep
