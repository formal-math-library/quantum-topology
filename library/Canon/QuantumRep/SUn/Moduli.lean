/-
The irreducible part of the moduli space of flat SU(n)-connections with central holonomy, and
the pairing of Atiyah and Bott on it.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Geometry.Manifold.FlatConnection.Toeplitz
import Canon.Lemmas.QuantumRep.SUnVelocity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Irreducible flat `SU(n)`-connections with central holonomy

The moduli space `FlatConnection.SpecialUnitaryModuli g n d` consists of the conjugacy classes of
the representations of the central extension of the surface group that send the central generator
to `exp(2πid/n)`.  Its points coming from irreducible representations form the locus on which it
is a smooth manifold.  A tangent vector at a representation is given by an `su(n)`-valued cocycle
for the adjoint action, such as the velocity of a smooth curve, and two cocycles have a pairing,
the symplectic form of Atiyah and Bott written through the fundamental class of the relator.

## Main definitions

* `QuantumRep.SUn.irreducibleModuli`: the classes of irreducible representations.
* `QuantumRep.SUn.IsSmoothRepCurve`: smooth curves of representations.
* `QuantumRep.SUn.velocity`: the cocycle of such a curve at time zero.
* `QuantumRep.SUn.IrreducibleRep.tangentCocycles`: the cocycles at a representation.
* `QuantumRep.SUn.atiyahBottPairing`: the pairing of two cocycles.
-/

open FlatConnection
open scoped ContDiff Real

noncomputable section

namespace QuantumRep.SUn

variable (g n : ℕ) (d : ZMod n)

/-- An irreducible representation of the central extension of the surface group of genus `g` in
`SU(n)` that sends the central generator to `exp(2πid/n)`, given by its values on the
generators. -/
abbrev IrreducibleRep : Type :=
  {ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d) // IsIrreducible ρ.1}

/-- The irreducible locus of the moduli space of flat `SU(n)`-connections on a punctured closed
surface of genus `g` with holonomy `exp(2πid/n)` around the puncture: the conjugacy classes of
the irreducible representations.  For `n` and `d` coprime it is the whole moduli space.

See more: standard notion (irreducible locus of the moduli space of flat connections) -/
def irreducibleModuli : Set (SpecialUnitaryModuli g n d) :=
  Quotient.mk'' '' {ρ | IsIrreducible ρ.1}

variable {g n d}

/-- The point of the irreducible locus of an irreducible representation. -/
def IrreducibleRep.toModuli (ρ : IrreducibleRep g n d) : irreducibleModuli g n d :=
  ⟨Quotient.mk'' ρ.1, ρ.1, ρ.2, rfl⟩

/-- The value of a representation at a word in the generators of the surface group, as a
matrix. -/
def IrreducibleRep.holonomy (ρ : IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (FreeGroup.lift (fun x => ρ.1.1 (some x)) w).1

/-- A smooth curve of irreducible representations: every matrix entry of the value at every
generator is a smooth function of the time. -/
def IsSmoothRepCurve (γ : ℝ → IrreducibleRep g n d) : Prop :=
  ∀ (x : Fin g × Fin 2) (i j : Fin n), ContDiff ℝ ∞ fun t =>
    (γ t).holonomy (FreeGroup.of x) i j

/-- The velocity at time `0` of a curve `γ` of representations: to a word `w` it gives
`(d/dt ρ_t(w)) ρ_0(w)⁻¹`, a cocycle for the adjoint action of `ρ_0`, which represents a tangent
vector of the moduli space in the twisted first cohomology of the surface. -/
def velocity (γ : ℝ → IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0) * star ((γ 0).holonomy w)

/-- The cocycles at `ρ` that represent tangent vectors of the moduli space: functions `c` on the
words in the generators with skew-Hermitian traceless values such that
`c (v w) = c v + Ad_{ρ v} (c w)` and `c` vanishes on the relator `∏ [aᵢ, bᵢ]`. -/
def IrreducibleRep.tangentCocycles (ρ : IrreducibleRep g n d) :
    Submodule ℝ (FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ) where
  carrier := {c | (∀ w, star (c w) = -c w ∧ Matrix.trace (c w) = 0) ∧
    (∀ v w, c (v * w) = c v + ρ.holonomy v * c w * star (ρ.holonomy v)) ∧
    c (FreeGroup.mk (surfaceWord g)) = 0}
  add_mem' := fun {c c'} hc hc' => ⟨fun w => ⟨by
      simp only [Pi.add_apply, star_add, (hc.1 w).1, (hc'.1 w).1, neg_add], by
      simp only [Pi.add_apply, Matrix.trace_add, (hc.1 w).2, (hc'.1 w).2, add_zero]⟩,
    fun v w => by
      simp only [Pi.add_apply, hc.2.1 v w, hc'.2.1 v w, mul_add, add_mul]
      abel,
    by simp only [Pi.add_apply, hc.2.2, hc'.2.2, add_zero]⟩
  zero_mem' := ⟨fun w => by simp, fun v w => by simp, rfl⟩
  smul_mem' := fun r c hc => ⟨fun w => ⟨by
      simp only [Pi.smul_apply, star_smul, star_trivial, (hc.1 w).1, smul_neg], by
      simp only [Pi.smul_apply, Matrix.trace_smul, (hc.1 w).2, smul_zero]⟩,
    fun v w => by
      simp only [Pi.smul_apply, hc.2.1 v w, smul_add, mul_smul_comm, smul_mul_assoc],
    by simp only [Pi.smul_apply, hc.2.2, smul_zero]⟩

/-- Along a smooth curve of representations the value at every word is smooth. -/
theorem IsSmoothRepCurve.contDiff_holonomy {γ : ℝ → IrreducibleRep g n d}
    (hγ : IsSmoothRepCurve γ) (w : FreeGroup (Fin g × Fin 2)) :
    ∀ i j, ContDiff ℝ ∞ fun t => (γ t).holonomy w i j := by
  induction w using FreeGroup.induction_on with
  | C1 => intro i j; simp only [IrreducibleRep.holonomy, map_one]; exact contDiff_const
  | of x => exact hγ x
  | inv_of x _ =>
    intro i j
    have h : ∀ t, (γ t).holonomy (FreeGroup.of x)⁻¹ i j =
        (starRingEnd ℂ) ((γ t).holonomy (FreeGroup.of x) j i) := by
      intro t
      simp only [IrreducibleRep.holonomy, map_inv]
      rfl
    simp only [h]
    exact Complex.conjCLE.contDiff.comp (hγ x j i)
  | mul x y hx hy =>
    intro i j
    simp only [IrreducibleRep.holonomy, map_mul, Submonoid.coe_mul, Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (hx i l).mul (hy l j)

/-- The value of a representation at the relator is the central element. -/
theorem IrreducibleRep.holonomy_relator (ρ : IrreducibleRep g n d) :
    ρ.holonomy (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1.1 := by
  have h := ρ.1.2.1 _ (Set.mem_insert _ _)
  have h3 : (FreeGroup.lift ρ.1.1).comp (FreeGroup.map some) =
      FreeGroup.lift fun x => ρ.1.1 (some x) :=
    FreeGroup.ext_hom _ _ fun x => by simp
  rw [map_mul, map_inv, FreeGroup.lift_apply_of, ← MonoidHom.comp_apply, h3, mul_inv_eq_one,
    ρ.1.2.2] at h
  rw [IrreducibleRep.holonomy, h]

/-- The value of a representation at a word is unitary. -/
theorem IrreducibleRep.holonomy_mul_star (ρ : IrreducibleRep g n d)
    (w : FreeGroup (Fin g × Fin 2)) : ρ.holonomy w * star (ρ.holonomy w) = 1 :=
  congrArg Subtype.val (mul_inv_cancel (FreeGroup.lift (fun y => ρ.1.1 (some y)) w))

/-- The value of a representation at a word has determinant one. -/
theorem IrreducibleRep.det_holonomy (ρ : IrreducibleRep g n d)
    (w : FreeGroup (Fin g × Fin 2)) : (ρ.holonomy w).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.1 (FreeGroup.lift (fun y => ρ.1.1 (some y)) w).2).2

/-- The value of a representation at a product of words is the product of the values. -/
theorem IrreducibleRep.holonomy_mul (ρ : IrreducibleRep g n d)
    (v w : FreeGroup (Fin g × Fin 2)) : ρ.holonomy (v * w) = ρ.holonomy v * ρ.holonomy w := by
  simp only [IrreducibleRep.holonomy, map_mul, Submonoid.coe_mul]

/-- The velocity satisfies the cocycle identity. -/
theorem IsSmoothRepCurve.velocity_mul {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ)
    (v w : FreeGroup (Fin g × Fin 2)) : velocity γ (v * w) =
      velocity γ v + (γ 0).holonomy v * velocity γ w * star ((γ 0).holonomy v) := by
  have hd := fun x i j => ((hγ.contDiff_holonomy x i j).differentiable (by simp) 0).hasDerivAt
  have hder : (Matrix.of fun i j => deriv (fun t => (γ t).holonomy (v * w) i j) 0) =
      (Matrix.of fun i j => deriv (fun t => (γ t).holonomy v i j) 0) * (γ 0).holonomy w +
      (γ 0).holonomy v * Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0 := by
    refine Matrix.ext fun i j => ?_
    simp only [IrreducibleRep.holonomy_mul]
    exact (Velocity.hasDerivAt_mul (A := fun t => (γ t).holonomy v)
      (B := fun t => (γ t).holonomy w) (hd v) (hd w) i j).deriv
  unfold velocity
  rw [hder, IrreducibleRep.holonomy_mul, StarMul.star_mul, add_mul, mul_assoc (Matrix.of _),
    ← mul_assoc ((γ 0).holonomy w) (star ((γ 0).holonomy w)),
    IrreducibleRep.holonomy_mul_star, one_mul]
  simp only [mul_assoc]

/-- The velocity of a smooth curve is a cocycle at the starting point of the curve. -/
theorem IsSmoothRepCurve.velocity_mem {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ) :
    velocity γ ∈ (γ 0).tangentCocycles := by
  refine ⟨fun w => ?_, hγ.velocity_mul, ?_⟩
  · have hd := fun i j => ((hγ.contDiff_holonomy w i j).differentiable (by simp) 0).hasDerivAt
    exact Velocity.velocity_mem (M := fun t => (γ t).holonomy w)
      (D := Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0) hd
      (fun t => (γ t).holonomy_mul_star w) fun t => (γ t).det_holonomy w
  · have hz : (Matrix.of fun i j =>
        deriv (fun t => (γ t).holonomy (FreeGroup.mk (surfaceWord g)) i j) 0) = 0 := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, IrreducibleRep.holonomy_relator, deriv_const, Matrix.zero_apply]
    rw [velocity, hz, zero_mul]

/-- The velocity at time `0` of a smooth curve through `ρ`, as a cocycle at `ρ`. -/
def IsSmoothRepCurve.velocityCocycle {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ)
    {ρ : IrreducibleRep g n d} (h : γ 0 = ρ) : ρ.tangentCocycles :=
  ⟨velocity γ, h ▸ hγ.velocity_mem⟩

/-- The symplectic pairing of Atiyah and Bott of two tangent vectors at one representation, given
by cocycles `c`, `c'`, for the invariant form `tr(XY)/8π²`, whose 3-form `-{θ ∧ [θ ∧ θ]}/6` gives
a generator of the integral classes: with `P₀, P₁, …` the initial subwords of the relator
`∏ [aᵢ, bᵢ]`, it is `(1/16π²) ∑ₗ tr(c(Pₗ) c'(Pₗ₊₁) - c'(Pₗ) c(Pₗ₊₁))`,
the value of the cup product of the two cocycles on the fundamental class.

See more: andersen-asymptotic-faithfulness p.5
Convention: the integral over the surface is written in group cohomology, as the antisymmetrised cup product of the cocycles on the fundamental class, the sum over the triangles of the polygon with sides spelling `∏ [aᵢ, bᵢ]` run anticlockwise from its base vertex; the invariant form is `tr(XY)/8π²`. -/
def atiyahBottPairing {ρ : IrreducibleRep g n d} (c c' : ρ.tangentCocycles) : ℝ :=
  let P := fun l => FreeGroup.mk ((surfaceWord g).take l)
  1 / (16 * π ^ 2) * (∑ l ∈ Finset.range (surfaceWord g).length,
    Matrix.trace (c.1 (P l) * c'.1 (P (l + 1)) - c'.1 (P l) * c.1 (P (l + 1)))).re

end QuantumRep.SUn
