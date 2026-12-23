import Canon.Published2.LieSuper.OfPairing
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Lie superalgebras from orthogonal triple systems

An orthogonal triple system is a module `V` with a symmetric bilinear form and a triple product
whose inner derivations preserve both.  It gives a Lie superalgebra whose even part is the sum of
`sl(2)` and a Lie algebra `K` that acts on `V`, and whose odd part is the tensor product of the
plane with `V`.  The orthosymplectic Lie superalgebras `osp(n|2)` and the exceptional ones `F(4)`
and `G(3)` arise in this way.
-/

namespace Published2.LieSuper

open LieAlgebra.SpecialLinear

variable {R K V : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [AddCommGroup V] [Module R V]

/-- The pairing on the tensor product of the plane with `V` with values in `sl(2) ⊕ K`. -/
private def planePairing (b : LinearMap.BilinForm R V) (φ : V →ₗ[R] V →ₗ[R] K) :
    (Fin 2 → V) →ₗ[R] (Fin 2 → V) →ₗ[R] sl (Fin 2) R × K :=
  LinearMap.mk₂ R (fun f g =>
      (⟨!![b (f 0) (g 1) + b (f 1) (g 0), -2 * b (f 0) (g 0);
        2 * b (f 1) (g 1), -(b (f 0) (g 1) + b (f 1) (g 0))],
          LinearMap.mem_ker.2 (by simp [Matrix.trace_fin_two])⟩,
        φ (f 0) (g 1) - φ (f 1) (g 0)))
    (fun f f' g => Prod.ext (Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring)) (by simp; abel))
    (fun c f g => Prod.ext (Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring)) (by simp [smul_sub]))
    (fun f g g' => Prod.ext (Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring)) (by simp; abel))
    (fun c f g => Prod.ext (Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring)) (by simp [smul_sub]))

private theorem planePairing_symmetric (b : LinearMap.BilinForm R V) (φ : V →ₗ[R] V →ₗ[R] K)
    (symmetric : ∀ x y, b x y = b y x) (alternating : ∀ x y, φ x y = -φ y x) (f g : Fin 2 → V) :
    planePairing b φ f g = planePairing b φ g f := by
  refine Prod.ext (Subtype.ext (Matrix.ext fun i j => ?_)) ?_
  · fin_cases i <;> fin_cases j <;> simp [planePairing, symmetric (g _), add_comm]
  · simp [planePairing, alternating (g _), neg_add_eq_sub]

variable [LieRingModule K V] [LieModule R K V]

/-- The action of `sl(2) ⊕ K` on the tensor product of the plane with `V`, whose elements are the
families `f : Fin 2 → V`: a matrix acts on the plane and an element of `K` on `V`. -/
@[reducible]
private def planeModule : LieRingModule (sl (Fin 2) R × K) (Fin 2 → V) where
  bracket p f i := p.1.1 i 0 • f 0 + p.1.1 i 1 • f 1 + ⁅p.2, f i⁆
  add_lie p q f := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add, Matrix.add_apply, add_lie,
      Pi.add_apply]
    module
  lie_add p f g := by
    ext i
    simp only [Pi.add_apply, lie_add]
    module
  leibniz_lie p q f := by
    ext i
    simp only [Pi.add_apply, LieAlgebra.Prod.bracket_apply, sl_bracket, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, lie_add, lie_smul, lie_lie]
    module

attribute [local instance] planeModule

private theorem plane_lie (p : sl (Fin 2) R × K) (f : Fin 2 → V) (i : Fin 2) :
    ⁅p, f⁆ i = p.1.1 i 0 • f 0 + p.1.1 i 1 • f 1 + ⁅p.2, f i⁆ := rfl

private theorem planeModule_isLieModule : LieModule R (sl (Fin 2) R × K) (Fin 2 → V) where
  smul_lie c p f := by
    ext i
    simp [plane_lie, smul_smul]
  lie_smul c p f := by
    ext i
    simp only [plane_lie, Pi.smul_apply, lie_smul]
    module

attribute [local instance] planeModule_isLieModule

private theorem planePairing_lie (b : LinearMap.BilinForm R V) (φ : V →ₗ[R] V →ₗ[R] K)
    (f g h : Fin 2 → V) (i : Fin 2) : ⁅planePairing b φ f g, h⁆ i =
      (b (f i) (g 1) + b (f 1) (g i)) • h 0 - (b (f i) (g 0) + b (f 0) (g i)) • h 1 +
        ⁅φ (f 0) (g 1), h i⁆ - ⁅φ (f 1) (g 0), h i⁆ := by
  fin_cases i <;> simp [plane_lie, planePairing] <;> module

private theorem planePairing_equivariant (b : LinearMap.BilinForm R V) (φ : V →ₗ[R] V →ₗ[R] K)
    (invariant : ∀ (X : K) (x y : V), b ⁅X, x⁆ y + b x ⁅X, y⁆ = 0)
    (equivariant : ∀ (X : K) (x y : V), ⁅X, φ x y⁆ = φ ⁅X, x⁆ y + φ x ⁅X, y⁆)
    (p : sl (Fin 2) R × K) (f g : Fin 2 → V) :
    ⁅p, planePairing b φ f g⁆ = planePairing b φ ⁅p, f⁆ g + planePairing b φ f ⁅p, g⁆ := by
  have hp : p.1.1 1 1 = -p.1.1 0 0 := eq_neg_of_add_eq_zero_right (by
    simpa [Matrix.trace_fin_two] using LinearMap.mem_ker.1 p.1.2)
  refine Prod.ext (Subtype.ext (Matrix.ext fun i j => ?_)) ?_
  · rw [LieAlgebra.Prod.bracket_apply, sl_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [planePairing, plane_lie, hp]
    · linear_combination -invariant p.2 (f 0) (g 1) - invariant p.2 (f 1) (g 0)
    · linear_combination 2 * invariant p.2 (f 0) (g 0)
    · linear_combination -2 * invariant p.2 (f 1) (g 1)
    · linear_combination invariant p.2 (f 0) (g 1) + invariant p.2 (f 1) (g 0)
  · simp [planePairing, plane_lie, hp, equivariant]
    module

private theorem planePairing_cyclic (b : LinearMap.BilinForm R V) (φ : V →ₗ[R] V →ₗ[R] K)
    (symmetric : ∀ x y, b x y = b y x) (alternating : ∀ x y, φ x y = -φ y x)
    (triple : ∀ x y z : V, ⁅φ x y, z⁆ + ⁅φ x z, y⁆ = b x y • z + b x z • y - (2 * b y z) • x)
    (f g h : Fin 2 → V) :
    ⁅planePairing b φ f g, h⁆ + ⁅planePairing b φ g h, f⁆ + ⁅planePairing b φ h f, g⁆ = 0 := by
  have swap : ∀ x y z : V, ⁅φ x y, z⁆ = -⁅φ y x, z⁆ := fun x y z => by rw [alternating, neg_lie]
  ext i
  simp only [Pi.add_apply, planePairing_lie, Pi.zero_apply]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [swap (f 0), swap (g 0), swap (h 0), symmetric (f 0) (g 1), symmetric (g 0) (h 1),
      symmetric (h 0) (f 1), symmetric (h 0) (f 0)]
    linear_combination (norm := module)
      -triple (g 1) (f 0) (h 0) - triple (f 1) (g 0) (h 0) - triple (h 1) (f 0) (g 0)
  · simp only [Fin.mk_one]
    rw [swap (f 1), swap (g 1), swap (h 1), symmetric (f 1) (g 0), symmetric (g 1) (h 0),
      symmetric (h 1) (f 0), symmetric (h 1) (f 1)]
    linear_combination (norm := module)
      triple (f 0) (g 1) (h 1) + triple (g 0) (f 1) (h 1) + triple (h 0) (f 1) (g 1)

/-- The Lie superalgebra of an orthogonal triple system, that is, of a module `V` over a Lie algebra
`K` with a `K`-invariant symmetric bilinear form `b` and a skew-symmetric `K`-equivariant map
`φ : V × V → K` such that `φ(x, y) z + φ(x, z) y = b(x, y) z + b(x, z) y - 2 b(y, z) x`.

Its even part is `sl(2) ⊕ K` and its odd part is the tensor product of the plane with `V`, with the
natural actions, and the bracket of two odd elements is
`[u ⊗ x, v ⊗ y] = b(x, y) (w ↦ ω(w, u) v + ω(w, v) u) + ω(u, v) φ(x, y)`, where
`ω(u, v) = u₀ v₁ - u₁ v₀`.  The tensor `u ⊗ x` is written as the family `i ↦ uᵢ x`.

See more: standard textbooks -/
def ofTripleSystem (b : LinearMap.BilinForm R V) (φ : V →ₗ[R] V →ₗ[R] K)
    (symmetric : ∀ x y, b x y = b y x)
    (invariant : ∀ (X : K) (x y : V), b ⁅X, x⁆ y + b x ⁅X, y⁆ = 0)
    (alternating : ∀ x y, φ x y = -φ y x)
    (equivariant : ∀ (X : K) (x y : V), ⁅X, φ x y⁆ = φ ⁅X, x⁆ y + φ x ⁅X, y⁆)
    (triple : ∀ x y z : V, ⁅φ x y, z⁆ + ⁅φ x z, y⁆ = b x y • z + b x z • y - (2 * b y z) • x) :
    LieSuperalgebraB R ((sl (Fin 2) R × K) × (Fin 2 → V)) :=
  ofPairing (planePairing b φ) (planePairing_symmetric b φ symmetric alternating)
    (planePairing_equivariant b φ invariant equivariant)
    (planePairing_cyclic b φ symmetric alternating triple)

end Published2.LieSuper
