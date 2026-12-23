import Canon.AlgebraicGeometry.AffineGrassmannian.LoopRotation
import Canon.Algebra.Vertex.FreeField.FockSpace

noncomputable section

universe u

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R]

/-- The loop rotation `𝔾_m → Aut(D)`, `c ↦ (t ↦ ct)`, given by the coordinate `t`: the rotation
torus `𝔾_m^rot ⊆ Aut⁺(D)` followed by the inclusion `Aut⁺(D) ⊆ Aut(D)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.4, unnumbered.
Catalogue: rt-con-action-aut-op-g-loop-rotation-gm-action. -/
def loopRotation : Rˣ →* discAut R := (Subgroup.inclusion inf_le_left).comp (rotation R)

end AlgebraicGeometry

namespace BetaGamma

/-- Generators of the Weyl algebra `A_𝔤` in a ring `A`: elements `a_{α,n}`, `a*_{α,n}` (`α ∈ ι`,
`n ∈ ℤ`; `ι = Δ₊`) with `[a_{α,n}, a*_{β,m}] = δ_{α,β} δ_{n,-m}` and all other commutators zero,
i.e. the images of the generators under a ring map `A_𝔤 → A` (`A = A_𝔤` itself included).
See more: frenkel-langlands-loop-groups, §5.3.3, p. 139, formulas (5.3-4), (5.3-5).
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
structure WeylGenerators (ι : Type*) (A : Type*) [Ring A] where
  /-- The generator `a_{α,n}`. -/
  a : ι → ℤ → A
  /-- The generator `a*_{α,n}`. -/
  aStar : ι → ℤ → A
  a_comm (α β : ι) (n m : ℤ) : a α n * a β m = a β m * a α n
  aStar_comm (α β : ι) (n m : ℤ) : aStar α n * aStar β m = aStar β m * aStar α n
  a_aStar_self (α : ι) (n : ℤ) : a α n * aStar α (-n) - aStar α (-n) * a α n = 1
  a_aStar_of_ne (α β : ι) (n m : ℤ) :
    (α, n) ≠ (β, -m) → a α n * aStar β m - aStar β m * a α n = 0

namespace WeylGenerators

variable {ι A : Type*} [Ring A] (W : WeylGenerators ι A)

/-- The generating function `a_α(z) = Σ_{n ∈ ℤ} a_{α,n} z^{-n-1}`, (5.3-4): the coefficient of
`z^m` is `a_{α,-m-1}`.
See more: frenkel-langlands-loop-groups, §5.3.3, p. 139, formulas (5.3-4), (5.3-5).
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
def field (α : ι) : FormalDistribution A := fun m => W.a α (-m - 1)

/-- The generating function `a*_α(z) = Σ_{n ∈ ℤ} a*_{α,n} z^{-n}`, (5.3-5): the coefficient of
`z^m` is `a*_{α,-m}`.
See more: frenkel-langlands-loop-groups, §5.3.3, p. 139, formulas (5.3-4), (5.3-5).
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
def conjField (α : ι) : FormalDistribution A := fun m => W.aStar α (-m)

/-- The coefficient of `z^m` in `a_α(z)` is `a_{α,-m-1}`.
See more: frenkel-langlands-loop-groups, §5.3.3, p. 139, formulas (5.3-4), (5.3-5).
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
@[simp] theorem field_apply (α : ι) (m : ℤ) : W.field α m = W.a α (-m - 1) := rfl

/-- The coefficient of `z^m` in `a*_α(z)` is `a*_{α,-m}`.
See more: frenkel-langlands-loop-groups, §5.3.3, p. 139, formulas (5.3-4), (5.3-5).
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
@[simp] theorem conjField_apply (α : ι) (m : ℤ) : W.conjField α m = W.aStar α (-m) := rfl

end WeylGenerators

variable (R : Type*) [CommRing R] (ι : Type*)

/-- The generators `a_{α,n}`, `a*_{α,n}` of the Weyl algebra `A_𝔤 = BetaGamma.WeylAlgebra R ι`,
with the Weyl relations proved from the defining relations of `A_𝔤`; at it `field α` and
`conjField α` are the generating functions `a_α(z)`, `a*_α(z)` of (5.3-4), (5.3-5).
See more: frenkel-langlands-loop-groups, §5.3.3, p. 139, formulas (5.3-4), (5.3-5).
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
def weylAlgebraGenerators : WeylGenerators ι (WeylAlgebra R ι) where
  a := a R ι
  aStar := aStar R ι
  a_comm α β n m := by
    simp only [a]
    rw [← map_mul, ← map_mul, RingQuot.mkAlgHom_rel R (Rel.comm _ _), map_add, AlgHom.commutes]
    simp only [map_mul, bracket, map_zero, add_zero]
  aStar_comm α β n m := by
    simp only [aStar]
    rw [← map_mul, ← map_mul, RingQuot.mkAlgHom_rel R (Rel.comm _ _), map_add, AlgHom.commutes]
    simp only [map_mul, bracket, map_zero, add_zero]
  a_aStar_self α n := by
    simp only [a, aStar]
    rw [← map_mul, ← map_mul, RingQuot.mkAlgHom_rel R (Rel.comm _ _), map_add, AlgHom.commutes]
    simp only [map_mul, bracket, neg_neg, and_self, ↓reduceIte, map_one, add_sub_cancel_left]
  a_aStar_of_ne α β n m h := by
    simp only [a, aStar]
    rw [← map_mul, ← map_mul, RingQuot.mkAlgHom_rel R (Rel.comm _ _), map_add, AlgHom.commutes,
      add_sub_cancel_left]
    simp only [bracket]
    rw [if_neg fun e => h (by simp only [e.1, e.2]), map_zero]

end BetaGamma
