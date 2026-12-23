/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.TensorCat.TrianglePermutation
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Tests for the isomorphisms of triangle state spaces of the even permutations

* The index: the even permutations of three positions are the powers `τⁿ`, `n < 3`, of the cyclic
  permutation, and `rotateTriple n` moves a triple by `τⁿ`, with `τ (x, y, z) = (y, z, x)`.
* The three cases: `θ(1)` is the identity, `θ(τ²)` is `θ(τ)` applied twice, and `θ(τ) f` is the
  one morphism `g : ĉ ⟶ b ⊗ a` such that bending the strand `b` of `g` to the left gives the
  same morphism `b̂ ⊗ ĉ ⟶ a` as bending the strand `c` of `f` to the right; equivalently it is
  the composite of the two bijections of Mathlib that the dualities give.
* `θ(τ)` is natural in the label `a` and in the label `b`.
* In the pointed category of an abelian group, whose morphisms are scalars, with the pivotal
  structure of a character `κ`: `θ(τ)` multiplies the scalar by `κ (deg c)`, `θ(τ²)` by
  `κ (deg c) κ (deg a)`, and applying `θ(τ)` after `θ(τ²)` gives the identity of `V(a, b, c)`.
* For the group `ℤ/3`, the character `n ↦ 2ⁿ` with values in `ℤ/7` and the label `x` of degree
  `1`: the space `V(x, x, x)` is not zero and `θ(τ)` is the multiplication by `2` on it, not the
  identity.
* For the group `ℤ`, the character `n ↦ 2ⁿ` with values in `ℚ` and labels of degrees `1`, `-1`,
  `0`: `θ(τ)` keeps the scalar and `θ(τ²)` doubles it.
-/

namespace CategoryTheory

namespace PivotalCategoryB

namespace TrianglePermutationSanity

open MonoidalCategory TensorCat

universe w v u

section Permutations

/-- The even permutations of three positions are the powers `τⁿ`, `n < 3`, of the cyclic
permutation `τ`. -/
theorem mem_alternatingGroup_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ alternatingGroup (Fin 3) ↔ ∃ n : Fin 3, σ = finRotate 3 ^ (n : ℕ) := by
  simp only [Equiv.Perm.mem_alternatingGroup]
  revert σ
  decide

/-- The triple moved by the index `n` is the triple moved by the permutation `τⁿ` of the
positions, where `τ (x, y, z) = (y, z, x)`: position `i` of the new triple holds the entry of
position `τⁿ i`. -/
theorem rotateTriple_eq {X : Type*} (n : Fin 3) (x : Fin 3 → X) :
    rotateTriple n (x 0, x 1, x 2) =
      (x ((finRotate 3 ^ (n : ℕ)) 0), x ((finRotate 3 ^ (n : ℕ)) 1),
        x ((finRotate 3 ^ (n : ℕ)) 2)) := by
  fin_cases n <;> rfl

/-- The index `1` stands for the permutation `τ (x, y, z) = (y, z, x)`. -/
theorem rotateTriple_one : rotateTriple 1 ((0 : ℕ), (1 : ℕ), (2 : ℕ)) = (1, 2, 0) :=
  rfl

/-- The index `2` stands for the permutation `τ² (x, y, z) = (z, x, y)`. -/
theorem rotateTriple_two : rotateTriple 2 ((0 : ℕ), (1 : ℕ), (2 : ℕ)) = (2, 0, 1) :=
  rfl

end Permutations

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (k : Type w) [Semiring k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The isomorphism of the identity permutation is the identity. -/
theorem triangleTheta_zero {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c) : triangleTheta k 0 a b c f = f :=
  rfl

/-- The isomorphism of `τ²` is the isomorphism of `τ` applied twice: first on `V(a, b, c)`, then
on `V(b, c, a)`. -/
theorem triangleTheta_two {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c) :
    triangleTheta k 2 a b c f = triangleTheta k 1 b c a (triangleTheta k 1 a b c f) :=
  rfl

/-- The isomorphism of `τ` is the composite of two bijections of Mathlib: the inverse of the
bijection between the morphisms `b̂ ⊗ ĉ ⟶ a` and `b̂ ⟶ a ⊗ c` of the duality of `ĉ` and `c` that
the pivotal structure gives, and the bijection between the morphisms `b̂ ⊗ ĉ ⟶ a` and
`ĉ ⟶ b ⊗ a` of the duality of `b` and `b̂`. -/
theorem triangleTheta_one {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c) :
    triangleTheta k 1 a b c f =
      tensorLeftHomEquiv (cᘁ : C) b (bᘁ : C) a
        ((@tensorRightHomEquiv C _ _ (bᘁ : C) (cᘁ : C) c a
          (exactPairingCongrRight (pivotalIso c))).symm f) :=
  (triangleRotateEquiv_apply f).symm

/-- The isomorphism of `τ` sends `f : b̂ ⟶ a ⊗ c` to the one morphism `g : ĉ ⟶ b ⊗ a` for which
bending the strand `b` of `g` to the left, with the evaluation `b̂ ⊗ b ⟶ 𝟙`, and bending the
strand `c` of `f` to the right, with the evaluation `c ⊗ ĉ ⟶ 𝟙` of the pivotal structure, give
the same morphism `b̂ ⊗ ĉ ⟶ a`. -/
theorem triangleTheta_one_eq_iff {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c) (g : (cᘁ : C) ⟶ b ⊗ a) :
    triangleTheta k 1 a b c f = g ↔
      (bᘁ : C) ◁ g ≫ (α_ (bᘁ : C) b a).inv ≫ ε_ b (bᘁ : C) ▷ a ≫ (λ_ a).hom =
        f ▷ (cᘁ : C) ≫ (α_ a c (cᘁ : C)).hom ≫
          a ◁ ((pivotalIso c).hom ▷ (cᘁ : C) ≫ ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C)) ≫ (ρ_ a).hom := by
  have h : triangleTheta k 1 a b c f = triangleRotateEquiv a b c f :=
    (triangleRotateEquiv_apply f).symm
  refine (Eq.congr_left h).trans ?_
  change (tensorLeftHomEquiv (cᘁ : C) b (bᘁ : C) a)
    ((@tensorRightHomEquiv C _ _ (bᘁ : C) (cᘁ : C) c a (leftDualPairing c)).symm f) = g ↔ _
  rw [← Equiv.eq_symm_apply, eq_comm]
  rfl

/-- The isomorphism of `τ` is natural in the label `a`. -/
theorem triangleTheta_one_comp_whiskerRight {a a' b c : C} (f : (bᘁ : C) ⟶ a ⊗ c)
    (h : a ⟶ a') :
    triangleTheta k 1 a' b c (f ≫ h ▷ c) = triangleTheta k 1 a b c f ≫ b ◁ h :=
  ((triangleRotateEquiv_apply _).symm.trans (triangleRotateEquiv_comp_whiskerRight f h)).trans
    (congrArg (· ≫ b ◁ h) (triangleRotateEquiv_apply f))

/-- The isomorphism of `τ` is natural in the label `b`: for `h : b' ⟶ b` with dual morphism
`ĥ : b̂ ⟶ b̂'`, composing with `ĥ` before `θ(τ)` is composing with `h` after it. -/
theorem triangleTheta_one_rightAdjointMate_comp {a b b' c : C} (h : b' ⟶ b)
    (f : (b'ᘁ : C) ⟶ a ⊗ c) :
    triangleTheta k 1 a b c (hᘁ ≫ f) = triangleTheta k 1 a b' c f ≫ h ▷ a :=
  ((triangleRotateEquiv_apply _).symm.trans (triangleRotateEquiv_rightAdjointMate_comp h f)).trans
    (congrArg (· ≫ h ▷ a) (triangleRotateEquiv_apply f))

end Pivotal

section Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] (c : Bicharacter G R)
  (κ : G → Rˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- Value. In the pointed category of an abelian group, whose morphisms are scalars, with the
pivotal structure of a character `κ`, the isomorphism of `τ` multiplies the scalar of a morphism
of `V(x, y, z)` by the value of `κ` at the degree of `z`, the label whose strand is bent. -/
theorem scalar_triangleTheta_one {x y z : Pointed c} (f : (yᘁ : Pointed c) ⟶ x ⊗ z) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    Pointed.scalar (triangleTheta R 1 x y z f) = κ z.deg * Pointed.scalar f := by
  intro _
  change Pointed.scalar (triangleCyclic R x y z f) = _
  simp [triangleCyclic, mul_comm]

/-- Value. In the same category the isomorphism of `τ²` multiplies the scalar of a morphism of
`V(x, y, z)` by the values of `κ` at the degrees of `z` and of `x`. -/
theorem scalar_triangleTheta_two {x y z : Pointed c} (f : (yᘁ : Pointed c) ⟶ x ⊗ z) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    Pointed.scalar (triangleTheta R 2 x y z f) = κ z.deg * κ x.deg * Pointed.scalar f := by
  intro _
  change Pointed.scalar (triangleCyclic R y z x (triangleCyclic R x y z f)) = _
  simp [triangleCyclic]
  ring

/-- In the same category the isomorphisms compose as the permutations do: `θ(τ)` after `θ(τ²)`
is the identity of `V(x, y, z)`, although each of the two changes the scalars. -/
theorem triangleTheta_one_triangleTheta_two {x y z : Pointed c}
    (f : (yᘁ : Pointed c) ⟶ x ⊗ z) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    triangleTheta R 1 z x y (triangleTheta R 2 x y z f) = f := by
  intro _
  refine Pointed.hom_ext ?_
  have h1 : Pointed.scalar (triangleTheta R 1 z x y (triangleTheta R 2 x y z f)) =
      κ y.deg * Pointed.scalar (triangleTheta R 2 x y z f) :=
    scalar_triangleTheta_one c κ hκ (x := z) (y := x) (z := y) (triangleTheta R 2 x y z f)
  have h2 := scalar_triangleTheta_two c κ hκ f
  refine (h1.trans (congrArg (fun r => (κ y.deg : R) * r) h2)).trans ?_
  by_cases hd : (yᘁ : Pointed c).deg = (x ⊗ z).deg
  · have h0 : y.deg + (z.deg + x.deg) = 0 := by
      have hd' : -y.deg = x.deg + z.deg := hd
      rw [add_comm z.deg, ← hd', add_neg_cancel]
    have hone : κ 0 = 1 := by simpa using hκ 0 0
    rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, mul_assoc, ← hκ, ← hκ, h0,
      hone, Units.val_one, one_mul]
    rfl
  · rw [Pointed.scalar_eq_zero f hd, mul_zero, mul_zero]
    exact (Pointed.scalar_eq_zero f hd).symm

end Pointed

section Examples

/-- Example. For the group `ℤ/3`, the character `n ↦ 2ⁿ` with values in `ℤ/7`, where `2` is a
primitive cube root of unity, and the label `x` of degree `1`, the state space `V(x, x, x)` is
not zero. -/
theorem exists_ne_zero_zmodThree :
    ∃ f : ((⟨1⟩ : Pointed Pointed.bicharOne)ᘁ : Pointed Pointed.bicharOne) ⟶
        (⟨1⟩ : Pointed Pointed.bicharOne) ⊗ (⟨1⟩ : Pointed Pointed.bicharOne), f ≠ 0 :=
  ⟨Pointed.ofScalar 1 (by decide), fun h => by
    have h1 := congrArg Pointed.scalar h
    rw [Pointed.scalar_ofScalar, Pointed.scalar_zero] at h1
    exact absurd h1 (by decide)⟩

/-- Example. In the same category, the isomorphism of `τ` of the state space `V(x, x, x)` with
itself is the multiplication by `2`: it is not the identity, and its third power is. -/
theorem triangleTheta_one_zmodThree :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.bicharOne)
      (fun n : ZMod 3 => Pointed.cubeRootSeven ^ n.val) (by decide)
    ∀ f : ((⟨1⟩ : Pointed Pointed.bicharOne)ᘁ : Pointed Pointed.bicharOne) ⟶
        (⟨1⟩ : Pointed Pointed.bicharOne) ⊗ (⟨1⟩ : Pointed Pointed.bicharOne),
      triangleTheta (ZMod 7) 1 (⟨1⟩ : Pointed Pointed.bicharOne) (⟨1⟩ : Pointed Pointed.bicharOne)
        (⟨1⟩ : Pointed Pointed.bicharOne) f = (2 : ZMod 7) • f := by
  intro _ f
  refine Pointed.hom_ext ?_
  have h := scalar_triangleTheta_one Pointed.bicharOne
    (fun n : ZMod 3 => Pointed.cubeRootSeven ^ n.val) (by decide) f
  have h2 : Pointed.scalar ((2 : ZMod 7) • f) = 2 * Pointed.scalar f := rfl
  exact h.trans ((congrArg (· * Pointed.scalar f)
    (by decide : ((Pointed.cubeRootSeven ^ (1 : ZMod 3).val : (ZMod 7)ˣ) : ZMod 7) = 2)).trans
      h2.symm)

/-- Example. For the group `ℤ`, the character `n ↦ 2ⁿ` with values in `ℚ` and labels `a`, `b`,
`c` of degrees `1`, `-1`, `0`, the isomorphism of `τ` keeps the scalar of a morphism of
`V(a, b, c)`: the strand that is bent is the strand of `c`, of degree `0`. -/
theorem scalar_triangleTheta_one_twoPow :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add
    ∀ f : ((⟨-1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))ᘁ :
          Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⟶
        (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗
          (⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)),
      Pointed.scalar (triangleTheta ℚ 1 (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))
        (⟨-1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))
        (⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) f) = Pointed.scalar f := by
  intro _ f
  refine (scalar_triangleTheta_one _ Pointed.twoPowCharacter Pointed.twoPowCharacter_add f).trans
    ?_
  simp [Pointed.twoPowCharacter]

/-- Example. In the same category and for the same labels the isomorphism of `τ²` doubles the
scalar: the strands that are bent are those of `c`, of degree `0`, and of `a`, of degree `1`. -/
theorem scalar_triangleTheta_two_twoPow :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add
    ∀ f : ((⟨-1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))ᘁ :
          Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⟶
        (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗
          (⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)),
      Pointed.scalar (triangleTheta ℚ 2 (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))
        (⟨-1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))
        (⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) f) = 2 * Pointed.scalar f := by
  intro _ f
  refine (scalar_triangleTheta_two _ Pointed.twoPowCharacter Pointed.twoPowCharacter_add f).trans
    ?_
  simp [Pointed.twoPowCharacter]

end Examples

end TrianglePermutationSanity

end PivotalCategoryB

end CategoryTheory
