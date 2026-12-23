/-
Tests for the equivariant homeomorphism from the smash product of two spheres onto a sphere.
-/
import Canon.Topology.Sphere.SmashHomeomorph
import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the equivariant homeomorphism `Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ`

* Values: the class of two points goes to the concatenation of their coordinates, the classes
  with a coordinate at infinity, and no others, go to the point at infinity; the inverse splits
  the coordinates of a point; examples in small dimensions.
* The actions: a permutation `γ` takes `(x₁, …, x_k)` to `(x_{γ⁻¹(1)}, …, x_{γ⁻¹(k)})`, fixes
  the point at infinity, and the permutations act from the left; the block sum acts as `τ` on
  the first indices and as `κ` on the last ones, and is an injective homomorphism.
* Equivariance, on the classes of points and in an example; the homeomorphism is not symmetric
  in the two factors, and it is not injective on the product of the two spheres.
* The homeomorphism, the actions and the block sum agree with `OnePoint.sphereSmash`,
  `OnePoint.sphereAct` and `Equiv.Perm.blockSum` of the library of spectra.
-/

namespace OnePoint.SmashSphereSanity

open Equiv.Perm

variable {n m k : ℕ}

/-! ### Values -/

/-- The class of two points of `ℝⁿ` and `ℝᵐ` goes to the point of `ℝⁿ⁺ᵐ` whose coordinates are
those of the first point followed by those of the second. -/
theorem smashSphereHomeomorph_mk_coe (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (smashSphereHomeomorph n m).1 (SmashProduct.mk ∞ ∞ (x : OnePoint (Fin n → ℝ)) y) =
      ((Fin.append x y : Fin (n + m) → ℝ) : OnePoint (Fin (n + m) → ℝ)) :=
  rfl

/-- The classes with a coordinate at infinity, and no others, go to the point at infinity. -/
theorem smashSphereHomeomorph_mk_eq_infty_iff (x : OnePoint (Fin n → ℝ))
    (y : OnePoint (Fin m → ℝ)) :
    (smashSphereHomeomorph n m).1 (SmashProduct.mk ∞ ∞ x y) = ∞ ↔ x = ∞ ∨ y = ∞ :=
  prodExt_eq_infty_iff _

/-- The base point of the smash product goes to the point at infinity. -/
theorem smashSphereHomeomorph_base :
    (smashSphereHomeomorph n m).1 (SmashProduct.base ∞ ∞) = ∞ :=
  rfl

/-- The inverse takes a point of `ℝⁿ⁺ᵐ` to the class of the point of its first `n` coordinates
and the point of its last `m` coordinates. -/
theorem smashSphereHomeomorph_symm_coe (z : Fin (n + m) → ℝ) :
    (smashSphereHomeomorph n m).1.symm (z : OnePoint (Fin (n + m) → ℝ)) =
      SmashProduct.mk ∞ ∞ ((fun i => z (Fin.castAdd m i) : Fin n → ℝ) : OnePoint (Fin n → ℝ))
        ((fun j => z (Fin.natAdd n j) : Fin m → ℝ) : OnePoint (Fin m → ℝ)) :=
  rfl

/-- The inverse takes the point at infinity to the base point. -/
theorem smashSphereHomeomorph_symm_infty :
    (smashSphereHomeomorph n m).1.symm ∞ = SmashProduct.base ∞ ∞ :=
  rfl

/-- The class of the points `a` and `b` of the line goes to the point `(a, b)` of the plane. -/
theorem smashSphereHomeomorph_one_one (a b : ℝ) :
    (smashSphereHomeomorph 1 1).1 (SmashProduct.mk ∞ ∞ ((![a] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
      ((![b] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) =
        ((![a, b] : Fin 2 → ℝ) : OnePoint (Fin (1 + 1) → ℝ)) := by
  rw [smashSphereHomeomorph_mk_coe]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The class of the point `(a, b)` of the plane and the point `c` of the line goes to the point
`(a, b, c)` of space. -/
theorem smashSphereHomeomorph_two_one (a b c : ℝ) :
    (smashSphereHomeomorph 2 1).1 (SmashProduct.mk ∞ ∞ ((![a, b] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ))
      ((![c] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) =
        ((![a, b, c] : Fin 3 → ℝ) : OnePoint (Fin (2 + 1) → ℝ)) := by
  rw [smashSphereHomeomorph_mk_coe]
  congr 1
  funext i
  fin_cases i <;> rfl

/-! ### The actions of the permutations -/

/-- A permutation `γ` takes the point `(x₁, …, x_k)` to `(x_{γ⁻¹(1)}, …, x_{γ⁻¹(k)})`. -/
theorem spherePerm_coe (γ : Equiv.Perm (Fin k)) (x : Fin k → ℝ) :
    spherePerm γ (x : OnePoint (Fin k → ℝ)) =
      ((fun i => x (γ⁻¹ i) : Fin k → ℝ) : OnePoint (Fin k → ℝ)) :=
  rfl

/-- Every permutation fixes the point at infinity. -/
theorem spherePerm_infty (γ : Equiv.Perm (Fin k)) :
    spherePerm γ (∞ : OnePoint (Fin k → ℝ)) = ∞ :=
  rfl

/-- The permutations act from the left: the product `γ γ'` acts as `γ'` followed by `γ`, and
the identity acts trivially. -/
theorem spherePerm_mul (γ γ' : Equiv.Perm (Fin k)) (p : OnePoint (Fin k → ℝ)) :
    spherePerm (γ * γ') p = spherePerm γ (spherePerm γ' p) ∧ spherePerm 1 p = p := by
  induction p using OnePoint.rec with
  | infty => exact ⟨rfl, rfl⟩
  | coe x => exact ⟨rfl, rfl⟩

/-- The cyclic permutation `1 ↦ 2 ↦ 3 ↦ 1` takes `(a, b, c)` to `(c, a, b)`: the coordinate of
index `i` of the image is the coordinate of index `γ⁻¹ i`. -/
theorem spherePerm_finRotate (a b c : ℝ) :
    spherePerm (finRotate 3) ((![a, b, c] : Fin 3 → ℝ) : OnePoint (Fin 3 → ℝ)) =
      ((![c, a, b] : Fin 3 → ℝ) : OnePoint (Fin 3 → ℝ)) := by
  rw [spherePerm_coe]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The block sum `τ + κ` acts as `τ` on the first `n` indices. -/
theorem blockAdd_castAdd (τ : Equiv.Perm (Fin n)) (κ : Equiv.Perm (Fin m)) (i : Fin n) :
    τ.blockAdd κ (Fin.castAdd m i) = Fin.castAdd m (τ i) := by
  simp [blockAdd]

/-- The block sum `τ + κ` acts as `κ` on the last `m` indices: it takes `n + j` to
`n + κ j`. -/
theorem blockAdd_natAdd (τ : Equiv.Perm (Fin n)) (κ : Equiv.Perm (Fin m)) (j : Fin m) :
    τ.blockAdd κ (Fin.natAdd n j) = Fin.natAdd n (κ j) := by
  simp [blockAdd]

/-- The block sum is a homomorphism from the product of the two symmetric groups. -/
theorem blockAdd_mul (τ τ' : Equiv.Perm (Fin n)) (κ κ' : Equiv.Perm (Fin m)) :
    (τ * τ').blockAdd (κ * κ') = τ.blockAdd κ * τ'.blockAdd κ' := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [Equiv.Perm.mul_apply, blockAdd_castAdd, blockAdd_castAdd, blockAdd_castAdd,
      Equiv.Perm.mul_apply]
  · rw [Equiv.Perm.mul_apply, blockAdd_natAdd, blockAdd_natAdd, blockAdd_natAdd,
      Equiv.Perm.mul_apply]

/-- The block sum is a monomorphism. -/
theorem blockAdd_injective :
    Function.Injective fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) => p.1.blockAdd p.2 := by
  rintro ⟨τ, κ⟩ ⟨τ', κ'⟩ h
  have h' : τ.blockAdd κ = τ'.blockAdd κ' := h
  refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun j => ?_)
  · have := congrArg (fun σ : Equiv.Perm (Fin (n + m)) => σ (Fin.castAdd m i)) h'
    simp only [blockAdd_castAdd] at this
    exact Fin.castAdd_injective n m this
  · have := congrArg (fun σ : Equiv.Perm (Fin (n + m)) => σ (Fin.natAdd n j)) h'
    simp only [blockAdd_natAdd] at this
    exact Fin.natAdd_injective m n this

/-! ### Equivariance -/

/-- The homeomorphism is equivariant: it takes the smash product of the actions of `τ` and `κ`
to the action of the block sum `τ + κ`. -/
theorem smashSphereHomeomorph_spherePerm (τ : Equiv.Perm (Fin n)) (κ : Equiv.Perm (Fin m))
    (x : OnePoint (Fin n → ℝ)) (y : OnePoint (Fin m → ℝ)) :
    (smashSphereHomeomorph n m).1 (SmashProduct.mk ∞ ∞ (spherePerm τ x) (spherePerm κ y)) =
      spherePerm (τ.blockAdd κ) ((smashSphereHomeomorph n m).1 (SmashProduct.mk ∞ ∞ x y)) :=
  (smashSphereHomeomorph n m).2 τ κ x y

/-- Equivariance on the classes of points, with the source's formula for the actions on the
two factors: rearranging the coordinates of `x` by `τ` and those of `y` by `κ` amounts to
letting the block sum `τ + κ` act on the image. -/
theorem smashSphereHomeomorph_mk_coe_comp (τ : Equiv.Perm (Fin n)) (κ : Equiv.Perm (Fin m))
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (smashSphereHomeomorph n m).1 (SmashProduct.mk ∞ ∞
        ((fun i => x (τ⁻¹ i) : Fin n → ℝ) : OnePoint (Fin n → ℝ))
        ((fun j => y (κ⁻¹ j) : Fin m → ℝ) : OnePoint (Fin m → ℝ))) =
      spherePerm (τ.blockAdd κ)
        ((smashSphereHomeomorph n m).1 (SmashProduct.mk ∞ ∞ (x : OnePoint (Fin n → ℝ)) y)) :=
  (smashSphereHomeomorph n m).2 τ κ x y

/-- Rotating the three coordinates of the first factor: the class of `(c, a, b)` and `d` goes to
the image of `(a, b, c, d)` under the block sum of the rotation and the identity, which is
`(c, a, b, d)`. -/
theorem smashSphereHomeomorph_finRotate (a b c d : ℝ) :
    spherePerm ((finRotate 3).blockAdd (1 : Equiv.Perm (Fin 1)))
        ((smashSphereHomeomorph 3 1).1 (SmashProduct.mk ∞ ∞
          ((![a, b, c] : Fin 3 → ℝ) : OnePoint (Fin 3 → ℝ))
          ((![d] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))) =
      ((![c, a, b, d] : Fin 4 → ℝ) : OnePoint (Fin (3 + 1) → ℝ)) := by
  rw [← smashSphereHomeomorph_spherePerm, spherePerm_finRotate,
    (spherePerm_mul 1 1 ((![d] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))).2,
    smashSphereHomeomorph_mk_coe]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The homeomorphism is not symmetric in the two factors: for `a ≠ b` the classes of `(a, b)`
and of `(b, a)` have different images. -/
theorem smashSphereHomeomorph_swap_ne {a b : ℝ} (h : a ≠ b) :
    (smashSphereHomeomorph 1 1).1 (SmashProduct.mk ∞ ∞ ((![a] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
        ((![b] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) ≠
      (smashSphereHomeomorph 1 1).1 (SmashProduct.mk ∞ ∞
        ((![b] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ((![a] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) := by
  rw [smashSphereHomeomorph_one_one, smashSphereHomeomorph_one_one]
  intro h'
  exact h (congrFun (OnePoint.coe_injective h') 0)

/-- The homeomorphism is defined on the smash product and not on the product of the two
spheres: on the product, all the pairs with a coordinate at infinity have the same image. -/
theorem not_injective_smashSphereHomeomorph_comp_mk :
    ¬ Function.Injective fun p : OnePoint (Fin n → ℝ) × OnePoint (Fin m → ℝ) =>
      (smashSphereHomeomorph n m).1 (SmashProduct.mk ∞ ∞ p.1 p.2) := by
  intro h
  have h' := @h (∞, ∞) (∞, ((0 : Fin m → ℝ) : OnePoint (Fin m → ℝ))) rfl
  exact OnePoint.infty_ne_coe _ (congrArg Prod.snd h')

/-! ### The library of spectra -/

/-- On the classes, the homeomorphism is the map `OnePoint.sphereSmash` of the library of
spectra, defined on the product of the two spheres. -/
theorem smashSphereHomeomorph_mk_eq_sphereSmash (x : OnePoint (Fin n → ℝ))
    (y : OnePoint (Fin m → ℝ)) :
    (smashSphereHomeomorph n m).1 (SmashProduct.mk ∞ ∞ x y) = OnePoint.sphereSmash n m (x, y) :=
  rfl

/-- The actions of the permutations and the block sum are those of the library of spectra,
`OnePoint.sphereAct` and `Equiv.Perm.blockSum`. -/
theorem spherePerm_eq_sphereAct (γ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n))
    (κ : Equiv.Perm (Fin m)) :
    spherePerm γ = OnePoint.sphereAct k γ ∧ τ.blockAdd κ = Equiv.Perm.blockSum n m (τ, κ) := by
  refine ⟨Homeomorph.ext fun p => ?_, rfl⟩
  induction p using OnePoint.rec with
  | infty => rfl
  | coe x => rfl

end OnePoint.SmashSphereSanity
