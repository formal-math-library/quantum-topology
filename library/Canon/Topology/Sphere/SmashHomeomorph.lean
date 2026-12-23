/-
The equivariant homeomorphism from the smash product of two spheres onto a sphere.
-/
import Canon.Lemmas.Topology.OnePointSmash
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The equivariant homeomorphism `Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ`

The sphere `Sᵏ` is the one-point compactification of `ℝᵏ`, based at the point at infinity.  The
symmetric group of `{1, …, k}` acts on it by permuting the coordinates.  Concatenation of
coordinates `ℝⁿ × ℝᵐ → ℝⁿ⁺ᵐ` extends to a homeomorphism from the smash product `Sⁿ ∧ Sᵐ` onto
`Sⁿ⁺ᵐ`, which is equivariant for the pairs of permutations, a pair `(τ, κ)` acting on `Sⁿ⁺ᵐ`
through its block sum `τ + κ`.

## Main definitions

* `Equiv.Perm.coordHomeomorph γ`: the action of a permutation `γ` on `ℝᵏ`.
* `OnePoint.spherePerm γ`: the action of `γ` on `Sᵏ`.
* `Equiv.Perm.blockAdd τ κ`: the block sum `τ + κ`.
* `OnePoint.smashSphereHomeomorph n m`: the homeomorphism `Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ`, with its
  equivariance.
-/

namespace Equiv.Perm

/-- The action of a permutation `γ` of the indices on `ℝᵏ` by rearranging coordinates: the
point `x` goes to the point whose coordinate of index `i` is the coordinate of `x` of index
`γ⁻¹ i`. -/
def coordHomeomorph {k : ℕ} (γ : Equiv.Perm (Fin k)) : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) where
  toEquiv := Equiv.arrowCongr γ (Equiv.refl ℝ)
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

/-- The block sum `τ + κ` of a permutation `τ` of `n` indices and a permutation `κ` of `m`
indices: the permutation of the `n + m` indices that acts as `τ` on the first `n` indices and as
`κ` on the last `m` indices. -/
def blockAdd {n m : ℕ} (τ : Equiv.Perm (Fin n)) (κ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (n + m)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr τ κ)

end Equiv.Perm

namespace OnePoint

/-- The action of a permutation `γ` of the indices on the sphere `Sᵏ`, the one-point
compactification of `ℝᵏ`: it rearranges the coordinates of the points of `ℝᵏ` and fixes the
point at infinity. -/
def spherePerm {k : ℕ} (γ : Equiv.Perm (Fin k)) :
    OnePoint (Fin k → ℝ) ≃ₜ OnePoint (Fin k → ℝ) :=
  γ.coordHomeomorph.onePointCongr

/-- The canonical **equivariant homeomorphism `Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ`**.  The sphere `Sᵏ` is the
one-point compactification of `ℝᵏ`, based at the point at infinity, and the symmetric group
`Σ_k` acts on it by rearranging coordinates, a permutation `γ` taking `(x₁, …, x_k)` to
`(x_{γ⁻¹(1)}, …, x_{γ⁻¹(k)})` and fixing the point at infinity.  The homeomorphism is the
extension to the smash product `Sⁿ ∧ Sᵐ` of the concatenation of coordinates
`c : ℝⁿ × ℝᵐ → ℝⁿ⁺ᵐ`: the class of two points `x` of `ℝⁿ` and `y` of `ℝᵐ` goes to the point of
`ℝⁿ⁺ᵐ` whose coordinates are those of `x` followed by those of `y`, and the base point goes to
the point at infinity.  It comes with its equivariance under `Σ_n × Σ_m`: a pair `(τ, κ)` acts
on `Sⁿ ∧ Sᵐ` by the smash product of the actions of `τ` and `κ`, and on `Sⁿ⁺ᵐ` through the
block sum `τ + κ`.

See more: schwede-symmetric-spectra p.6
See more: schwede-symmetric-spectra p.7
See more: schwede-symmetric-spectra p.6
See more: schwede-symmetric-spectra p.7
Convention: coordinates of `ℝᵏ` are indexed by `Fin k`; the smash product is `SmashProduct`, the quotient of the product, with the quotient topology, by the points with a coordinate at a base point; the value pairs the homeomorphism `(OnePoint.smashSphereHomeomorph n m).1` with its equivariance. -/
def smashSphereHomeomorph (n m : ℕ) :
    {e : SmashProduct (∞ : OnePoint (Fin n → ℝ)) (∞ : OnePoint (Fin m → ℝ)) ≃ₜ
        OnePoint (Fin (n + m) → ℝ) //
      ∀ (τ : Equiv.Perm (Fin n)) (κ : Equiv.Perm (Fin m)) (x : OnePoint (Fin n → ℝ))
        (y : OnePoint (Fin m → ℝ)),
        e (SmashProduct.mk ∞ ∞ (spherePerm τ x) (spherePerm κ y)) =
          spherePerm (τ.blockAdd κ) (e (SmashProduct.mk ∞ ∞ x y))} :=
  ⟨smashHomeomorph (Fin.appendHomeomorph n m), fun τ κ =>
    smashHomeomorph_equivariant _ _ _ _ fun x y => funext fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
        simp [Equiv.Perm.coordHomeomorph, Equiv.Perm.blockAdd, Fin.appendHomeomorph,
          Equiv.permCongr_def]⟩

end OnePoint
