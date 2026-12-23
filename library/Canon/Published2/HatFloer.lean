/-
The rank of the hat Heegaard Floer homology of a three-manifold, and the surgery exact triangle.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.BorderedFloer.CurvePairing.Invariance
import Canon.Manifold3.DehnSurgery
import Canon.Published2.ExactTriangle
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Ranks and the surgery exact triangle of hat Heegaard Floer homology

The hat Heegaard Floer homology of a closed connected three-manifold over the field with two
elements is a vector space of finite dimension. The surgeries on a framed knot along the slopes
`-1`, `0` and `∞` have homologies that form an exact triangle.

In bordered Floer homology the triangle comes from a short exact sequence of the type D structures
of the three solid tori that are glued to the exterior of the knot.

## Main definitions

* `Published2.HatFloer.HasRank Y r`: the hat homology of `Y` has rank `r`.
* `Published2.HatFloer.HasExactTriangle T M₁ M₀ f g k`: the maps `f`, `g` and `k` form the surgery
  exact triangle of a framed knot.
-/

open scoped Manifold

namespace Published2.HatFloer

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.TorusAlgebra HeegaardFloer

/-- The **total rank** of the hat Heegaard Floer homology `ĤF(Y)` of the closed connected
three-manifold `Y` is `r`: over the field with two elements, and summed over all `Spin^c`
structures, the homology has dimension `r`.

The rank does not depend on an orientation of `Y`.

See more: ozsvath-szabo-knot-floer-homology p.13 ; hrrw-l-spaces-taut p.2
Convention: over the field with two elements; a relation, by the library's relation `HeegaardFloer.IsHatHomology`: some nice admissible diagram gives a group of dimension `r`. That all diagrams give one dimension is a theorem of the sources. False for a space without a Heegaard diagram. -/
def HasRank (Y : Type*) [TopologicalSpace Y] [T2Space Y] (r : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
    IsHatHomology Y V ∧ Module.finrank (ZMod 2) V = r

/-- The type D structure of the solid torus of slope `∞`: one generator `r` with `∂r = ρ₂₃ r`. -/
def infinityTorus : TypeD (Fin 1) where
  idem := ![1]
  δ := !![ρ {2, 3}]
  idem_mul_δ_mul_idem := fun x y => by fin_cases x; fin_cases y; decide +kernel
  δ_mul_δ := by decide +kernel

/-- The type D structure of the solid torus of slope `-1`: two generators `a` and `b` with
`∂a = ρ₃ b + ρ₁ b` and `∂b = 0`. -/
def minusOneTorus : TypeD (Fin 2) where
  idem := ![0, 1]
  δ := !![0, ρ {3} + ρ {1}; 0, 0]
  idem_mul_δ_mul_idem := fun x y => by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- The type D structure of the solid torus of slope `0`: one generator `n` with `∂n = ρ₁₂ n`. -/
def zeroTorus : TypeD (Fin 1) where
  idem := ![0]
  δ := !![ρ {1, 2}]
  idem_mul_δ_mul_idem := fun x y => by fin_cases x; fin_cases y; decide +kernel
  δ_mul_δ := by decide +kernel

/-- The morphism `r ↦ b + ρ₂ a` from slope `∞` to slope `-1`. -/
def inclusion : LinearMap.ker (morphismDiff infinityTorus minusOneTorus) :=
  ⟨⟨!![ρ {2}, ι 1], fun x y => by fin_cases x; fin_cases y <;> decide +kernel⟩,
    Subtype.ext (by decide +kernel)⟩

/-- The morphism `a ↦ n`, `b ↦ ρ₂ n` from slope `-1` to slope `0`. -/
def projection : LinearMap.ker (morphismDiff minusOneTorus zeroTorus) :=
  ⟨⟨!![ι 0; ρ {2}], fun x y => by fin_cases x <;> fin_cases y <;> decide +kernel⟩,
    Subtype.ext (by decide +kernel)⟩

/-- The morphism `n ↦ ρ₁ r + ρ₃ r` from slope `0` to slope `∞`. -/
def connection : LinearMap.ker (morphismDiff zeroTorus infinityTorus) :=
  ⟨⟨!![ρ {1} + ρ {3}], fun x y => by fin_cases x; fin_cases y; decide +kernel⟩,
    Subtype.ext (by decide +kernel)⟩

variable {G G' G'' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] [Fintype G'']
  [DecidableEq G''] (N : TypeD G) {N' : TypeD G'} {N'' : TypeD G''}

/-- Composition with a morphism `g` from `N'` to `N''`, from the homology of the complex of
morphisms from `N` to `N'` to that of the complex of morphisms from `N` to `N''`. -/
def compose (g : LinearMap.ker (morphismDiff N' N'')) :
    homology (morphismDiff N N') →ₗ[ZMod 2] homology (morphismDiff N N'') :=
  homologyMap (postcomp N g.1.2) (postcomp_morphismDiff N g.1.2 (congrArg Subtype.val g.2))

/-- The plane as the universal cover of the boundary torus of the tube `T`: the first coordinate
runs along the parallel and the second one along the meridian.  The first one runs against the
direction of the parallel, which reverses the orientation of the exterior. -/
noncomputable def reversedBoundaryMap {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)
    (x : ℝ × ℝ) : M :=
  T 0 (-(2 * Real.pi * x.1), Complex.exp (2 * Real.pi * x.2 * Complex.I))

/-- The **surgery exact triangle** of the framed knot `K` in the closed connected three-manifold
`M`: the maps `f`, `g` and `k` form the exact triangle

`ĤF(M₁) → ĤF(M₀) → ĤF(M) → ĤF(M₁)`,

where `M₁` and `M₀` are the surgeries on `K` with coefficients `-1` and `0`, and `M` itself is the
surgery with coefficient `∞`. The parallel of the tube `T` is the framing, and the tube orients `M`.

The maps are those of bordered Floer homology. The exterior of the knot, with the opposite
orientation, has a type D structure `N`, and pairing it with those of the three solid tori gives the
three groups. The maps `f` and `k` come from the morphisms `a ↦ n`, `b ↦ ρ₂ n` and `r ↦ b + ρ₂ a` of
the solid tori, and `g` comes from the morphism `n ↦ ρ₁ r + ρ₃ r`, which is the connecting one.

See more: lot-bordered-heegaard-floer p.130
Convention: over the field with two elements, without gradings; the pairing with the exterior is the complex of morphisms from the type D structure of the exterior with the opposite orientation, in place of the tensor product with its type A module. -/
def HasExactTriangle {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)
    (M₁ M₀ : Type*) [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₀] [T2Space M₀]
    {V₁ V₀ V : Type*} [AddCommGroup V₁] [AddCommGroup V₀] [AddCommGroup V] [Module (ZMod 2) V₁]
    [Module (ZMod 2) V₀] [Module (ZMod 2) V] (f : V₁ →ₗ[ZMod 2] V₀) (g : V₀ →ₗ[ZMod 2] V)
    (k : V →ₗ[ZMod 2] V₁) : Prop :=
  Manifold3.IsDehnSurgery T (fun _ => -1) (fun _ => 1) M₁ ∧
    Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M₀ ∧
    IsHatHomology M₁ V₁ ∧ IsHatHomology M₀ V₀ ∧ IsHatHomology M V ∧ IsExactTriangle f g k ∧
    ∃ (φ : ℝ × ℝ → T.exterior) (n : ℕ) (N : TypeD (Fin n))
      (e₁ : V₁ ≃ₗ[ZMod 2] homology (morphismDiff N minusOneTorus))
      (e₀ : V₀ ≃ₗ[ZMod 2] homology (morphismDiff N zeroTorus))
      (e : V ≃ₗ[ZMod 2] homology (morphismDiff N infinityTorus)),
      (∀ x, φ x = reversedBoundaryMap T x) ∧ IsCFD (Subtype.val ⁻¹' T.boundaryTorus 0) φ N ∧
      (∀ v, e₀ (f v) = compose N projection (e₁ v)) ∧
      (∀ v, e (g v) = compose N connection (e₀ v)) ∧ ∀ v, e₁ (k v) = compose N inclusion (e v)

end Published2.HatFloer
