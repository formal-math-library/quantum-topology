import Canon.Lemmas.AlgebraicTopology.IntervalClass
import Canon.Lemmas.AlgebraicTopology.SteenrodSquareProjective
import Canon.Lemmas.Topology.StableSteenrod
import Canon.Lemmas.Topology.StableSteenrodInvariance
import Canon.Topology.StableSteenrod

/-!
# Tests for the Steenrod squares of formal suspensions

The Steenrod squares `Topology.FormalSuspension.sq` of a formal suspension `(X, n)` are those of
the space `X` relative to its base point, moved by `n` degrees: under the identifications of the
reduced cohomology of `(X, n)` with the relative cohomology of `X` they are the squares
`AlgebraicTopology.steenrodSq`.  So `Sq⁰` is the identity, `Sqᵏ` vanishes on the classes that
come from classes of `X` of degree less than `k`, and formal suspension does not change the
squares, and a stable homotopy equivalence of formal suspensions of well-pointed spaces gives
isomorphisms of the reduced cohomology that commute with the squares.  The square `Sq¹` is the
Bockstein homomorphism of the coefficient sequence `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`, and
`Sq¹ Sq¹ = 0`.  On the `0`-sphere, formally suspended `d` times, `Sq⁰` is not zero and `Sq¹`
is.
On the real projective spaces of dimension `2` and `5`, formally suspended `d` times, `Sq¹` and
`Sq²` are not zero: with `x` the generator of the first cohomology, `Sq¹ x = x² ≠ 0` and
`Sq² x³ = x⁵ ≠ 0`.
-/

namespace Topology.StableSteenrodSanity

universe u

open Topology.FormalSuspension

section Properties

variable (E : FormalSuspension.{u})

/-- Under the identifications of the reduced cohomology of `(X, n)` in the degrees `l + n` and
`l + k + n` with the cohomology of `X` relative to its base point in the degrees `l` and
`l + k`, the square `Sqᵏ` of the formal suspension is the Steenrod square of `X` relative to
its base point. -/
theorem reducedCohomologyEquiv_sq (k : ℕ) {i : ℤ} {l : ℕ} (hl : (l : ℤ) + E.degree = i)
    (hlk : ((l + k : ℕ) : ℤ) + E.degree = i + k)
    (c : E.reducedCohomology (ZMod 2) (ZMod 2) i) :
    reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hlk (sq k E i c) =
      AlgebraicTopology.steenrodSq k {E.space.pt} rfl
        (reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hl c) :=
  FormalSuspension.reducedCohomologyEquiv_sq k E hl hlk c

/-- The square `Sq⁰` is the identity: the components of `Sq⁰ c` are those of `c`. -/
theorem sq_zero_apply (i : ℤ) (c : E.reducedCohomology (ZMod 2) (ZMod 2) i)
    (m : {m : ℕ // (m : ℤ) + E.degree = i + (0 : ℕ)}) :
    sq 0 E i c m = c ⟨m.1, by have := m.2; omega⟩ :=
  FormalSuspension.sq_zero_apply E i c m

/-- The square `Sqᵏ` of `(X, n)` vanishes in the degrees `i < n + k`, where the classes come
from classes of `X` of degree less than `k`. -/
theorem sq_eq_zero_of_lt (k : ℕ) {i : ℤ} (h : i < E.degree + k) : sq k E i = 0 :=
  FormalSuspension.sq_eq_zero_of_lt k E h

/-- Formal suspension does not change the squares: under the identification of the reduced
cohomology of the `m`-fold formal suspension of `E` in degree `i + m` with that of `E` in degree
`i`, the components of `Sqᵏ c` are those of `Sqᵏ` of the class corresponding to `c`. -/
theorem sq_suspend_apply (k : ℕ) (m i : ℤ)
    (c : (E.suspend m).reducedCohomology (ZMod 2) (ZMod 2) (i + m)) (l : ℕ)
    (h₁ : (l : ℤ) + (E.suspend m).degree = i + m + k) (h₂ : (l : ℤ) + E.degree = i + k) :
    sq k (E.suspend m) (i + m) c ⟨l, h₁⟩ =
      sq k E i (reducedCohomologySuspendEquiv (ZMod 2) (ZMod 2) E m i c) ⟨l, h₂⟩ :=
  FormalSuspension.sq_suspend_apply k E m i c l h₁ h₂

/-- The squares are invariants of the stable homotopy type: for stably homotopy equivalent
formal suspensions `E` and `F` of well-pointed spaces there are isomorphisms of the reduced
cohomology modulo 2 of `E` and of `F`, one in each degree, which commute with all the squares
`Sqᵏ`. -/
theorem exists_linearEquiv_sq_of_stablyEquivalent {E F : FormalSuspension.{u}}
    (hE : E.space.IsWellPointed) (hF : F.space.IsWellPointed) (h : E.StablyEquivalent F) :
    ∃ e : ∀ i : ℤ, E.reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        F.reducedCohomology (ZMod 2) (ZMod 2) i,
      ∀ (k : ℕ) (i : ℤ) (c : E.reducedCohomology (ZMod 2) (ZMod 2) i),
        e (i + k) (sq k E i c) = sq k F i (e i c) :=
  h.exists_linearEquiv_sq hE hF

/-- The square `Sq¹` is the Bockstein homomorphism of the coefficient sequence
`0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`: if the class of `X` relative to its base point that corresponds to
`c` is the class of the reduction modulo 2 of a relative cochain `a` with values in `ℤ/4`, and
the coboundary of `a` is `2 y` for a cochain `y` modulo 2, then the class that corresponds to
`Sq¹ c` is the class of `y`. -/
theorem reducedCohomologyEquiv_sq_one_eq {i : ℤ} {l : ℕ} (hl : (l : ℤ) + E.degree = i)
    (hl' : ((l + 1 : ℕ) : ℤ) + E.degree = i + (1 : ℕ))
    {a : AlgebraicTopology.singularCochain E.space.right (ZMod 4) l}
    {y : AlgebraicTopology.singularCochain E.space.right (ZMod 2) (l + 1)}
    (ha : a ∈ AlgebraicTopology.relativeCochains (ZMod 4) E.space.right (ZMod 4)
      {E.space.pt} l)
    (h : ∀ σ, AlgebraicTopology.singularCoboundary (ZMod 4) E.space.right (ZMod 4) l a σ =
      2 * ((y σ).cast : ZMod 4))
    (c : E.reducedCohomology (ZMod 2) (ZMod 2) i)
    (hc : reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hl c = Submodule.Quotient.mk
      ⟨fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ),
        AlgebraicTopology.castHom_comp_mem_relativeCocycles ha h⟩) :
    reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hl' (sq 1 E i c) = Submodule.Quotient.mk
      ⟨y, AlgebraicTopology.mem_relativeCocycles_of_singularCoboundary_eq_two_mul ha h⟩ := by
  rw [FormalSuspension.reducedCohomologyEquiv_sq 1 E hl hl' c, hc]
  exact AlgebraicTopology.steenrodSq_one_mk_castHom ha h

/-- The relation `Sq¹ Sq¹ = 0`. -/
theorem sq_one_sq_one (i : ℤ) (c : E.reducedCohomology (ZMod 2) (ZMod 2) i) :
    sq 1 E (i + (1 : ℕ)) (sq 1 E i c) = 0 :=
  FormalSuspension.sq_one_sq_one E i c

end Properties

section Sphere

/-- On the `0`-sphere, the two-point space `Bool` with base point `false`, the square `Sq⁰` is
not zero: the reduced cohomology of degree `0` is not zero, and `Sq⁰` is the identity. -/
theorem exists_sq_zero_sphere_ne_zero :
    ∃ c : (⟨PointedTopCat.of Bool false, 0⟩ : FormalSuspension.{0}).reducedCohomology
        (ZMod 2) (ZMod 2) 0,
      sq 0 ⟨PointedTopCat.of Bool false, 0⟩ 0 c ≠ 0 := by
  obtain ⟨x, hx⟩ := AlgebraicTopology.relativeCohomology.exists_ne_zero_bool (ZMod 2) (ZMod 2)
  refine ⟨(reducedCohomologyEquiv (ZMod 2) (ZMod 2)
    (⟨PointedTopCat.of Bool false, 0⟩ : FormalSuspension.{0}) (k := 0) rfl).symm x, fun h => hx ?_⟩
  have h0 := congrFun h ⟨0, rfl⟩
  rw [FormalSuspension.sq_zero_apply] at h0
  have h1 := (reducedCohomologyEquiv (ZMod 2) (ZMod 2)
    (⟨PointedTopCat.of Bool false, 0⟩ : FormalSuspension.{0}) (k := 0) rfl).apply_symm_apply x
  exact h1.symm.trans h0

/-- On the `0`-sphere, formally suspended `d` times, the square `Sq¹` vanishes on the reduced
cohomology of degree `d`, which is the cohomology of degree `0` of the sphere. -/
theorem sq_one_sphere_eq_zero (d : ℤ) :
    sq 1 (⟨PointedTopCat.of Bool false, d⟩ : FormalSuspension.{0}) d = 0 :=
  FormalSuspension.sq_eq_zero_of_lt 1 _ (by change d < d + ((1 : ℕ) : ℤ); omega)

end Sphere

section ProjectiveSpace

open AlgebraicTopology

/-- On the real projective plane with any base point, formally suspended `d` times, the square
`Sq¹` is not zero on the reduced cohomology of degree `1 + d`: it sends the generator `x` to
`x² ≠ 0`. -/
theorem exists_sq_one_projectivePlane_ne_zero (x₀ : RealProjectiveSpace 2) (d : ℤ) :
    ∃ c : (⟨PointedTopCat.of (RealProjectiveSpace 2) x₀, d⟩ :
        FormalSuspension.{0}).reducedCohomology (ZMod 2) (ZMod 2) (1 + d),
      sq 1 ⟨PointedTopCat.of (RealProjectiveSpace 2) x₀, d⟩ (1 + d) c ≠ 0 :=
  FormalSuspension.exists_sq_ne_zero 1 ⟨PointedTopCat.of (RealProjectiveSpace 2) x₀, d⟩ rfl
    (RealProjectiveSpace.exists_steenrodSq_one_ne_zero le_rfl Set.subsingleton_singleton)

/-- On the real projective space of dimension `5` with any base point, formally suspended `d`
times, the square `Sq²` is not zero on the reduced cohomology of degree `3 + d`: it sends the
cube `x³` of the generator to `x⁵ ≠ 0`. -/
theorem exists_sq_two_projectiveSpace_ne_zero (x₀ : RealProjectiveSpace 5) (d : ℤ) :
    ∃ c : (⟨PointedTopCat.of (RealProjectiveSpace 5) x₀, d⟩ :
        FormalSuspension.{0}).reducedCohomology (ZMod 2) (ZMod 2) (3 + d),
      sq 2 ⟨PointedTopCat.of (RealProjectiveSpace 5) x₀, d⟩ (3 + d) c ≠ 0 :=
  FormalSuspension.exists_sq_ne_zero 2 ⟨PointedTopCat.of (RealProjectiveSpace 5) x₀, d⟩ rfl
    (RealProjectiveSpace.exists_steenrodSq_two_three_ne_zero le_rfl Set.subsingleton_singleton)

end ProjectiveSpace

end Topology.StableSteenrodSanity
