/-
Tests for ranks and the surgery exact triangle of hat Heegaard Floer homology.
-/
import Canon.HeegaardFloer.Hat.Sanity
import Canon.HeegaardFloer.LSpace
import Canon.Lemmas.Checks.BigonDiagram.SphereCircle
import Canon.Lemmas.Checks.UnknotTriangle
import Canon.Lemmas.HeegaardFloer.LensTorusSquares
import Canon.Lemmas.Surgery.UnknotTwistedTube
import Canon.Published2.ExactTriangle.Sanity
import Canon.Published2.HatFloer
import Canon.Surgery.Witnesses.UnknotLensSpace

/-!
# Tests for ranks and the surgery exact triangle of hat Heegaard Floer homology

The three-sphere has rank one and real projective three-space has rank two. An L-space is a rational
homology sphere whose rank is the order of its first homology. The real line has no rank.

The maps of the surgery exact triangle are exact for every type D structure, and the unknot with the
framing `1` has a surgery exact triangle. The ranks of the three groups do not determine whether
three spaces form a surgery exact triangle.
-/

namespace Published2.HatFloer.Tests

open HeegaardFloer Metric Module
open scoped Manifold ContDiff

/-- The three-sphere has rank one. -/
theorem hasRank_sphere : HasRank (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  ⟨ZMod 2, inferInstance, inferInstance, isHatHomology_sphere, finrank_self _⟩

/-- The real line has no rank: it has no Heegaard diagram. -/
theorem not_hasRank_real (r : ℕ) : ¬ HasRank ℝ r := fun ⟨_, _, _, hV, _⟩ =>
  not_isHatHomology_real hV

section Projective

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Real projective three-space has rank two. -/
theorem hasRank_projectiveSpace : HasRank (Manifold3.SphereQuotient Quaternion.signSubgroup) 2 :=
  ⟨Fin 2 → ZMod 2, inferInstance, inferInstance, isHatHomology_projectiveSpace, finrank_fin_fun _⟩

end Projective

/-- A vector space of the right dimension is a hat homology. -/
theorem isHatHomology_of_finrank_eq {Y V W : Type*} [TopologicalSpace Y] [T2Space Y]
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] (h : IsHatHomology Y V)
    (hr : finrank (ZMod 2) W = finrank (ZMod 2) V) : IsHatHomology Y W := by
  have := h.finite
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, hd, hc, hn, ha, ⟨e⟩⟩ := h
  exact ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, hd, hc, hn, ha,
    ⟨(LinearEquiv.ofFinrankEq W V hr).trans e⟩⟩

/-- The product `S¹ × S²` has a hat homology. -/
theorem isHatHomology_circle_prod_sphere :
    IsHatHomology (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (hatHomology Checks.BigonDiagram.edge (fun _ => (0 : Fin 1)) Checks.BigonDiagram.base) :=
  Checks.BigonDiagram.isHatHomology.of_homeomorph (Homeomorph.prodComm _ _)

/-- The product `S¹ × S²` has rank two. Its first homology is infinite. -/
theorem hasRank_circle_prod_sphere :
    HasRank (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 :=
  ⟨_, _, _, isHatHomology_circle_prod_sphere, Checks.BigonDiagram.finrank_hatHomology⟩

/-- Homeomorphic spaces have the same ranks. -/
theorem hasRank_of_homeomorph {Y Y₁ : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Y₁]
    [T2Space Y₁] {r : ℕ} (h : HasRank Y r) (e : Y ≃ₜ Y₁) : HasRank Y₁ r := by
  obtain ⟨V, iV, mV, hV, hr⟩ := h
  exact ⟨V, iV, mV, hV.of_homeomorph e, hr⟩

/-- An L-space is a space with finite first homology whose rank is the order of that group. -/
theorem isLSpace_iff_hasRank {Y : Type} [TopologicalSpace Y] [T2Space Y] :
    IsLSpace Y ↔ 0 < Manifold3.firstHomologyOrder Y ∧ HasRank Y (Manifold3.firstHomologyOrder Y) :=
  Iff.rfl

section Triangle

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CurveTwist BorderedFloer.TorusAlgebra
  Checks.SurgeryTriangle

/-- The solid torus `D² × S¹` has the type D structure of slope `-1`, for one parametrisation of its
boundary. -/
theorem isCFD_minusOneTorus : IsCFD SolidTorus.edge SolidDiagram.solidParam minusOneTorus := by
  rw [minusOneTorus_eq]
  exact CurveInvariantModel.slopeOne_isCFD

/-- The plane covers the boundary torus of a tube, and the periods are the integral points. -/
theorem reversedBoundaryMap_eq_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) (x y : ℝ × ℝ) :
    reversedBoundaryMap T x = reversedBoundaryMap T y ↔
      ∃ k l : ℤ, x.1 = y.1 + k ∧ x.2 = y.2 + l := by
  have hexp : Complex.exp (2 * Real.pi * x.2 * Complex.I) =
      Complex.exp (2 * Real.pi * y.2 * Complex.I) ↔ ∃ l : ℤ, x.2 = y.2 + l := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr fun l => ?_
    rw [show (2 * Real.pi * y.2 * Complex.I + l * (2 * Real.pi * Complex.I) : ℂ) =
      2 * Real.pi * Complex.I * (y.2 + l) by ring, show (2 * Real.pi * x.2 * Complex.I : ℂ) =
      2 * Real.pi * Complex.I * x.2 by ring, mul_right_inj' Complex.two_pi_I_ne_zero]
    norm_cast
  constructor
  · intro h
    obtain ⟨k, hk⟩ := T.exists_int_of_apply_eq h
    obtain ⟨l, hl⟩ := hexp.1 (T.disc_eq_of_apply_eq h)
    refine ⟨-k, l, ?_, hl⟩
    push_cast
    linarith [mul_right_cancel₀ Real.two_pi_pos.ne'
      (by linarith : (y.1 - x.1) * (2 * Real.pi) = k * (2 * Real.pi))]
  · rintro ⟨k, l, hk, hl⟩
    have hp : Function.Periodic (fun t => T 0 (t, Complex.exp (2 * Real.pi * y.2 * Complex.I)))
      (2 * Real.pi) := fun t => T.periodic 0 t _
    rw [reversedBoundaryMap, reversedBoundaryMap, hexp.2 ⟨l, hl⟩, hk,
      show -(2 * Real.pi * (y.1 + k)) = -(2 * Real.pi * y.1) - k * (2 * Real.pi) by ring]
    exact hp.sub_int_mul_eq k

/-- The plane is mapped onto the boundary torus. -/
theorem range_reversedBoundaryMap {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) :
    Set.range (reversedBoundaryMap T) = T.boundaryTorus 0 :=
  Checks.SurgeryTriangle.range_reversedBoundaryMap T

/-- **The triangle is exact** for every type D structure, geometric or not. -/
theorem isExactTriangle {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) :
    IsExactTriangle (compose N projection) (compose N connection) (compose N inclusion) :=
  isExactTriangle_compose N

section Ranks

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {M₁ M₀ : Type} [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₀] [T2Space M₀]
  {V₁ V₀ V : Type} [AddCommGroup V₁] [AddCommGroup V₀] [AddCommGroup V] [Module (ZMod 2) V₁]
  [Module (ZMod 2) V₀] [Module (ZMod 2) V] {f : V₁ →ₗ[ZMod 2] V₀} {g : V₀ →ₗ[ZMod 2] V}
  {k : V →ₗ[ZMod 2] V₁}

/-- The ranks in a surgery exact triangle: none is larger than the sum of the others, and the sum of
all is even. -/
theorem exists_hasRank (h : HasExactTriangle T M₁ M₀ f g k) : ∃ r₁ r₀ r, HasRank M₁ r₁ ∧
    HasRank M₀ r₀ ∧ HasRank M r ∧ Even (r₁ + r₀ + r) ∧ r₁ ≤ r₀ + r ∧ r₀ ≤ r + r₁ ∧ r ≤ r₁ + r₀ := by
  obtain ⟨-, -, h₁, h₀, h, he, -⟩ := h
  have := h₁.finite
  have := h₀.finite
  have := h.finite
  exact ⟨_, _, _, ⟨_, _, _, h₁, rfl⟩, ⟨_, _, _, h₀, rfl⟩, ⟨_, _, _, h, rfl⟩,
    ExactTriangleSanity.exists_isExactTriangle_iff.1 ⟨_, _, _, he⟩⟩

/-- The two surgeries may be replaced by homeomorphic spaces. -/
theorem hasExactTriangle_of_homeomorph {M₁' M₀' : Type} [TopologicalSpace M₁'] [T2Space M₁']
    [TopologicalSpace M₀'] [T2Space M₀'] (e₁ : M₁ ≃ₜ M₁') (e₀ : M₀ ≃ₜ M₀')
    (h : HasExactTriangle T M₁ M₀ f g k) : HasExactTriangle T M₁' M₀' f g k :=
  ⟨h.1.of_homeomorph e₁, h.2.1.of_homeomorph e₀, h.2.2.1.of_homeomorph e₁,
    h.2.2.2.1.of_homeomorph e₀, h.2.2.2.2⟩

/-- The maps are those that bordered Floer homology gives: for these the triangle is exact without
further conditions. -/
theorem hasExactTriangle_of_isCFD {φ : ℝ × ℝ → T.exterior} {n : ℕ} {N : TypeD (Fin n)}
    (hφ : ∀ x, φ x = reversedBoundaryMap T x) (hN : IsCFD (Subtype.val ⁻¹' T.boundaryTorus 0) φ N)
    (h₁ : Manifold3.IsDehnSurgery T (fun _ => -1) (fun _ => 1) M₁)
    (h₀ : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M₀)
    (hV₁ : IsHatHomology M₁ (homology (morphismDiff N minusOneTorus)))
    (hV₀ : IsHatHomology M₀ (homology (morphismDiff N zeroTorus)))
    (hV : IsHatHomology M (homology (morphismDiff N infinityTorus))) :
    HasExactTriangle T M₁ M₀ (compose N projection) (compose N connection) (compose N inclusion) :=
  ⟨h₁, h₀, hV₁, hV₀, hV, isExactTriangle_compose N, φ, n, N, .refl _ _, .refl _ _, .refl _ _, hφ,
    hN, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Ranks

section Unknot

attribute [local instance] LensTorus.t2Space_lensSpace

open Manifold3 (LensSpace)
open Surgery.Unknot

/-- **The surgery exact triangle of the unknot** with the framing `1` consists of `S¹ × S²` and two
three-spheres. The exterior is a solid torus. -/
theorem hasExactTriangle_unknot : HasExactTriangle (Knot.SphereTube.tube 1)
    (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (compose minusOneTorus projection) (compose minusOneTorus connection)
    (compose minusOneTorus inclusion) := by
  refine hasExactTriangle_of_isCFD unknotExterior_solidParam isCFD_unknotExterior
    ((isDehnSurgery_tube_circle_prod_sphere_iff 1 (-1) 1).2 (by simp))
    ((isDehnSurgery_tube_sphere_iff 1 0 1).2 (by simp))
    (isHatHomology_of_finrank_eq isHatHomology_circle_prod_sphere ?_)
    (isHatHomology_of_finrank_eq isHatHomology_sphere ?_)
    (isHatHomology_of_finrank_eq isHatHomology_sphere ?_)
  · rw [finrank_homology_minusOneTorus, Checks.BigonDiagram.finrank_hatHomology]
  · rw [finrank_homology_zeroTorus, finrank_self]
  · rw [finrank_homology_infinityTorus, finrank_self]

/-- The lens space `L(p, q)` has rank `p`. -/
theorem hasRank_lensSpace (p : ℕ) [NeZero p] {q : ℤ} (hq : IsCoprime (p : ℤ) q) :
    HasRank (LensSpace p q) p :=
  exists_isHatHomology_lensSpace p q hq

section Order

variable {V₁ V₀ V : Type} [AddCommGroup V₁] [AddCommGroup V₀] [AddCommGroup V] [Module (ZMod 2) V₁]
  [Module (ZMod 2) V₀] [Module (ZMod 2) V] (f : V₁ →ₗ[ZMod 2] V₀) (g : V₀ →ₗ[ZMod 2] V)
  (k : V →ₗ[ZMod 2] V₁)

/-- The order matters: the surgery with coefficient `-1` comes first. -/
theorem not_hasExactTriangle_swap : ¬ HasExactTriangle (Knot.SphereTube.tube 0)
    (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    f g k := fun h => by
  simpa using (isDehnSurgery_tube_circle_prod_sphere_iff 0 (-1) 1).1 h.1

/-- The ranks do not suffice. Two three-spheres and `L(2, 1)` have the ranks `1`, `1` and `2`, but
for the unknot with the framing `0` the surgery with coefficient `0` is `S¹ × S²`. -/
theorem not_hasExactTriangle_lensSpace : ¬ HasExactTriangle (Knot.SphereTube.tube 0)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (LensSpace 2 1) f g k := fun h => by
  let x : LensSpace 2 1 := LensSpace.mk 2 1 ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery h.2.1 x
  obtain ⟨f⟩ := nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery
    (isDehnSurgery_tube_zero_lensSpace 2 two_pos 1 isCoprime_one_right) x
  have := Nat.card_congr (e.symm.trans f).toEquiv
  simp at this

end Order

end Unknot

end Triangle

end Published2.HatFloer.Tests
