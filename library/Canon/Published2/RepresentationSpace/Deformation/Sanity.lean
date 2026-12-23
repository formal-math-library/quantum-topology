import Canon.Published2.RepresentationSpace.Deformation
import Canon.Goldman.RepresentationSpace.Sanity
import Canon.Lemmas.Goldman.Ergodicity.CohomologyDim

/-!
# Tests for infinitesimal deformations of representations

* In the quaternions the generator of `ℤ`, sent to `1 + k`, turns `i` into `j`, and its inverse does
  not.  The cocycles with coefficients in the adjoint module are Goldman's crossed homomorphisms,
  and its invariants are the infinitesimal centraliser.
* The variation of a curve is its velocity; in the units of an algebra a variation is the derivative
  times the inverse of the value, from the right.  Variations are cocycles, and smooth points are
  those where every cocycle is a variation.
* The dimension is `2p` for `ℝˣ` and `8p - 6` for `ℍˣ`; at a representation with minimal
  infinitesimal centraliser it is the dimension of the first cohomology.
-/

namespace Published2.RepresentationSpace.DeformationTest

open scoped Manifold ContDiff Quaternion
open Goldman (IsSmoothPoint IsLocalParametrization minimalInfinitesimalCentralizer velocity)
open Goldman.RepresentationSpaceSanity (adRepresentation_units adRepresentation_turn)
open Goldman.QuaternionSwitch (genI genJ turn turn_ne_zero)
open groupCohomology Module

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] {π : Type*} [Group π]

/-- The variation of a curve of representations at `0` in the positive direction is its
velocity. -/
theorem variation_curve (c : 𝕜 → (π →* G)) : variation I 𝓘(𝕜, 𝕜) c 0 (1 : 𝕜) = velocity I c := rfl

variable [LieGroup I ∞ G]

/-- A representation has minimal infinitesimal centraliser exactly when the invariants of its
adjoint module are those of the adjoint representation of the whole group. -/
theorem mem_minimal_iff (φ : π →* G) : φ ∈ minimalInfinitesimalCentralizer I G π ↔
    (adjointModule I φ).invariants = (LieGroup.adRepresentation I G).invariants := by
  rw [Submodule.ext_iff]
  rfl

/-- At a smooth point every cocycle in the adjoint module is a variation of some smooth local
parametrisation. -/
theorem isSmoothPoint_iff (φ : π →* G) : IsSmoothPoint I φ ↔
    ∃ (n : ℕ) (V : TopologicalSpace.Opens (EuclideanSpace 𝕜 (Fin n))) (ψ : V → (π →* G)),
      IsLocalParametrization I ψ ∧ ∃ x : V, ψ x = φ ∧ ∀ u : π → GroupLieAlgebra I G,
        (∀ a b, u (a * b) = u a + adjointModule I φ a (u b)) →
          ∃ v : EuclideanSpace 𝕜 (Fin n),
            u = variation I 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) ψ x v := by
  constructor
  · rintro ⟨n, V, ψ, hψ, x, rfl, h⟩
    exact ⟨n, V, ψ, hψ, x, rfl, fun u hu => (h u hu).imp fun v hv => funext hv⟩
  · rintro ⟨n, V, ψ, hψ, x, rfl, h⟩
    exact ⟨n, V, ψ, hψ, x, rfl, fun u hu => (h u hu).imp fun v hv => congrFun hv⟩

end General

/-- The functions that obey the cocycle condition of Goldman are the 1-cocycles of the adjoint
module. -/
theorem mem_cocycles_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*}
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π]
    (φ : π →* G) (u : π → GroupLieAlgebra 𝓘(ℝ, E) G) :
    u ∈ cocycles₁ (Rep.of (adjointModule 𝓘(ℝ, E) φ)) ↔ ∀ a b,
      u (a * b) = u a + LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) (u b) := by
  rw [mem_cocycles₁_iff]
  exact forall₂_congr fun a b => by rw [add_comm]; rfl

/-- The generator of `ℤ`, sent to `1 + k`, takes `i` to `j`; its inverse does not. -/
theorem adjointModule_turn :
    @id ℍ[ℝ] (adjointModule 𝓘(ℝ, ℍ[ℝ]) (zpowersHom ℍ[ℝ]ˣ (Units.mk0 turn turn_ne_zero))
        (Multiplicative.ofAdd 1) genI) = genJ ∧
      @id ℍ[ℝ] (adjointModule 𝓘(ℝ, ℍ[ℝ]) (zpowersHom ℍ[ℝ]ˣ (Units.mk0 turn turn_ne_zero))
        (Multiplicative.ofAdd (-1)) genI) ≠ genJ := by
  have h := adRepresentation_turn
  simp only [adjointModule, MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    zpow_neg]
  exact h

section Variation

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R] {π : Type*} [Group π]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In the units of an algebra the variation is the derivative along the tangent vector times the
inverse of the value, from the right. -/
theorem variation_units {ψ : F → (π →* Rˣ)} {γ : π} {x : F} {D : F →L[ℝ] R}
    (h : HasFDerivAt (fun y => (ψ y γ : R)) D x) (v : F) :
    @id R (variation 𝓘(ℝ, R) 𝓘(ℝ, F) ψ x v γ) = D v * (↑(ψ x γ)⁻¹ : R) := by
  have h' := h.mul_const' (↑(ψ x γ)⁻¹ : R)
  have hm : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, R) (fun y => ψ y γ * (ψ x γ)⁻¹) x
      (MulOpposite.op (↑(ψ x γ)⁻¹ : R) • D) := by
    refine ⟨(Units.isOpenEmbedding_val.toIsInducing.continuousAt_iff).2 h'.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, Function.comp_def, mfld_simps]
    exact h'.hasFDerivWithinAt
  exact DFunLike.congr_fun hm.mfderiv v

/-- Both parameters count: the homomorphisms `n ↦ exp (n (s + t²))` vary at `(0, 3)` along `(a, b)`
by `a + 6 b` at the generator. -/
theorem variation_exp (a b : ℝ) :
    @id ℝ (variation 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y => zpowersHom ℝˣ (Units.mk0 (Real.exp (y.1 + y.2 ^ 2)) (Real.exp_ne_zero _)))
      (0, 3) (a, b) (Multiplicative.ofAdd 1)) = a + 6 * b := by
  have h : HasFDerivAt (fun y : ℝ × ℝ => Real.exp (y.1 + y.2 ^ 2)) _ (0, 3) :=
    (hasFDerivAt_fst.add (hasFDerivAt_snd.pow 2)).exp
  have h' := variation_units (R := ℝ) (γ := Multiplicative.ofAdd (1 : ℤ))
    (ψ := fun y : ℝ × ℝ =>
      zpowersHom ℝˣ (Units.mk0 (Real.exp (y.1 + y.2 ^ 2)) (Real.exp_ne_zero _)))
    (by simpa using h) (a, b)
  rw [h']
  simp
  field_simp
  ring

/-- The variations of a smooth family are cocycles with values in the adjoint module. -/
theorem variation_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*}
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {ψ : F → (π →* G)}
    {x : F} (h : ∀ γ, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (fun y => ψ y γ) x) (v : F) (a b : π) :
    variation 𝓘(ℝ, E) 𝓘(ℝ, F) ψ x v (a * b) = variation 𝓘(ℝ, E) 𝓘(ℝ, F) ψ x v a +
      adjointModule 𝓘(ℝ, E) (ψ x) a (variation 𝓘(ℝ, E) 𝓘(ℝ, F) ψ x v b) := by
  have key : ∀ γ, @id E (variation 𝓘(ℝ, E) 𝓘(ℝ, F) ψ x v γ) =
      LieGroup.ChartCalculus.rightLogDeriv 𝓘(ℝ, E) (fun y => ψ y γ) x v := fun γ =>
    DFunLike.congr_fun
      (LieGroup.ChartCalculus.mfderiv_mul_inv_eq_rightLogDeriv 𝓘(ℝ, E) (h γ)) v
  have hab := DFunLike.congr_fun (LieGroup.ChartCalculus.rightLogDeriv_map_mul 𝓘(ℝ, E) h a b) v
  refine (key (a * b)).trans (hab.trans (congrArg₂ (· + ·) (key a).symm ?_))
  exact (congrArg _ (key b).symm).trans (Goldman.adRepresentation_apply (ψ x a) _).symm

end Variation

section Dimension

/-- For the non-zero reals the dimension is `2p`, the number of the generators of the surface
group. -/
theorem surfaceQuotientDim_real (p : ℕ) : surfaceQuotientDim 𝓘(ℝ, ℝ) ℝˣ p = 2 * p := by
  have h1 : finrank ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) = 1 := finrank_self ℝ
  have h2 : (LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).invariants = ⊤ := by
    refine eq_top_iff.2 fun X _ a => (adRepresentation_units (R := ℝ) a X).trans ?_
    rw [mul_comm ((a : ℝˣ) : ℝ), mul_assoc, Units.mul_inv, mul_one]
    rfl
  rw [surfaceQuotientDim, h2, finrank_top, h1]
  ring

/-- The quaternions fixed by all conjugations are the real ones. -/
theorem invariants_quaternion :
    (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ).invariants =
      Submodule.span ℝ {(show GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ from (1 : ℍ[ℝ]))} := by
  have hJ : genJ ≠ 0 := fun h => by simpa [genJ] using congrArg QuaternionAlgebra.imJ h
  have hI : genI ≠ 0 := fun h => by simpa [genI] using congrArg QuaternionAlgebra.imI h
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  ext X
  set x : ℍ[ℝ] := @id ℍ[ℝ] X with hx
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    have e : ∀ g : ℍ[ℝ]ˣ, (g : ℍ[ℝ]) * x = x * g := fun g =>
      (Units.mul_inv_eq_iff_eq_mul _).1
        ((adRepresentation_units g X).symm.trans (congrArg (@id ℍ[ℝ]) (h g)))
    have e0 : genI * x = x * genI := e (Units.mk0 genI hI)
    have e1 : genJ * x = x * genJ := e (Units.mk0 genJ hJ)
    have c1 := congrArg QuaternionAlgebra.imK e0
    have c2 := congrArg QuaternionAlgebra.imJ e0
    have c3 := congrArg QuaternionAlgebra.imK e1
    simp [hi, hj] at c1 c2 c3
    refine ⟨x.re, ?_⟩
    show x.re • (1 : ℍ[ℝ]) = x
    ext <;> simp <;> linarith
  · rintro ⟨r, hr⟩ g
    have hxr : x = (r : ℍ[ℝ]) := hr.symm.trans (by
      show r • (1 : ℍ[ℝ]) = r
      ext <;> simp)
    refine (adRepresentation_units g X).trans ?_
    show (g : ℍ[ℝ]) * x * (↑g⁻¹ : ℍ[ℝ]) = x
    rw [hxr, ← Quaternion.coe_commutes, Units.mul_inv_cancel_right]

/-- For the non-zero quaternions the dimension is `8p - 6`. -/
theorem surfaceQuotientDim_quaternion (p : ℕ) :
    surfaceQuotientDim 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ p = 8 * p - 6 := by
  have h1 : finrank ℝ (GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) = 4 := Quaternion.finrank_eq_four
  have h2 : finrank ℝ (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ).invariants = 1 := by
    rw [invariants_quaternion]
    exact finrank_span_singleton (one_ne_zero (α := ℍ[ℝ]))
  rw [surfaceQuotientDim, h1, h2]
  ring

/-- At a representation of a surface group with minimal infinitesimal centraliser the dimension is
that of the first cohomology, for a connected group with an invariant nondegenerate symmetric form
on its Lie algebra. -/
theorem finrank_H1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [PreconnectedSpace G] {π : Type} [Group π] {g : ℕ}
    (hg : 1 ≤ g) (e : π ≃* SurfaceGroup g) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), B (LieGroup.adRepresentation 𝓘(ℝ, E) G k a)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) {φ : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    (finrank ℝ (H1 (Rep.of (adjointModule 𝓘(ℝ, E) φ))) : ℤ) =
      surfaceQuotientDim 𝓘(ℝ, E) G g := by
  have hB' : ∀ (k : G) (a b : E), B (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) k a)
      (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) k b) = B a b := fun k a b => by
    rw [← hB k a b]
    exact congrArg₂ (fun x y => B x y) (Goldman.adRepresentation_apply k a).symm
      (Goldman.adRepresentation_apply k b).symm
  have h1 := Goldman.finrank_H1_eq_orbitSpaceDim e B hB' hsym hnd hφ
  have h2 : finrank ℝ (LieGroup.adRepresentation 𝓘(ℝ, E) G).invariants =
      finrank ℝ (Goldman.centerSubmodule 𝓘(ℝ, E) G) :=
    LinearEquiv.finrank_eq
      { toFun := fun z => ⟨z.1, Goldman.invariants_chartAdRep_le_center 𝓘(ℝ, E) fun k =>
          (Goldman.adRepresentation_apply k z.1).symm.trans (z.2 k)⟩
        invFun := fun z => ⟨z.1, fun k => (Goldman.adRepresentation_apply k z.1).trans
          (Goldman.chartAd_apply_of_mem_centerSubmodule 𝓘(ℝ, E) z.2 k)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Goldman.orbitSpaceDim, ← h2] at h1
  have h3 : finrank ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) = finrank ℝ E := rfl
  have h4 : 2 * finrank ℝ E ≤ 2 * g * finrank ℝ E := Nat.mul_le_mul_right _ (by omega)
  have h5 : finrank ℝ (H1 (Rep.of (adjointModule 𝓘(ℝ, E) φ))) = _ := h1
  rw [h5, surfaceQuotientDim, h3]
  push_cast [Nat.cast_sub (h4.trans (Nat.le_add_right _ _))]
  ring

end Dimension

end Published2.RepresentationSpace.DeformationTest
