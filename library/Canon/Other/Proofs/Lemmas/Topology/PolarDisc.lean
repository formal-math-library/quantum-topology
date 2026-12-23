import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Contractible

/-!
# Maps of the closed disc from polar coordinates

A map of the square that is constant at radius zero and periodic in the angle is a map of the disc,
and if the rim of such a map is null-homotopic as a map of the circle, then its loop is. A
null-homotopic map of the circle extends over the disc.

## Main results

* `Canon.exists_disc_lift`, `Canon.homotopic_refl_of_rim_nullhomotopic`,
  `Canon.nullhomotopic_of_rim_homotopic_refl`,
  `Canon.exists_disc_extension_of_nullhomotopic`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A point of radius at most one is in the closed disc. -/
theorem turnPolar_mem_closedBall (q : I × I) :
    turnPolar ((q.2 : ℝ), (q.1 : ℝ)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_closedBall_zero_iff, norm_turnPolar, abs_of_nonneg q.1.2.1]
  exact q.1.2.2

/-- A point of radius one is on the rim. -/
theorem turnPolar_one_mem_sphere (θ : ℝ) :
    turnPolar (θ, 1) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp [norm_turnPolar]

/-- The point of the closed disc with radius `q.1` and angle `q.2` turns. -/
def discPolar : C(I × I, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) where
  toFun q := ⟨turnPolar ((q.2 : ℝ), (q.1 : ℝ)), turnPolar_mem_closedBall q⟩
  continuous_toFun := Continuous.subtype_mk (contDiff_turnPolar.continuous.comp
    (by fun_prop : Continuous fun q : I × I => ((q.2 : ℝ), (q.1 : ℝ)))) turnPolar_mem_closedBall

/-- Polar coordinates of the disc as a point of the plane. -/
theorem coe_discPolar (q : I × I) :
    (discPolar q : EuclideanSpace ℝ (Fin 2)) = turnPolar ((q.2 : ℝ), (q.1 : ℝ)) :=
  rfl

/-- Every point of the disc has polar coordinates. -/
theorem surjective_discPolar : Function.Surjective discPolar := by
  intro z
  have hz : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, turnPolar (a, ‖z.1‖) = z.1 := ⟨_, turnPolar_arg z.1⟩
  refine ⟨(⟨‖z.1‖, norm_nonneg _, hz⟩, ⟨Int.fract a, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩),
    Subtype.ext ?_⟩
  rw [coe_discPolar]
  show turnPolar (Int.fract a, ‖z.1‖) = z.1
  conv_rhs => rw [← ha]
  have h : (2 * Real.pi * a : ℝ) * Complex.I =
      (2 * Real.pi * Int.fract a : ℝ) * Complex.I + (⌊a⌋ : ℂ) * (2 * Real.pi * Complex.I) := by
    conv_lhs => rw [← Int.floor_add_fract a]
    push_cast
    ring
  simp only [turnPolar, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A map of the square that is constant at radius zero and periodic in the angle factors through
the disc. -/
theorem exists_disc_lift (G : C(I × I, X)) (h0 : ∀ θ, G (0, θ) = G (0, 0))
    (h1 : ∀ ρ, G (ρ, 1) = G (ρ, 0)) :
    ∃ F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X), ∀ q, F (discPolar q) = G q := by
  have hq : IsQuotientMap discPolar :=
    IsQuotientMap.of_surjective_continuous surjective_discPolar discPolar.continuous
  have hG : Function.FactorsThrough G discPolar := by
    rintro ⟨ρ, θ⟩ ⟨ρ', θ'⟩ h
    have h' : turnPolar ((θ : ℝ), (ρ : ℝ)) = turnPolar ((θ' : ℝ), (ρ' : ℝ)) :=
      (coe_discPolar (ρ, θ)).symm.trans ((congrArg Subtype.val h).trans (coe_discPolar (ρ', θ')))
    have hn : (ρ : ℝ) = ρ' := by
      simpa [norm_turnPolar, abs_of_nonneg ρ.2.1, abs_of_nonneg ρ'.2.1] using congrArg norm h'
    obtain rfl : ρ = ρ' := Subtype.ext hn
    rcases eq_or_lt_of_le ρ.2.1 with hρ | hρ
    · obtain rfl : ρ = 0 := Subtype.ext hρ.symm
      rw [h0 θ, h0 θ']
    obtain ⟨-, m, hm⟩ := turnPolar_eq (p := ((θ : ℝ), (ρ : ℝ))) (q := ((θ' : ℝ), (ρ : ℝ))) hρ hρ h'
    simp only at hm
    have hm1 : (m : ℝ) ≤ 1 ∧ -1 ≤ (m : ℝ) := by
      constructor <;> linarith [θ.2.1, θ.2.2, θ'.2.1, θ'.2.2]
    obtain ⟨hm2, hm3⟩ : m ≤ 1 ∧ -1 ≤ m := ⟨by exact_mod_cast hm1.1, by exact_mod_cast hm1.2⟩
    rcases (by omega : m = -1 ∨ m = 0 ∨ m = 1) with rfl | rfl | rfl <;> push_cast at hm
    · obtain rfl : θ = 1 := Subtype.ext (show (θ : ℝ) = 1 by linarith [θ.2.2, θ'.2.1])
      obtain rfl : θ' = 0 := Subtype.ext (show (θ' : ℝ) = 0 by simpa using hm)
      exact h1 ρ
    · obtain rfl : θ' = θ := Subtype.ext (by simpa using hm)
      rfl
    · obtain rfl : θ = 0 := Subtype.ext (show (θ : ℝ) = 0 by linarith [θ.2.1, θ'.2.2])
      obtain rfl : θ' = 1 := Subtype.ext (show (θ' : ℝ) = 1 by simpa using hm)
      exact (h1 ρ).symm
  exact ⟨hq.lift G hG, fun q => DFunLike.congr_fun (hq.lift_comp G hG) q⟩

/-- The loop once round the rim of the disc. -/
def rimLoop : Path (⟨turnPolar (0, 1), turnPolar_one_mem_sphere 0⟩ :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ⟨turnPolar (0, 1), turnPolar_one_mem_sphere 0⟩ where
  toFun θ := ⟨turnPolar ((θ : ℝ), 1), turnPolar_one_mem_sphere θ⟩
  continuous_toFun := Continuous.subtype_mk (contDiff_turnPolar.continuous.comp
    (by fun_prop : Continuous fun θ : I => ((θ : ℝ), (1 : ℝ)))) fun θ => turnPolar_one_mem_sphere θ
  source' := rfl
  target' := Subtype.ext <| by
    show turnPolar (1, 1) = turnPolar (0, 1)
    simp [turnPolar, Complex.exp_two_pi_mul_I]

/-- A map of the circle that is null-homotopic carries the loop round the circle to a null one. -/
theorem homotopic_refl_of_rim_nullhomotopic {R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, X)}
    (hR : R.Nullhomotopic) {y : X} {γ : Path y y} (h : ∀ θ, R (rimLoop θ) = γ θ) :
    γ.Homotopic (Path.refl y) := by
  obtain rfl : R ⟨turnPolar (0, 1), turnPolar_one_mem_sphere 0⟩ = y := by
    have := h 0
    rwa [rimLoop.source, γ.source] at this
  obtain rfl : γ = rimLoop.map R.continuous := Path.ext (funext fun θ => (h θ).symm)
  obtain ⟨z, ⟨K⟩⟩ := hR
  refine Path.Homotopic.Quotient.eq.1 ?_
  have e := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt K rimLoop)
  have hc : Path.Homotopic.Quotient.mk (rimLoop.map (ContinuousMap.const _ z).continuous) =
      Path.Homotopic.Quotient.refl
        ((ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) z)
          ⟨turnPolar (0, 1), turnPolar_one_mem_sphere 0⟩) := rfl
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hc,
    Path.Homotopic.Quotient.trans_refl] at e
  have := congrArg (fun p => p.trans (Path.Homotopic.Quotient.mk (K.evalAt _)).symm) e
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at this
  exact this

/-- A map of the circle whose loop round it is null is null-homotopic. -/
theorem nullhomotopic_of_rim_homotopic_refl {R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, X)}
    (h : (rimLoop.map R.continuous).Homotopic (Path.refl _)) : R.Nullhomotopic := by
  obtain ⟨K⟩ := h
  obtain ⟨F, hF⟩ := exists_disc_lift ⟨fun q => K (unitInterval.symm q.1, q.2), by fun_prop⟩
    (fun θ => by simp) (fun ρ => by simp)
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  let incl : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨Set.inclusion sphere_subset_closedBall, continuous_inclusion _⟩
  have hR : R = F.comp incl := ContinuousMap.ext fun z => by
    obtain ⟨⟨ρ, θ⟩, hq⟩ := surjective_discPolar (incl z)
    have hq' : turnPolar ((θ : ℝ), (ρ : ℝ)) = (z : EuclideanSpace ℝ (Fin 2)) :=
      congrArg Subtype.val hq
    obtain rfl : ρ = 1 := Subtype.ext (by
      simpa [norm_turnPolar, abs_of_nonneg ρ.2.1, mem_sphere_zero_iff_norm.1 z.2]
        using congrArg norm hq')
    show R z = F (incl z)
    rw [← hq, hF]
    simp only [ContinuousMap.coe_mk, unitInterval.symm_one]
    rw [K.apply_zero]
    exact congrArg R (Subtype.ext hq'.symm)
  rw [hR]
  exact ((id_nullhomotopic _).comp_right F).comp_left incl

/-- A null-homotopic map of the circle extends over the disc. -/
theorem exists_disc_extension_of_nullhomotopic {f : C(Circle, X)} (hf : f.Nullhomotopic) :
    ∃ F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X), ∀ (z : Circle)
      (hz : Complex.orthonormalBasisOneI.repr (z : ℂ) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      F ⟨Complex.orthonormalBasisOneI.repr (z : ℂ), hz⟩ = f z := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  obtain ⟨F, hF⟩ := exists_disc_lift
    ⟨fun q => H (unitInterval.symm q.1, Circle.exp (2 * Real.pi * q.2)), by fun_prop⟩
    (fun θ => by simp) (fun ρ => by simp)
  refine ⟨F, fun z hz => ?_⟩
  obtain ⟨⟨ρ, θ⟩, hq⟩ := surjective_discPolar ⟨_, hz⟩
  have hq' : turnPolar ((θ : ℝ), (ρ : ℝ)) = Complex.orthonormalBasisOneI.repr (z : ℂ) :=
    congrArg Subtype.val hq
  obtain rfl : ρ = 1 := Subtype.ext (by
    simpa [norm_turnPolar, abs_of_nonneg ρ.2.1, Circle.norm_coe] using congrArg norm hq')
  rw [← hq, hF]
  have hz' : Circle.exp (2 * Real.pi * θ) = z := Subtype.ext (by
    rw [Circle.coe_exp, ← Complex.orthonormalBasisOneI.repr.injective hq']
    simp)
  simp [hz']

end Canon
