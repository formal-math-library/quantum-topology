/-
Tests for the action of the modular group on the skein algebra of the torus.
-/
import Canon.Published2.TorusSkein.ModularAction
import Canon.Lemmas.Skein.EvenTransfer
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Skein.TorusGenerators

/-!
# Tests for the action of the modular group

The action on framed links, on the curves of given slope and on the threaded curves; the matrix
`-1` acts trivially and the quarter turn exchanges the two generators `x` and `y`.
-/

namespace Published2.TorusSkeinSanity

open TorusSkein Skein
open scoped MatrixGroups Manifold

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Value. The class of a framed link goes to the class of its image under the diffeomorphism of the
torus, applied at every height. -/
theorem modularAction_mk (M : SL(2, ℤ))
    (L L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
    (h : (L' : Set ((Circle × Circle) × ℝ)) =
      (fun p => (Manifold3.torusAutomorphism M p.1, p.2)) '' (L : Set ((Circle × Circle) × ℝ))) :
    modularAction R A M (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L) =
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L' :=
  SkeinModule.map_prodMap_id_mk_of_coe_eq (Manifold3.torusAutomorphism M).contMDiff
    (Manifold3.torusAutomorphism M).injective
    (Surface.preserves_torusOrientation_linMap (by
      have h := (Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans M.det_coe
      omega)) h

/-- Value. The curve of slope `(p, q)` goes to the curve of slope `M (p, q)`. -/
theorem modularAction_curveClass (M : SL(2, ℤ)) (p q : ℤ) :
    modularAction R A M (curveClass Surface.torusOrientation R A (torusCurve p q)) =
      curveClass Surface.torusOrientation R A
        (torusCurve (M 0 0 * p + M 0 1 * q) (M 1 0 * p + M 1 1 * q)) := by
  refine (SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint _ _
    (fun x => BoundarylessManifold.isInteriorPoint) _).trans ?_
  exact congrArg _ (Torus.linMap_image_range_slopeMap _ _ _ _ p q)

/-- Value. The threaded curve `(p, q)_T` goes to the threaded curve of `M (p, q)`, for all integers
`p` and `q`. -/
theorem modularAction_torusThreaded (M : SL(2, ℤ)) (p q : ℤ) :
    modularAction R A M (torusThreaded R A (p, q)) =
      torusThreaded R A (M 0 0 * p + M 0 1 * q, M 1 0 * p + M 1 1 * q) := by
  have hM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
    (Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans M.det_coe
  obtain ⟨g, u, v, hu, rfl, rfl⟩ : ∃ g u v : ℤ, IsCoprime u v ∧ p = g * u ∧ q = g * v := by
    rcases eq_or_ne (Int.gcd p q) 0 with h | h
    · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h
      exact ⟨0, 1, 0, isCoprime_one_left, by simp, by simp⟩
    · exact ⟨Int.gcd p q, p / Int.gcd p q, q / Int.gcd p q,
        Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_ediv_gcd_ediv_gcd (Nat.pos_of_ne_zero h)),
        (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm,
        (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)).symm⟩
  have hMu : IsCoprime (M 0 0 * u + M 0 1 * v) (M 1 0 * u + M 1 1 * v) := by
    obtain ⟨a, b, hab⟩ := hu
    exact ⟨a * M 1 1 - b * M 1 0, b * M 0 0 - a * M 0 1,
      by linear_combination hab + (a * u + b * v) * hM⟩
  have h₁ : ((g * u, g * v) : ℤ × ℤ) = g • (u, v) := rfl
  have h₂ : ((M 0 0 * (g * u) + M 0 1 * (g * v), M 1 0 * (g * u) + M 1 1 * (g * v)) : ℤ × ℤ) =
      g • (M 0 0 * u + M 0 1 * v, M 1 0 * u + M 1 1 * v) := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_mk, smul_eq_mul] <;> ring
  rw [h₁, h₂, torusThreaded_zsmul R A hu, torusThreaded_zsmul R A hMu,
    ← Polynomial.aeval_algHom_apply, modularAction_curveClass]

/-- Property. The matrix `-1` acts trivially, as curves are not oriented. -/
theorem modularAction_neg_one_torusThreaded (v : ℤ × ℤ) :
    modularAction R A (-1) (torusThreaded R A v) = torusThreaded R A v := by
  obtain ⟨p, q⟩ := v
  rw [modularAction_torusThreaded, ← torusThreaded_neg]
  congr 1
  simp

/-- Value. The quarter turn exchanges the generators `x` and `y`, the curves of slopes `(0, 1)` and
`(1, 0)`. -/
theorem modularAction_quarterTurn (M : SL(2, ℤ)) (h : M.1 = !![0, -1; 1, 0]) :
    modularAction R A M (torusX R A) = torusY R A ∧
      modularAction R A M (torusY R A) = torusX R A := by
  have h₀ : M 0 0 = 0 ∧ M 0 1 = -1 ∧ M 1 0 = 1 ∧ M 1 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact congrFun (congrFun h _) _
  have hc : torusCurve (-1) 0 = torusCurve 1 0 := torusCurve_neg_neg 1 0
  refine ⟨(modularAction_curveClass R A M 0 1).trans ?_,
    (modularAction_curveClass R A M 1 0).trans ?_⟩
  · rw [h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2]
    norm_num [hc, torusY]
  · rw [h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2]
    norm_num [torusX]

/-- Non-example. A shear does not act trivially: it moves the curve of slope `(0, 1)` to that of
slope `(1, 1)`. -/
theorem modularAction_shear_ne_one [Nontrivial R] (M : SL(2, ℤ)) (h : M.1 = !![1, 1; 0, 1]) :
    modularAction R A M ≠ 1 := by
  have h₀ : M 0 0 = 1 ∧ M 0 1 = 1 ∧ M 1 0 = 0 ∧ M 1 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact congrFun (congrFun h _) _
  intro h1
  have h₁ := modularAction_torusThreaded R A M 0 1
  rw [h1, h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2] at h₁
  exact torusThreaded_ne_of_isRep R A (v := (0, 1)) (w := (1, 1)) (Or.inr ⟨rfl, one_pos⟩)
    (Or.inl one_pos) (by decide) (by simpa using h₁)

end Published2.TorusSkeinSanity
