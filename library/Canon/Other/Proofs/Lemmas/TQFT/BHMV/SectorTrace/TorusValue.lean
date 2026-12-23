import Canon.Other.Proofs.Lemmas.TQFT.BHMV.GenusOneTrace
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.TorusFactor
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Nonzero

/-!
# The value of a handle on a torus times a circle

In a product of a torus with the circle, thread a polynomial that picks out the colour `k` along a
circle of the torus framed along the circle factor, and the colour `2 k` along a straight circle.
At a primitive `4 r`-th root of unity the pair value is one constant, not zero, for all colours
`2 k ≤ r - 2`: after the factors are permuted it is a trace on the state space of the torus.

## Main results

* `Canon.SectorTrace.exists_apply_torusHandle_eq`
-/

noncomputable section

open Set Function Real Polynomial Canon.Skein.Torus
open scoped Manifold ContDiff

namespace Canon

open TraceClosure

namespace SectorTrace

/-- In a torus times the circle a polynomial picking out the colour `k` along a circle of the
torus, framed along the circle factor, and the colour `2 k` along a straight circle with a
constant framing have one value for all `2 k ≤ r - 2`, and it is not zero. -/
theorem exists_apply_torusHandle_eq {r : ℕ} {a : ℂˣ} (hr : 2 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (4 * r)) (T : ClosedOrientedManifold 2)
    (ψ : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
    (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    (d : (T.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) a K v →
      v = Φ (SkeinModule.mk N.orientation ℂ a K)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x : T.carrier, (ψ x).2 ≠ 1 → ∀ (τ : Circle)
      (v : EuclideanSpace ℝ (Fin 2)), v ≠ 0 →
      ∀ v₁ : EuclideanSpace ℝ (Fin 1), v₁ ≠ 0 → ∀ k : ℕ, 2 * k ≤ r - 2 → ∀ q : ℂ[X],
      (∀ i : ℕ, i ≤ r - 2 → q.eval (GenusOneSpace.meridianEigenvalue a i) =
        if i = k then 1 else 0) →
      ∀ (C : FramedLink (𝓡 3) N.carrier) (h : C.numComponents = 2),
      (∀ t, C.band (Fin.cast h.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
        ⟨(ψ.symm (Circle.exp (2 * π * t), 1), τ),
          ((0 : EuclideanSpace ℝ (Fin 2)), v₁)⟩) →
      (∀ t, C.band (Fin.cast h.symm 1) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
        ⟨(x, Circle.exp (2 * π * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩) →
      Φ (SkeinModule.threadEach N.orientation a C
        (fun i => if (i : ℕ) = 0 then q else Chebyshev.S ℂ ((2 * k : ℕ) : ℤ))) = c := by
  have : ConnectedSpace FlatTorus.orientedTorus.carrier :=
    inferInstanceAs (ConnectedSpace (Fin 2 → UnitAddCircle))
  have hp : 3 ≤ 2 * r := by omega
  have ha' : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by rwa [← mul_assoc]
  refine ⟨Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) /
    (Module.finrank ℂ (bhmvStateSpace ℂ a [1]) : ℂ), ?_, fun x hx τ v hv v₁ hv₁ k hk q hq C h h₀ h₁ => ?_⟩
  · obtain ⟨e, he, -⟩ := exists_torusFactor ψ d
      (ψ.symm (1, Circle.exp π)) (by
        rw [ψ.apply_symm_apply]
        intro e0
        obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 e0
        have h2 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
          push_cast
          exact mul_right_cancel₀ pi_ne_zero (by linarith)
        exact absurd (Int.cast_inj.1 h2) (by omega)) 1
      (v := EuclideanSpace.single 0 1) (by simp) (v₁ := EuclideanSpace.single 0 1) (by simp)
    exact div_ne_zero (apply_empty_ne_zero (S := FlatTorus.orientedTorus) e he hp ha' Φ hΦ)
      (Nat.cast_ne_zero.2 (GenusOneSpace.finrank_ne_zero hr ha))
  · obtain ⟨e, he, hfac⟩ := exists_torusFactor ψ d x hx τ hv hv₁
    have key := finrank_mul_apply_closure (S := FlatTorus.orientedTorus) e he hp ha'
      GenusOneCollar.isBoundaryCollar_collar Φ hΦ
      (SkeinAlgebra.inducedMap ℂ a FlatTorus.torusDiffeomorph.symm.contMDiff
        FlatTorus.torusDiffeomorph.symm.injective
        FlatTorus.isOrientationPreserving_torusDiffeomorph_symm
        (aeval (threaded a 1 0) (Chebyshev.S ℂ ((2 * k : ℕ) : ℤ)) * aeval (threaded a 0 1) q :
          SkeinAlgebra Skein.Torus.orientation ℂ a))
    have htr := GenusOneSpace.trace_longitude_mul_meridian hr ha (k := k) (by omega) q
      fun i hi => hq i (by omega)
    rw [GenusOneSpace.torusOperator, AlgHom.comp_apply] at htr
    rw [htr, one_mul] at key
    rw [hfac (contMDiff_closureMap (S := FlatTorus.orientedTorus) e)
      (injective_closureMap (S := FlatTorus.orientedTorus) e)
      (isOrientationPreserving_closureMap (S := FlatTorus.orientedTorus) e he) (fun _ _ => rfl)
      C h h₀ h₁]
    exact (eq_div_iff (Nat.cast_ne_zero.2 (GenusOneSpace.finrank_ne_zero hr ha))).2
      ((mul_comm _ _).trans key)

end SectorTrace

end Canon

end
