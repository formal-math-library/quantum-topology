/-
The limit of the values of a link in a surface times the circle from the limits of coloured sums.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.SurfaceCircle.LiftValue
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured

/-!
# The limit of the values of a combination of lifts

A link that is a combination of lifts of curve systems, uniformly in the parameter, has as
quotient of its value by that of the empty link the same combination of quotients of coloured
sums; so a limit of these quotients as `A → -1` gives the limit of the values.

## Main results

* `ConjectureProofs.SymplecticVolume.tendsto_of_combination`: the limit.
-/

noncomputable section

open Set Filter Topology Canon
open scoped Manifold ContDiff LaurentPolynomial

namespace ConjectureProofs.SymplecticVolume

/-- A Laurent polynomial with integer coefficients is continuous at the units. -/
theorem tendsto_eval₂_laurent (a : ℤ[T;T⁻¹]) {A : ℕ → ℂˣ} {B : ℂˣ}
    (hA : Tendsto (fun r => (A r : ℂ)) atTop (𝓝 (B : ℂ))) :
    Tendsto (fun r => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (A r) a) atTop
      (𝓝 (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) B a)) := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | C_mul_T n c =>
    simp only [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      Units.val_zpow_eq_zpow_val]
    exact (hA.zpow₀ n (Or.inl B.ne_zero)).const_mul _

/-- The limit of the quotient of the value of a combination of lifts by that of the empty link. -/
theorem tendsto_of_combination {X : ClosedOrientedManifold 2} [ConnectedSpace X.carrier]
    {g : ℕ} (hX : IsSurfaceOfType g 0 X.carrier)
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (e : (X.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (X.orientation.prod TQFT.circleOrientation) N.orientation e)
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X.carrier × Circle)}
    {m : ℕ} {a : Fin m → ℤ[T;T⁻¹]} {C : Fin m → CurveSystem X.carrier}
    {b : ∀ k, Fin (C k).numCurves → ℤ}
    {L' : Fin m → FramedLink ((𝓡 2).prod (𝓡 1)) (X.carrier × Circle)}
    (hlift : ∀ k, (C k).IsLift (b k) (L' k))
    (hspan : ∀ A : ℂˣ, SkeinModule.mk (X.orientation.prod TQFT.circleOrientation) ℂ A L =
      ∑ k, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A (a k) •
        SkeinModule.mk (X.orientation.prod TQFT.circleOrientation) ℂ A (L' k))
    [∀ k, Fintype (C k).regions] (l rt : ∀ k, Fin (C k).numCurves → (C k).regions)
    (hsides : ∀ k, ∀ σ, (C k).IsColouring σ → ∀ i, ∀ x ∈ (l k i : Set X.carrier),
      ∀ y ∈ (rt k i : Set X.carrier),
        (C k).IsSideColours X.orientation σ i (σ x) (σ y) ∧ |σ x - σ y| = 1)
    (hcol : ∀ k, ∀ σ : X.carrier → ℤ,
      (∀ x ∉ (C k).support, ∀ y ∈ connectedComponentIn (C k).supportᶜ x, σ y = σ x) →
      (∀ i, ∀ x ∈ (l k i : Set X.carrier), ∀ y ∈ (rt k i : Set X.carrier), |σ x - σ y| = 1) →
      (C k).IsColouring σ)
    (n : ∀ _ : Fin m, Set X.carrier → ℤ)
    (hn : ∀ k, ∀ V ∈ (C k).regions, HasEulerChar V (n k V))
    (A : ℕ → ℂˣ) (hA : ∀ r, 3 ≤ r → IsPrimitiveRoot (A r : ℂ) (4 * r))
    (hAlim : Tendsto (fun r => (A r : ℂ)) atTop (𝓝 ((-1 : ℂˣ) : ℂ)))
    (Λ : Fin m → ℂ)
    (hΛ : ∀ k, Tendsto (fun r => graphSum (l k) (rt k) (b k)
        (fun V : (C k).regions => n k V) (A r) r /
        ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim (A r) s ^ (2 - 2 * (g : ℤ))) atTop (𝓝 (Λ k)))
    (z : ℕ → ℂ)
    (hz : ∀ r, 3 ≤ r → ∀ Φ : SkeinModule N.orientation ℂ (A r) →ₗ[ℂ] ℂ,
      (∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) (A r) K v →
        v = Φ (SkeinModule.mk N.orientation ℂ (A r) K)) →
      z r * Φ (SkeinModule.mk N.orientation ℂ (A r) (FramedLink.emptyLink _ _)) =
        Φ (SkeinModule.mk N.orientation ℂ (A r) (L.map e.contMDiff e.injective
            fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective))) :
    Tendsto z atTop
      (𝓝 (∑ k, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1 : ℂˣ) (a k) * Λ k)) := by
  classical
  refine (tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_eval₂_laurent (a k) hAlim).mul (hΛ k)).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with r hr
  obtain ⟨Φ, hΦ, -⟩ := N.exists_pairFunctional (p := 2 * r) (by omega)
    (show IsPrimitiveRoot (A r : ℂ) (2 * (2 * r)) by rw [← mul_assoc]; exact hA r hr)
  obtain ⟨K, hK, hempty, hval⟩ := exists_liftValues hX e he hr (hA r hr) Φ hΦ
  have h := hz r hr Φ hΦ
  have hmap := SkeinModule.map_mk (R := ℂ) (A := A r) e.contMDiff e.injective he L
  set S := ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim (A r) s ^ (2 - 2 * (g : ℤ))
  have hS : S ≠ 0 := fun h0 => TraceClosure.apply_empty_ne_zero e he (p := 2 * r) (by omega)
    (by rw [← mul_assoc]; exact hA r hr) Φ hΦ (by rw [hempty, h0, mul_zero])
  rw [← hmap, hspan (A r)] at h
  simp only [map_sum, map_smul, SkeinModule.map_mk, smul_eq_mul, hempty,
    fun k => hval (C k) (l k) (rt k) (hsides k) (hcol k) (n k) (hn k) (b k) (L' k) (hlift k)] at h
  rw [eq_comm, ← mul_left_inj' (mul_ne_zero hK hS), h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by field_simp

end ConjectureProofs.SymplecticVolume
