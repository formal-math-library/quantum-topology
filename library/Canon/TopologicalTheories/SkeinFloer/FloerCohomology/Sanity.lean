/-
Tests of the conjecture of Gunningham, Jordan and Safronov.
-/
import Canon.TopologicalTheories.SkeinFloer.FloerCohomology
import Canon.TopologicalTheories.SkeinFloer.FloerCohomology.FramedSheaf.Sanity
import Canon.Lemmas.FurtherTheory.SkeinFloer.SphereCircleSkein.Conclusion
import Canon.Lemmas.Skein.DehnFillingCount.Mirror
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.LensSpace.Conclusion
import Canon.Lemmas.Skein.ModuleBaseChange
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests of the conjecture of Gunningham, Jordan and Safronov

Lens spaces and the product of the two-sphere and the circle satisfy the conjecture, where both
sides are known; Euclidean space, which is not closed, does not.  The conjecture does not depend on
the orientation, and diffeomorphisms preserve it.  For surgeries on the figure-eight knot and for
homology spheres with finite and reduced character scheme it gives the dimension of the skein
module.
-/

noncomputable section

namespace FarTopology.SkeinFloer

open scoped Manifold ContDiff

universe u

/-- Euclidean space does not satisfy the conjecture, whatever its orientation. -/
theorem not_satisfiesGJSConjecture_euclidean
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ SatisfiesGJSConjecture o := by
  rintro ⟨N, hN, -⟩
  exact not_hasFramedFloerRank_of_not_compactSpace (fun _ => not_compactSpace_iff.2
    inferInstance ‹CompactSpace _›) 0 N hN

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

/-- With a known degree zero rank, the conjecture says that this is the dimension of the skein
module over `ℚ(A)`. -/
theorem satisfiesGJSConjecture_iff_of_hasFramedFloerRank {N : ℕ}
    (h : HasFramedFloerRank ℂ M 0 N) :
    SatisfiesGJSConjecture oM ↔ Module.rank (RatFunc ℚ)
        (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
      (N : Cardinal) :=
  ⟨fun ⟨_, hN', hr⟩ => by rwa [hasFramedFloerRank_unique h hN'], fun hr => ⟨N, h, hr⟩⟩

/-- Under the conjecture the skein module over `ℚ(A)` is finite dimensional. -/
theorem rank_lt_aleph0_of_satisfiesGJSConjecture (h : SatisfiesGJSConjecture oM) :
    Module.rank (RatFunc ℚ)
        (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) <
      Cardinal.aleph0 := by
  obtain ⟨N, -, hr⟩ := h
  rw [hr]
  exact Cardinal.natCast_lt_aleph0

/-- The conjecture does not depend on the orientation. -/
theorem satisfiesGJSConjecture_neg_iff :
    SatisfiesGJSConjecture (-oM) ↔ SatisfiesGJSConjecture oM := by
  suffices h : ∀ o : Manifold.Orientation (𝓡 3) M,
      SatisfiesGJSConjecture o → SatisfiesGJSConjecture (-o) from
    ⟨fun H => Manifold.Orientation.neg_neg oM ▸ h _ H, h oM⟩
  rintro o ⟨N, hN, hr⟩
  obtain ⟨_, hd⟩ := Skein.SkeinModule.finiteDimensional_finrank_neg o
    (Module.rank_lt_aleph0_iff.1 (hr ▸ Cardinal.natCast_lt_aleph0))
  exact ⟨N, hN, by rw [← Module.finrank_eq_rank, hd, Module.finrank_eq_of_rank_eq hr]⟩

/-- The conjecture holds for a manifold when it holds for a diffeomorphic one: diffeomorphisms that
preserve the orientation keep both sides. -/
theorem satisfiesGJSConjecture_iff_of_diffeomorph {M' : Type u} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {oM' : Manifold.Orientation (𝓡 3) M'} (e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (he : oM.Preserves oM' e) :
    SatisfiesGJSConjecture oM ↔ SatisfiesGJSConjecture oM' := by
  have hrank := (Skein.SkeinModule.mapEquiv (R := RatFunc ℚ)
    (A := Units.mk0 RatFunc.X RatFunc.X_ne_zero) e he).rank_eq
  exact ⟨fun ⟨N, hN, hr⟩ => ⟨N, hasFramedFloerRank_of_homeomorph e.toHomeomorph 0 N hN,
      hrank.symm.trans hr⟩, fun ⟨N, hN, hr⟩ =>
    ⟨N, hasFramedFloerRank_of_homeomorph e.symm.toHomeomorph 0 N hN, hrank.trans hr⟩⟩

/-- The conjecture holds for the product of the two-sphere and the circle: both sides are one. -/
theorem satisfiesGJSConjecture_sphereCircle {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) (e : M ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ sphereCircle) :
    SatisfiesGJSConjecture oM :=
  ⟨1, hasFramedFloerRank_of_homeomorph e.symm.toHomeomorph 0 _ (hasFramedFloerRank_sphereCircle 0),
    by rw [FurtherTheory.SkeinFloer.rank_skeinModule_sphereCircle oM e, Nat.cast_one]⟩

section LensSpace

open scoped LaurentPolynomial
open Metric Manifold3

variable {p : ℕ} {q : ℤ} {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

/-- The conjecture holds for the lens spaces `L(p, q)`, `p ≥ 1`, with any orientation: both sides
are `⌊p/2⌋ + 1` (Hoste–Przytycki for the skein side). -/
theorem satisfiesGJSConjecture_lensSpace (oM : Manifold.Orientation (𝓡 3) M)
    (hπ : IsLensSpaceProjection (𝓡 3) p q π) (hp : 0 < p) : SatisfiesGJSConjecture oM := by
  obtain ⟨hfree, hrank, -⟩ := Skein.Lens.free_and_basis_of_isLensSpaceProjection
    (LaurentPolynomial.isUnit_T 1).unit oM hp hπ (IsUnit.unit_spec _)
  have : Module.Finite ℤ[T;T⁻¹] (Skein.SkeinModule oM ℤ[T;T⁻¹]
      (LaurentPolynomial.isUnit_T 1).unit) := Module.finite_of_finrank_pos (by omega)
  let : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) := (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).toAlgebra
  have hA : Units.map (algebraMap ℤ[T;T⁻¹] (RatFunc ℚ) : ℤ[T;T⁻¹] →* RatFunc ℚ)
      (LaurentPolynomial.isUnit_T 1).unit = Units.mk0 RatFunc.X RatFunc.X_ne_zero := by
    ext
    simp [IsUnit.unit_spec, RingHom.algebraMap_toAlgebra]
  let ε := Skein.SkeinModule.baseChangeEquiv oM ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
    (RatFunc ℚ)
  refine ⟨p / 2 + 1, hasFramedFloerRank_lensSpace ℂ hπ hp 0, ?_⟩
  rw [← hA, ← ε.rank_eq, Module.rank_baseChange, ← Module.finrank_eq_rank, hrank]
  simp

/-- Lens spaces of every order exist: the conjecture has true instances whose common dimension
takes every positive value. -/
theorem exists_satisfiesGJSConjecture (p : ℕ) (hp : 0 < p) :
    ∃ (cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p 1))
      (_ : T2Space (LensSpace p 1)) (_ : letI := cs; IsManifold (𝓡 3) ∞ (LensSpace p 1)),
      letI := cs
      ∃ oM : Manifold.Orientation (𝓡 3) (LensSpace p 1),
        SatisfiesGJSConjecture oM ∧ HasFramedFloerRank ℂ (LensSpace p 1) 0 (p / 2 + 1) := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp 1
    isCoprime_one_right
  let := cs
  have hπ : IsLensSpaceProjection (𝓡 3) p 1 (LensSpace.mk p 1) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  have := hπ.t2Space hp
  obtain ⟨o, -⟩ := hπ.exists_orientation
  exact ⟨cs, this, hM, o, satisfiesGJSConjecture_lensSpace o hπ hp,
    hasFramedFloerRank_lensSpace ℂ hπ hp 0⟩

end LensSpace

section Characters

open CharacterVariety Manifold3

variable {g : ℕ} {U₀ U₁ : Set M}

/-- For the surgery `p / q` on the figure-eight knot the conjecture says that the skein module has
dimension `d + 1 + ⌊|p|/2⌋`, as Detcherry, Kalfagianni and Sikora prove. -/
theorem satisfiesGJSConjecture_figureEight_iff {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (h4 : |p| ≠ 4 * |q|) {T : Knot.Tube Knot.figureEight.toSphere} (hT : T.IsZeroFramed)
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    (h : IsHeegaardSplitting g U₀ U₁) {d : ℕ} (hd : Skein.figureEightFillingCount p q = d) :
    SatisfiesGJSConjecture oM ↔ Module.rank (RatFunc ℚ)
        (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
      ((d + 1 + p.natAbs / 2 : ℕ) : Cardinal) :=
  satisfiesGJSConjecture_iff_of_hasFramedFloerRank
    (hasFramedFloerRank_figureEight ℂ hpq hp h4 hT hM h hd 0)

/-- For a homology sphere with finite and reduced character scheme the conjecture says that the
dimension of the skein module is the number of characters. -/
theorem satisfiesGJSConjecture_homologySphere_iff [CompactSpace M]
    (oM : Manifold.Orientation (𝓡 3) M) (h : IsHeegaardSplitting g U₀ U₁)
    (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M) (x : M)
    [Finite (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ)]
    [IsReduced (CharRing ℂ (FundamentalGroup M x))] :
    SatisfiesGJSConjecture oM ↔ Module.rank (RatFunc ℚ)
        (Skein.SkeinModule oM (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
      ((characterSet (FundamentalGroup M x)).ncard : Cardinal) :=
  satisfiesGJSConjecture_iff_of_hasFramedFloerRank (hasFramedFloerRank_homologySphere ℂ h hM x 0)

end Characters

end FarTopology.SkeinFloer

end
