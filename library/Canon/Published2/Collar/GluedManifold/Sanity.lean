/-
Tests for the closed manifold glued from two compact manifolds.
-/
import Canon.Bordism.Monoidal
import Canon.Published2.Collar.EndCollar.Sanity
import Canon.Published2.Collar.GluedManifold

/-!
# Tests for the glued manifold

The glued manifold contains the two pieces, glued along their collars, and it is the only one.  Two
balls give the 3-sphere, and two closed manifolds give their disjoint union.
-/

namespace Published2.Collar.GluedManifoldSanity

open Set Function Metric
open scoped Manifold ContDiff

variable {E₁ H₁ E₂ H₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₁ F] [IsManifold J₁ ∞ F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H₂ G] [IsManifold J₂ ∞ G]
  {oF : Manifold.Orientation J₁ F} {oG : Manifold.Orientation J₂ G} {n : ℕ}
  {A : Type} [TopologicalSpace A] [T2Space A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  [IsManifold (𝓡 n) ∞ A] {oA : Manifold.Orientation (𝓡 n) A}
  {B : Type} [TopologicalSpace B] [T2Space B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B] {oB : Manifold.Orientation (𝓡 n) B}
  {a : F × ℝ → A} {b : G × ℝ → B} (ha : IsBoundaryCollar oF oA a)
  (hb : IsBoundaryCollar oG oB b) {φ : F ≃ₘ^∞⟮J₁, J₂⟯ G} (hφ : oF.Reverses oG φ)

/-- The glued manifold is glued from the two pieces. -/
theorem exists_isOrientedGluing_gluedManifold :
    ∃ (i : A → (gluedManifold ha hb φ hφ).carrier) (j : B → (gluedManifold ha hb φ hφ).carrier),
      IsOrientedGluing oA oB (gluedManifold ha hb φ hφ).orientation a b φ i j :=
  (exists_isOrientedGluing ha hb hφ).choose_spec

/-- **Uniqueness.**  Every closed oriented manifold that is glued from the two pieces by `φ` is the
glued manifold, up to an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph {M : BordismB.ClosedOrientedManifold n} {i : A → M.carrier}
    {j : B → M.carrier} (h : IsOrientedGluing oA oB M.orientation a b φ i j) :
    ∃ Φ : (gluedManifold ha hb φ hφ).carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M.carrier,
      (gluedManifold ha hb φ hφ).orientation.Preserves M.orientation Φ := by
  obtain ⟨i', j', h'⟩ := exists_isOrientedGluing_gluedManifold ha hb hφ
  obtain ⟨Φ, hΦ, -⟩ := h'.exists_diffeomorph h
  exact ⟨Φ, hΦ⟩

/-- **Closed manifolds.**  Two closed manifolds, which have the empty boundary, are glued to their
disjoint union. -/
theorem exists_diffeomorph_sum [IsEmpty F] {M N : BordismB.ClosedOrientedManifold n}
    {a : F × ℝ → M.carrier} {b : G × ℝ → N.carrier} (ha : IsBoundaryCollar oF M.orientation a)
    (hb : IsBoundaryCollar oG N.orientation b) :
    ∃ Φ : (gluedManifold ha hb φ hφ).carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ (M.sum N).carrier,
      (gluedManifold ha hb φ hφ).orientation.Preserves (M.sum N).orientation Φ := by
  refine exists_diffeomorph ha hb hφ (i := Sum.inl) (j := Sum.inr) ⟨⟨(isCollarOfEnd_iff.1 ha.1).1,
    (isCollarOfEnd_iff.1 hb.1).1, isLocalDiffeomorphAt_inl,
    isLocalDiffeomorphAt_inr, Sum.inl_injective, Sum.inr_injective,
    range_inl_union_range_inr, fun x y => ⟨fun h => absurd h Sum.inl_ne_inr, ?_⟩⟩,
    Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _⟩
  rintro ⟨p, -⟩
  exact isEmptyElim p

/-! ### The 3-sphere -/

/-- The 2-sphere has the dimension `2` as the unit sphere of `ℝ³`. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The 3-sphere has the dimension `3` as the unit sphere of `ℝ⁴`. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **Space is the interior of a ball.**  For a suitable orientation of the sphere, the polar
coordinates are a collar of the boundary of the ball with interior `ℝ³`. -/
theorem exists_isBoundaryCollar_polar
    (oE : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ∃ oS : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsBoundaryCollar oS oE WRT.Hemisphere.polar := by
  have hd := WRT.Hemisphere.isLocalDiffeomorph_polar
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) 1 WRT.Hemisphere.polar :=
    hd.contMDiff.of_le (by norm_num)
  have hf' : ∀ x, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) WRT.Hemisphere.polar x) :=
    fun x => (hd.mfderivToContinuousLinearEquiv (by norm_num) x).bijective
  have := WRT.Hemisphere.preconnectedSpace_prod
  obtain ⟨oS, hoS⟩ : ∃ oS : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (Skein.thickenedOrientation oS).Preserves oE WRT.Hemisphere.polar := by
    rcases Manifold.Orientation.eq_or_eq_neg
      (Skein.thickenedOrientation (Manifold.sphereOrientation 2))
      (oE.comap WRT.Hemisphere.polar hf hf') with h | h
    · exact ⟨_, (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 h⟩
    · refine ⟨-Manifold.sphereOrientation 2,
        (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 ?_⟩
      rw [Skein.thickenedOrientation, Manifold.Orientation.neg_prod, ← Skein.thickenedOrientation, h,
        Manifold.Orientation.neg_neg]
  refine ⟨oS, isCollarOfEnd_iff.2 ⟨EndCollarSanity.isEndCollar_polar, hoS⟩, ?_⟩
  have hK : (WRT.Hemisphere.polar '' {p | 0 < p.2})ᶜ =
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext x
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_iff_comm, not_le]
    constructor
    · intro hx
      have h0 : (0 : ℝ) < ‖x‖ := one_pos.trans hx
      refine ⟨(⟨‖x‖⁻¹ • x, ?_⟩, Real.log ‖x‖), Real.log_pos hx, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · rw [WRT.Hemisphere.polar, Real.exp_log h0, smul_inv_smul₀ h0.ne']
    · rintro ⟨p, hp, rfl⟩
      rw [WRT.Hemisphere.norm_polar]
      exact Real.one_lt_exp_iff.2 hp
  rw [hK]
  exact isCompact_closedBall 0 1

/-- **The sphere.**  Two balls are glued along their boundary spheres to the 3-sphere. -/
theorem exists_diffeomorph_sphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (oS : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (oE : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (ha : IsBoundaryCollar oS oE WRT.Hemisphere.polar)
      (hb : IsBoundaryCollar (-oS) (-oE) WRT.Hemisphere.polar)
      (hφ : oS.Reverses (-oS)
        (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞))
      (Φ : (gluedManifold ha hb _ hφ).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (gluedManifold ha hb _ hφ).orientation.Preserves o Φ := by
  obtain ⟨oE, h⟩ := EndCollarSanity.exists_isOrientedGluing_sphere
    ⟨EuclideanSpace.single 0 1, by simp⟩ o
  obtain ⟨oS, ha⟩ := exists_isBoundaryCollar_polar oE
  have hb : IsBoundaryCollar (-oS) (-oE) WRT.Hemisphere.polar := by
    refine ⟨isCollarOfEnd_iff.2 ⟨EndCollarSanity.isEndCollar_polar, ?_⟩, ha.2⟩
    rw [Skein.thickenedOrientation, Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 (isCollarOfEnd_iff.1 ha.1).2
  have hφ : oS.Reverses (-oS)
      (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) :=
    Manifold.Orientation.reverses_neg_iff.2 (Manifold.Orientation.preserves_diffeomorph_refl oS)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph ha hb hφ (M := ⟨_, o⟩) h
  exact ⟨oS, oE, ha, hb, hφ, Φ, hΦ⟩

end Published2.Collar.GluedManifoldSanity
