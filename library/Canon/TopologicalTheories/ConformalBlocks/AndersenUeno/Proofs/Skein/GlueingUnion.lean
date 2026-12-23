/-
Glueing data and discs of a glueing made in one part of a disjoint union.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueGlued
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# A glueing inside a disjoint union

Let `G` glue `S` and let glueing data of `S ⊔ T`, or of `T ⊔ S`, collapse as `G` does on the part
of `S` and as the identity on that of `T`.  Then its seam is that of `G`, its map of rays is that
of `G`, and discs of `G` are discs of it.

## Main results

* `FarTopology.ConformalBlocks.glueingMap_eq_of_sumInl`,
  `FarTopology.ConformalBlocks.glueingMap_eq_of_sumInr`: the map of rays.
* `FarTopology.ConformalBlocks.IsGlueingDiscs.sumInl`,
  `FarTopology.ConformalBlocks.IsGlueingDiscs.sumInr`: the discs.
-/

open BordismB BordismB.MarkedSurface Set
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S S' T : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {P Q : ℂ → S.surface.carrier}

section Left

variable {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
  (G : S.Glueing p q c S')
  (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T))
  (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)

include hG

/-- The seam of the glueing of the union is that of the glueing of the first part. -/
theorem range_seam_of_sumInl : range G'.seam = Sum.inl '' range G.seam := by
  ext y
  rw [G'.mem_range_seam_iff, hG]
  rcases y with a | b
  · constructor
    · exact fun h => ⟨a, (G.mem_range_seam_iff a).2 (Sum.inl_injective h), rfl⟩
    · rintro ⟨a', ha', e⟩
      rw [← Sum.inl_injective e]
      exact congrArg Sum.inl ((G.mem_range_seam_iff a').1 ha')
  · constructor
    · exact fun h => absurd h Sum.inr_ne_inl
    · rintro ⟨a', -, e⟩
      exact absurd e Sum.inl_ne_inr

/-- **The glueing map of the union is that of the first part.** -/
theorem glueingMap_eq_of_sumInl (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    c' u = c u := by
  have hr : range G'.seam = range (Sum.inl ∘ G.seam) :=
    (range_seam_of_sumInl G G' hG).trans (range_comp _ _).symm
  obtain ⟨hpq, A₀, hA₀, hor, hray⟩ := G.isGlueingMap
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hgc, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G.exists_polar
  -- the data of the union read with the glueing map and the seam of the first part
  let G'' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c (S'.union T) :=
    { isGlueingMap := ⟨G'.isGlueingMap.1, A₀, hA₀, hor, hray⟩
      seam := Sum.inl ∘ G.seam
      collapse := G'.collapse
      injective_seam := Sum.inl_injective.comp G.injective_seam
      collapse_seam := fun u => (hG _).trans (congrArg Sum.inl (G.collapse_seam u))
      bijOn_collapse := hr ▸ G'.bijOn_collapse
      contMDiffOn_collapse := hr ▸ G'.contMDiffOn_collapse
      preservesAt_collapse := fun y hy =>
        G'.preservesAt_collapse y fun h => hy (hr.subset h)
      exists_polar := by
        refine ⟨Sum.inl ∘ P, Sum.inl ∘ Q, A, B, Sum.inl ∘ Ψ, ε, hε, ContMDiff.inl.comp hP,
          congrArg Sum.inl hP0, fun v => (hA v).trans ?_, ContMDiff.inl.comp hQ,
          congrArg Sum.inl hQ0, fun v => (hB v).trans ?_, hgc, fun θ => ?_,
          fun θ => congrArg Sum.inl (hΨ0 θ), fun r θ h₀ h₁ => ?_, fun r θ h₀ h₁ => ?_⟩
        · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
            (Manifold.mfderiv_inl_comp (M' := T.surface.carrier) P 0)).symm
        · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
            (Manifold.mfderiv_inl_comp (M' := T.surface.carrier) Q 0)).symm
        · exact isLocalDiffeomorphAt_inl_comp_iff.2 (hΨ θ)
        · exact (hG _).trans (congrArg Sum.inl (hPlaw r θ h₀ h₁))
        · exact (hG _).trans (congrArg Sum.inl (hQlaw r θ h₀ h₁))
      continuous_pinch := G'.continuous_pinch
      mem_points_iff := fun y => (G'.mem_points_iff y).trans
        (and_congr_left' (not_congr (Set.ext_iff.1 hr y)))
      ray_eq := G'.ray_eq
      lagrangian_eq := G'.lagrangian_eq }
  induction u using Module.Ray.ind with
  | h v hv =>
    obtain ⟨v', hv', e⟩ : ∃ (v' : EuclideanSpace ℝ (Fin 2)) (hv' : v' ≠ 0),
        c (rayOfNeZero ℝ v hv) = rayOfNeZero ℝ v' hv' := by
      induction c (rayOfNeZero ℝ v hv) using Module.Ray.ind with
      | h w hw => exact ⟨w, hw, rfl⟩
    obtain ⟨w, hw, w', hw', ew, ew', hcw, -⟩ := Glueing.exists_seam_eq_of_glued G'' G'
      ⟨_, Morphism.isMarkedDiffeo_refl _⟩ ⟨_, Morphism.isMarkedDiffeo_refl _⟩ rfl rfl
      (fun y _ => rfl) v hv v' hv' e
    have hid : ∀ (z : (S.union T).surface.carrier) (x : EuclideanSpace ℝ (Fin 2)),
        mfderiv (𝓡 2) (𝓡 2) (Diffeomorph.refl (𝓡 2) (S.union T).surface.carrier ∞) z x = x :=
      fun z x => by
        change mfderiv (𝓡 2) (𝓡 2) id z x = x
        rw [mfderiv_id]
        rfl
    obtain rfl : w = v := ew.trans (hid _ _)
    obtain rfl : w' = v' := ew'.trans (hid _ _)
    exact hcw.trans e.symm

/-- Discs of a glueing are discs in the disjoint union. -/
theorem IsGlueingDiscs.sumInl (hD : IsGlueingDiscs c P Q) :
    IsGlueingDiscs c' (Sum.inl ∘ P) (Sum.inl ∘ Q) := by
  have hdisc : ∀ {x : S.points} {R : ℂ → S.surface.carrier}, IsMarkedDisc S x R →
      IsMarkedDisc (S.union T) (S.sumInl T x) (Sum.inl ∘ R) := by
    intro x R hR
    have hd : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (Sum.inl ∘ R : ℂ → (S.union T).surface.carrier) 0 (1 : ℂ) :
        EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) R 0 (1 : ℂ) :=
      congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℂ))
        (Manifold.mfderiv_inl_comp (M' := T.surface.carrier) R 0)
    obtain ⟨h0, hl, hinj, hor, ⟨hne, hray⟩, hpts⟩ := hR
    refine ⟨congrArg Sum.inl h0, fun z => isLocalDiffeomorphAt_inl_comp_iff.2 (hl z),
      Sum.inl_injective.comp hinj,
      (Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ R 0).2 hor, ?_, ?_⟩
    · refine ⟨by rwa [hd], Eq.trans ?_ hray⟩
      congr 1
    · rintro ⟨_, hy⟩ ⟨z, rfl⟩
      exact congrArg (S.sumInl T) (hpts ⟨R z, Finset.inl_mem_disjSum.1 hy⟩ ⟨z, rfl⟩)
  obtain ⟨hP, hQ, hd, hc⟩ := hD
  refine ⟨hdisc hP, hdisc hQ, ?_, fun z hz hz' => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, e⟩
    exact Set.disjoint_left.1 hd ⟨z, rfl⟩ ⟨w, Sum.inl_injective e⟩
  · have e := congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L z)
      (Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℂ)) (M' := T.surface.carrier) P 0)
    have e' := congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (starRingEnd ℂ z))
      (Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℂ)) (M' := T.surface.carrier) Q 0)
    refine (glueingMap_eq_of_sumInl G G' hG _).trans (Eq.trans ?_ ((hc z
      (fun h => hz (e.trans h)) (fun h => hz' (e'.trans h))).trans ?_))
    · congr 2
    · congr 1
      exact e'.symm

end Left

section Right

variable {c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
  (G : S.Glueing p q c S')
  (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S'))
  (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y)

include hG

/-- The seam of the glueing of the union is that of the glueing of the second part. -/
theorem range_seam_of_sumInr : range G'.seam = Sum.inr '' range G.seam := by
  ext y
  rw [G'.mem_range_seam_iff, hG]
  rcases y with b | a
  swap
  · constructor
    · exact fun h => ⟨a, (G.mem_range_seam_iff a).2 (Sum.inr_injective h), rfl⟩
    · rintro ⟨a', ha', e⟩
      rw [← Sum.inr_injective e]
      exact congrArg Sum.inr ((G.mem_range_seam_iff a').1 ha')
  · constructor
    · exact fun h => absurd h Sum.inl_ne_inr
    · rintro ⟨a', -, e⟩
      exact absurd e Sum.inr_ne_inl

/-- **The glueing map of the union is that of the second part.** -/
theorem glueingMap_eq_of_sumInr (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    c' u = c u := by
  have hr : range G'.seam = range (Sum.inr ∘ G.seam) :=
    (range_seam_of_sumInr G G' hG).trans (range_comp _ _).symm
  obtain ⟨hpq, A₀, hA₀, hor, hray⟩ := G.isGlueingMap
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hgc, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G.exists_polar
  -- the data of the union read with the glueing map and the seam of the second part
  let G'' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c (T.union S') :=
    { isGlueingMap := ⟨G'.isGlueingMap.1, A₀, hA₀, hor, hray⟩
      seam := Sum.inr ∘ G.seam
      collapse := G'.collapse
      injective_seam := Sum.inr_injective.comp G.injective_seam
      collapse_seam := fun u => (hG _).trans (congrArg Sum.inr (G.collapse_seam u))
      bijOn_collapse := hr ▸ G'.bijOn_collapse
      contMDiffOn_collapse := hr ▸ G'.contMDiffOn_collapse
      preservesAt_collapse := fun y hy =>
        G'.preservesAt_collapse y fun h => hy (hr.subset h)
      exists_polar := by
        refine ⟨Sum.inr ∘ P, Sum.inr ∘ Q, A, B, Sum.inr ∘ Ψ, ε, hε, ContMDiff.inr.comp hP,
          congrArg Sum.inr hP0, fun v => (hA v).trans ?_, ContMDiff.inr.comp hQ,
          congrArg Sum.inr hQ0, fun v => (hB v).trans ?_, hgc, fun θ => ?_,
          fun θ => congrArg Sum.inr (hΨ0 θ), fun r θ h₀ h₁ => ?_, fun r θ h₀ h₁ => ?_⟩
        · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
            (Manifold.mfderiv_inr_comp (M := T.surface.carrier) P 0)).symm
        · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
            (Manifold.mfderiv_inr_comp (M := T.surface.carrier) Q 0)).symm
        · exact isLocalDiffeomorphAt_inr_comp_iff.2 (hΨ θ)
        · exact (hG _).trans (congrArg Sum.inr (hPlaw r θ h₀ h₁))
        · exact (hG _).trans (congrArg Sum.inr (hQlaw r θ h₀ h₁))
      continuous_pinch := G'.continuous_pinch
      mem_points_iff := fun y => (G'.mem_points_iff y).trans
        (and_congr_left' (not_congr (Set.ext_iff.1 hr y)))
      ray_eq := G'.ray_eq
      lagrangian_eq := G'.lagrangian_eq }
  induction u using Module.Ray.ind with
  | h v hv =>
    obtain ⟨v', hv', e⟩ : ∃ (v' : EuclideanSpace ℝ (Fin 2)) (hv' : v' ≠ 0),
        c (rayOfNeZero ℝ v hv) = rayOfNeZero ℝ v' hv' := by
      induction c (rayOfNeZero ℝ v hv) using Module.Ray.ind with
      | h w hw => exact ⟨w, hw, rfl⟩
    obtain ⟨w, hw, w', hw', ew, ew', hcw, -⟩ := Glueing.exists_seam_eq_of_glued G'' G'
      ⟨_, Morphism.isMarkedDiffeo_refl _⟩ ⟨_, Morphism.isMarkedDiffeo_refl _⟩ rfl rfl
      (fun y _ => rfl) v hv v' hv' e
    have hid : ∀ (z : (T.union S).surface.carrier) (x : EuclideanSpace ℝ (Fin 2)),
        mfderiv (𝓡 2) (𝓡 2) (Diffeomorph.refl (𝓡 2) (T.union S).surface.carrier ∞) z x = x :=
      fun z x => by
        change mfderiv (𝓡 2) (𝓡 2) id z x = x
        rw [mfderiv_id]
        rfl
    obtain rfl : w = v := ew.trans (hid _ _)
    obtain rfl : w' = v' := ew'.trans (hid _ _)
    exact hcw.trans e.symm

/-- Discs of a glueing are discs in the disjoint union. -/
theorem IsGlueingDiscs.sumInr (hD : IsGlueingDiscs c P Q) :
    IsGlueingDiscs c' (Sum.inr ∘ P) (Sum.inr ∘ Q) := by
  have hdisc : ∀ {x : S.points} {R : ℂ → S.surface.carrier}, IsMarkedDisc S x R →
      IsMarkedDisc (T.union S) (T.sumInr S x) (Sum.inr ∘ R) := by
    intro x R hR
    have hd : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (Sum.inr ∘ R : ℂ → (T.union S).surface.carrier) 0 (1 : ℂ) :
        EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) R 0 (1 : ℂ) :=
      congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℂ))
        (Manifold.mfderiv_inr_comp (M := T.surface.carrier) R 0)
    obtain ⟨h0, hl, hinj, hor, ⟨hne, hray⟩, hpts⟩ := hR
    refine ⟨congrArg Sum.inr h0, fun z => isLocalDiffeomorphAt_inr_comp_iff.2 (hl z),
      Sum.inr_injective.comp hinj,
      (Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ R 0).2 hor, ?_, ?_⟩
    · refine ⟨by rwa [hd], Eq.trans ?_ hray⟩
      congr 1
    · rintro ⟨_, hy⟩ ⟨z, rfl⟩
      exact congrArg (T.sumInr S) (hpts ⟨R z, Finset.inr_mem_disjSum.1 hy⟩ ⟨z, rfl⟩)
  obtain ⟨hP, hQ, hd, hc⟩ := hD
  refine ⟨hdisc hP, hdisc hQ, ?_, fun z hz hz' => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, e⟩
    exact Set.disjoint_left.1 hd ⟨z, rfl⟩ ⟨w, Sum.inr_injective e⟩
  · have e := congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L z)
      (Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℂ)) (M := T.surface.carrier) P 0)
    have e' := congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (starRingEnd ℂ z))
      (Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℂ)) (M := T.surface.carrier) Q 0)
    refine (glueingMap_eq_of_sumInr G G' hG _).trans (Eq.trans ?_ ((hc z
      (fun h => hz (e.trans h)) (fun h => hz' (e'.trans h))).trans ?_))
    · congr 2
    · congr 1
      exact e'.symm

end Right

end FarTopology.ConformalBlocks

end
