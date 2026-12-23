/-
Extension of diffeomorphisms of the frontier over smooth handlebodies.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SphereSideExtension
import Canon.Trisection.Proofs.Standard.SideSystems

/-!
# Extension of diffeomorphisms over smooth handlebodies

A smooth handlebody with a collar of its frontier has a copy in the three-sphere.  So a
diffeomorphism of the frontiers of two handlebodies which carries a maximal cut system of curves
bounding discs in the one to such curves of the other extends to a diffeomorphism of the
handlebodies, a product with the line near the frontiers.

## Main results

* `HandleCalculus.Standard.exists_sphereCopy`: the copy in the sphere.
* `HandleCalculus.Standard.exists_extension`: the extension.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Manifold3 Surface.StandardModel

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {M' : Type*} [TopologicalSpace M'] [T2Space M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']

/-- A closed side which is a smooth handlebody is read in the three-sphere, its collar squashed to
a thin band. -/
theorem exists_sphereCopy {F : Type} [TopologicalSpace F] [CompactSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {C : F × ℝ → M} {U : Set M}
    {g : ℕ} (hC : IsSideCollar C U) (h : IsSmoothHandlebody g (closure U)) :
    ∃ (P : PartialDiffeomorph (𝓡 3) (𝓡 3) SphereThree M ∞) (δ : ℝ), 0 < δ ∧
      closure U ⊆ P.target ∧ (∀ p t, |t| < δ → C (p, t) ∈ P.target) ∧
      ∀ q : ℝ → ℝ, IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ q → Injective q → q 0 = 0 →
        (∀ t, |q t| < δ) → (∀ t, (q t ≤ 0 ↔ t ≤ 0)) →
        IsSideCollar (fun z => P.symm (C (z.1, q z.2))) (P.symm '' U) ∧
          closure (P.symm '' U) = P.symm '' closure U := by
  obtain ⟨f, hf, hinj, hU⟩ := h
  set S := smoothHandlebody g
  have hat : ∀ v ∈ S, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f v := fun v hv => hf ⟨v, hv⟩
  obtain ⟨W₁, hW₁, hW₁i⟩ := hinj.exists_mem_nhdsSet (isCompact_smoothHandlebody g)
    (fun v hv => (hat v hv).contMDiffAt.continuousAt) fun v hv => by
      obtain ⟨Φ, hΦ, he⟩ := hat v hv
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ,
        fun a ha b hb e => Φ.toPartialEquiv.injOn ha hb (by rwa [← he ha, ← he hb])⟩
  obtain ⟨W₂, hW₂, hSW₂, hW₂₁⟩ := mem_nhdsSet_iff_exists.1 hW₁
  set R : Set (EuclideanSpace ℝ (Fin 3)) := {v | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f v}
  have hR : IsOpen R := isOpen_iff_mem_nhds.2 fun v ⟨Φ, hΦ, he⟩ =>
    Filter.mem_of_superset (Φ.open_source.mem_nhds hΦ) fun a ha => ⟨Φ, ha, he⟩
  have hfW : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (W₂ ∩ R) := fun v => v.2.2
  have hiW : InjOn f (W₂ ∩ R) := hW₁i.mono fun v hv => hW₂₁ hv.1
  set Pf := hfW.toPartialDiffeomorphOfInjOn hiW (hW₂.inter hR)
  set τ := IsLocalDiffeomorph.toPartialDiffeomorphOfInjective
    (fun q => isLocalDiffeomorphAt_toSphereThree q) toSphereThree_injective
  set P := τ.symm.trans Pf
  have hmem : ∀ v ∈ W₂ ∩ R, f v ∈ P.target := fun v hv => by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    show invFunOn f (W₂ ∩ R) (f v) ∈ τ.symm.target
    rw [hiW.leftInvOn_invFunOn hv]
    simp [τ, IsLocalDiffeomorph.toPartialDiffeomorphOfInjective, PartialDiffeomorph.symm]
  have hclU : closure U ⊆ P.target := by
    rw [← hU]
    rintro _ ⟨v, hv, rfl⟩
    exact hmem v ⟨hSW₂ hv, hat v hv⟩
  obtain ⟨δ, hδ, hband⟩ := Bridge.exists_band_subset hC.isLocalDiffeomorph.contMDiff.continuous
    P.open_target fun p => hclU (frontier_subset_closure
      (hC.frontier_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩))
  refine ⟨P, δ, hδ, hclU, hband, fun q hq hqi hq0 hqδ hqs => ?_⟩
  have hUt : U ⊆ P.target := subset_closure.trans hclU
  have hinjP : InjOn P.symm P.target := P.symm.toPartialEquiv.injOn
  have hcl : closure (P.symm '' U) = P.symm '' closure U := by
    have hc : IsCompact (closure U) :=
      hU ▸ (isCompact_smoothHandlebody g).image_of_continuousOn hf.contMDiffOn.continuousOn
    have hk := hc.image_of_continuousOn (P.symm.contMDiffOn.continuousOn.mono hclU)
    refine subset_antisymm (closure_minimal (image_mono subset_closure) hk.isClosed) ?_
    exact (P.symm.contMDiffOn.continuousOn.mono hclU).image_closure
  have hqneg : ∀ t, q t < 0 ↔ t < 0 := fun t => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hqs]
    exact and_congr_right' (not_congr ⟨fun h => hqi (h.trans hq0.symm), fun h => h ▸ hq0⟩)
  refine ⟨⟨fun z => ?_, fun z w e => ?_, fun p t => ?_, ?_, ?_⟩, hcl⟩
  · exact ((IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡 2) F ∞).isLocalDiffeomorph hq z).comp
      _ _ (hC.isLocalDiffeomorph _)).comp _ _
        (P.symm.isLocalDiffeomorphAt _ _ _ (hx := hband z.1 _ (hqδ z.2)))
  · have h1 := hC.injective (hinjP (hband _ _ (hqδ z.2)) (hband _ _ (hqδ w.2)) e)
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (hqi h1.2)
  · show P.symm (C (p, q t)) ∈ P.symm '' U ↔ t < 0
    rw [hinjP.mem_image_iff hUt (hband p _ (hqδ t)), hC.mem_iff, hqneg]
  · exact P.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source hC.isOpen hUt
  · have hop : IsOpen (P.symm '' U) :=
      P.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source hC.isOpen hUt
    rw [hop.frontier_eq,
      hcl, ← (hinjP.mono hclU).image_sdiff_subset subset_closure, ← hC.isOpen.frontier_eq,
      hC.frontier_eq,
      image_image]
    refine image_congr fun z hz => ?_
    show P.symm (C z) = P.symm (C (z.1, q z.2))
    rw [show z.2 = 0 from hz.2, hq0, ← (show z.2 = 0 from hz.2)]

/-- A diffeomorphism of the surfaces carrying a maximal cut system of curves bounding discs in
one smooth handlebody to curves bounding discs in another extends to the handlebodies, a product
with the line near the surfaces. -/
theorem exists_extension {S S' : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    [ConnectedSpace S'.carrier] {g : ℕ} {C : S.carrier × ℝ → M} {U : Set M}
    {C' : S'.carrier × ℝ → M'} {U' : Set M'}
    (hC : IsSideCollar C U) (h : IsSmoothHandlebody g (closure U))
    (hC' : IsSideCollar C' U') (h' : IsSmoothHandlebody g (closure U'))
    (φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.carrier) (x : CutVertex g S.carrier)
    (hd : ∀ i, ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) (closure U) ∧ InjOn D (sphere 0 1) ∧
      D '' sphere 0 1 = (fun p => C (p, 0)) '' (x.curve i).range)
    (hd' : ∀ i, ∃ D : ℂ → M', ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) (closure U') ∧ InjOn D (sphere 0 1) ∧
      D '' sphere 0 1 = (fun p => C' (p, 0)) '' (φ '' (x.curve i).range)) :
    ∃ (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) M M' ∞) (δ : ℝ), 0 < δ ∧ closure U ⊆ Ψ.source ∧
      Ψ '' closure U = closure U' ∧
      ∀ p t, |t| < δ → C (p, t) ∈ Ψ.source ∧ Ψ (C (p, t)) = C' (φ p, t) := by
  obtain ⟨P, δ, hδ, hclU, hband, hP⟩ := exists_sphereCopy hC h
  obtain ⟨P', δ', hδ', hclU', hband', hP'⟩ := exists_sphereCopy hC' h'
  obtain ⟨q, hq, hqi, hq0, hqδ, hqs⟩ := Bridge.exists_squash (lt_min hδ hδ')
  obtain ⟨hC₀, hcl⟩ := hP q hq hqi hq0 (fun t => (hqδ t).trans_le (min_le_left _ _)) hqs
  obtain ⟨hC₁, hcl'⟩ := hP' q hq hqi hq0 (fun t => (hqδ t).trans_le (min_le_right _ _)) hqs
  have hexp : ∀ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * t) ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp]
  obtain ⟨Ψ₀, δ₀, hδ₀, hs₀, hi₀, hg₀⟩ := hC₀.exists_extension_sphere hC₁ φ x
    (fun i => by
      obtain ⟨D, hD, hDm, hDi, hDr⟩ := hd i
      obtain ⟨b, hb, hbt, hbs, -, -⟩ := hC.exists_bandMap S.orientation (x.curve i)
      obtain ⟨D', hD', hsub, heq⟩ := exists_disc_eqOn_sphere hD hDi
        (a := fun z => C (b z, 0))
        (hbs.continuousOn.mono fun z hz => ne_of_mem_sphere hz one_ne_zero)
        (by rw [hDr, ← image_image (fun p => C (p, 0)) b, hb])
      have hm : MapsTo D' (closedBall 0 1) (closure U) := fun z hz => by
        obtain ⟨w, hw, e⟩ := hsub (mem_image_of_mem D' hz)
        exact e ▸ hDm hw
      refine ⟨P.symm ∘ D', (P.symm.contMDiffOn.continuousOn.mono hclU).comp hD' hm,
        fun z hz => hcl.ge (mem_image_of_mem _ (hm hz)), fun t => ?_⟩
      show P.symm (D' _) = P.symm (C (x.curve i t, q 0))
      simp only [heq (hexp t), hq0, hbt])
    (fun i => by
      obtain ⟨D, hD, hDm, hDi, hDr⟩ := hd' i
      obtain ⟨b, hb, hbt, hbs, -, -⟩ :=
        hC'.exists_bandMap S'.orientation ((x.curve i).mapDiffeomorph φ)
      obtain ⟨D', hD', hsub, heq⟩ := exists_disc_eqOn_sphere hD hDi
        (a := fun z => C' (b z, 0))
        (hbs.continuousOn.mono fun z hz => ne_of_mem_sphere hz one_ne_zero)
        (by rw [hDr, ← image_image (fun p => C' (p, 0)) b, hb,
          SimpleClosedCurve.range_mapDiffeomorph])
      have hm : MapsTo D' (closedBall 0 1) (closure U') := fun z hz => by
        obtain ⟨w, hw, e⟩ := hsub (mem_image_of_mem D' hz)
        exact e ▸ hDm hw
      refine ⟨P'.symm ∘ D', (P'.symm.contMDiffOn.continuousOn.mono hclU').comp hD' hm,
        fun z hz => hcl'.ge (mem_image_of_mem _ (hm hz)), fun t => ?_⟩
      show P'.symm (D' _) = P'.symm (C' (φ (x.curve i t), q 0))
      simp only [heq (hexp t), hq0, hbt]
      rfl)
  rw [hcl] at hs₀ hi₀
  rw [hcl'] at hi₀
  set Ψ := P.symm.trans (Ψ₀.trans P')
  have hΨ : ∀ y, Ψ y = P' (Ψ₀ (P.symm y)) := fun _ => rfl
  have hin : ∀ y ∈ closure U, y ∈ Ψ.source := fun y hy => by
    refine ⟨hclU hy, hs₀ (mem_image_of_mem _ hy), ?_⟩
    obtain ⟨y', hy', e⟩ := hi₀.subset (mem_image_of_mem Ψ₀ (mem_image_of_mem P.symm hy))
    show Ψ₀ (P.symm y) ∈ P'.source
    rw [← e]
    exact P'.symm.map_source (hclU' hy')
  obtain ⟨ε, hε, hεq⟩ := Metric.isOpen_iff.1
    (hq.isLocalHomeomorph.isOpenMap _ (isOpen_Ioo (a := -δ₀) (b := δ₀))) 0
    ⟨0, ⟨by linarith, hδ₀⟩, hq0⟩
  refine ⟨Ψ, ε, hε, hin, ?_, fun p t ht => ?_⟩
  · refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨y', hy', e⟩ := hi₀.subset (mem_image_of_mem Ψ₀ (mem_image_of_mem P.symm hy))
      rw [hΨ, ← e]
      exact (P'.right_inv (hclU' hy')).symm ▸ hy'
    · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hi₀.superset (mem_image_of_mem P'.symm hy)
      exact ⟨z, hz, by rw [hΨ, e]; exact P'.right_inv (hclU' hy)⟩
  · obtain ⟨s, hs, rfl⟩ := hεq (by simpa using ht)
    obtain ⟨hsrc, he⟩ := hg₀ p s (abs_lt.2 hs)
    have hb' := hband' (φ p) (q s) ((hqδ s).trans_le (min_le_right _ _))
    refine ⟨⟨hband p (q s) ((hqδ s).trans_le (min_le_left _ _)), hsrc, ?_⟩, ?_⟩
    · show Ψ₀ (P.symm (C (p, q s))) ∈ P'.source
      rw [he]
      exact P'.symm.map_source hb'
    · rw [hΨ, he]
      exact P'.right_inv hb'

end HandleCalculus.Standard

end
