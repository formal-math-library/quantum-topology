/-
A configuration read on the standard surface.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Value
import Canon.Trisection.Proofs.Standard.ColourMoves
import Canon.Trisection.Proofs.Standard.Frame
import Canon.Trisection.Proofs.Standard.SurfaceValue

/-!
# Configurations on the standard surface

A configuration of a diagram with `k` handles in its first piece is read on a standard surface of a
larger genus `G`: there are `g` curves on it which, moved by any isotopy and framed along it, are
with the first `k` meridians pushed off a presentation of the manifold with loops having the values
of the configuration, and which with
the meridians, and with the first `k` meridians and the other rims, are loose systems with the
value of the diagram times a power of the pairing.

## Main results

* `HandleCalculus.IsLevelConfiguration.exists_standardPosition`.
-/

open Set Function Metric Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Canon Canon.CodeValue Canon.SurgeryDiagram Manifold3

universe w v u

namespace Standard

/-- A disc with its rim in a level is carried to one with its rim in the image of the level. -/
theorem exists_disc_image {X X' F F' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {C : F → X} {C' : F' → X'} {α : F → F'} {Ψ : X → X'} (hΨ : Continuous Ψ) (hi : Injective Ψ)
    (hC : ∀ p, Ψ (C p) = C' (α p)) {A : Set X} {A' : Set X'} (hA : Ψ '' A ⊆ A') {s : Set F}
    (h : ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) A ∧
      InjOn D (sphere 0 1) ∧ D '' sphere 0 1 = C '' s) :
    ∃ D : ℂ → X', ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) A' ∧
      InjOn D (sphere 0 1) ∧ D '' sphere 0 1 = C' '' (α '' s) := by
  obtain ⟨D, hD, hm, hDi, hr⟩ := h
  refine ⟨Ψ ∘ D, hΨ.comp_continuousOn hD, fun z hz => hA (mem_image_of_mem Ψ (hm hz)),
    hi.comp_injOn hDi, ?_⟩
  rw [image_comp, hr, image_image, image_image]
  exact image_congr fun p _ => hC p

variable {G k₀ : ℕ} {m : HandleModel G} {N : ClosedOrientedManifold 3}
  {b : Fin k₀ → SignedBand m.f.ZeroSet} {ψ : SphereThree → N.carrier} {U : Set N.carrier}

/-- An isotopy of the standard surface moves discs in a side to discs in it. -/
theorem IsSurgeredSplitting.exists_movedDisc (hN : IsSurgeredSplitting m k₀ N b ψ U)
    {f : m.f.ZeroSet → m.f.ZeroSet} (hf : IsCompactlyIsotopicToId (𝓡 2) f) {A : Set N.carrier}
    (hA : A = closure U ∨ A = Uᶜ) {s : Set m.f.ZeroSet}
    (h : ∃ D : ℂ → N.carrier, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) A ∧
      InjOn D (sphere 0 1) ∧ D '' sphere 0 1 = (fun p => turnedCollar m ψ (p, 0)) '' s) :
    ∃ D : ℂ → N.carrier, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) A ∧
      InjOn D (sphere 0 1) ∧ D '' sphere 0 1 = (fun p => turnedCollar m ψ (p, 0)) '' (f '' s) := by
  obtain ⟨E, -, hEU, -, hE⟩ := exists_bandExtension hN.isSideCollar hf
  refine exists_disc_image (C := fun p => turnedCollar m ψ (p, 0))
    (C' := fun p => turnedCollar m ψ (p, 0)) (α := f) E.continuous E.injective
    (fun p => hE p 0 (by simp)) ?_ h
  rcases hA with rfl | rfl
  · exact ((E.toHomeomorph.image_closure U).trans (congrArg closure hEU)).le
  · exact ((image_compl_eq E.bijective).trans (congrArg (fun t => tᶜ) hEU)).le

end Standard

open Standard

namespace IsLevelConfiguration

variable {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier} {H : Fin 2 → Set Y.carrier}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]
  {A B B' : Type*} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring B'] [HopfAlgebra k B'] [FiniteDimensional k B']
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] B' →ₗ[k] k} {R : B' →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : B'}

variable (C) in
/-- **A configuration on the standard surface.** -/
theorem exists_standardPosition [ConnectedSpace Y.carrier] (h : IsLevelConfiguration T Y c H)
    (hb : IsBracketInput P Q R ΛA ΛB ΛC) (hA : colourFactor (k := k) ΛA ΛB ΛC 0 ≠ 0)
    (hB : colourFactor (k := k) ΛA ΛB ΛC 1 ≠ 0) :
    ∃ G, T.genus ≤ G ∧ T.k 0 ≤ G ∧ ∀ m : HandleModel G,
      ∃ (κ : Fin T.genus → SimpleClosedCurve (𝓡 2) m.f.ZeroSet)
        (b : Fin (T.k 0) → SignedBand m.f.ZeroSet)
        (hb' : Pairwise (Disjoint on fun i => range (b i).band)),
        (Pairwise fun i j => Disjoint (κ i).range (κ j).range) ∧
        (∀ i : Fin (T.k 0), ∃ (hi : (i : ℕ) < G) (t₀ : ℝ),
          ∀ t, (b i).band (t, 0) = m.sphere.meridian ⟨i, hi⟩ (-(t + t₀))) ∧
        (∀ f : m.f.ZeroSet → m.f.ZeroSet, IsCompactlyIsotopicToId (𝓡 2) f →
          ∀ (K : SpatialFramedLink) (e : Fin T.genus ≃ Fin K.numComponents),
            (∀ i t, K.toFramedLink.band (e i) t =
              surfaceBand (squeezedCollar m) (fun s => f (κ i s)) t) →
            (∃ L, IsPairPresentation Y L (surfaceLink m.collar.layerCollar b hb') K e) ∧
            ∀ W : Fin T.genus → SimpleClass C → k, HasPairValue Y (kappaBand c) W
              (pairValue k (surfaceLink m.collar.layerCollar b hb') K fun i => W (e.symm i))) ∧
        ∀ D : Trisection.Code T.genus, Trisection.IsCode T D →
          ∀ f₀ f₁ f : m.f.ZeroSet → m.f.ZeroSet, IsCompactlyIsotopicToId (𝓡 2) f₀ →
            IsCompactlyIsotopicToId (𝓡 2) f₁ → IsCompactlyIsotopicToId (𝓡 2) f →
            ∀ γ : Fin G ⊕ Fin G ⊕ Fin T.genus → SimpleClosedCurve (𝓡 2) m.f.ZeroSet,
              IsLooseSystem (stageCol G T.genus) γ →
              (∀ a, (γ (.inl a)).range = f₀ '' (m.sphere.meridian a).range) →
              (∀ a, (γ (.inr (.inl a))).range = f₁ '' (mixedCurve m (T.k 0) a).range) →
              (∀ j, (γ (.inr (.inr j))).range = f '' (κ j).range) →
              HasLooseValue P Q R ΛA ΛB ΛC (-m.orientation) (stageCol G T.genus) γ
                (P ΛA ΛB ^ (G - T.genus) * D.stateSum P Q R ΛA ΛB ΛC) := by
  obtain ⟨G, σ, ρ, hG, hside, hcarry, hdisj, hpat, hval⟩ := h.exists_jointStages C hb
  have hk : T.k 0 ≤ G := by
    obtain ⟨s, hs, -⟩ := hpat
    exact hs ▸ (Finset.card_le_univ s).trans (Fintype.card_fin G).le
  refine ⟨G, hG, hk, fun m => ?_⟩
  have : ConnectedSpace m.f.ZeroSet := m.connectedSpace
  obtain ⟨N, b, ψ, U, hcon, hN⟩ := exists_surgeredSplitting m hk
  obtain ⟨φ, Φ, δ, hδ, hφ, hΦ, hΦi, hΦo, he⟩ :=
    exists_surgeredDiffeomorph σ ρ hside hpat m hN
  obtain ⟨hb', τ, g₀⟩ := hN.exists_gluing
  let κ : Fin T.genus → SimpleClosedCurve (𝓡 2) m.f.ZeroSet := fun i =>
    (σ.curve i).mapDiffeomorph φ
  have hC : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (turnedCollar m ψ) :=
    hN.isSideCollar.isLocalDiffeomorph.mdifferentiable (by simp)
  have hσC : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) σ.collar :=
    σ.isSideCollar.isLocalDiffeomorph.mdifferentiable (by simp)
  have hnear : ∀ {r : ℝ}, 0 < r → ∀ {p : m.f.ZeroSet},
      univ ×ˢ Ioo (-r) r ∈ 𝓝 (p, (0 : ℝ)) := fun {r} hr {p} =>
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, neg_lt_zero.2 hr, hr⟩
  refine ⟨κ, b, hb', fun i j hij => ?_, hN.exists_core, fun f hf K e hK => ⟨?_, fun W => ?_⟩,
    fun D hD f₀ f₁ f hf₀ hf₁ hf γ hγ hγ₀ hγ₁ hγ₂ => ?_⟩
  · show Disjoint ((σ.curve i).mapDiffeomorph φ).range ((σ.curve j).mapDiffeomorph φ).range
    rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph]
    exact disjoint_image_of_injective φ.injective (hdisj hij)
  · obtain ⟨hd, τ', ψ', σ', hτ', g', -⟩ :=
      isPairPresentation_surfaceLink m hb' g₀ (fun i s => f (κ i s)) K e hK
    exact ⟨_, ⟨hd, τ', _, _, hτ', g'.comp_diffeomorph Φ.symm hΦ.symm_diffeomorph,
      fun i t => rfl⟩⟩
  · set Tf : Fin T.genus → ℝ → TangentBundle (𝓡 3) N.carrier :=
      fun i => surfaceBand (turnedCollar m ψ) fun s => f (κ i s)
    set Tκ : Fin T.genus → ℝ → TangentBundle (𝓡 3) N.carrier :=
      fun i => surfaceBand (turnedCollar m ψ) (κ i)
    have hf' : MDifferentiable (𝓡 2) (𝓡 2) f :=
      hf.isIsotopicToIdIn_univ.contMDiff.mdifferentiable (by simp)
    obtain ⟨E, hE, -, -, hEc⟩ := exists_bandExtension hN.isSideCollar hf
    have hcar : ∀ i t, tangentMap (𝓡 3) (𝓡 3) E (Tκ i t) = Tf i t :=
      fun i t => tangentMap_surfaceBand hC hC (E.mdifferentiable (by simp))
        (fun u => hf' _) (fun u => Filter.eventually_of_mem (hnear one_pos)
          fun z hz => hEc z.1 z.2 (abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩)) t
    have h₁ : HasPairValue N Tκ W
        (pairValue k (surfaceLink m.collar.layerCollar b hb') K fun i => W (e.symm i)) :=
      (Stage.hasPairValue_iff_of_carry E hE.isOrientationPreserving hcar W _).2
        ⟨_, K, e, isPairPresentation_surfaceLink m hb' g₀ (fun i s => f (κ i s)) K e hK, rfl⟩
    have hback : ∀ i t, tangentMap (𝓡 3) (𝓡 3) Φ.symm (Tκ i t) = σ.bands i t := fun i t => by
      have hfw : tangentMap (𝓡 3) (𝓡 3) Φ (σ.bands i t) = Tκ i t :=
        tangentMap_surfaceBand hσC hC (Φ.mdifferentiable (by simp))
          (fun u => φ.mdifferentiable (by simp) _) (fun u => Filter.eventually_of_mem
            ((isOpen_univ.prod isOpen_Ioo).mem_nhds
              (show (σ.curve i u, (0 : ℝ)) ∈ univ ×ˢ Ioo (-δ) δ from
                ⟨mem_univ _, neg_lt_zero.2 hδ, hδ⟩))
            fun z hz => he z.1 z.2 (abs_lt.2 hz.2)) t
      rw [← hfw, ← tangentMap_comp_at _ (Φ.symm.mdifferentiable (by simp) _)
        (Φ.mdifferentiable (by simp) _), show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply,
        tangentMap_id]
      rfl
    exact (hcarry W _).2 (h₁.map Φ.symm
      (fun p => (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (hΦ.symm_diffeomorph p))
      hback)
  · obtain ⟨hloose, hv⟩ := hval D hD
    let γ₀ : Fin G ⊕ Fin G ⊕ Fin T.genus → SimpleClosedCurve (𝓡 2) m.f.ZeroSet :=
      fun i => (σ.allCurves i).mapDiffeomorph φ
    have hl : ∀ p ∈ (univ : Set σ.surface.carrier), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ p :=
      fun p _ => φ.isLocalDiffeomorph p
    have h₀ : IsLooseSystem (stageCol G T.genus) γ₀ :=
      hloose.map (fun _ => subset_univ _) φ.injective.injOn hl fun _ _ => rfl
    have hv₀ := hv.map (γ' := γ₀) (o' := -m.orientation) (fun _ => subset_univ _)
      φ.injective.injOn hl (fun p _ => hφ p) fun _ _ => rfl
    obtain ⟨φ₀, rfl⟩ := hf₀.isIsotopicToIdIn_univ.exists_diffeomorph
    obtain ⟨φ₁, rfl⟩ := hf₁.isIsotopicToIdIn_univ.exists_diffeomorph
    obtain ⟨x, hx⟩ := exists_mixedSystem m (T.k 0)
    have hcol : ∀ p, Φ (σ.collar (p, 0)) = turnedCollar m ψ (φ p, 0) :=
      fun p => he p 0 (by simpa using hδ)
    have hV : closure (closure U)ᶜ = Uᶜ := hN.isSideCollar.closure_compl_closure
    refine hasLooseValue_of_chains hb hA hB h₀ hγ
      (r₀ := σ.right.map φ) (r₁ := m.meridianSystem.map φ₀)
      (l₀ := σ.left.map φ) (l₁ := x.map φ₁)
      (fun a => (SimpleClosedCurve.range_mapDiffeomorph _ _).trans
        (CutVertex.range_map_curve _ _ _).symm)
      (fun a => by rw [hγ₀, CutVertex.range_map_curve]; rfl) ?_
      (fun a => (SimpleClosedCurve.range_mapDiffeomorph _ _).trans
        (CutVertex.range_map_curve _ _ _).symm)
      (fun a => by rw [hγ₁, CutVertex.range_map_curve, hx]) ?_ hf (fun j => hγ₂ j) hv₀
    · refine isNeutralChain_of_discs hN.isSmoothHandlebody_compl hN.isSideCollar.turn rfl _ _
        (fun i => ?_) fun i => ?_
      · simp only [neg_zero, CutVertex.range_map_curve]
        obtain ⟨d, hd⟩ := exists_disc_of_boundsSmoothDiscIn (σ.right_disc i)
        refine exists_disc_image (C' := fun p => turnedCollar m ψ (p, 0)) Φ.continuous
          Φ.injective hcol ?_ ⟨d, hd⟩
        rw [σ.isSideCollar.closure_compl_closure, hV, hΦo]
      · simp only [neg_zero, CutVertex.range_map_curve]
        exact hN.exists_movedDisc hf₀ (.inr hV) (hN.discs_compl i)
    · refine isNeutralChain_of_discs hN.isSmoothHandlebody hN.isSideCollar rfl _ _
        (fun i => ?_) fun i => ?_
      · rw [CutVertex.range_map_curve]
        exact exists_disc_image (C' := fun p => turnedCollar m ψ (p, 0)) Φ.continuous
          Φ.injective hcol hΦi.le
          (exists_disc_of_boundsSmoothDiscIn (σ.left_disc i))
      · rw [CutVertex.range_map_curve, hx]
        exact hN.exists_movedDisc hf₁ (.inl rfl) (hN.discs i)

end IsLevelConfiguration

end HandleCalculus

end
