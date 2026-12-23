import Canon.Other.Proofs.CharacterVariety.Representation
import Canon.Other.Proofs.Lemmas.Manifold.Loop.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CancelIteration
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.HeegaardSides
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.MatrixFibre
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.ShadowTransport
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Irreducible characters are shadows

A closed connected three-manifold is split by a Heegaard surface, on which an irreducible
character stays irreducible. If the fibre of the skein algebra of the surface there is a matrix
algebra, the skeins killed on either side give a proper left and a proper right ideal of it, and a
functional that kills both extends to a functional on the manifold with the character as shadow.

## Main results

* `Canon.Skein.character_mem_shadowSupport_of_fibre`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff Topology MatrixGroups

namespace Canon

open CharacterVariety

namespace HeegaardFlow.MiddleSurface

variable {C : ClosedOrientedManifold 3} {H : HeegaardFlow C} (m : H.MiddleSurface)

/-- The middle surface in the manifold, at height zero of the collar. -/
private def level : C(m.surface.carrier, C.carrier) :=
  ⟨fun p => m.collar (p, 0),
    m.isLocalDiffeomorph.contMDiff.continuous.comp
      (Continuous.prodMk continuous_id continuous_const)⟩

/-- The fundamental group of the middle surface maps onto that of the manifold. -/
private theorem surjective_map_level (p₀ : m.surface.carrier) :
    Surjective (FundamentalGroup.map m.level p₀) := by
  have hK := (LinearZeroFlow.isCompact_lowGraph H.hasBranchesToExtrema).union
    (LinearZeroFlow.isCompact_highGraph H.hasBranchesToExtrema)
  obtain ⟨F, hF, hcov⟩ := H.exists_orbits_lowGraph_union_highGraph
  have := hF.countable.to_subtype
  have hx : m.level p₀ ∉ H.lowGraph ∪ H.highGraph := fun h =>
    m.mem_lowGraph_union_highGraph_iff.1 h ⟨_, rfl⟩
  intro b
  obtain ⟨η', rfl⟩ := surjective_map_compl_of_subset_iUnion_range hK.isClosed
    (k := fun (y : F) t => H.flow t (y : C.carrier))
    (fun _ => H.isFlow.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
    (hcov.trans (iUnion_mono fun y => (image_univ (f := fun t => H.flow t (y : C.carrier))).subset))
    hx b
  obtain ⟨η, rfl⟩ : ∃ η : Path (⟨m.level p₀, hx⟩ : ↥(H.lowGraph ∪ H.highGraph)ᶜ) ⟨m.level p₀, hx⟩,
      FundamentalGroup.fromPath (.mk η) = η' := Quotient.exists_rep η'
  have := m.connectedSpace
  let P := m.isLocalDiffeomorph.toPartialDiffeomorphOfInjective m.injective
  let ret : C(↥(H.lowGraph ∪ H.highGraph)ᶜ, m.surface.carrier × ℝ) :=
    ⟨fun y => invFun m.collar y,
      (P.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtype_val
        fun y => m.range_eq.ge y.2)⟩
  have hret : ∀ y, m.collar (ret y) = (y : C.carrier) := fun y =>
    invFun_eq (m.range_eq.ge y.2)
  have hbase : ret ⟨m.level p₀, hx⟩ = (p₀, 0) := leftInverse_invFun m.injective (p₀, 0)
  let δ : Path p₀ p₀ := ⟨⟨fun t => (ret (η t)).1, by fun_prop⟩,
    by simp [hbase], by simp [hbase]⟩
  refine ⟨FundamentalGroup.fromPath (.mk δ), Path.Homotopic.Quotient.eq.2 ⟨
    { toFun := fun z => m.collar ((ret (η z.2)).1, (z.1 : ℝ) * (ret (η z.2)).2)
      continuous_toFun := m.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
      map_zero_left := fun t => ?_
      map_one_left := fun t => ?_
      prop' := fun s t ht => ?_ }⟩⟩
  · show m.collar ((ret (η t)).1, ((0 : unitInterval) : ℝ) * (ret (η t)).2) = _
    rw [Icc.coe_zero, zero_mul]
    rfl
  · show m.collar ((ret (η t)).1, ((1 : unitInterval) : ℝ) * (ret (η t)).2) = _
    rw [Icc.coe_one, one_mul]
    exact hret (η t)
  · have ht' : η t = ⟨m.level p₀, hx⟩ := by
      rcases ht with rfl | rfl
      exacts [η.source, η.target]
    show m.collar ((ret (η t)).1, (s : ℝ) * (ret (η t)).2) = m.collar ((ret (η t)).1, 0)
    rw [ht', hbase, mul_zero]

/-- A curve in the thickened middle surface and its projection represent the same elements. -/
private theorem loopRepresents_level {c : ℝ → m.surface.carrier × openUnitInterval}
    (hc : Continuous c) (hper : Periodic c 1) {x : C.carrier} {g : FundamentalGroup C.carrier x}
    (h : LoopRepresents (m.thickening ∘ c) g) : LoopRepresents (m.level ∘ Prod.fst ∘ c) g := by
  let Hc : C(ℝ × ℝ, C.carrier) :=
    ⟨fun q => m.collar ((c q.2).1, (1 - q.1) * Skein.lineHeight (c q.2).2),
      m.isLocalDiffeomorph.contMDiff.continuous.comp
        ((continuous_fst.comp (hc.comp continuous_snd)).prodMk
          ((continuous_const.sub continuous_fst).mul (Skein.lineHeight.contMDiff.continuous.comp
            (continuous_snd.comp (hc.comp continuous_snd)))))⟩
  have h₀ : (fun t => Hc (0, t)) = m.thickening ∘ c := funext fun t => by
    show m.collar ((c t).1, (1 - 0) * Skein.lineHeight (c t).2) = _
    rw [sub_zero, one_mul]
    rfl
  have h₁ := LoopRepresents.of_homotopy (H := Hc) (fun s t => by
    show m.collar ((c (t + 1)).1, _) = m.collar ((c t).1, _)
    rw [hper t]) (by rwa [h₀])
  rwa [show (fun t => Hc (1, t)) = m.level ∘ Prod.fst ∘ c from funext fun t => by
    show m.collar ((c t).1, (1 - 1) * Skein.lineHeight (c t).2) = _
    rw [sub_self, zero_mul]
    rfl] at h₁

end HeegaardFlow.MiddleSurface

namespace Skein

open HeegaardFlow.MiddleSurface

/-- The value of a character is one at conjugate elements. -/
private lemma character_eq_of_isConj {G : Type*} [Group G] (ρ : G →* SL(2, ℂ)) {g g' : G}
    (h : IsConj g g') : character ρ g = character ρ g' := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  simp only [character, map_mul]
  rw [Matrix.SpecialLinearGroup.coe_mul _ (ρ c⁻¹), Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- An irreducible representation stays irreducible on a group that maps onto its own. -/
private lemma isIrreducible_comp_of_surjective {G G' : Type*} [Group G] [Group G']
    {ρ : G →* SL(2, ℂ)} (hρ : CharacterVariety.IsIrreducible ρ) {f : G' →* G}
    (hf : Surjective f) : CharacterVariety.IsIrreducible (ρ.comp f) :=
  fun ⟨v, hv, h⟩ => hρ ⟨v, hv, fun g => by obtain ⟨g, rfl⟩ := hf g; exact h g⟩

/-- A map carries a class of a loop to one of its image. -/
private lemma loopRepresents_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {γ : ℝ → X} {g : FundamentalGroup X x} (h : LoopRepresents γ g) (f : C(X, Y)) :
    LoopRepresents (f ∘ γ) (FundamentalGroup.map f x g) := by
  have e := h.mapOfEq f rfl
  rwa [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at e

variable {C : ClosedOrientedManifold 3} {H : HeegaardFlow C} (m : H.MiddleSurface)
  {p₀ : m.surface.carrier} {N : ℕ} {A : ℂˣ}
  {χ : FundamentalGroup C.carrier (m.level p₀) → ℂ}

/-- A functional on the skeins of the surface with the shadow of the restricted character has the
shadow of the character along the thickening. -/
private theorem hasShadowAlong_thickening (hχ : ∀ g g', IsConj g g' → χ g = χ g')
    {φ : SkeinModule (thickeningOrientation m.surface.orientation) ℂ A →ₗ[ℂ] ℂ}
    (hφ : HasShadowAlong Prod.fst N (χ ∘ FundamentalGroup.map m.level p₀) φ) :
    HasShadowAlong m.thickening N χ φ := by
  intro L K hd hK g hg
  have := m.connectedSpace
  have : LocallyPathConnectedSpace m.surface.carrier :=
    locallyPathConnectedSpace_of_modelWithCorners (𝓡 2)
  have : PathConnectedSpace m.surface.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  set c := K.curve ⟨0, by omega⟩
  have hc : Continuous c := (K.contMDiff_curve _).continuous
  obtain ⟨h, hh⟩ := exists_loopRepresents ⟨fun t => (c t).1, continuous_fst.comp hc⟩
    (fun t => congrArg Prod.fst (K.periodic_curve _ t)) p₀
  rw [hφ L K hd hK h hh, comp_apply,
    hχ _ _ ((loopRepresents_map hh m.level).isConj
      (m.loopRepresents_level hc (K.periodic_curve _) hg))]

/-- A functional pulled back from an embedding in the thickening of an open piece around it, by a
map homotopic to the inclusion, has the shadow of the restricted character. -/
private theorem hasShadowAlong_displaced
    {V : TopologicalSpace.Opens C.carrier} (hjV : ∀ z, m.thickening z ∈ V)
    {e : V → m.surface.carrier × openUnitInterval} (he : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ e)
    (hei : Injective e) (heo : IsOrientationPreserving (C.orientation.restrict V)
      (thickeningOrientation m.surface.orientation) e)
    (Φ : C(ℝ × V, C.carrier)) (hΦ : ∀ x, Φ (0, x) = x ∧ Φ (1, x) = m.thickening (e x))
    {φ : SkeinModule (thickeningOrientation m.surface.orientation) ℂ A →ₗ[ℂ] ℂ}
    (hφ : HasShadowAlong m.thickening N χ φ) :
    HasShadowAlong Prod.fst N (χ ∘ FundamentalGroup.map m.level p₀)
      ((φ.comp (SkeinModule.map ℂ A he hei heo)).comp
        (SkeinModule.map ℂ A (contMDiff_codRestrictOpens m.contMDiff_thickening V hjV)
          (injective_codRestrictOpens m.injective_thickening hjV)
          (m.isOrientationPreserving_thickening.codRestrict m.contMDiff_thickening V hjV))) := by
  have hjs := contMDiff_codRestrictOpens m.contMDiff_thickening V hjV
  intro L K hd hK h hh
  have hh' : LoopRepresents (Prod.fst ∘ K.curve ⟨0, by omega⟩) h := hh
  have hmap := loopRepresents_map hh' m.level
  -- the level loop, pushed to the thickening, is carried along the homotopy
  set c := K.curve ⟨0, by omega⟩
  have hc : Continuous c := (K.contMDiff_curve _).continuous
  have hper : Periodic c 1 := K.periodic_curve _
  let Hc : C(ℝ × ℝ, C.carrier) :=
    ⟨fun q => m.collar ((c q.2).1, q.1 * Skein.lineHeight (c q.2).2),
      m.isLocalDiffeomorph.contMDiff.continuous.comp
        ((continuous_fst.comp (hc.comp continuous_snd)).prodMk
          (continuous_fst.mul (lineHeight.contMDiff.continuous.comp
            (continuous_snd.comp (hc.comp continuous_snd)))))⟩
  have h₁ := LoopRepresents.of_homotopy (H := Hc) (fun s t => by
    show m.collar ((c (t + 1)).1, _) = m.collar ((c t).1, _)
    rw [hper t]) (show LoopRepresents (fun t => Hc (0, t)) _ by
      rw [show (fun t => Hc (0, t)) = m.level ∘ Prod.fst ∘ c from funext fun t => by
        show m.collar ((c t).1, 0 * Skein.lineHeight (c t).2) = _
        rw [zero_mul]; rfl]
      exact hmap)
  let He : C(ℝ × ℝ, C.carrier) :=
    Φ.comp ⟨fun q => (q.1, (⟨m.thickening (c q.2), hjV _⟩ : V)),
      continuous_fst.prodMk (hjs.continuous.comp (hc.comp continuous_snd))⟩
  have h₂ := LoopRepresents.of_homotopy (H := He) (fun s t => by
    show Φ (s, ⟨m.thickening (c (t + 1)), _⟩) = Φ (s, ⟨m.thickening (c t), _⟩)
    exact congrArg (fun z => Φ (s, z)) (Subtype.ext (congrArg m.thickening (hper t))))
    (show LoopRepresents (fun t => He (0, t)) _ by
      rw [show (fun t => He (0, t)) = fun t => Hc (1, t) from funext fun t => by
        show Φ (0, _) = m.collar ((c t).1, 1 * Skein.lineHeight (c t).2)
        rw [(hΦ _).1, one_mul]; rfl]
      exact h₁)
  rw [show (fun t => He (1, t)) = m.thickening ∘ e ∘ (fun z => (⟨m.thickening z, hjV z⟩ : V)) ∘ c
    from funext fun t => (hΦ _).2] at h₂
  simp only [← Function.comp_assoc] at h₂
  exact ((hφ.comp_map he hei heo).comp_map hjs
    (injective_codRestrictOpens m.injective_thickening hjV)
    (m.isOrientationPreserving_thickening.codRestrict m.contMDiff_thickening V hjV))
      L K hd hK _ h₂

/-- The skeins killed on a side are proper at the fibre of the surface algebra. -/
private theorem map_ker_ne_top (hχ : ∀ g g', IsConj g g' → χ g = χ g')
    {V : TopologicalSpace.Opens C.carrier} (hjV : ∀ z, m.thickening z ∈ V)
    (hdisp : ∃ (e : V → m.surface.carrier × openUnitInterval),
      ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ e ∧ Injective e ∧
      IsOrientationPreserving (C.orientation.restrict V)
        (thickeningOrientation m.surface.orientation) e ∧
      ∃ Φ : C(ℝ × V, C.carrier), ∀ x, Φ (0, x) = x ∧ Φ (1, x) = m.thickening (e x))
    {n : ℕ} (hn : 0 < n)
    (π : SkeinAlgebra m.surface.orientation ℂ A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hshadow : ∀ ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ,
      HasShadowAlong Prod.fst N (χ ∘ FundamentalGroup.map m.level p₀) (ψ ∘ₗ π.toLinearMap))
    (hker : ∀ φ : SkeinModule (thickeningOrientation m.surface.orientation) ℂ A →ₗ[ℂ] ℂ,
      HasShadowAlong Prod.fst N (χ ∘ FundamentalGroup.map m.level p₀) φ →
        ∀ a, π a = 0 → φ a = 0) :
    (LinearMap.ker (SkeinModule.map ℂ A (contMDiff_codRestrictOpens m.contMDiff_thickening V hjV)
      (injective_codRestrictOpens m.injective_thickening hjV)
      (m.isOrientationPreserving_thickening.codRestrict m.contMDiff_thickening V hjV))).map
        π.toLinearMap ≠ ⊤ := by
  obtain ⟨e, he, hei, heo, Φ, hΦ⟩ := hdisp
  let ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun a => a ⟨0, hn⟩ ⟨0, hn⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q := SkeinModule.map ℂ A (contMDiff_codRestrictOpens m.contMDiff_thickening V hjV)
    (injective_codRestrictOpens m.injective_thickening hjV)
    (m.isOrientationPreserving_thickening.codRestrict m.contMDiff_thickening V hjV)
  let φ := ((ψ ∘ₗ π.toLinearMap).comp (SkeinModule.map ℂ A he hei heo)).comp q
  have hφ := hasShadowAlong_displaced m hjV he hei heo Φ hΦ
    (hasShadowAlong_thickening m hχ (hshadow ψ))
  intro htop
  obtain ⟨x, hx, hx1⟩ := htop.ge (Submodule.mem_top (x := (1 : Matrix (Fin n) (Fin n) ℂ)))
  replace hx : q x = 0 := hx
  have h0 : φ x = φ (1 : SkeinAlgebra m.surface.orientation ℂ A) := by
    refine sub_eq_zero.1 ((map_sub φ x _).symm.trans (hker φ hφ _ ?_))
    show π ((x : SkeinAlgebra m.surface.orientation ℂ A) - 1) = 0
    rw [map_sub, map_one]
    exact sub_eq_zero.2 hx1
  have h1 : φ (1 : SkeinAlgebra m.surface.orientation ℂ A) = 1 := by
    have hempty : SkeinModule.map ℂ A he hei heo (q (1 : SkeinAlgebra m.surface.orientation ℂ A)) =
        (1 : SkeinAlgebra m.surface.orientation ℂ A) := by
      show SkeinModule.map ℂ A he hei heo (q (SkeinModule.mk _ ℂ A (FramedLink.emptyLink _ _))) = _
      rw [SkeinModule.map_mk, SkeinModule.map_mk]
      exact SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => i.elim0)
    show ψ (π (SkeinModule.map ℂ A he hei heo (q _))) = 1
    rw [hempty, map_one]
    exact Matrix.one_apply_eq _
  have hx0 : φ x = 0 := by
    show (ψ ∘ₗ π.toLinearMap).comp (SkeinModule.map ℂ A he hei heo) (q x) = 0
    exact (congrArg _ hx).trans (map_zero _)
  exact zero_ne_one (hx0.symm.trans (h0.trans h1))

/-- At a Heegaard surface a character with a matrix fibre on the surface is in the support. -/
private theorem exists_hasShadow_of_fibre (hχ : ∀ g g', IsConj g g' → χ g = χ g') {n : ℕ}
    (hn : 0 < n) (π : SkeinAlgebra m.surface.orientation ℂ A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hπ : Surjective π)
    (hshadow : ∀ ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ,
      HasShadowAlong Prod.fst N (χ ∘ FundamentalGroup.map m.level p₀) (ψ ∘ₗ π.toLinearMap))
    (hker : ∀ φ : SkeinModule (thickeningOrientation m.surface.orientation) ℂ A →ₗ[ℂ] ℂ,
      HasShadowAlong Prod.fst N (χ ∘ FundamentalGroup.map m.level p₀) φ →
        ∀ a, π a = 0 → φ a = 0) :
    ∃ φ : SkeinModule C.orientation ℂ A →ₗ[ℂ] ℂ, φ ≠ 0 ∧ HasShadow N χ φ := by
  have hlow := LinearZeroFlow.isCompact_lowGraph H.hasBranchesToExtrema
  have hhigh := LinearZeroFlow.isCompact_highGraph H.hasBranchesToExtrema
  let V₀ : TopologicalSpace.Opens C.carrier := ⟨H.highGraphᶜ, hhigh.isClosed.isOpen_compl⟩
  let V₁ : TopologicalSpace.Opens C.carrier := ⟨H.lowGraphᶜ, hlow.isClosed.isOpen_compl⟩
  have hj₀ : ∀ z, m.thickening z ∈ V₀ := m.thickening_notMem_highGraph
  have hj₁ : ∀ z, m.thickening z ∈ V₁ := m.thickening_notMem_lowGraph
  let q₀ := SkeinModule.map ℂ A (contMDiff_codRestrictOpens m.contMDiff_thickening V₀ hj₀)
    (injective_codRestrictOpens m.injective_thickening hj₀)
    (m.isOrientationPreserving_thickening.codRestrict m.contMDiff_thickening V₀ hj₀)
  let q₁ := SkeinModule.map ℂ A (contMDiff_codRestrictOpens m.contMDiff_thickening V₁ hj₁)
    (injective_codRestrictOpens m.injective_thickening hj₁)
    (m.isOrientationPreserving_thickening.codRestrict m.contMDiff_thickening V₁ hj₁)
  obtain ⟨φ, hφ, hφ₀, hφ₁⟩ := exists_dual_eq_zero_of_left_right
    ((LinearMap.ker q₀).map π.toLinearMap) ((LinearMap.ker q₁).map π.toLinearMap)
    (map_ker_ne_top m hχ hj₀ (m.exists_displacement_lowGraph rfl) hn π hshadow hker)
    (map_ker_ne_top m hχ hj₁ (m.exists_displacement_highGraph rfl) hn π hshadow hker) (by
      rintro a _ ⟨x, hx, rfl⟩
      obtain ⟨b, rfl⟩ := hπ a
      exact ⟨(b * x : SkeinAlgebra m.surface.orientation ℂ A),
        m.map_mul_eq_zero_of_eq_compl_highGraph rfl hj₀ b hx, map_mul π b x⟩) (by
      rintro a _ ⟨x, hx, rfl⟩
      obtain ⟨b, rfl⟩ := hπ a
      exact ⟨((x : SkeinAlgebra m.surface.orientation ℂ A) * b),
        m.map_mul_eq_zero_of_eq_compl_lowGraph rfl hj₁ hx b, map_mul π x b⟩)
  obtain ⟨F, hF, hcov⟩ := H.exists_orbits_lowGraph_union_highGraph
  have := hF.countable.to_subtype
  have horb : ∀ y : F, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => H.flow t (y : C.carrier) := fun _ =>
    H.isFlow.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hcov' : H.lowGraph ∪ H.highGraph ⊆ ⋃ y : F, range fun t => H.flow t (y : C.carrier) :=
    hcov.trans (iUnion_mono fun y => (image_univ (f := fun t => H.flow t (y : C.carrier))).subset)
  obtain ⟨x₀⟩ : Nonempty (m.surface.carrier × openUnitInterval) := ⟨(p₀, middleHeight)⟩
  have : Nonempty (m.surface.carrier × openUnitInterval) := ⟨x₀⟩
  obtain ⟨G, hG⟩ := exists_extension_of_ker_le m.contMDiff_thickening m.injective_thickening
    m.isOrientationPreserving_thickening hlow hhigh
    (LinearZeroFlow.disjoint_lowGraph_highGraph H.hasBranchesToExtrema) horb hcov'
    m.range_thickening (V := V₁) (V' := V₀) rfl rfl hj₁ hj₀ (φ ∘ₗ π.toLinearMap)
    (fun x hx => hφ₁ _ ⟨x, hx, rfl⟩) fun x hx => hφ₀ _ ⟨x, hx, rfl⟩
  refine ⟨G, fun h0 => hφ (LinearMap.ext fun y => ?_), ?_⟩
  · obtain ⟨a, rfl⟩ := hπ y
    exact (LinearMap.congr_fun hG a).symm.trans (LinearMap.congr_fun h0 _)
  refine HasShadowAlong.of_comp_map_of_avoiding (h := id) continuous_id m.contMDiff_thickening
    m.injective_thickening m.isOrientationPreserving_thickening (fun U => ?_) ?_
  · obtain ⟨g, ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩, hgd⟩ := exists_isIsotopicToIdIn_disjoint_image
      (hlow.union hhigh).isClosed horb hcov' isOpen_univ (subset_univ _) fun _ : Unit => U
    exact ⟨fun s => Φ s, hΦ, fun s => (Φ s).injective,
      fun s x => (((Φ s).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective,
      funext hΦ0, by
        show ⇑(Φ 1) '' _ ⊆ _
        rw [hΦ1, m.range_thickening]; exact subset_compl_iff_disjoint_right.2 (hgd ())⟩
  rw [hG]
  exact hasShadowAlong_thickening m hχ (hshadow φ)

/-- If on closed surfaces the skein algebras have matrix fibres at irreducible characters, the
irreducible characters of a closed connected oriented three-manifold are shadows of non-zero
functionals on its skein module. -/
theorem character_mem_shadowSupport_of_fibre {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : ManifoldOrientation (𝓡 3) M) (x₀ : M)
    (hfib : ∀ (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier] (x : S.carrier)
      (σ : FundamentalGroup S.carrier x →* SL(2, ℂ)), CharacterVariety.IsIrreducible σ →
      ∃ (n : ℕ) (π : SkeinAlgebra S.orientation ℂ A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ), 0 < n ∧
        Surjective π ∧ (∀ ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ,
          HasShadowAlong Prod.fst N (character σ) (ψ ∘ₗ π.toLinearMap)) ∧
        ∀ φ : SkeinModule (thickeningOrientation S.orientation) ℂ A →ₗ[ℂ] ℂ,
          HasShadowAlong Prod.fst N (character σ) φ → ∀ a, π a = 0 → φ a = 0)
    {ρ : FundamentalGroup M x₀ →* SL(2, ℂ)} (hρ : CharacterVariety.IsIrreducible ρ) :
    character ρ ∈ shadowSupport o A x₀ N := by
  let C : ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace C.carrier := ‹ConnectedSpace M›
  have : LocallyPathConnectedSpace C.carrier := locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  have : PathConnectedSpace C.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨H⟩ := exists_heegaardFlow C
  obtain ⟨m⟩ := H.nonempty_middleSurface
  have := m.connectedSpace
  obtain ⟨p₀⟩ : Nonempty m.surface.carrier := ‹ConnectedSpace m.surface.carrier›.toNonempty
  let p : Path x₀ (m.level p₀) := PathConnectedSpace.somePath (X := C.carrier) _ _
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (X := C.carrier) p
  set ρ₁ : FundamentalGroup C.carrier (m.level p₀) →* SL(2, ℂ) := ρ.comp e.symm.toMonoidHom
  obtain ⟨n, π, hn, hπ, hshadow, hker⟩ := hfib m.surface p₀
    (ρ₁.comp (FundamentalGroup.map m.level p₀))
    (isIrreducible_comp_of_surjective (isIrreducible_comp_of_surjective hρ e.symm.surjective)
      (m.surjective_map_level p₀))
  obtain ⟨φ, hne, hφ⟩ := exists_hasShadow_of_fibre m (χ := character ρ₁)
    (fun _ _ h => character_eq_of_isConj ρ₁ h) hn π hπ hshadow hker
  have hmem := comp_changeBasePoint_mem_shadowSupport p
    (show character ρ₁ ∈ shadowSupport o A (m.level p₀ : M) N from ⟨⟨ρ₁, rfl⟩, φ, hne, hφ⟩)
  rwa [show character ρ₁ ∘ e = character ρ from funext fun g => by
    simp [character, ρ₁, e.symm_apply_apply]] at hmem

end Skein

end Canon
