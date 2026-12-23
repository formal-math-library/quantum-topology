import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Core
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.HandleCode
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.SideValue

/-!
# Stabilising a side keeps its value

The bend of a stabilisation is moved off two transverse systems of the side. Their lifts, with
the rims of the two new discs, are systems of the stabilised side whose value is the
handle factor times the old one.

## Main results

* `CodeValue.IsSideValue.stabilise`.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon.CodeValue

universe u

/-- A map injective on the points of two transverse curves, and a local diffeomorphism there,
carries them to transverse curves. -/
private theorem isTransverse_of_map {F G : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 2) ∞ G]
    {γ δ : SimpleClosedCurve (𝓡 2) F} {γ' δ' : SimpleClosedCurve (𝓡 2) G} {f : F → G} {O : Set F}
    (hf : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x) (hi : InjOn f O)
    (hγ : γ.range ⊆ O) (hδ : δ.range ⊆ O) (eγ : ∀ t, γ' t = f (γ t)) (eδ : ∀ t, δ' t = f (δ t))
    (h : γ.IsTransverse δ) : γ'.IsTransverse δ' := by
  intro s t hst
  rw [eγ, eδ] at hst
  have he : γ s = δ t := hi (hγ (mem_range_self s)) (hδ (mem_range_self t)) hst
  have hl := hf _ (hγ (mem_range_self s))
  rw [velocity_of_map eγ (hl.mdifferentiableAt (by simp)),
    velocity_of_map eδ ((hf _ (hδ (mem_range_self t))).mdifferentiableAt (by simp)), ← he]
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡 2) (𝓡 2) f (γ s)
  show Submodule.span ℝ {L (γ.velocity s), L (δ.velocity t)} = ⊤
  rw [← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image, h s t he,
    Submodule.map_top]
  exact LinearMap.range_eq_top.2 (bijective_differential hl (by simp)).2

variable {k : Type u} [Field k] {E : CodeValue k}
  {M : ClosedOrientedManifold 3} {U V : Set M.carrier} {g : ℕ} {z : k}

/-- A stabilisation of a side has the number of the side, one genus up. -/
theorem IsSideValue.stabilise (h : IsSideValue E M U g z) (hst : IsStabilisationSet U V)
    {S' : ClosedOrientedManifold 2} [ConnectedSpace S'.carrier]
    {C' : S'.carrier × ℝ → M.carrier} (hC' : IsSideCollar C' V)
    (hC'o : IsOrientationPreserving (S'.orientation.prod ManifoldOrientation.real) M.orientation C')
    (v : CutVertex (g + 1) S'.carrier) : IsSideValue E M V (g + 1) z := by
  obtain ⟨S, C, x, y₀, hS, hC, hCo, hx, hy₀, y, w, ⟨f, σ, hf, hfr⟩, ht, hw, rfl⟩ := h
  have hy : BoundDisjointDiscsIn (closure U)ᶜ
      fun i => (fun p => C (p, 0)) '' (y.curve i).range := by
    obtain ⟨W, hW, hWd⟩ := (hC.boundDisjointDiscsIn_isotopy hf _).2 hy₀
    refine ⟨W ∘ σ.symm, fun i j hij => hW (σ.symm.injective.ne hij), fun i => ?_⟩
    have := hWd (σ.symm i)
    simp only [hfr, σ.apply_symm_apply] at this
    exact this
  obtain ⟨π₀, e, hh, B, a, b, H₀, hB, hV, haT, hbT, ⟨s₀, t₀, hst₀, hmeet, hind⟩, hdA, hdB⟩ :=
    hst.exists_bentOver hC
  -- the bend is moved off both systems
  obtain ⟨gm, -, hgm, hγ, -⟩ :=
    exists_moved_plane H₀.isLocalDiffeomorph_plane H₀.injective_plane B
      (Sum.elim x.curve y.curve) []
  set π := gm ∘ π₀
  have hxO : ∀ i, (x.curve i).range ⊆ bentOutside π B := fun i => hγ (.inl i)
  have hyO : ∀ i, (y.curve i).range ⊆ bentOutside π B := fun i => hγ (.inr i)
  have hgs : IsCompactlyIsotopicToId (𝓡 2) gm.symm := by
    obtain ⟨ψ, hψ, hl, -⟩ := hgm.isIsotopicToIdIn_univ.exists_inverse
    rw [show ⇑gm.symm = ψ from funext fun q => by
      conv_rhs => rw [← gm.apply_symm_apply q]
      exact (hl _).symm]
    exact hψ.isCompactlyIsotopicToId
  set C₁ : S.carrier × ℝ → M.carrier := fun q => C (gm.symm q.1, q.2)
  have hC₁ : IsSideCollar C₁ U := hC.comp_isotopy gm.symm
  have H₁ : IsBentOver C₁ U V π e hh B := H₀.comp_isotopy gm.symm
  have hC₁o : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real)
      M.orientation C₁ :=
    IsOrientationPreserving.comp (g := C) (f := Prod.map gm.symm id) hCo
      (IsOrientationPreserving.prodMap hgs.isOrientationPreserving (isOrientationPreserving_id _)
        (gm.symm.mdifferentiable (by simp)) mdifferentiable_id)
      (hC.isLocalDiffeomorph.mdifferentiable (by simp))
      ((gm.symm.contMDiff.prodMap contMDiff_id).mdifferentiable (by simp))
  -- the surface of the stabilised side
  obtain ⟨κ, hk, hki, hkd, hkr, hkin, hkout⟩ := H₁.exists_levelMap hC₁ hC'
  have K : IsLevelMap π hh B κ :=
    ⟨H₁.isLocalDiffeomorph_plane, H₁.injective_plane, H₁.isBentPlane, hk, hki, hkd, hkr⟩
  have hrel : ∀ p ∈ bentOutside π B, C' (outsideLift κ p, 0) = C₁ (p, 0) := fun p hp => by
    have hkp := K.apply_lift hp
    by_cases hr : C' (outsideLift κ p, 0) ∈ range e
    · obtain ⟨q, hq⟩ := hr
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hkin _ q hq.symm).symm.trans hkp)
      rw [← hq, show q = (q.1, 0) from Prod.ext rfl h2, H₁.plane, show π q.1 = p from h1]
    · rw [(hkout _ hr).1, hkp]
  -- the two curves of the bend
  have hfront : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier},
      c.range ⊆ e '' {q | hh q = 0 ∧ planeLineSq q < B} → c.range ⊆ frontier V := fun hc r hr => by
    obtain ⟨q, hq, rfl⟩ := hc hr
    exact ((H₁.mem_frontier_iff hV hC₁.isOpen).2 q).2 hq.1
  obtain ⟨a', ha'⟩ := hC'.exists_curve a (hfront haT)
  obtain ⟨b', hb'⟩ := hC'.exists_curve b (hfront hbT)
  have hab : a'.MeetsOnce b' := hC'.meetsOnce ha' hb' hst₀ hmeet hind
  have hcurve : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier} {c' : SimpleClosedCurve (𝓡 2) S'.carrier},
      c.range ⊆ e '' {q | hh q = 0 ∧ planeLineSq q < B} → (∀ t, C' (c' t, 0) = c t) →
      (∀ q ∈ c'.range, (κ q).1 ∉ bentOutside π B) ∧
        (∀ q ∈ e ⁻¹' c.range, planeLineSq q < B) ∧
        (fun q => C' (q, 0)) '' c'.range = e '' (e ⁻¹' c.range) := by
    intro c c' hc hc'
    refine ⟨?_, fun q hq => ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩ hO
      obtain ⟨q, ⟨-, hqB⟩, hqt⟩ := hc (mem_range_self t)
      have hkq : κ (c' t) = (π q.1, q.2) := hkin _ q ((hc' t).trans hqt.symm)
      refine hO ⟨q.1, show ‖q.1‖ ^ 2 ≤ B + 2 from ?_, (congrArg Prod.fst hkq).symm⟩
      simp only [planeLineSq] at hqB
      nlinarith [sq_nonneg q.2]
    · obtain ⟨r, hr, hrq⟩ := hc hq
      exact H₁.injective hrq ▸ hr.2
    · rw [image_preimage_eq_of_subset (hc.trans (image_subset_range _ _)), SimpleClosedCurve.range,
        SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext hc')
  obtain ⟨ha₁, ha₃, ha₂⟩ := hcurve haT ha'
  obtain ⟨hb₁, hb₃, hb₂⟩ := hcurve hbT hb'
  have hba : b'.MeetsOnce a' :=
    ⟨fun u u' huu => Set.pair_comm (a'.velocity u') (b'.velocity u) ▸ hab.1 u' u huu.symm,
      by rw [inter_comm]; exact hab.2⟩
  obtain ⟨x', hx0, hxs⟩ := K.exists_cutVertex hB S'.orientation v hxO ha₁ hb₁ hab
  obtain ⟨y', hy0, hys⟩ := K.exists_cutVertex hB S'.orientation v hyO hb₁ ha₁ hba
  have hxr : ∀ i : Fin g, (x'.curve i.succ).range = outsideLift κ '' (x.curve i).range :=
    fun i => (congrArg Set.range (hxs i)).trans (range_comp _ _)
  have hyr : ∀ i : Fin g, (y'.curve i.succ).range = outsideLift κ '' (y.curve i).range :=
    fun i => (congrArg Set.range (hys i)).trans (range_comp _ _)
  have hmiss : ∀ {q : SimpleClosedCurve (𝓡 2) S'.carrier} {T : Set S.carrier},
      (∀ r ∈ q.range, (κ r).1 ∉ bentOutside π B) → T ⊆ bentOutside π B →
      Disjoint q.range (outsideLift κ '' T) := fun hq hT => disjoint_left.2 <| by
    rintro _ hr ⟨r, hrT, rfl⟩
    exact hq _ hr (by rw [K.apply_lift (hT hrT)]; exact hT hrT)
  have hl : ∀ p ∈ bentOutside π B, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (outsideLift κ) p :=
    fun p hp => K.isLocalDiffeomorphAt_lift hp
  have hC₁eq : (fun p => C₁ (p, 0)) = (fun p => C (p, 0)) ∘ gm.symm := rfl
  refine ⟨S', C', x', y', inferInstance, hC', hC'o, ?_, ?_,
    y', E.handleFactor * w, .refl y', fun i j => ?_, ?_, ?_⟩
  · refine Eq.subst (motive := BoundDisjointDiscsIn V) (funext fun i => ?_)
      ((H₁.boundDisjointDiscsIn_cons hC₁ hxO ha₃).1 ?_ hdA)
    · cases i using Fin.cases with
      | zero => rw [Fin.cons_zero, hx0, ha₂]
      | succ i => rw [Fin.cons_succ, hxr, image_image, image_congr fun p hp => hrel p (hxO i hp)]
    · simp only [hC₁eq, image_comp]
      exact (hC.boundDisjointDiscsIn_isotopy hgs _).1 hx
  · refine Eq.subst (motive := BoundDisjointDiscsIn (closure V)ᶜ) (funext fun i => ?_)
      ((H₁.boundDisjointDiscsIn_cons hC₁ hyO hb₃).2 ?_ hdB)
    · cases i using Fin.cases with
      | zero => rw [Fin.cons_zero, hy0, hb₂]
      | succ i => rw [Fin.cons_succ, hyr, image_image, image_congr fun p hp => hrel p (hyO i hp)]
    · simp only [hC₁eq, image_comp]
      exact (hC.boundDisjointDiscsIn_isotopy hgs _).2 hy
  · cases i using Fin.cases <;> cases j using Fin.cases
    · rw [hx0, hy0]; exact hab.1
    · rename_i j
      intro u u' e'
      have hd : Disjoint (x'.curve j.succ).range (y'.curve 0).range := by
        rw [hxr, hy0]; exact (hmiss hb₁ (hxO j)).symm
      exact absurd (⟨u', e'.symm⟩ : (x'.curve j.succ).toFun u ∈ (y'.curve 0).range)
        (disjoint_left.1 hd (mem_range_self u))
    · rename_i i
      intro u u' e'
      have hd : Disjoint (x'.curve 0).range (y'.curve i.succ).range := by
        rw [hyr, hx0]; exact hmiss ha₁ (hyO i)
      exact absurd (⟨u', e'.symm⟩ : (x'.curve 0).toFun u ∈ (y'.curve i.succ).range)
        (disjoint_left.1 hd (mem_range_self u))
    · exact isTransverse_of_map hl K.injOn_lift (hxO _) (hyO _) (fun t => congrFun (hxs _) t)
        (fun t => congrFun (hys _) t) (ht _ _)
  · have hsub : (⋃ j, (x.curve j).range) ∪ ⋃ i, (y.curve i).range ⊆ bentOutside π B :=
      union_subset (iUnion_subset hxO) (iUnion_subset hyO)
    have hlift : IsCurveValue E S'.orientation (fun j : Fin g => x'.curve j.succ)
        (fun i : Fin g => y'.curve i.succ) w :=
      hw.of_map (fun j t => congrFun (hxs j) t) (fun i t => congrFun (hys i) t)
        (K.injOn_lift.mono hsub) (fun p hp => (hl p (hsub hp)).mdifferentiableAt (by simp))
        fun p hp => K.preservesOrientationAt_lift H₁ hC₁ hC' hC₁o hC'o hrel (hsub hp)
    have := hlift.cons_meetsOnce hab (fun i => hyr i ▸ hmiss ha₁ (hyO i))
      (fun j => (hxr j ▸ hmiss hb₁ (hxO j)).symm)
    rw [← hx0, ← hy0] at this
    exact (Fin.cons_self_tail x'.curve) ▸ (Fin.cons_self_tail y'.curve) ▸ this
  · have hne : E.handleFactor ≠ 0 := E.handleFactor_ne_zero
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel_left₀ hne]

end Canon.CodeValue

end
