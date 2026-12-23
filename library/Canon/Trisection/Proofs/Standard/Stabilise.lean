/-
A bend of a side with two cut systems and further curves.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Core
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Trisection.Proofs.Standard.Bands
import Canon.Trisection.Proofs.Standard.BendStabilisation
import Canon.Trisection.Proofs.Standard.PlaneMove

/-!
# A bend with its cut systems, carrying curves along

A bend of a side of a splitting is a side of a splitting one genus up.  The curves of two cut
systems of the first surface bounding discs on either side, and finitely many further curves, are
moved off the bend and lifted to the new surface; the systems are completed by the two curves of
the bend.  One diffeomorphism of the manifold isotopic to the identity carries the collar over
the old curves exactly to the new collar over the lifted ones.

## Main definitions and results

* `HandleCalculus.Standard.IsBendLift`: the lift.
* `HandleCalculus.Standard.exists_bendLift`: a bend has one.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Bridge.Stable

section Lift

variable {S S' : ClosedOrientedManifold 2} {M : ClosedOrientedManifold 3} {g : ℕ}

/-- The systems `x'`, `y'` are the lifts along `f` of the systems `x`, `y`, completed by a pair of
curves meeting once, and a positive diffeomorphism carries the collar `C` over the set `O` to the
collar `C'`. -/
structure IsBendLift (C : S.carrier × ℝ → M.carrier) (C' : S'.carrier × ℝ → M.carrier)
    (x y : CutVertex g S.carrier) (x' y' : CutVertex (g + 1) S'.carrier)
    (f : S.carrier → S'.carrier) (O : Set S.carrier) : Prop where
  /-- The set lifted is open. -/
  isOpen : IsOpen O
  /-- It contains the first system. -/
  left_subset : ∀ i, (x.curve i).range ⊆ O
  /-- It contains the second system. -/
  right_subset : ∀ i, (y.curve i).range ⊆ O
  /-- The lift is injective there. -/
  injOn : InjOn f O
  /-- The lift is a local diffeomorphism there. -/
  isLocalDiffeomorphAt : ∀ p ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f p
  /-- The lift keeps the orientation. -/
  preservesOrientationAt : ∀ p ∈ O, PreservesOrientationAt S.orientation S'.orientation f p
  /-- The first new curves meet once. -/
  meetsOnce : (x'.curve 0).MeetsOnce (y'.curve 0)
  /-- The new curve of the first system is off the lift. -/
  left_disjoint : Disjoint (x'.curve 0).range (f '' O)
  /-- The new curve of the second system is off the lift. -/
  right_disjoint : Disjoint (y'.curve 0).range (f '' O)
  /-- The other curves of the first system are lifted. -/
  left_succ : ∀ i t, x'.curve i.succ t = f (x.curve i t)
  /-- The other curves of the second system are lifted. -/
  right_succ : ∀ i t, y'.curve i.succ t = f (y.curve i t)
  /-- The collars over the lifted set correspond. -/
  exists_carry : ∃ D : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
    IsOrientationPreserving M.orientation M.orientation D ∧
      ∀ p ∈ O, ∀ t, |t| ≤ 1 → D (C (p, t)) = C' (f p, t)

variable {C : S.carrier × ℝ → M.carrier} {C' : S'.carrier × ℝ → M.carrier}
  {x y : CutVertex g S.carrier} {x' y' : CutVertex (g + 1) S'.carrier} {f : S.carrier → S'.carrier}
  {O : Set S.carrier}

/-- The lift of a curve in the set. -/
theorem IsBendLift.exists_curve (h : IsBendLift C C' x y x' y' f O)
    (γ : SimpleClosedCurve (𝓡 2) S.carrier) (hγ : γ.range ⊆ O) :
    ∃ γ' : SimpleClosedCurve (𝓡 2) S'.carrier, ∀ t, γ' t = f (γ t) := by
  have hmem : ∀ t, γ t ∈ O := fun t => hγ (mem_range_self t)
  refine ⟨{ toFun := f ∘ γ.toFun
            contMDiff_toFun := fun t =>
              (h.isLocalDiffeomorphAt _ (hmem t)).contMDiffAt.comp t (γ.contMDiff_toFun t)
            periodic := fun t => congrArg f (γ.periodic t)
            injective_mod := fun s t e => γ.injective_mod s t (h.injOn (hmem s) (hmem t) e)
            immersion := fun t h0 => γ.immersion t
              ((bijective_differential (h.isLocalDiffeomorphAt _ (hmem t)) (by simp)).1 ?_) },
    fun _ => rfl⟩
  rw [mfderiv_comp t ((h.isLocalDiffeomorphAt _ (hmem t)).mdifferentiableAt (by simp))
    (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h0
  exact h0.trans (map_zero _).symm

/-- The carrying diffeomorphism carries the framed curves in the set. -/
theorem IsBendLift.exists_carry_band (h : IsBendLift C C' x y x' y' f O)
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
    (hC' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C') :
    ∃ D : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving M.orientation M.orientation D ∧
        ∀ γ : ℝ → S.carrier, range γ ⊆ O → ∀ t,
          tangentMap (𝓡 3) (𝓡 3) D (surfaceBand C γ t) = surfaceBand C' (f ∘ γ) t := by
  obtain ⟨D, hD, hDC⟩ := h.exists_carry
  refine ⟨D, hD, fun γ hγ t => tangentMap_surfaceBand (hC.mdifferentiable (by simp))
    (hC'.mdifferentiable (by simp)) (D.mdifferentiable (by simp))
    (fun u => (h.isLocalDiffeomorphAt _ (hγ (mem_range_self u))).mdifferentiableAt (by simp))
    (fun u => ?_) t⟩
  filter_upwards [(h.isOpen.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))).mem_nhds
    (show (γ u, (0 : ℝ)) ∈ O ×ˢ Ioo (-1 : ℝ) 1 from
      ⟨hγ (mem_range_self u), by norm_num⟩)] with z hz
  exact hDC z.1 hz.1 z.2 (abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩)

end Lift

section Straightened

variable {F F' : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [TopologicalSpace F']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  [IsManifold (𝓡 2) ∞ F'] {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {π : EuclideanSpace ℝ (Fin 2) → F}
  {h : PlaneLine → ℝ} {B : ℝ} {C₁ : F × ℝ → X} {U : Set X}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The product of a plane with the line is a local diffeomorphism. -/
theorem isLocalDiffeomorph_planeProduct
    (hπ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π) (hi : Injective π) :
    IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (fun z : PlaneLine => (π z.1, z.2)) := fun z => by
  refine isLocalDiffeomorphAt_of_injOn isOpen_univ
    ((hπ.contMDiff.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff).contMDiffOn
    (fun a _ b _ hab => Prod.ext (hi (Prod.ext_iff.1 hab).1)
      (show a.2 = b.2 from (Prod.ext_iff.1 hab).2)) (fun w _ => ?_) (mem_univ z)
  rw [show mfderiv 𝓘(ℝ, PlaneLine) ((𝓡 2).prod 𝓘(ℝ)) (fun z : PlaneLine => (π z.1, z.2)) w = _
    from (((hπ.mdifferentiable (by simp) w.1).hasMFDerivAt.comp w
      (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).hasMFDerivAt).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := w)).hasMFDerivAt).mfderiv]
  exact Bijective.prodMap (bijective_differential (hπ w.1) (by simp)) bijective_id

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] [IsManifold (𝓡 2) ∞ F'] [T2Space X] in
/-- A move of a side which straightens the copy of a bend carries the bent side to the straight
bent side. -/
theorem image_eq_bentSide {V : Set X} {e e₀ : PlaneLine → X}
    (H₁ : IsBentOver C₁ U V π e h B) (H₂ : IsBentOver C₁ U (bentSide U e₀ h B) π e₀ h B)
    {H : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X} (hU : H '' U = U)
    (he : ∀ z, planeLineSq z ≤ B → H (e z) = e₀ z) : H '' V = bentSide U e₀ h B := by
  have hmem : ∀ x, H x ∈ U ↔ x ∈ U := fun x => by
    conv_lhs => rw [← hU]
    exact H.injective.mem_set_image
  have hiff : ∀ x, H x ∈ bentSide U e₀ h B ↔ x ∈ V := fun x => by
    by_cases hx : ∃ z, planeLineSq z ≤ B ∧ x = e z
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [he z hz, H₂.mem_bent, H₁.mem_bent]
    · push Not at hx
      rw [H₁.eqOff x hx, H₂.eqOff (H x) fun z hz e' => hx z hz (H.injective
        (e'.trans (he z hz).symm)), hmem]
  ext y
  obtain ⟨x, rfl⟩ := H.surjective y
  exact H.injective.mem_set_image.trans (hiff x).symm

omit [T2Space X] in
/-- A parametrised bent level gives a collar of the straight bent side which is the product over
the outside. -/
theorem exists_collar_bentSide {V₀ : Set X} {e₀ : PlaneLine → X} {C' : F' × ℝ → X}
    (H₂ : IsBentOver C₁ U V₀ π e₀ h B) (hC : IsSideCollar C₁ U) (hC' : IsSideCollar C' V₀)
    {k : F' → F × ℝ} (K : IsLevelMap π h B k) (hlevel : ∀ q, C₁ (k q) = C' (q, 0))
    (he₀ : ∀ z : PlaneLine, e₀ z = C₁ (π z.1, z.2)) :
    ∃ J : F' × ℝ → F × ℝ, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ J ∧
      (∀ q, J (q, 0) = k q) ∧
      (∀ q, (k q).1 ∈ bentOutside π B → ∀ t, J (q, t) = ((k q).1, t)) ∧
      IsSideCollar (C₁ ∘ J) V₀ := by
  have hi := K.injective_plane
  have hk0 : ∀ q, bentLevel π h (k q) = 0 := fun q => K.range_eq.le (mem_range_self q)
  obtain ⟨J, hJl, hJi, hJ0, hJout, hJcross⟩ := K.isBentPlane.exists_bentCollar
    K.isLocalDiffeomorph_plane hi K.contMDiff K.injective K.immersion hk0
  have hsign : ∀ y : F × ℝ, C₁ y ∈ V₀ ↔ bentLevel π h y < 0 := by
    rintro ⟨p, t⟩
    by_cases hp : p ∈ range π
    · obtain ⟨u, rfl⟩ := hp
      rw [show C₁ (π u, t) = e₀ (u, t) from (he₀ (u, t)).symm, H₂.mem_bent]
      exact iff_of_eq (congrArg (· < (0 : ℝ)) (bentLevel_plane hi (u, t)).symm)
    · rw [H₂.eqOff _ fun z _ e' => hp ⟨z.1, (Prod.ext_iff.1 (hC.injective
        (e'.trans (he₀ z)))).1.symm⟩, hC.mem_iff]
      simp [bentLevel, hp]
  refine ⟨J, hJl, hJ0, fun q hq => hJout q (notMem_bendDisc_of_mem_bentOutside hq),
    ⟨fun z => (hJl z).comp _ _ (hC.isLocalDiffeomorph _), hC.injective.comp hJi, fun q t => ?_,
      hC'.isOpen, ?_⟩⟩
  · rw [comp_apply, hsign]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact iff_of_true (neg_neg t ▸ (hJcross q (-t) (by linarith)).2) ht
    · exact iff_of_false (by simp [hJ0, hk0]) (lt_irrefl _)
    · exact iff_of_false (not_lt.2 (hJcross q t ht).1.le) (not_lt.2 ht.le)
  · rw [hC'.frontier_eq]
    refine image_congr ?_
    rintro ⟨q, t⟩ ⟨-, rfl : t = 0⟩
    rw [comp_apply, hJ0, hlevel]

end Straightened

variable {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]

/-- A bend of the side of a node with a positive collar, two cut systems bounding discs and
further curves, has a lift to a node of the next genus. -/
theorem exists_bendLift {g : ℕ} {N : SplittingNode M} (hg : N.genus = g) {U V : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) (hb : IsBend U V) {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] {C : S.carrier × ℝ → M.carrier} (hC : IsSideCollar C U)
    (hCo : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real) M.orientation C)
    (x y : CutVertex g S.carrier)
    (hx : ∀ i, BoundsSmoothDiscIn U ((fun p => C (p, 0)) '' (x.curve i).range))
    (hy : ∀ i, BoundsSmoothDiscIn (closure U)ᶜ ((fun p => C (p, 0)) '' (y.curve i).range))
    {ι : Type*} [Finite ι] (γ : ι → SimpleClosedCurve (𝓡 2) S.carrier) :
    ∃ (N' : SplittingNode M) (S' : ClosedOrientedManifold 2) (C' : S'.carrier × ℝ → M.carrier)
      (x' y' : CutVertex (g + 1) S'.carrier) (f : S.carrier → S'.carrier) (O : Set S.carrier),
      N'.genus = g + 1 ∧ IsFlowMovable 3 N'.middle.lowSide V ∧ ConnectedSpace S'.carrier ∧
      IsSideCollar C' V ∧
      IsOrientationPreserving (S'.orientation.prod ManifoldOrientation.real) M.orientation C' ∧
      (∀ i, BoundsSmoothDiscIn V ((fun p => C' (p, 0)) '' (x'.curve i).range)) ∧
      (∀ i, BoundsSmoothDiscIn (closure V)ᶜ ((fun p => C' (p, 0)) '' (y'.curve i).range)) ∧
      IsBendLift C C' x y x' y' f O ∧ ∀ i, (γ i).range ⊆ O := by
  classical
  -- the node of the bent side
  obtain ⟨N', hg', hm⟩ := hb.exists_node hU
  obtain ⟨Θ, hΘ, hΘV⟩ := exists_move_of_isFlowMovable hm
  set S' := N'.middle.surface
  have : ConnectedSpace S'.carrier := N'.middle.connectedSpace
  have hΘi : IsCompactlyIsotopicToId (𝓡 3) Θ.symm := by
    obtain ⟨ψ, hψ, hl, -⟩ := hΘ.isIsotopicToIdIn_univ.exists_inverse
    rw [show ⇑Θ.symm = ψ from funext fun q => by
      conv_rhs => rw [← Θ.apply_symm_apply q]
      exact (hl _).symm]
    exact hψ.isCompactlyIsotopicToId
  set CV : S'.carrier × ℝ → M.carrier := Θ.symm ∘ N'.middle.collar
  have hCV : IsSideCollar CV V := by
    have := N'.middle.isSideCollar.image Θ.symm
    rwa [← hΘV, ← image_comp, show ⇑Θ.symm ∘ ⇑Θ = id from funext Θ.symm_apply_apply,
      image_id] at this
  have hmidl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ N'.middle.collar :=
    N'.middle.isLocalDiffeomorph
  have hCVo : IsOrientationPreserving (S'.orientation.prod ManifoldOrientation.real)
      M.orientation CV :=
    IsOrientationPreserving.comp (g := Θ.symm) (f := N'.middle.collar)
      hΘi.isOrientationPreserving N'.middle.preservesOrientation
      (Θ.symm.mdifferentiable (by simp)) (hmidl.mdifferentiable (by simp))
  obtain ⟨v⟩ : Nonempty (CutVertex (g + 1) S'.carrier) := by
    obtain ⟨Bs⟩ := N'.middle.nonempty_saddleBands
    exact ⟨Bs.cutVertex (Finset.equivFinOfCardEq (hg'.trans (congrArg (· + 1) hg))).symm⟩
  -- the bend over a plane moved off the curves
  obtain ⟨π₀, e, h, B, a, b, H₀, hB, hV, haT, hbT, ⟨s₀, t₀, hst₀, hmeet, hind⟩, hdA, hdB⟩ :=
    (isStabilisationSet_of_isBend hb hCV).exists_bentOver hC
  obtain ⟨gm, -, hgm, hγ, -⟩ :=
    exists_moved_plane H₀.isLocalDiffeomorph_plane H₀.injective_plane B
      (Sum.elim (Sum.elim x.curve y.curve) γ) []
  set π := gm ∘ π₀
  set O := bentOutside π B
  have hxO : ∀ i, (x.curve i).range ⊆ O := fun i => hγ (.inl (.inl i))
  have hyO : ∀ i, (y.curve i).range ⊆ O := fun i => hγ (.inl (.inr i))
  have hgs : IsCompactlyIsotopicToId (𝓡 2) gm.symm := by
    obtain ⟨ψ, hψ, hl, -⟩ := hgm.isIsotopicToIdIn_univ.exists_inverse
    rw [show ⇑gm.symm = ψ from funext fun q => by
      conv_rhs => rw [← gm.apply_symm_apply q]
      exact (hl _).symm]
    exact hψ.isCompactlyIsotopicToId
  set C₁ : S.carrier × ℝ → M.carrier := fun z => C (gm.symm z.1, z.2)
  have hC₁ : IsSideCollar C₁ U := hC.comp_isotopy gm.symm
  have H₁ : IsBentOver C₁ U V π e h B := H₀.comp_isotopy gm.symm
  have hC₁o : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real)
      M.orientation C₁ :=
    IsOrientationPreserving.comp (g := C) (f := Prod.map gm.symm id) hCo
      (IsOrientationPreserving.prodMap hgs.isOrientationPreserving (isOrientationPreserving_id _)
        (gm.symm.mdifferentiable (by simp)) mdifferentiable_id)
      (hC.isLocalDiffeomorph.mdifferentiable (by simp))
      ((gm.symm.contMDiff.prodMap contMDiff_id).mdifferentiable (by simp))
  -- the copy straightened into the collar
  set e₀ : PlaneLine → M.carrier := fun z => C₁ (π z.1, z.2)
  have he₀ : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e₀ := fun z =>
    (isLocalDiffeomorph_planeProduct H₁.isLocalDiffeomorph_plane H₁.injective_plane z).comp _ _
      (hC₁.isLocalDiffeomorph _)
  have he₀i : Injective e₀ := fun u w huw => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hC₁.injective huw)
    exact Prod.ext (H₁.injective_plane h1) h2
  have hU₀ : ∀ z, e₀ z ∈ U ↔ z.2 < 0 := fun z => hC₁.mem_iff _ _
  obtain ⟨H, ⟨hHi, hHU⟩, hHe⟩ := exists_planeMove H₁.isLocalDiffeomorph H₁.injective he₀ he₀i
    H₁.mem_iff hU₀ H₁.plane B
  set V₀ := bentSide U e₀ h B
  have H₂ : IsBentOver C₁ U V₀ π e₀ h B :=
    .of_bentSide H₁.isLocalDiffeomorph_plane H₁.injective_plane he₀ he₀i (fun _ => rfl)
      H₁.isBentPlane hU₀
  have hHV : H '' V = V₀ := image_eq_bentSide H₁ H₂ hHU hHe
  have hV₀ : IsOpen V₀ :=
    IsBentOver.isOpen_bentSide he₀ hC₁.isOpen H₁.isBentPlane.contDiff.continuous
  set CV₀ : S'.carrier × ℝ → M.carrier := H ∘ CV
  have hCV₀ : IsSideCollar CV₀ V₀ := hHV ▸ hCV.image H
  have hCV₀o : IsOrientationPreserving (S'.orientation.prod ManifoldOrientation.real)
      M.orientation CV₀ :=
    IsOrientationPreserving.comp (g := H) (f := CV) hHi.isOrientationPreserving hCVo
      (H.mdifferentiable (by simp)) (hCV.isLocalDiffeomorph.mdifferentiable (by simp))
  -- the bent level and its collar, a product with the old one over the outside
  obtain ⟨k, hk, hki, hkd, hkr, hkin, hkout⟩ := H₂.exists_levelMap hC₁ hCV₀
  have K : IsLevelMap π h B k :=
    ⟨H₂.isLocalDiffeomorph_plane, H₂.injective_plane, H₂.isBentPlane, hk, hki, hkd, hkr⟩
  have hlevel : ∀ q, C₁ (k q) = CV₀ (q, 0) := fun q => by
    by_cases hr : CV₀ (q, 0) ∈ range e₀
    · obtain ⟨z, hz⟩ := hr
      rw [hkin q z hz.symm, ← hz]
    · exact ((hkout q hr).1).symm
  obtain ⟨J, hJ, hJ0, hJout, hside⟩ := exists_collar_bentSide H₂ hC₁ hCV₀ K hlevel fun _ => rfl
  have hrel : ∀ p ∈ O, CV₀ (outsideLift k p, 0) = C₁ (p, 0) := fun p hp => by
    rw [← hlevel, K.apply_lift hp]
  have hι := fun p hp => K.preservesOrientationAt_lift H₂ hC₁ hCV₀ hC₁o hCV₀o hrel (p := p) hp
  obtain ⟨-, p₀, hp₀, -⟩ := K.isPreconnected_compl_lift hB isClosed_empty (empty_subset _)
    (by rw [compl_empty]; exact isPreconnected_univ)
  set CJ : S'.carrier × ℝ → M.carrier := C₁ ∘ J
  have hCJo : IsOrientationPreserving (S'.orientation.prod ManifoldOrientation.real)
      M.orientation CJ :=
    IsOrientationPreserving.comp (g := C₁) (f := J) hC₁o
      (K.isOrientationPreserving_collar hι hJ hJout hp₀)
      (hC₁.isLocalDiffeomorph.mdifferentiable (by simp)) (hJ.mdifferentiable (by simp))
  have hHs : IsCompactlyIsotopicToId (𝓡 3) H.symm :=
    (Bends.IsSideMove.symm ⟨hHi, hHU⟩).1
  have hHsV : H.symm '' V₀ = V := by
    rw [← hHV, ← image_comp, show ⇑H.symm ∘ ⇑H = id from funext H.symm_apply_apply, image_id]
  set C' : S'.carrier × ℝ → M.carrier := H.symm ∘ CJ
  have hC' : IsSideCollar C' V := hHsV ▸ hside.image H.symm
  have hC'o : IsOrientationPreserving (S'.orientation.prod ManifoldOrientation.real)
      M.orientation C' :=
    IsOrientationPreserving.comp (g := H.symm) (f := CJ) hHs.isOrientationPreserving hCJo
      (H.symm.mdifferentiable (by simp)) (hside.isLocalDiffeomorph.mdifferentiable (by simp))
  have hC'0 : ∀ q, C' (q, 0) = CV (q, 0) := fun q => by
    show H.symm (C₁ (J (q, 0))) = _
    rw [hJ0, hlevel]
    exact H.symm_apply_apply _
  -- the two curves of the bend
  have hfront : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier},
      c.range ⊆ e '' {z | h z = 0 ∧ planeLineSq z < B} → c.range ⊆ frontier V := fun hc r hr => by
    obtain ⟨z, hz, rfl⟩ := hc hr
    exact ((H₁.mem_frontier_iff hV hC₁.isOpen).2 z).2 hz.1
  obtain ⟨a', ha'⟩ := hCV.exists_curve a (hfront haT)
  obtain ⟨b', hb'⟩ := hCV.exists_curve b (hfront hbT)
  have hab : a'.MeetsOnce b' := hCV.meetsOnce ha' hb' hst₀ hmeet hind
  have hcurve : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier}
      {c' : SimpleClosedCurve (𝓡 2) S'.carrier},
      c.range ⊆ e '' {z | h z = 0 ∧ planeLineSq z < B} → (∀ t, CV (c' t, 0) = c t) →
      (∀ q ∈ c'.range, (k q).1 ∉ O) ∧
        (fun q => C' (q, 0)) '' c'.range = e '' (e ⁻¹' c.range) := by
    intro c c' hc hc'
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, rfl⟩ hO
      obtain ⟨z, ⟨-, hzB⟩, hzt⟩ := hc (mem_range_self t)
      have hkz : k (c' t) = (π z.1, z.2) := hkin _ z (by
        show H (CV (c' t, 0)) = e₀ z
        rw [hc', ← hHe z hzB.le]
        exact congrArg H hzt.symm)
      refine hO ⟨z.1, show ‖z.1‖ ^ 2 ≤ B + 2 from ?_, (congrArg Prod.fst hkz).symm⟩
      simp only [planeLineSq] at hzB
      nlinarith [sq_nonneg z.2]
    · rw [image_preimage_eq_of_subset (hc.trans (image_subset_range _ _)), SimpleClosedCurve.range,
        SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext fun t => (hC'0 _).trans (hc' t))
  obtain ⟨ha₁, ha₂⟩ := hcurve haT ha'
  obtain ⟨hb₁, hb₂⟩ := hcurve hbT hb'
  have hba : b'.MeetsOnce a' :=
    ⟨fun u u' huu => Set.pair_comm (a'.velocity u') (b'.velocity u) ▸ hab.1 u' u huu.symm,
      by rw [inter_comm]; exact hab.2⟩
  obtain ⟨x', hx0, hxs⟩ := K.exists_cutVertex hB S'.orientation v hxO ha₁ hb₁ hab
  obtain ⟨y', hy0, hys⟩ := K.exists_cutVertex hB S'.orientation v hyO hb₁ ha₁ hba
  have hmiss : ∀ {c : SimpleClosedCurve (𝓡 2) S'.carrier}, (∀ q ∈ c.range, (k q).1 ∉ O) →
      Disjoint c.range (outsideLift k '' O) := fun hc => disjoint_left.2 <| by
    rintro _ hr ⟨r, hrO, rfl⟩
    exact hc _ hr (by rw [K.apply_lift hrO]; exact hrO)
  have hold : ∀ (W W₀ : Set M.carrier) {c' : SimpleClosedCurve (𝓡 2) S'.carrier}
      {c : SimpleClosedCurve (𝓡 2) S.carrier}, H.symm '' W₀ = W → c.range ⊆ O →
      c'.range = outsideLift k '' c.range →
      BoundsSmoothDiscIn W₀ ((fun p => C₁ (p, 0)) '' c.range) →
      BoundsSmoothDiscIn W ((fun q => C' (q, 0)) '' c'.range) := fun W W₀ c' c hW hc he hd => by
    have := hd.image_of_isLocalDiffeomorph H.symm.isLocalDiffeomorph H.symm.injective
    rw [hW, image_image] at this
    rw [he, image_image, image_congr fun p hp => ?_]
    · exact this
    show H.symm (C₁ (J (outsideLift k p, 0))) = _
    rw [hJ0, K.apply_lift (hc hp)]
  have hxr : ∀ i : Fin g, (x'.curve i.succ).range = outsideLift k '' (x.curve i).range :=
    fun i => (congrArg Set.range (hxs i)).trans (range_comp _ _)
  have hyr : ∀ i : Fin g, (y'.curve i.succ).range = outsideLift k '' (y.curve i).range :=
    fun i => (congrArg Set.range (hys i)).trans (range_comp _ _)
  have hC₁eq : (fun p => C₁ (p, 0)) = (fun p => C (p, 0)) ∘ gm.symm := rfl
  have hHc : H.symm '' (closure V₀)ᶜ = (closure V)ᶜ := by
    refine (image_compl_eq H.symm.bijective).trans ?_
    exact congrArg (fun s => sᶜ) ((H.symm.toHomeomorph.image_closure V₀).trans
      (congrArg closure hHsV))
  have hTB : ∀ {c : SimpleClosedCurve (𝓡 3) M.carrier},
      c.range ⊆ e '' {z | h z = 0 ∧ planeLineSq z < B} → ∀ z ∈ e ⁻¹' c.range, planeLineSq z < B :=
    fun hc z hz => by
      obtain ⟨w, hw, hwz⟩ := hc hz
      exact H₁.injective hwz ▸ hw.2
  refine ⟨N', S', C', x', y', outsideLift k, O, hg'.trans (congrArg (· + 1) hg), hm.symm,
    inferInstance, hC', hC'o, fun i => ?_, fun i => ?_,
    ⟨IsLevelMap.isOpen_bentOutside K.isLocalDiffeomorph_plane.contMDiff.continuous B, hxO, hyO,
      K.injOn_lift, fun p hp => K.isLocalDiffeomorphAt_lift hp, hι, by rw [hx0, hy0]; exact hab,
      by rw [hx0]; exact hmiss ha₁, by rw [hy0]; exact hmiss hb₁, fun i t => congrFun (hxs i) t,
      fun i t => congrFun (hys i) t, ?_⟩, fun i => hγ (.inr i)⟩
  · cases i using Fin.cases with
    | zero =>
      rw [hx0, ha₂]
      exact hdA.image H₁.isLocalDiffeomorph H₁.injective fun z hz => (H₁.mem_bent z).2 hz.1
    | succ i =>
      refine hold V V₀ hHsV (hxO i) (hxr i) ?_
      have h1 : BoundsSmoothDiscIn U ((fun p => C₁ (p, 0)) '' (x.curve i).range) := by
        rw [hC₁eq, image_comp]
        exact (hC.boundsDiscIn_isotopy hgs _).1 (hx i)
      exact ((H₂.boundDisjointDiscsIn_cons hC₁ (fun _ => hxO i) (hTB haT)).1
        h1.boundDisjointDiscsIn hdA).boundsDiscIn 1
  · cases i using Fin.cases with
    | zero =>
      rw [hy0, hb₂]
      refine hdB.image H₁.isLocalDiffeomorph H₁.injective fun z hz => ?_
      rw [mem_compl_iff, H₁.mem_closure_iff, not_le]
      exact hz.1
    | succ i =>
      refine hold _ (closure V₀)ᶜ hHc (hyO i) (hyr i) ?_
      have h1 : BoundsSmoothDiscIn (closure U)ᶜ ((fun p => C₁ (p, 0)) '' (y.curve i).range) := by
        rw [hC₁eq, image_comp]
        exact (hC.boundsDiscIn_isotopy hgs _).2 (hy i)
      exact ((H₂.boundDisjointDiscsIn_cons hC₁ (fun _ => hyO i) (hTB hbT)).2
        h1.boundDisjointDiscsIn hdB).boundsDiscIn 1
  · obtain ⟨D, hD, -, -, hDC⟩ := exists_bandExtension hC hgs
    refine ⟨D.trans H.symm, IsOrientationPreserving.comp (g := H.symm) (f := D)
      hHs.isOrientationPreserving hD.isOrientationPreserving (H.symm.mdifferentiable (by simp))
      (D.mdifferentiable (by simp)), fun p hp t ht => ?_⟩
    show H.symm (D (C (p, t))) = H.symm (C₁ (J (outsideLift k p, t)))
    rw [hDC p t ht, hJout _ (by rw [K.apply_lift hp]; exact hp), K.apply_lift hp]

end HandleCalculus.Standard

end
