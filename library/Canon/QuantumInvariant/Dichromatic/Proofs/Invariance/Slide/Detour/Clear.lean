import Canon.Lemmas.HandleCalculus.Proofs.Extension.Transplant
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingIsotopy
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Squeeze

/-!
# Clearing the site of a slide

A thickened square less a disc in a three-manifold, whose unit circle and horizontal axis at
`y = -3` carry given loops off the new cores of a surgery and off the point over infinity, is
freed of these by moving the gluing: first the cores are moved off a segment joining the line to
the circle by general position, then the square is squeezed onto the three curves.  Nothing near
the loops moves.

## Main results

* `HandleCalculus.Detour.exists_cleared_gluing`
-/

noncomputable section

open Set Filter Real Function
open scoped Manifold ContDiff Topology
open Canon (SphereThree toSphereThree ManifoldOrientation IsOrientationPreserving
  IsIsotopicToIdIn PreservesOrientationAt)

namespace HandleCalculus.Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

/-- The thickened square less a disc in which a slide takes place. -/
def slideRegion : Set Model :=
  {p | 1 / 4 < p.1.1 ^ 2 + p.1.2 ^ 2 ∧ |p.1.1| < 8 ∧ |p.1.2| < 8 ∧ |p.2| < 1}

/-- The region is open. -/
theorem isOpen_slideRegion : IsOpen slideRegion := by
  simp only [slideRegion, ofPred_and]
  exact (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt (by fun_prop)
    continuous_const).inter ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)))

/-- The squeeze happens in the region. -/
theorem squeezeRegion_subset : squeezeRegion ⊆ slideRegion := fun _ ⟨h0, h1, h2, h3⟩ =>
  ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The line and the circle on which the loops lie. -/
def siteAxes : Set Model := {p | p.2 = 0 ∧ (p.1.1 ^ 2 + p.1.2 ^ 2 = 1 ∨ p.1.2 = -3)}

/-- The coordinates of space read in the model. -/
def spaceModel : E3 ≃L[ℝ] Model :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((p 0, p 1), p 2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun P => WithLp.toLp 2 ![P.1.1, P.1.2, P.2]
      left_inv := fun p => by ext l; fin_cases l <;> rfl
      right_inv := fun _ => rfl }

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

omit [CompactSpace M] in
/-- A diffeomorphism which moves points in an embedded region only, and each of them no further
than over a segment in it from a fixed point, preserves orientations. -/
theorem isOrientationPreserving_of_segments (o : ManifoldOrientation (𝓡 3) M)
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Ψ : Model → M} {K : Set Model}
    (hΨ : ∀ p ∈ slideRegion, IsLocalDiffeomorphAt 𝓘(ℝ, Model) (𝓡 3) ∞ Ψ p)
    (hΨi : InjOn Ψ slideRegion) (hK : IsCompact K) (hKR : K ⊆ squeezeRegion)
    (hfix : ∀ y, y ∉ Ψ '' K → φ y = y) : IsOrientationPreserving o o φ := by
  have hcl : IsClosed (Ψ '' K) := (hK.image_of_continuousOn fun p hp =>
    (hΨ p (squeezeRegion_subset (hKR hp))).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hout : ∀ y, y ∉ Ψ '' K → PreservesOrientationAt o o φ y := fun y hy =>
    (Canon.preservesOrientationAt_id y).congr
      (eventually_of_mem (hcl.isOpen_compl.mem_nhds hy) hfix)
  intro y
  show PreservesOrientationAt o o φ y
  by_cases hy : y ∈ Ψ '' K
  swap
  · exact hout y hy
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨hs, hx, hyb, hz⟩ := hKR hp
  -- the vertical segment up to the height three quarters
  set S : Set Model := (fun t : ℝ => (p.1, t)) '' uIcc p.2 (3 / 4)
  have hSR : S ⊆ slideRegion := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    obtain ⟨a, b⟩ := abs_le.1 hz
    obtain ⟨t0, t1⟩ := ht
    show |t| < 1
    rw [abs_lt]
    constructor
    · linarith [le_min (show -(1 / 2 : ℝ) ≤ p.2 by linarith)
        (show -(1 / 2 : ℝ) ≤ 3 / 4 by norm_num)]
    · linarith [max_le (show p.2 ≤ 3 / 4 by linarith) (le_refl (3 / 4 : ℝ))]
  have hSc : IsPreconnected (Ψ '' S) :=
    (isPreconnected_uIcc.image _ (by fun_prop : Continuous fun t : ℝ => (p.1, t)).continuousOn).image
      _ fun q hq => (hΨ q (hSR hq)).contMDiffAt.continuousAt.continuousWithinAt
  have htop : Ψ (p.1, 3 / 4) ∉ Ψ '' K := fun ⟨q, hq, e⟩ => by
    have := hΨi (squeezeRegion_subset (hKR hq)) (hSR ⟨_, right_mem_uIcc, rfl⟩) e
    have h34 := (hKR hq).2.2.2
    rw [this] at h34
    norm_num at h34
  exact PreservesOrientationAt.of_isPreconnected hSc
    (fun y _ => (φ.contMDiff y).of_le (by simp))
    (fun y _ => Canon.bijective_differential (φ.isLocalDiffeomorph y) (by simp))
    (mem_image_of_mem Ψ (⟨_, right_mem_uIcc, rfl⟩ : (p.1, (3 / 4 : ℝ)) ∈ S)) (hout _ htop)
    (mem_image_of_mem Ψ ⟨p.2, left_mem_uIcc, rfl⟩)

variable {L : Canon.Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

omit [T2Space M] [CompactSpace M] in
/-- The points of the manifold over points of space off the link form an open set whose complement
is covered by the new cores and the point over infinity. -/
theorem isOpen_exterior (g : L.IsSurgeryGluing o τ ψ σ) :
    IsOpen ((ψ ∘ toSphereThree) '' L.imageᶜ) ∧
      ((ψ ∘ toSphereThree) '' L.imageᶜ)ᶜ ⊆ ⋃ l : Option (Fin L.numComponents),
        range fun t : ℝ => l.elim (ψ SphereThree.northPole) fun l => σ l (t, 0) := by
  refine ⟨isOpen_image_of_isLocalDiffeomorphAt L.isCompact_image.isClosed.isOpen_compl
    fun x hx => (Canon.isLocalDiffeomorphAt_toSphereThree x).comp (K := 𝓡 3) (P := M)
      (g.exterior_localDiffeomorph _ fun h =>
        hx (Canon.toSphereThree_injective.mem_set_image.1 h)), fun y hy => ?_⟩
  rcases g.cover y with ⟨z, hz, rfl⟩ | ⟨l, t, rfl⟩
  · by_cases hn : z = SphereThree.northPole
    · exact mem_iUnion.2 ⟨none, 0, by rw [hn]; rfl⟩
    obtain ⟨x, rfl⟩ : z ∈ range toSphereThree := by
      rw [Canon.range_toSphereThree]
      exact hn
    exact absurd ⟨x, fun hx => hz (mem_image_of_mem _ hx), rfl⟩ hy
  · exact mem_iUnion.2 ⟨some l, t, rfl⟩

/-- **Clearing the site.**  The gluing is moved, nowhere near the loops in `B`, so that the
square less a slightly smaller disc lies over space off the link. -/
theorem exists_cleared_gluing (g : L.IsSurgeryGluing o τ ψ σ) {Ψ : Model → M}
    (hΨ : ∀ p ∈ slideRegion, IsLocalDiffeomorphAt 𝓘(ℝ, Model) (𝓡 3) ∞ Ψ p)
    (hΨi : InjOn Ψ slideRegion) {B : Set M} (hB : IsCompact B)
    (hBext : B ⊆ (ψ ∘ toSphereThree) '' L.imageᶜ)
    (haxes : ∀ p ∈ slideRegion, Ψ p ∈ B ↔ p ∈ siteAxes) :
    ∃ (ψ' : SphereThree → M) (σ' : Fin L.numComponents → ℝ × ℂ → M) (η : ℝ),
      L.IsSurgeryGluing o τ ψ' σ' ∧ (∃ W, IsOpen W ∧ B ⊆ W ∧ ∀ z, ψ z ∈ W → ψ' z = ψ z) ∧
      0 < η ∧ η ≤ 1 / 4 ∧ ∀ p : Model, p.2 = 0 → 1 - η ≤ p.1.1 ^ 2 + p.1.2 ^ 2 → |p.1.1| ≤ 5 →
        |p.1.2| ≤ 5 → ∃ x, x ∉ L.image ∧ ψ' (toSphereThree x) = Ψ p := by
  set χ := ψ ∘ toSphereThree
  obtain ⟨hfree, hcov⟩ := isOpen_exterior g
  set C : Set M := (χ '' L.imageᶜ)ᶜ
  have hC : IsClosed C := hfree.isClosed_compl
  have hBC : Disjoint B C := disjoint_compl_right_iff_subset.2 hBext
  -- neighbourhoods of the loops
  obtain ⟨W₂, hW₂, hBW₂, hW₂C⟩ := normal_exists_closure_subset hB.isClosed hfree hBext
  obtain ⟨W₁, hW₁, hBW₁, hW₁₂⟩ := normal_exists_closure_subset hB.isClosed hW₂ hBW₂
  -- the segment below the circle
  set γ : Unit → ℝ → M := fun _ y => Ψ ((0, y), 0)
  have hγR : ∀ y ∈ Icc (-5 : ℝ) (-1), (((0, y), 0) : Model) ∈ slideRegion := fun y hy =>
    ⟨by nlinarith [hy.2], by norm_num, abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by norm_num⟩
  have hγs : ∀ u, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ u) (Icc (-5) (-1)) := fun _ y hy =>
    ((hΨ _ (hγR y hy)).contMDiffAt.comp y (ContDiff.contMDiff
      (f := fun t : ℝ => (((0, t), 0) : Model)) (by fun_prop) y)).contMDiffWithinAt
  set A := γ () '' Icc (-5) (-1) \ W₂
  have hA : IsCompact A := (isCompact_Icc.image_of_continuousOn (hγs ()).continuousOn).diff hW₂
  have hk : ∀ l : Option (Fin L.numComponents), ContMDiff 𝓘(ℝ) (𝓡 3) ∞
      fun t : ℝ => l.elim (ψ SphereThree.northPole) fun l => σ l (t, (0 : ℂ)) := by
    intro l
    cases l with
    | none => exact contMDiff_const
    | some l =>
      exact fun t => (g.solid_localDiffeomorph l (t, 0)).contMDiffAt.comp t
        (ContDiff.contMDiff (f := fun t : ℝ => ((t, 0) : ℝ × ℂ)) (by fun_prop) t)
  obtain ⟨h, hh, hhd⟩ := Canon.exists_isIsotopicToIdIn_disjoint_of_subset_curves hk
    hC hcov (fun _ : Unit => convex_Icc (-5 : ℝ) (-1)) hγs hA
    (fun x hx => mem_iUnion.2 ⟨(), hx.1⟩) (B := closure W₂) isClosed_closure.isCompact
    (disjoint_compl_right_iff_subset.2 hW₂C) (V := (closure W₁)ᶜ) isClosed_closure.isOpen_compl
    (fun x hx hx' => hx.2 (hW₁₂ hx'))
  obtain ⟨h', hh', hl, hr⟩ := hh.exists_inverse
  obtain ⟨H', rfl⟩ := hh'.exists_diffeomorph
  have g₁ := g.comp_isIsotopicToIdIn hh'
  -- the squeeze into the open set that is now free
  set O : Set Model := slideRegion ∩ Ψ ⁻¹' (h ⁻¹' Cᶜ)
  have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage
    (fun p hp => (hΨ p hp).contMDiffAt.continuousAt.continuousWithinAt) isOpen_slideRegion
    (hC.isOpen_compl.preimage hh.contMDiff.continuous)
  have hgraph : squeezeGraph ⊆ O := fun p ⟨hz, hp⟩ => by
    have hcl : ∀ x, x ∈ closure W₂ ∪ A → h x ∈ Cᶜ := fun x hx =>
      fun hxC => disjoint_left.1 hhd ⟨x, hx, rfl⟩ hxC
    rcases hp with hp | ⟨hp, hp'⟩ | ⟨hp, hp'⟩
    · have hx : |p.1.1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1.2]) zero_le_one
      have hy : |p.1.2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1.1]) zero_le_one
      have hR : p ∈ slideRegion := ⟨by linarith, by linarith, by linarith,
        by rw [hz]; norm_num⟩
      exact ⟨hR, hcl _ (.inl (subset_closure (hBW₂ ((haxes p hR).2 ⟨hz, .inl hp⟩))))⟩
    · have hR : p ∈ slideRegion := ⟨by rw [hp]; nlinarith [sq_nonneg p.1.1], by linarith,
        by rw [hp]; norm_num, by rw [hz]; norm_num⟩
      exact ⟨hR, hcl _ (.inl (subset_closure (hBW₂ ((haxes p hR).2 ⟨hz, .inr hp⟩))))⟩
    · have he : p = ((0, p.1.2), 0) := Prod.ext (Prod.ext hp rfl) hz
      rw [he]
      refine ⟨hγR _ hp', hcl _ ?_⟩
      by_cases hw : Ψ ((0, p.1.2), 0) ∈ W₂
      · exact .inl (subset_closure hw)
      · exact .inr ⟨⟨_, hp', rfl⟩, hw⟩
  obtain ⟨E, η, hη, hE0, hEfix, hEO⟩ := exists_squeeze hO hgraph
  set K : Set Model := squeezeRegion ∩ {p | η ≤ |p.1.2 + 3| ∧ 1 + η ≤ p.1.1 ^ 2 + p.1.2 ^ 2}
  have hK : IsCompact K := by
    refine isCompact_squeezeRegion.inter_right ?_
    simp only [ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))
  have hEK : ∀ p, p ∉ K → E.symm p = p := fun p hp => by
    have hfix : E p = p := by
      by_cases hR : p ∈ squeezeRegion
      · refine hEfix p ?_
        by_contra h'
        push Not at h'
        exact hp ⟨hR, h'.1.le, h'.2.le⟩
      · exact hE0 p hR
    conv_lhs => rw [← hfix]
    exact E.symm_apply_apply p
  set a : E3 → M := Ψ ∘ spaceModel
  have hKc : IsCompact (spaceModel ⁻¹' K) := spaceModel.toHomeomorph.isCompact_preimage.2 hK
  obtain ⟨φ, hφ, hφ0⟩ := exists_transplant (a := a)
    (isOpen_slideRegion.preimage spaceModel.continuous)
    (fun x hx y hy e => spaceModel.injective (hΨi hx hy e))
    (fun x hx => (spaceModel.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := M)
      (hΨ _ hx))
    hKc
    (fun x hx => squeezeRegion_subset hx.1)
    (spaceModel.toDiffeomorph.trans (E.symm.trans spaceModel.symm.toDiffeomorph)) fun x hx => by
      show spaceModel.symm (E.symm (spaceModel x)) = x
      rw [hEK _ hx, spaceModel.symm_apply_apply]
  have haK : a '' (spaceModel ⁻¹' K) = Ψ '' K := by
    show (Ψ ∘ spaceModel) '' _ = _
    rw [image_comp, image_preimage_eq _ spaceModel.surjective]
  rw [haK] at hφ0
  have hor : IsOrientationPreserving o o φ :=
    isOrientationPreserving_of_segments o hΨ hΨi hK inter_subset_left hφ0
  have hKcl : IsClosed (Ψ '' K) := (hK.image_of_continuousOn fun p hp =>
    (hΨ p (squeezeRegion_subset hp.1)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hBK : B ⊆ (Ψ '' K)ᶜ := by
    rintro _ hb ⟨p, ⟨hR, h1, h2⟩, rfl⟩
    rcases ((haxes p (squeezeRegion_subset hR)).1 hb).2 with h3 | h3
    · linarith
    · rw [h3, neg_add_cancel, abs_zero] at h1
      linarith
  refine ⟨φ ∘ (H' ∘ ψ), fun l => φ ∘ (H' ∘ σ l), min η (1 / 4), g₁.postcomp_diffeomorph φ hor,
    ⟨W₁ ∩ (Ψ '' K)ᶜ, hW₁.inter hKcl.isOpen_compl, subset_inter hBW₁ hBK, fun z hz => ?_⟩,
    lt_min hη (by norm_num), min_le_right _ _, fun p hz hs hx hy => ?_⟩
  · have h1 : H' (ψ z) = ψ z := hh'.apply_of_notMem fun hV => hV (subset_closure hz.1)
    show φ (H' (ψ z)) = ψ z
    rw [h1]
    exact hφ0 _ hz.2
  · obtain ⟨hER, hEC⟩ := hEO p hz (by linarith [min_le_left η (1 / 4)]) hx hy
    obtain ⟨x, hxL, hx'⟩ := not_not.1 hEC
    refine ⟨x, hxL, ?_⟩
    show φ (H' (ψ (toSphereThree x))) = Ψ p
    rw [show ψ (toSphereThree x) = h (Ψ (E p)) from hx', hl]
    have := hφ (spaceModel.symm (E p))
      (show spaceModel (spaceModel.symm (E p)) ∈ slideRegion by
        rwa [spaceModel.apply_symm_apply])
    simp only [a, comp_apply, spaceModel.apply_symm_apply] at this
    rw [this]
    show Ψ (spaceModel (spaceModel.symm (E.symm (spaceModel (spaceModel.symm (E p)))))) = _
    simp only [ContinuousLinearEquiv.apply_symm_apply, Diffeomorph.symm_apply_apply]

end HandleCalculus.Detour

end
