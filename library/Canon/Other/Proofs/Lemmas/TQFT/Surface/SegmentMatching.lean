import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Circle
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleSegments
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.TQFT.Labelling

/-!
# Matching arcs in closed one-manifolds

Two closed oriented one-manifolds with the same number of components are diffeomorphic, and the
diffeomorphism may be required to carry two given disjoint parametrised arcs onto two others,
provided the arcs lie on one circle on both sides or on two circles on both sides.

## Main results

* `exists_circleFamily`: the circles of a closed oriented one-manifold;
* `exists_diffeomorph_of_componentCount_eq`: equal numbers of components give a diffeomorphism;
* `exists_diffeomorph_segments`: the diffeomorphism carrying two arcs onto two others.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

/-- A listing of the circles of a closed oriented one-manifold: positively oriented local
diffeomorphisms from the circle, jointly bijective, each filling one component. -/
structure IsCircleFamily (X : ClosedOrientedManifold 1) {n : ℕ} (e : Fin n → Circle → X.carrier) :
    Prop where
  /-- Each circle is included by a local diffeomorphism. -/
  isLocalDiffeomorph (i : Fin n) : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)
  /-- Each circle is included with its orientation. -/
  isOrientationPreserving (i : Fin n) :
    IsOrientationPreserving circleOrientation X.orientation (e i)
  /-- Every point is on exactly one circle, once. -/
  bijective : Bijective fun p : Fin n × Circle => e p.1 p.2
  /-- The circles are the components. -/
  mk_eq_iff (i j : Fin n) (z w : Circle) :
    ConnectedComponents.mk (e i z) = ConnectedComponents.mk (e j w) ↔ i = j

/-- A closed oriented one-manifold has a listing of its circles, as many as it has components. -/
theorem exists_circleFamily (X : ClosedOrientedManifold 1) :
    ∃ e : Fin (componentCount X.carrier) → Circle → X.carrier, IsCircleFamily X e := by
  obtain ⟨n, φ, hφ⟩ := exists_circlePower_diffeomorph X
  set e : Fin n → Circle → X.carrier := fun i z => φ (circlePowerIncl n i z)
  have hloc : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i) := fun i z =>
    (isLocalDiffeomorph_circlePowerIncl n i z).comp _ _ (φ.isLocalDiffeomorph _)
  have hor : ∀ i, IsOrientationPreserving circleOrientation X.orientation (e i) := fun i =>
    hφ.comp (isOrientationPreserving_circlePowerIncl n i) (φ.mdifferentiable (by simp))
      ((isLocalDiffeomorph_circlePowerIncl n i).mdifferentiable (by simp))
  have hbij : Bijective fun p : Fin n × Circle => e p.1 p.2 := by
    refine ⟨fun p q h => circlePowerIncl_injective n (φ.injective h), fun x => ?_⟩
    obtain ⟨i, z, hz⟩ := exists_circlePowerIncl (φ.symm x)
    exact ⟨(i, z), (congrArg φ hz).trans (φ.apply_symm_apply x)⟩
  have hclopen : ∀ i, IsClopen (range (e i)) := fun i =>
    ⟨(isCompact_range (hloc i).contMDiff.continuous).isClosed, (hloc i).isOpen_range⟩
  have hmk : ∀ i j z w,
      ConnectedComponents.mk (e i z) = ConnectedComponents.mk (e j w) ↔ i = j := by
    refine fun i j z w => ⟨fun h => ?_, fun h => ?_⟩
    · have hw : e j w ∈ range (e i) := by
        refine ((hclopen i).connectedComponent_subset (mem_range_self z)) ?_
        rw [ConnectedComponents.coe_eq_coe.1 h]
        exact mem_connectedComponent
      obtain ⟨v, hv⟩ := hw
      exact congrArg Prod.fst (hbij.1 (a₁ := (i, v)) (a₂ := (j, w)) hv)
    · subst h
      exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range
        (hloc i).contMDiff.continuous).subset_connectedComponent (mem_range_self w)
        (mem_range_self z))
  have hn : componentCount X.carrier = n := by
    have hb : Bijective fun i => ConnectedComponents.mk (e i 1) := by
      refine ⟨fun i j h => (hmk i j 1 1).1 h, fun c => ?_⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨⟨i, z⟩, rfl⟩ := hbij.2 x
      exact ⟨i, (hmk i i 1 z).2 rfl⟩
    rw [componentCount, ← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_fin]
  obtain rfl := hn
  exact ⟨e, hloc, hor, hbij, hmk⟩

variable {X X' : ClosedOrientedManifold 1} {n : ℕ} {e : Fin n → Circle → X.carrier}
  {e' : Fin n → Circle → X'.carrier}

/-- An arc lies on one circle and is an arc of that circle. -/
theorem IsCircleFamily.exists_segment (he : IsCircleFamily X e) {R : ℝ} {J : ℝ → X.carrier}
    (hR : 0 < R) (h : IsSegment X R J) :
    ∃ i, ∃ K : ℝ → Circle, IsSegment circle R K ∧ ∀ u ∈ Ioo (-R) R, J u = e i (K u) := by
  classical
  obtain ⟨⟨i, z₀⟩, hz⟩ := he.bijective.2 (J 0)
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hmem : ∀ u ∈ Ioo (-R) R, ∃ z, e i z = J u := fun u hu => by
    obtain ⟨⟨j, w⟩, hw⟩ := he.bijective.2 (J u)
    have hc := isPreconnected_Ioo.image J h.contMDiffOn.continuousOn
    have : ConnectedComponents.mk (e j w) = ConnectedComponents.mk (e i z₀) := by
      rw [show e j w = J u from hw, show e i z₀ = J 0 from hz]
      exact ConnectedComponents.coe_eq_coe'.2
        (hc.subset_connectedComponent ⟨0, h0, rfl⟩ ⟨u, hu, rfl⟩)
    obtain rfl := (he.mk_eq_iff _ _ _ _).1 this
    exact ⟨w, hw⟩
  have hinj : Injective (e i) := fun a b hab =>
    congrArg Prod.snd (he.bijective.1 (a₁ := (i, a)) (a₂ := (i, b)) hab)
  have hemb := (he.isLocalDiffeomorph i).isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  set K : ℝ → Circle := fun u => invFun (e i) (J u)
  have hK : ∀ u ∈ Ioo (-R) R, J u = e i (K u) := fun u hu =>
    (invFun_eq (hmem u hu)).symm
  have hKc : ∀ u ∈ Ioo (-R) R, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ K u := by
    intro u hu
    have hJ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (e i ∘ K) u :=
      (h.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hu)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv => (hK v hv).symm)
    exact (he.isLocalDiffeomorph i (K u)).contMDiffAt_of_comp_o
      (hemb.isInducing.continuousAt_iff.2 hJ.continuousAt) hJ
  refine ⟨i, K, ⟨fun u hu => (hKc u hu).contMDiffWithinAt, fun a ha b hb hab => h.injOn ha hb ?_,
    fun u hu => ?_⟩, hK⟩
  · rw [hK a ha, hK b hb, hab]
  · refine PreservesOrientation.of_comp_left
      (A := (differential 𝓘(ℝ, ℝ) (𝓡 1) K u).toLinearMap)
      (he.isOrientationPreserving i (K u)) ?_
    have hd : differential 𝓘(ℝ, ℝ) (𝓡 1) J u = (differential (𝓡 1) (𝓡 1) (e i) (K u)).comp
        (differential 𝓘(ℝ, ℝ) (𝓡 1) K u) :=
      (Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (isOpen_Ioo.mem_nhds hu) hK)).trans
        (mfderiv_comp u ((he.isLocalDiffeomorph i).mdifferentiable (by simp) _)
          ((hKc u hu).mdifferentiableAt (by simp)))
    have hp := h.preserves u hu
    rw [hd, hK u hu] at hp
    exact hp

/-- Circle by circle diffeomorphisms and a matching of the circles give a diffeomorphism. -/
theorem IsCircleFamily.exists_diffeomorph (he : IsCircleFamily X e) (he' : IsCircleFamily X' e')
    (π : Equiv.Perm (Fin n)) (Δ : Fin n → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (hΔ : ∀ i, IsOrientationPreserving circleOrientation circleOrientation (Δ i)) :
    ∃ σ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier,
      IsOrientationPreserving X.orientation X'.orientation σ ∧
      ∀ i z, σ (e i z) = e' (π i) (Δ i z) := by
  let E := Equiv.ofBijective _ he.bijective
  set f : X.carrier → X'.carrier := fun x => e' (π (E.symm x).1) (Δ (E.symm x).1 (E.symm x).2)
  have hf : ∀ i z, f (e i z) = e' (π i) (Δ i z) := fun i z => by
    have : E.symm (e i z) = (i, z) := E.symm_apply_apply (i, z)
    simp only [f, this]
  have hloc : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ f := fun x => by
    obtain ⟨⟨i, z⟩, rfl⟩ := he.bijective.2 x
    refine (he.isLocalDiffeomorph i z).of_comp_right ?_
    rw [show f ∘ e i = e' (π i) ∘ Δ i from funext (hf i)]
    exact ((Δ i).isLocalDiffeomorph z).comp _ _ (he'.isLocalDiffeomorph _ _)
  have hbij : Bijective f := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · obtain ⟨⟨i, z⟩, rfl⟩ := he.bijective.2 x
      obtain ⟨⟨j, w⟩, rfl⟩ := he.bijective.2 y
      rw [hf, hf] at h
      have hp := he'.bijective.1 (a₁ := (π i, Δ i z)) (a₂ := (π j, Δ j w)) h
      obtain rfl := π.injective (congrArg Prod.fst hp)
      exact congrArg (e i) ((Δ i).injective (congrArg Prod.snd hp))
    · obtain ⟨⟨j, w⟩, rfl⟩ := he'.bijective.2 y
      refine ⟨e (π.symm j) ((Δ (π.symm j)).symm w), ?_⟩
      rw [hf, π.apply_symm_apply, Diffeomorph.apply_symm_apply]
  refine ⟨hloc.diffeomorphOfBijective hbij, fun x => ?_, hf⟩
  obtain ⟨⟨i, z⟩, rfl⟩ := he.bijective.2 x
  refine PreservesOrientationAt.of_comp_right (he.isOrientationPreserving i z) ?_
    (hloc.mdifferentiable (by simp) _)
    ((he.isLocalDiffeomorph i).mdifferentiable (by simp) z)
  show PreservesOrientationAt circleOrientation X'.orientation (f ∘ e i) z
  rw [show f ∘ e i = e' (π i) ∘ Δ i from funext (hf i)]
  exact ((he'.isOrientationPreserving (π i)).comp (hΔ i)
    ((he'.isLocalDiffeomorph _).mdifferentiable (by simp)) ((Δ i).mdifferentiable (by simp))) z

/-- Closed oriented one-manifolds with the same number of components are diffeomorphic. -/
theorem exists_diffeomorph_of_componentCount_eq
    (h : componentCount X.carrier = componentCount X'.carrier) :
    ∃ σ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier,
      IsOrientationPreserving X.orientation X'.orientation σ := by
  obtain ⟨e, he⟩ := exists_circleFamily X
  obtain ⟨e', he'⟩ : ∃ e' : Fin (componentCount X.carrier) → Circle → X'.carrier,
      IsCircleFamily X' e' := h.symm ▸ exists_circleFamily X'
  obtain ⟨σ, hσ, -⟩ := he.exists_diffeomorph he' (Equiv.refl _)
    (fun _ => Diffeomorph.refl _ _ _) fun _ => isOrientationPreserving_id _
  exact ⟨σ, hσ⟩

/-- Two disjoint arcs on each side, on one circle on both sides or on two on both sides, are
matched by a diffeomorphism. -/
theorem exists_diffeomorph_segments (h : componentCount X.carrier = componentCount X'.carrier)
    {R b : ℝ} {J₀ J₁ : ℝ → X.carrier} {J₀' J₁' : ℝ → X'.carrier} (hb : 0 < b) (hbR : b < R)
    (h₀ : IsSegment X R J₀) (h₁ : IsSegment X R J₁)
    (hd : Disjoint (J₀ '' Ioo (-R) R) (J₁ '' Ioo (-R) R))
    (h₀' : IsSegment X' R J₀') (h₁' : IsSegment X' R J₁')
    (hd' : Disjoint (J₀' '' Ioo (-R) R) (J₁' '' Ioo (-R) R))
    (hiff : ConnectedComponents.mk (J₀ 0) = ConnectedComponents.mk (J₁ 0) ↔
      ConnectedComponents.mk (J₀' 0) = ConnectedComponents.mk (J₁' 0)) :
    ∃ σ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X'.carrier,
      IsOrientationPreserving X.orientation X'.orientation σ ∧
      ∀ u ∈ Icc (-b) b, σ (J₀ u) = J₀' u ∧ σ (J₁ u) = J₁' u := by
  obtain ⟨e, he⟩ := exists_circleFamily X
  obtain ⟨e', he'⟩ : ∃ e' : Fin (componentCount X.carrier) → Circle → X'.carrier,
      IsCircleFamily X' e' := h.symm ▸ exists_circleFamily X'
  have hR : 0 < R := hb.trans hbR
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hsub : Icc (-b) b ⊆ Ioo (-R) R := Icc_subset_Ioo (by linarith) hbR
  obtain ⟨i₀, K₀, hK₀, hJ₀⟩ := he.exists_segment hR h₀
  obtain ⟨i₁, K₁, hK₁, hJ₁⟩ := he.exists_segment hR h₁
  obtain ⟨j₀, K₀', hK₀', hJ₀'⟩ := he'.exists_segment hR h₀'
  obtain ⟨j₁, K₁', hK₁', hJ₁'⟩ := he'.exists_segment hR h₁'
  rw [hJ₀ 0 h0, hJ₁ 0 h0, hJ₀' 0 h0, hJ₁' 0 h0, he.mk_eq_iff, he'.mk_eq_iff] at hiff
  classical
  by_cases hi : i₀ = i₁
  · have hj := hiff.1 hi
    subst hi hj
    have hdK : Disjoint (K₀ '' Ioo (-R) R) (K₁ '' Ioo (-R) R) := disjoint_left.2 <| by
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
      exact disjoint_left.1 hd ⟨u, hu, rfl⟩ ⟨v, hv, by rw [hJ₁ v hv, hJ₀ u hu, hvu]⟩
    have hdK' : Disjoint (K₀' '' Ioo (-R) R) (K₁' '' Ioo (-R) R) := disjoint_left.2 <| by
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
      exact disjoint_left.1 hd' ⟨u, hu, rfl⟩ ⟨v, hv, by rw [hJ₁' v hv, hJ₀' u hu, hvu]⟩
    obtain ⟨Γ, hΓ, hΓe⟩ :=
      exists_circle_diffeomorph_segments hK₀ hK₁ hdK hK₀' hK₁' hdK' hb hbR
    obtain ⟨σ, hσ, hσe⟩ := he.exists_diffeomorph he' (Equiv.swap i₀ j₀)
      (fun i => if i = i₀ then Γ else Diffeomorph.refl _ _ _)
      (fun i => by split_ifs; exacts [hΓ, isOrientationPreserving_id _])
    refine ⟨σ, hσ, fun u hu => ?_⟩
    rw [hJ₀ u (hsub hu), hJ₁ u (hsub hu), hσe, hσe, Equiv.swap_apply_left, if_pos rfl,
      (hΓe u hu).1, (hΓe u hu).2]
    exact ⟨(hJ₀' u (hsub hu)).symm, (hJ₁' u (hsub hu)).symm⟩
  · have hj : j₀ ≠ j₁ := fun h => hi (hiff.2 h)
    obtain ⟨Γ₀, hΓ₀, hΓ₀e⟩ := exists_circle_diffeomorph_segment hK₀ hK₀' hb hbR
    obtain ⟨Γ₁, hΓ₁, hΓ₁e⟩ := exists_circle_diffeomorph_segment hK₁ hK₁' hb hbR
    set π₀ := Equiv.swap i₀ j₀
    set π := π₀.trans (Equiv.swap (π₀ i₁) j₁)
    have hπ₁ : π i₁ = j₁ := by simp [π]
    have hπ₀ : π i₀ = j₀ := by
      simp only [π, Equiv.trans_apply]
      rw [show π₀ i₀ = j₀ from Equiv.swap_apply_left _ _]
      refine Equiv.swap_apply_of_ne_of_ne ?_ hj
      intro h
      exact hi (π₀.injective ((Equiv.swap_apply_left i₀ j₀).trans h))
    obtain ⟨σ, hσ, hσe⟩ := he.exists_diffeomorph he' π
      (fun i => if i = i₀ then Γ₀ else if i = i₁ then Γ₁ else Diffeomorph.refl _ _ _)
      (fun i => by split_ifs; exacts [hΓ₀, hΓ₁, isOrientationPreserving_id _])
    refine ⟨σ, hσ, fun u hu => ?_⟩
    rw [hJ₀ u (hsub hu), hJ₁ u (hsub hu), hσe, hσe, hπ₀, hπ₁, if_pos rfl, if_neg (Ne.symm hi),
      if_pos rfl, hΓ₀e u hu, hΓ₁e u hu]
    exact ⟨(hJ₀' u (hsub hu)).symm, (hJ₁' u (hsub hu)).symm⟩

end Canon.TQFT
