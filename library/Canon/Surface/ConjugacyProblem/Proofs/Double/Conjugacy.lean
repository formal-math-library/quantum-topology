/-
Conjugacy of mapping classes of a bordered surface, read in its double.
-/
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy
import Canon.Other.Proofs.Lemmas.Skein.Derivation.CrossingBracket
import Canon.Surface.ConjugacyProblem.Proofs.Double.BoundaryTracks
import Canon.Surface.CutSystem.Action.Proofs.CurveHomotopy

/-!
# Conjugacy in the double

Two homeomorphisms of a bordered surface have conjugate classes exactly when their doubles are
conjugate by a class of the double which permutes the free classes of the boundary curves.  Such
a conjugator is isotopic to one keeping the curves and, up to the swap of the copies, the first
copy; there it gives a conjugator of the surface.

* `NormalSurfaces.Conjugacy.IsCutDouble.isConj_mk_iff`
-/

open Set Function Topology TopManifold Homeomorph
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.Conjugacy

variable {P : Canon.MarkedSurface} {G k : ℕ} {J₁ J₂ : P.carrier → Surface.standard G}
  {x : Fin k → Canon.SimpleClosedCurve (𝓡 2) (Surface.standard G)} {a : Fin k → ℝ → P.carrier}

namespace IsCutDouble

variable (h : IsCutDouble J₁ J₂ x a)
include h

/-- A doubled homeomorphism carries each curve to one of them, up to free homotopy and direction. -/
theorem exists_loopHomotopic_double {u : P.carrier ≃ₜ P.carrier}
    {Du : Surface.standard G ≃ₜ Surface.standard G} (hu : ∀ y, Du (J₁ y) = J₁ (u y)) (i : Fin k) :
    ∃ i', ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Surface.LoopHomotopic (Du ∘ (x i).toFun) fun t => x i' (ε * t) := by
  obtain ⟨i', hi'⟩ := h.exists_range_subset u i
  refine ⟨i', Surface.LoopHomotopic.of_range_subset_range
    (Du.continuous.comp (x i).contMDiff_toFun.continuous)
    (fun t => congrArg Du ((x i).periodic t))
    (fun s t e => (x i).injective_mod s t (Du.injective e))
    (x i').contMDiff_toFun.continuous (x i').periodic (x i').injective_mod ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs⟩ := hi' ⟨t, rfl⟩
  refine ⟨s, ?_⟩
  rw [comp_apply, ← h.lift, ← h.lift, hu, hs]
  rfl

variable [ConnectedSpace P.carrier]

/-- A homeomorphism of the double keeping the curves carries the interior of the first copy onto
that of one of the two. -/
theorem image_interior (K : Surface.standard G ≃ₜ Surface.standard G)
    (hK : K '' ⋃ i, (x i).range = ⋃ i, (x i).range) :
    K '' (J₁ '' P.boundaryᶜ) = J₁ '' P.boundaryᶜ ∨
      K '' (J₁ '' P.boundaryᶜ) = J₂ '' P.boundaryᶜ := by
  set A := J₁ '' P.boundaryᶜ
  set B := J₂ '' P.boundaryᶜ
  set C := ⋃ i, (x i).range
  have hu : A ∪ B = Cᶜ := by
    refine Subset.antisymm (union_subset h.disjoint_interior.subset_compl_right
      h.symm.disjoint_interior.subset_compl_right) fun p hp => ?_
    rcases eq_or_eq_of_double h.double p with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact .inl ((h.range_copy ▸ mem_range_self y : J₁ y ∈ A ∪ C).resolve_right hp)
    · exact .inr ((h.symm.range_copy ▸ mem_range_self y : J₂ y ∈ B ∪ C).resolve_right hp)
  have hKu : K '' A ∪ K '' B = A ∪ B := by rw [← image_union, hu, K.image_compl, hK]
  have hside : ∀ S, IsConnected S → S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B := fun S hS hSu =>
    isPreconnected_iff_subset_of_disjoint.1 hS.isPreconnected _ _ h.isOpen_interior
      h.symm.isOpen_interior hSu (by rw [h.disjoint_copies.inter_eq, inter_empty])
  have hA := hside _ (h.isConnected_interior.image K K.continuous.continuousOn)
    (hKu ▸ subset_union_left)
  have hB := hside _ (h.symm.isConnected_interior.image K K.continuous.continuousOn)
    (hKu ▸ subset_union_right)
  have hdisj : Disjoint (K '' A) (K '' B) :=
    disjoint_image_of_injective K.injective h.disjoint_copies
  have key : ∀ S T, Disjoint S T → S ∪ T = A ∪ B → K '' A ⊆ S → S.Nonempty → T.Nonempty →
      (K '' B ⊆ S ∨ K '' B ⊆ T) → K '' A = S := by
    intro S T hST hSTu hAS hS hT hBST
    refine hAS.antisymm fun p hp => ?_
    rcases (hKu.symm ▸ hSTu ▸ Or.inl hp : p ∈ K '' A ∪ K '' B) with hp' | hp'
    · exact hp'
    · rcases hBST with hb | hb
      · obtain ⟨q, hq⟩ := hT
        rcases (hKu.symm ▸ hSTu ▸ Or.inr hq : q ∈ K '' A ∪ K '' B) with hq' | hq'
        · exact absurd hq (disjoint_left.1 hST (hAS hq'))
        · exact absurd hq (disjoint_left.1 hST (hb hq'))
      · exact absurd (hb hp') (disjoint_left.1 hST hp)
  rcases hA with hA | hA
  · exact .inl (key A B h.disjoint_copies rfl hA h.isConnected_interior.nonempty
      h.symm.isConnected_interior.nonempty hB)
  · exact .inr (key B A h.disjoint_copies.symm (union_comm B A) hA
      h.symm.isConnected_interior.nonempty h.isConnected_interior.nonempty hB.symm)

/-- A conjugator of doubles which keeps the first copy restricts to a conjugator. -/
theorem isConj_mk_of_image_range {u w : P.carrier ≃ₜ P.carrier}
    {Du Dw K : Surface.standard G ≃ₜ Surface.standard G}
    (hu : (∀ y, Du (J₁ y) = J₁ (u y)) ∧ ∀ y, Du (J₂ y) = J₂ (u y))
    (hw : (∀ y, Dw (J₁ y) = J₁ (w y)) ∧ ∀ y, Dw (J₂ y) = J₂ (w y))
    (hK : K '' range J₁ = range J₁)
    (e : MappingClassGroup.mk K * MappingClassGroup.mk Du * (MappingClassGroup.mk K)⁻¹ =
      MappingClassGroup.mk Dw) :
    IsConj (MappingClassGroup.mk u) (MappingClassGroup.mk w) := by
  let e₁ := h.double.1.isEmbedding.toHomeomorph
  let g : P.carrier ≃ₜ P.carrier :=
    e₁.trans (((K.image (range J₁)).trans (Homeomorph.setCongr hK)).trans e₁.symm)
  have hg : ∀ y, J₁ (g y) = K (J₁ y) := fun y =>
    congrArg Subtype.val (e₁.apply_symm_apply _)
  refine isConj_iff.2 ⟨MappingClassGroup.mk g, ?_⟩
  let U := K * Du * K⁻¹ * Dw⁻¹
  let v := g * u * g⁻¹ * w⁻¹
  have hv : ∀ y, U (J₁ y) = J₁ (v y) := fun y => by
    have hw' : Dw⁻¹ (J₁ y) = J₁ (w⁻¹ y) := Dw.injective (by simp [hw.1])
    have hg' : K⁻¹ (J₁ (w⁻¹ y)) = J₁ (g⁻¹ (w⁻¹ y)) := K.injective (by
      rw [← hg]; simp)
    show K (Du (K⁻¹ (Dw⁻¹ (J₁ y)))) = J₁ (g (u (g⁻¹ (w⁻¹ y))))
    rw [hw', hg', hu.1, hg]
  have hU : MappingClassGroup.mk U = 1 := by
    show MappingClassGroup.mk K * MappingClassGroup.mk Du * (MappingClassGroup.mk K)⁻¹ *
      (MappingClassGroup.mk Dw)⁻¹ = 1
    rw [e, mul_inv_cancel]
  obtain ⟨q, hq, -⟩ := exists_fold h.double
  obtain ⟨F, hF0, hF1, -⟩ := isotopicThrough_iff.1 (mk_eq_mk_iff_isotopicThrough.1
    (hU : (QuotientGroup.mk _ : MappingClassGroup (Surface.standard G)) = _))
  have hhom : (v : C(P.carrier, P.carrier)).Homotopic (ContinuousMap.id P.carrier) :=
    ⟨⟨q.comp (F.comp ⟨Prod.map id J₁, continuous_id.prodMap h.double.1.continuous⟩),
      fun y => (congrArg q ((hF0 _).trans (hv y))).trans (hq _),
      fun y => (congrArg q (hF1 _)).trans (hq _)⟩⟩
  have := h.mk_eq_one_of_homotopic v hhom
  rwa [← mul_inv_eq_one]

/-- Two homeomorphisms of the surface have conjugate classes exactly when their doubles are
conjugate by a class which permutes the free classes of the curves. -/
theorem isConj_mk_iff {u w : P.carrier ≃ₜ P.carrier}
    {Du Dw : Surface.standard G ≃ₜ Surface.standard G}
    (hu : (∀ y, Du (J₁ y) = J₁ (u y)) ∧ ∀ y, Du (J₂ y) = J₂ (u y))
    (hw : (∀ y, Dw (J₁ y) = J₁ (w y)) ∧ ∀ y, Dw (J₂ y) = J₂ (w y)) :
    IsConj (MappingClassGroup.mk u) (MappingClassGroup.mk w) ↔
      ∃ H : Surface.standard G ≃ₜ Surface.standard G,
        MappingClassGroup.mk H * MappingClassGroup.mk Du * (MappingClassGroup.mk H)⁻¹ =
          MappingClassGroup.mk Dw ∧
        ∀ i, ∃ i', ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          Surface.LoopHomotopic (H ∘ (x i).toFun) fun t => x i' (ε * t) := by
  have := h.compactSpace
  refine ⟨fun hc => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := isConj_iff.1 hc
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective _ c
    obtain ⟨Dg, hDg⟩ := exists_homeomorph_double h.double g
    exact ⟨Dg, mk_conj_double h.double hu hw hDg hc, h.exists_loopHomotopic_double hDg.1⟩
  · rintro ⟨H, hH, hcurves⟩
    choose s ε hε hs using hcurves
    obtain ⟨Φ, Gt, hGc, hG0, hG1⟩ := Surface.exists_diffeomorph_isotopy H
    have hΦ : MappingClassGroup.mk Φ.toHomeomorph = MappingClassGroup.mk H := by
      rw [show Φ.toHomeomorph = Gt 1 * H from Homeomorph.ext fun z => (hG1 z).symm,
        show MappingClassGroup.mk (Gt 1 * H) =
          MappingClassGroup.mk (Gt 1) * MappingClassGroup.mk H from rfl,
        mk_eq_one_of_family hGc hG0, one_mul]
    let y : Fin k → Canon.SimpleClosedCurve (𝓡 2) (Surface.standard G) := fun i =>
      (x i).image Φ.contMDiff Φ.injective fun p => (Φ.mfderivToContinuousLinearEquiv
        (by simp) p).injective
    have hy : ∀ i, (y i).IsHomotopicTo (x (s i)) := fun i => by
      refine ⟨ε i, hε i, ?_⟩
      have h₁ := Surface.LoopHomotopic.of_family hGc hG0
        (H.continuous.comp (x i).contMDiff_toFun.continuous) fun t => congrArg H ((x i).periodic t)
      rw [show (fun t => Gt 1 ((H ∘ (x i).toFun) t)) = (y i).toFun from funext fun t => hG1 _] at h₁
      exact h₁.symm.trans (hs i)
    have hsinj : Injective s := fun i j hij => by_contra fun hne => h.not_isHomotopicTo hne <| by
      obtain ⟨δ, hδ, hd⟩ := (hy i).trans (hij ▸ (hy j).symm)
      refine ⟨δ, hδ, ?_⟩
      simpa [comp_def, y, Canon.SimpleClosedCurve.image] using hd.comp Φ.symm.continuous
    obtain ⟨K₀, ⟨Ψ, hΨ, -, hΨ0, hΨ1, -⟩, hK₀⟩ :=
      Canon.exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic
        (Surface.standardOrientation G).toOther (x := y) (y := fun i => x (s i))
        (fun i j hij => by
          simpa [y, Canon.SimpleClosedCurve.range, Canon.SimpleClosedCurve.image, range_comp] using
            disjoint_image_of_injective Φ.injective (h.disjoint hij))
        (fun i z hz => h.not_null i (Φ.symm z) (by
          simpa [comp_def, y, Canon.SimpleClosedCurve.image] using hz.comp Φ.symm.continuous))
        (fun i j hij => h.disjoint (hsinj.ne hij)) hy
    let K₁ := (Ψ 1).toHomeomorph
    have hK₁ : MappingClassGroup.mk K₁ = 1 :=
      mk_eq_one_of_family (G := fun t : I => (Ψ t).toHomeomorph)
        (hΨ.continuous.comp (f := fun q : I × Surface.standard G => ((q.1 : ℝ), q.2)) (by fun_prop))
        (Homeomorph.ext hΨ0)
    let K := K₁ * Φ.toHomeomorph
    have hKmk : MappingClassGroup.mk K = MappingClassGroup.mk H := by
      show MappingClassGroup.mk K₁ * MappingClassGroup.mk Φ.toHomeomorph = _
      rw [hK₁, hΦ, one_mul]
    have hKC : K '' ⋃ i, (x i).range = ⋃ i, (x i).range := by
      rw [show ⇑K = K₀ ∘ Φ from hΨ1 ▸ rfl, image_comp, image_iUnion]
      have : ∀ i, Φ '' (x i).range = (y i).range := fun i => by
        simp [y, Canon.SimpleClosedCurve.range, Canon.SimpleClosedCurve.image, range_comp]
      rw [iUnion_congr this, hK₀]
      exact (Finite.injective_iff_surjective.1 hsinj).iUnion_comp fun i => (x i).range
    rw [← hKmk] at hH
    rcases h.image_interior K hKC with hA | hA
    · exact h.isConj_mk_of_image_range hu hw
        (by rw [h.range_copy, image_union, hA, hKC]) hH
    · obtain ⟨S, hS₁, hS₂⟩ := exists_swap h.double
      have hcomm : S * Dw = Dw * S := eq_of_eqOn_copies h.double
        (fun z => by simp [hw.1, hw.2, hS₁]) fun z => by simp [hw.1, hw.2, hS₂]
      refine h.isConj_mk_of_image_range hu hw (K := S * K) ?_ ?_
      · have hS : ∀ T, S '' (J₂ '' T) = J₁ '' T := fun T => by simp [image_image, hS₂]
        have hSC : S '' ⋃ i, (x i).range = ⋃ i, (x i).range := by
          conv_lhs => rw [← h.symm.image_boundary, hS, h.image_boundary]
        rw [show ⇑(S * K) = S ∘ K from rfl, image_comp, h.range_copy, image_union, hA, hKC,
          image_union, hS, hSC]
      · show MappingClassGroup.mk S * MappingClassGroup.mk K * _ *
          (MappingClassGroup.mk S * MappingClassGroup.mk K)⁻¹ = _
        rw [mul_inv_rev, show MappingClassGroup.mk S * MappingClassGroup.mk K *
          MappingClassGroup.mk Du * ((MappingClassGroup.mk K)⁻¹ * (MappingClassGroup.mk S)⁻¹) =
          MappingClassGroup.mk S * (MappingClassGroup.mk K * MappingClassGroup.mk Du *
            (MappingClassGroup.mk K)⁻¹) * (MappingClassGroup.mk S)⁻¹ by group, hH,
          mul_inv_eq_iff_eq_mul]
        exact congrArg MappingClassGroup.mk hcomm

end IsCutDouble

end NormalSurfaces.Conjugacy
