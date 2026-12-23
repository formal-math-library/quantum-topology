import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.ExactPullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Steps
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Substitution
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTrim
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ScaledCube
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Collar
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# Substitution read in space

Closed graphs in a manifold that agree off the cube of a chart, show diagrams there and miss the
cores and the point at infinity of a surgery together with the column of the chart pull back to
graphs in space whose values with loops along the link depend linearly on the evaluations of the
diagrams.

## Main results

* `Canon.ColouredTriple.exists_pullbacks_of_substitution`
-/

noncomputable section

open CategoryTheory Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

/-- A row of the part of a picture in a region is a row of the picture. -/
private lemma isStraightRow_of_restrict {P : SpacePicture (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r))} {l : List (TangleEnd (UnrolledWeightModule r))}
    {x : Fin l.length → ℝ} {a b : ℝ} {U : Set E3} (hU : columnBox a b ⊆ U)
    (h : IsStraightRow (P.restrict U) l x a b) : IsStraightRow P l x a b where
  strictMono := h.strictMono
  abs_lt := h.abs_lt
  coupons := eq_empty_of_forall_notMem fun c hc => h.coupons.subset
    ⟨⟨hc.1, hc.2.imp fun _ hp => hU hp⟩, hc.2⟩
  covered j y hy := by
    obtain ⟨e, he, he'⟩ := h.covered j y hy
    exact ⟨e, he.1, he'⟩
  straight e he hp := h.straight e ⟨he, hU hp⟩ hp

end SpaceRibbonGraph

namespace ColouredTriple

/-- The box of a modification stretched over a column. -/
private def stretch (δ : ℝ) : E3 → E3 := axisAffine ![2 / 3, 1 + δ, 1] !₂[-1, 0, -1]

/-- The stretch undone. -/
private def unstretch (δ : ℝ) : E3 → E3 := axisAffine ![3 / 2, (1 + δ)⁻¹, 1] !₂[3 / 2, 0, 1]

private lemma stretch_unstretch {δ : ℝ} (hδ : 0 < δ) (z : E3) :
    stretch δ (unstretch δ z) = z ∧ unstretch δ (stretch δ z) = z := by
  constructor <;> ext i <;> fin_cases i <;> simp [stretch, unstretch, axisAffine] <;> field_simp

private lemma unstretch_mem_iff {δ : ℝ} (hδ : 0 < δ) (z : E3) :
    unstretch δ z ∈ modificationBox ↔ z ∈ columnBox (-(1 + δ)) (1 + δ) := by
  have h1 : (0 : ℝ) < 1 + δ := by linarith
  have e : unstretch δ z 0 = 3 / 2 * z 0 + 3 / 2 ∧ unstretch δ z 1 = (1 + δ)⁻¹ * z 1 ∧
      unstretch δ z 2 = z 2 + 1 := by simp [unstretch, axisAffine]
  have e1 : (1 + δ) * ((1 + δ)⁻¹ * z 1) = z 1 := by field_simp
  simp only [modificationBox, columnBox, mem_ofPred_eq, mem_Icc, e, abs_le]
  constructor
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      by nlinarith [mul_le_mul_of_nonneg_left b h1.le],
      by nlinarith [mul_le_mul_of_nonneg_left b' h1.le]⟩
  · rintro ⟨⟨a, a'⟩, ⟨c, c'⟩, b, b'⟩
    refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, by linarith, by linarith⟩
    · rw [le_inv_mul_iff₀ h1]
      linarith
    · rw [inv_mul_le_iff₀ h1]
      linarith

variable {X : ColouredTriple r} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}

/-- **Substitution read in space.** -/
theorem exists_pullbacks_of_substitution
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    {φ : E3 → X.manifold.carrier} (hφ : IsPositiveEmbedding X.manifold.orientation φ) {n : ℕ}
    (G : Fin n → EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)
    (hG : ∀ i, (G i).numEnds = 0) (a : Fin n → ℂ)
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    (d : Fin n →
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t)
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    (P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
    (hshow : ∀ i, ShowsInCube φ (G i) (d i) δ x x' (P i))
    (hsame : ∀ i j, (RibbonPicture.ofGraph (G i)).restrict (φ '' closedBox)ᶜ =
      (RibbonPicture.ofGraph (G j)).restrict (φ '' closedBox)ᶜ)
    (hcore : ∀ i k u, σ k (u, 0) ∉ (G i).image)
    (hcore' : ∀ k u, σ k (u, 0) ∉ φ '' columnBox (-(1 + δ)) (1 + δ))
    (hpole : ∀ i, ψ SphereThree.northPole ∉ (G i).image)
    (hpole' : ψ SphereThree.northPole ∉ φ '' columnBox (-(1 + δ)) (1 + δ))
    (hP : ∃ e ∈ s ++ t, Projective e.1)
    (h : ∑ i, a i • (d i).eval id (fun _ _ f => f) = 0) :
    ∃ (C : Set E3) (T : Fin n → SpaceRibbonGraph r),
      IsClosed C ∧ Disjoint L.toLink.image C ∧ (ψ ∘ toSphereThree) '' C = φ '' closedBox ∧
      (∀ i, Disjoint L.toLink.image (T i).1.image ∧
        EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) (T i).1 (G i)) ∧
      ∀ Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ,
        ∑ i, a i * (T i).valueWithLoops L.toFramedLink Ω = 0 := by
  set Col := columnBox (-(1 + δ)) (1 + δ)
  set F := ψ ∘ toSphereThree
  set V := L.toLink.imageᶜ
  have hVo : IsOpen V := L.toLink.isCompact_image.isClosed.isOpen_compl
  have hFi : InjOn F V := hg.injOn_comp_toSphereThree
  have hFl : ∀ z ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F z := fun z hz =>
    hg.isLocalDiffeomorphAt_comp_toSphereThree hz
  have hFd : ∀ z ∈ V, Injective (mfderiv (𝓡 3) (𝓡 3) F z) := fun z hz =>
    (bijective_differential (E := E3) (F := E3) (hFl z hz) (by simp)).injective
  -- the column in space
  have hst : ∀ i, (0 : ℝ) < (![2 / 3, 1 + δ, 1] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> simp <;> linarith
  have hust : ∀ i, (0 : ℝ) < (![3 / 2, (1 + δ)⁻¹, 1] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> simp <;> linarith
  have hφs : IsPositiveEmbedding X.manifold.orientation (φ ∘ stretch δ) :=
    hφ.comp_axisAffine hst _
  have hbox : stretch δ '' modificationBox = Col := by
    ext z
    refine ⟨?_, fun hz => ⟨_, (unstretch_mem_iff hδ z).2 hz, (stretch_unstretch hδ z).1⟩⟩
    rintro ⟨w, hw, rfl⟩
    exact (unstretch_mem_iff hδ _).1 ((stretch_unstretch hδ w).2.symm ▸ hw)
  obtain ⟨Φ', hΦ', hΦ'V, hΦ'F⟩ := exists_spaceChart_modificationBox hg (φ := φ ∘ stretch δ)
    (fun p => isLocalDiffeomorphAt_of_injOn isOpen_univ hφs.2.1.contMDiffOn
      hφs.1.injective.injOn (fun y _ => hφs.bijective_mfderiv y) trivial)
    hφs.1.injective hφs.isOrientationPreserving
    (fun k u => by rw [image_comp, hbox]; exact hcore' k u)
    (by rw [image_comp, hbox]; exact hpole')
  set Φ := Φ' ∘ unstretch δ
  have hΦ : IsPositiveEmbedding (standardOrientation 3) Φ := hΦ'.comp_axisAffine hust _
  have hΦV : ∀ p, Φ p ∈ V := fun p => hΦ'V _
  have hΦF : ∀ z ∈ Col, F ∘ Φ =ᶠ[𝓝 z] φ := fun z hz => by
    have hc : Continuous (unstretch δ) :=
      (axisScale _).continuous.add continuous_const
    filter_upwards [hc.continuousAt.eventually (hΦ'F _ ((unstretch_mem_iff hδ z).2 hz))] with w hw
    exact hw.trans (congrArg φ (stretch_unstretch hδ w).1)
  have hFimg : ∀ S ⊆ Col, F '' (Φ '' S) = φ '' S := fun S hS => by
    rw [image_image]
    exact image_congr fun z hz => (hΦF z (hS hz)).self_of_nhds
  have hcube : closedBox ⊆ Col := closedBox_subset_columnBox hδ.le
  have hiff : ∀ S ⊆ Col, ∀ z ∈ V, (z ∈ Φ '' S ↔ F z ∈ φ '' S) := fun S hS z hz => by
    refine ⟨fun hm => hFimg S hS ▸ mem_image_of_mem F hm, fun hm => ?_⟩
    rw [← hFimg S hS] at hm
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := hm
    exact ⟨w, hw, hFi (hΦV w) hz e⟩
  -- the graphs in space
  have hcov : ∀ i, (G i).image ⊆ F '' V := fun i y hy => by
    rcases hg.cover y with ⟨q, hq, rfl⟩ | ⟨k, u, rfl⟩
    · have hn : q ≠ SphereThree.northPole := fun e => hpole i (e ▸ hy)
      exact ⟨ofSphereThree q, fun h => hq ⟨_, h, toSphereThree_ofSphereThree hn⟩,
        congrArg ψ (toSphereThree_ofSphereThree hn)⟩
    · exact (hcore i k u hy).elim
  choose T₀ hnum hTV hcar hstrand hcp using fun i =>
    EmbeddedRibbonGraph.exists_strandsAlong_eq_of_injOn hVo hFi hFl (G i) (hcov i)
  let T : Fin n → SpaceRibbonGraph r := fun i => ⟨T₀ i, (hnum i).trans (hG i)⟩
  have hd : ∀ i, Disjoint L.toLink.image (T i).1.image := fun i =>
    disjoint_right.2 fun z hz => hTV i hz
  refine ⟨Φ '' closedBox, T, ((RibbonTangle.isCompact_closedBox).image hΦ.1.continuous).isClosed,
    disjoint_right.2 fun z ⟨w, _, e⟩ => e ▸ hΦV w, hFimg _ hcube, fun i => ⟨hd i, hcar i⟩,
    fun Ω => ?_⟩
  -- the pictures in space
  have hV : ∀ i, (RibbonPicture.ofGraph (T₀ i)).points ⊆ V := fun i => by
    rw [RibbonPicture.points_ofGraph]; exact hTV i
  have hmap : ∀ i, (RibbonPicture.ofGraph (T₀ i)).map F =
      (RibbonPicture.ofGraph (G i) : RibbonPicture _ _ (𝓡 3) X.manifold.carrier) := fun i =>
    EmbeddedRibbonGraph.map_ofGraph_eq_of_strandsAlong_eq (hstrand i) (hcp i)
  have hpts : ∀ {Q : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))} (U : Set E3),
      (Q.restrict U).points ⊆ Q.points := fun U =>
    union_subset_union (image_mono inter_subset_left)
      (biUnion_subset_biUnion_left fun c hc => hc.1)
  have hdir : ∀ i, ∀ e ∈ (P i).ribbons, e.direction.proj = e.framed.proj := fun i e he => by
    have h' := (congrArg RibbonPicture.ribbons (hshow i).restrict_eq).symm.subset
      (mem_image_of_mem _ he)
    exact hφ.1.injective (RibbonPicture.proj_direction_ofGraph (G i) _ h'.1)
  have hPcol : ∀ i, (P i).points ⊆ Col := fun i z hz => by
    rcases hz with ⟨e, he, rfl⟩ | hz
    · exact (hshow i).ribbon_mem hφ.1.injective he
    · obtain ⟨c, hc, q, rfl⟩ := mem_iUnion₂.1 hz
      obtain ⟨h0, h1, h2⟩ := (hshow i).coupon_mem hφ.1.injective hc q
      refine hcube fun k => ?_
      fin_cases k
      exacts [h0.le, h1, h2.le]
  have hcol : ∀ i, (RibbonPicture.ofGraph (T₀ i)).restrict (Φ '' Col) = (P i).map Φ := fun i => by
    refine RibbonPicture.eq_of_map_eq hFi hFd ((hpts _).trans (hV i)) ?_
      (fun e he => RibbonPicture.proj_direction_ofGraph (T₀ i) e he.1) ?_ ?_
      (J := 𝓡 3) (N := X.manifold.carrier)
    · rw [RibbonPicture.points_map]
      exact image_subset_iff.2 fun z _ => hΦV z
    · rintro _ ⟨e, he, rfl⟩
      exact congrArg Φ (hdir i e he)
    · rw [RibbonPicture.restrict_congr _ (U' := F ⁻¹' (φ '' Col))
          fun z hz => hiff Col subset_rfl z (hV i hz),
        ← RibbonPicture.restrict_map, hmap, (hshow i).restrict_eq,
        RibbonPicture.map_map_of_eventuallyEq (hdir i) (fun z hz => hΦF z (hPcol i hz))
          (fun z _ => hΦ.2.1.mdifferentiable (by simp) z)
          fun z _ => (hFl _ (hΦV z)).mdifferentiableAt (by simp)]
  have hout : ∀ i j, (RibbonPicture.ofGraph (T₀ i)).restrict (Φ '' closedBox)ᶜ =
      (RibbonPicture.ofGraph (T₀ j)).restrict (Φ '' closedBox)ᶜ := fun i j => by
    refine RibbonPicture.eq_of_map_eq hFi hFd ((hpts _).trans (hV i)) ((hpts _).trans (hV j))
      (fun e he => RibbonPicture.proj_direction_ofGraph (T₀ i) e he.1)
      (fun e he => RibbonPicture.proj_direction_ofGraph (T₀ j) e he.1) ?_
      (J := 𝓡 3) (N := X.manifold.carrier)
    have key : ∀ k, ((RibbonPicture.ofGraph (T₀ k)).restrict (Φ '' closedBox)ᶜ).map F =
        ((RibbonPicture.ofGraph (G k)).restrict (φ '' closedBox)ᶜ :
          RibbonPicture _ _ (𝓡 3) X.manifold.carrier) := fun k => by
      rw [RibbonPicture.restrict_congr _ (U := (Φ '' closedBox)ᶜ)
        (U' := F ⁻¹' (φ '' closedBox)ᶜ) fun z hz => not_congr (hiff _ hcube z (hV k hz)),
        ← RibbonPicture.restrict_map, hmap]
    rw [key, key, hsame i j]
  -- standard position
  obtain ⟨ψ', hψ'⟩ := exists_ambientIsotopy_eqOn_id hΦ
    (isCompact_closedBall (0 : E3) (4 + δ))
  set m := ψ'.toFun 1
  have hball : ∀ z ∈ Col, ‖z‖ < 4 + δ := fun z hz => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by linarith), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    have h1 : |z 1| ≤ 1 + δ := abs_le.2 hz.2.2
    nlinarith [hz.1, hz.2.1, abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2)]
  have hmΦ : ∀ z ∈ Col, m ∘ Φ =ᶠ[𝓝 z] _root_.id := fun z hz => by
    filter_upwards [(continuous_norm.continuousAt (x := z)).eventually
      (gt_mem_nhds (hball z hz))] with w hw
    exact hψ' w (mem_closedBall_zero_iff.2 hw.le)
  have hpre : ∀ S ⊆ Col, m ⁻¹' S = Φ '' S := fun S hS => by
    ext y
    constructor
    · intro hy
      exact ⟨m y, hy, ψ'.injective_at 1 (hmΦ _ (hS hy)).self_of_nhds⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_preimage, show m (Φ w) = w from (hmΦ _ (hS hw)).self_of_nhds]
      exact hw
  -- each colouring of the loops
  have hd' : ∀ i, Disjoint L.toFramedLink.image (T i).1.image := fun i => by
    rw [L.toFramedLink_image_eq]; exact hd i
  simp only [SpaceRibbonGraph.valueWithLoops, dif_pos (hd' _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [mul_left_comm (a _)]
  rw [← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  set K : Fin n → SpaceRibbonGraph r := fun i =>
    ((T i).withLoops L.toFramedLink c (hd' i)).moved ψ' with hK
  have himm : ∀ u y, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ'.toFun u) y) := fun u y => by
    rw [mfderiv_eq_fderiv]
    have d1 := (ψ'.smooth_at u).differentiable (by simp) y
    have d2 := (ψ'.smooth_inv_at u).differentiable (by simp) (ψ'.toFun u y)
    have e := (d2.hasFDerivAt.comp y d1.hasFDerivAt).unique
      ((funext (ψ'.left_inv u) : ψ'.invFun u ∘ ψ'.toFun u = _root_.id) ▸ hasFDerivAt_id y)
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  have hval : ∀ i, (K i).value = ((T i).withLoops L.toFramedLink c (hd' i)).value := fun i => by
    refine (SpaceRibbonGraph.value_eq_of_isIsotopic ?_).symm
    have hsm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × E3 => ψ'.toFun p.1 p.2 := by
      have h2 := ψ'.smooth.contMDiff
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at *
    exact ClosedEmbeddedRibbonGraph.isIsotopic_map (g := ψ'.toFun) _ hsm ψ'.injective_at
      himm ψ'.map_zero
  simp only [← hval]
  set A := (L.toFramedLink.toRibbonGraph
    (Coupon := CouponColour (UnrolledWeightModule r)) c).1 with hA
  have hpic : ∀ i, RibbonPicture.ofGraph (K i).1 =
      (((RibbonPicture.ofGraph A).union (RibbonPicture.ofGraph (T₀ i))).map m :
        SpacePicture _ _) := fun i => by
    refine (EmbeddedRibbonGraph.ofGraph_map _ (ψ'.smooth_at 1).contMDiff
      (ψ'.injective_at 1) (himm 1)).trans ?_
    exact congrArg _ (RibbonPicture.ofGraph_union A (T₀ i)
      (by rw [hA, FramedLink.image_toRibbonGraph]; exact hd' i))
  have hA0 : ∀ S : Set E3, (RibbonPicture.ofGraph A).restrict (Φ '' S) = (∅, ∅) := fun S => by
    have hoff : ∀ y ∈ (RibbonPicture.ofGraph A).points, y ∉ Φ '' S := by
      rintro y hy ⟨w, -, rfl⟩
      rw [RibbonPicture.points_ofGraph, hA, FramedLink.image_toRibbonGraph,
        L.toFramedLink_image_eq] at hy
      exact hΦV w hy
    exact Prod.ext (eq_empty_of_forall_notMem fun e he => hoff _ (.inl ⟨e, he.1, rfl⟩) he.2)
      (eq_empty_of_forall_notMem fun e ⟨he, q, hq⟩ =>
        hoff _ (.inr (mem_iUnion₂.2 ⟨e, he, q, rfl⟩)) hq)
  have hKcol : ∀ i, (RibbonPicture.ofGraph (K i).1).restrict Col = P i := fun i => by
    rw [hpic, RibbonPicture.restrict_map, hpre Col subset_rfl, RibbonPicture.restrict_union,
      hA0, hcol]
    simp only [RibbonPicture.union, RibbonPicture.ribbons, RibbonPicture.coupons, empty_union]
    rw [RibbonPicture.map_map_of_eventuallyEq (k := _root_.id) (hdir i)
      (fun z hz => hmΦ z (hPcol i hz)) (fun z _ => hΦ.2.1.mdifferentiable (by simp) z)
      fun z _ => ((ψ'.smooth_at 1).contMDiff.mdifferentiable (by simp)) _]
    exact Prod.ext
      (by simp [RibbonPicture.map, RibbonPicture.ribbons, tangentMap_id, RibbonPoint.framed,
        RibbonPoint.direction, RibbonPoint.colour])
      (by simp [RibbonPicture.map, RibbonPicture.coupons])
  refine SpaceRibbonGraph.sum_mul_value_eq_zero_of_substitution K a d (fun i j => ?_) (fun i => ?_)
    hδ (x := x) (x' := x') (fun i => ⟨?_, ?_⟩) hP h
  · show (RibbonPicture.ofGraph (K i).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph (K j).1).restrict closedBoxᶜ
    rw [hpic, hpic, RibbonPicture.restrict_map, RibbonPicture.restrict_map, preimage_compl,
      hpre _ hcube, RibbonPicture.restrict_union, RibbonPicture.restrict_union, hout i j]
  · show IsDrawing ((RibbonPicture.ofGraph (K i).1).restrict closedBox) (d i)
    rw [← RibbonPicture.restrict_restrict _ hcube, hKcol]
    exact (hshow i).isDrawing
  · refine SpaceRibbonGraph.isStraightRow_of_restrict (U := Col)
      (columnBox_subset le_rfl (by linarith)) ?_
    rw [hKcol]
    exact (hshow i).below
  · refine SpaceRibbonGraph.isStraightRow_of_restrict (U := Col)
      (columnBox_subset (by linarith) le_rfl) ?_
    rw [hKcol]
    exact (hshow i).above

end ColouredTriple

end Canon

end
