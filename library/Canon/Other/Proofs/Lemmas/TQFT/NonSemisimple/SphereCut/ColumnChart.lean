import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BallPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.EncircledCube
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ProfileColumn
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.RowFraming
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.CubeVariation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CollarPicture

/-!
# The chart of a column across a cut sphere

The column in the collar of the first ball of a sphere cut, extended to all of space inside the
collar and carried by the cut map, is a chart of the cut cobordism. Its cube shows the identity of
the ends of the sphere, with straight rows below and above.

## Main results

* `Canon.DecoratedCobordism.IsSphereCut.exists_columnChart`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

open Skein (RibbonPicture SpacePicture IsPositiveEmbedding ShowsInCube columnBox)
open Skein.Torus (squash squash_abs_lt squash_eq_self contDiff_squash deriv_squash_pos)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Skein.RibbonPicture

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- In the range of a map with surjective differentials a picture is the image of its preimage. -/
lemma map_preimage {f : M → N} (hd : ∀ x, Surjective (mfderiv I J f x))
    {P : RibbonPicture κ Coupon J N} (hP : P.points ⊆ range f)
    (hv : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj) :
    ((P.preimage f : RibbonPicture κ Coupon I M).map f : RibbonPicture κ Coupon J N) = P := by
  have ht : ∀ a : TangentBundle J N, a.proj ∈ range f → ∃ b, tangentMap I J f b = a := by
    rintro ⟨_, v⟩ ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := hd x v
    exact ⟨⟨x, w⟩, rfl⟩
  refine Prod.ext (image_preimage_eq_of_subset fun d hd' => ?_)
    (image_preimage_eq_of_subset fun c hc => ?_)
  · have hm : d.framed.proj ∈ range f := hP (.inl ⟨d, hd', rfl⟩)
    obtain ⟨a, ha⟩ := ht _ hm
    obtain ⟨b, hb⟩ := ht _ ((hv d hd').symm ▸ hm)
    exact ⟨(a, b, d.colour), Prod.ext ha (Prod.ext hb rfl)⟩
  · choose g hg using fun p => hP (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩) : c.1 p ∈ P.points)
    exact ⟨(g, c.2), Prod.ext (funext hg) rfl⟩

end Skein.RibbonPicture

/-- A rising profile that moves no height of absolute value at most eleven tenths. -/
private def bandProfile (y : ℝ) : ℝ := 11 / 10 * squash (10 / 11 * y)

private lemma contDiff_bandProfile : ContDiff ℝ ∞ bandProfile :=
  contDiff_const.mul (contDiff_squash.comp (contDiff_const.mul contDiff_id))

private lemma deriv_bandProfile_pos (y : ℝ) : 0 < deriv bandProfile y := by
  have h : HasDerivAt bandProfile
      (11 / 10 * (deriv squash (10 / 11 * y) * (10 / 11 * 1))) y :=
    ((contDiff_squash.differentiable (by simp) _).hasDerivAt.comp y
      ((hasDerivAt_id y).const_mul (10 / 11))).const_mul _
  rw [h.deriv]
  linarith [deriv_squash_pos (10 / 11 * y)]

private lemma abs_bandProfile_lt (y : ℝ) : |bandProfile y| < 7 / 2 := by
  rw [bandProfile, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11 / 10)]
  linarith [squash_abs_lt (10 / 11 * y)]

private lemma bandProfile_eq_self {y : ℝ} (hy : |y| ≤ 11 / 10) : bandProfile y = y := by
  rw [bandProfile, squash_eq_self (by rw [abs_mul]; norm_num; linarith)]
  ring

namespace DecoratedCobordism.IsSphereCut

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M N : DecoratedCobordism S T}
  {φ₁ φ₂ : E3 → N.Carrier} {e : N.Carrier → M.Carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- **The chart of a column across a cut sphere.** A thin column in the collar of the first ball is
carried by the cut map onto a column of a positive chart of the cut cobordism, in whose cube the
graph shows the identity of the ends of the sphere. -/
theorem exists_columnChart (h : M.IsSphereCut N φ₁ φ₂ e t x P₁ P₂) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) (1 / 20)) {x' : Fin t.length → ℝ} (hx : ∀ j, x j = c * x' j)
    (hx' : ∀ j, |x' j| < 1) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 10)) :
    ∃ χ : E3 → M.Carrier, IsPositiveEmbedding M.bordism.orientation χ ∧
      (∀ z ∈ columnBox (-(1 + δ)) (1 + δ), χ z = e (φ₁ (capColumn c z))) ∧
      range χ ⊆ e '' (φ₁ '' collarShell) ∧
      ∃ P, ShowsInCube χ M.graph (SlicedTangle.id t) δ x' x' P := by
  set col := profileColumn c bandProfile
  set B : Set E3 := columnBox (-(1 + δ)) (1 + δ)
  have hc' : c ∈ Ioc (0 : ℝ) (1 / 15) := ⟨hc.1, hc.2.trans (by norm_num)⟩
  have hshell : ∀ z, col z ∈ collarShell := fun z => by
    obtain ⟨h2, h3⟩ := norm_profileColumn_mem abs_bandProfile_lt (Ioc_subset_Icc_self hc') z
    exact ⟨by linarith, by linarith⟩
  have hout : ∀ z, φ₁ (col z) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := fun z =>
    h.collar_subset_compl (.inl ⟨_, hshell z, rfl⟩)
  have hcs : ContDiff ℝ ∞ col := contDiff_profileColumn c contDiff_bandProfile
  have hcd : ∀ z, MDifferentiableAt (𝓡 3) (𝓡 3) col z := fun z =>
    hcs.contMDiff.mdifferentiableAt (by simp)
  have hci : Injective col :=
    profileColumn_injective hc.1.ne' (strictMono_of_deriv_pos deriv_bandProfile_pos).injective
  have hed : ∀ z, MDifferentiableAt (collarModel 2) (collarModel 2) e (φ₁ (col z)) := fun z =>
    (h.exterior.isLocalDiffeomorphAt _ (hout z)).mdifferentiableAt (by simp)
  have hφd : ∀ v, MDifferentiableAt (𝓡 3) (collarModel 2) φ₁ v := fun v =>
    h.chart₁.2.1.mdifferentiableAt (by simp)
  have hfd : ∀ z, MDifferentiableAt (𝓡 3) (collarModel 2) (e ∘ φ₁) (col z) := fun z =>
    (hed z).comp _ (hφd _)
  have hinj : Injective ((e ∘ φ₁) ∘ col) := fun v w hvw => hci <| by
    rcases h.eq_iff _ (hout v) _ (hout w) hvw with he | ⟨u, hu, ⟨-, he⟩ | ⟨-, he⟩⟩
    · exact h.chart₁.1.injective he
    all_goals
      exact absurd ⟨_, mem_closedBall_zero_iff.2 (sphereTurn_mem_collarShell hu).2.le, he.symm⟩
        (disjoint_left.1 h.disjoint ⟨_, mem_closedBall_zero_iff.2 (hshell _).2.le, rfl⟩)
  have hχ : IsPositiveEmbedding M.bordism.orientation ((e ∘ φ₁) ∘ col) := by
    refine Skein.isPositiveEmbedding_of_isOrientationPreserving (fun z => ?_) hinj fun z => ?_
    · exact ((h.exterior.isLocalDiffeomorphAt _ (hout z)).contMDiffAt.comp _
        h.chart₁.2.1.contMDiffAt).comp z hcs.contMDiff.contMDiffAt
    · refine PreservesOrientationAt.comp ?_ (preservesOrientationAt_profileColumn hc.1
        contDiff_bandProfile deriv_bandProfile_pos abs_bandProfile_lt z) (hfd z) (hcd z)
      exact PreservesOrientationAt.comp (h.exterior.positive _ (hout z))
        (h.chart₁.isOrientationPreserving _) (hed z) (hφd _)
  have hdir₁ : ∀ d ∈ P₁.ribbons, d.direction.proj = d.framed.proj := fun d hd =>
    h.chart₁.1.injective (RibbonPicture.proj_direction_ofGraph N.graph _
      ((congrArg RibbonPicture.ribbons h.ball₁).superset (mem_image_of_mem _ hd)).1 :)
  have hsub : col '' B ⊆ collarShell := image_subset_iff.2 fun z _ => hshell z
  -- the picture read in the column
  have hnc : (P₁.restrict (col '' B)).coupons = ∅ := subset_empty_iff.1 fun k ⟨hk, p, hp⟩ =>
    h.cap.row.coupons ▸ (⟨hk, p, hsub hp⟩ : k ∈ (P₁.restrict collarShell).coupons)
  have hpts : ∀ z ∈ (P₁.restrict (col '' B)).points, z ∈ col '' B := by
    rintro _ (⟨d, hd, rfl⟩ | hz)
    · exact hd.2
    · simp [hnc] at hz
  set P : SpacePicture _ _ := (P₁.restrict (col '' B)).preimage col
  have hPmap : P.map col = P₁.restrict (col '' B) := by
    refine RibbonPicture.map_preimage (fun z => ?_)
      (fun z hz => image_subset_range _ _ (hpts z hz)) fun d hd => hdir₁ d hd.1
    exact ((preservesOrientationAt_profileColumn hc.1 contDiff_bandProfile deriv_bandProfile_pos
      abs_bandProfile_lt z).bijective).surjective
  have hdirP : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj := fun d hd =>
    hci (hdir₁ _ hd.1 :)
  have hR : (RibbonPicture.ofGraph M.graph).restrict (((e ∘ φ₁) ∘ col) '' B) =
      P.map ((e ∘ φ₁) ∘ col) := by
    have hball : col '' B ⊆ closedBall 0 4 := fun v hv =>
      mem_closedBall_zero_iff.2 (hsub hv).2.le
    rw [image_comp, image_comp, ← h.picture_image (U := φ₁ '' (col '' B))
        ((image_mono hsub).trans (subset_union_left.trans h.collar_subset_compl)),
      RibbonPicture.restrict_image_of_subset h.chart₁.1.injective h.ball₁ hball,
      RibbonPicture.map_map_of_eventuallyEq (k := e ∘ φ₁) (P := P₁.restrict (col '' B))
        (fun d hd => hdir₁ d hd.1)
        (fun z _ => Filter.Eventually.of_forall fun _ => rfl) (fun z _ => hφd z)
        (fun z hz => by obtain ⟨w, -, rfl⟩ := hpts z hz; exact hed w),
      ← hPmap]
    exact RibbonPicture.map_map_of_eventuallyEq hdirP
      (fun z _ => Filter.Eventually.of_forall fun _ => rfl) (fun z _ => hcd z) fun z _ => hfd z
  have hrow : Skein.IsStraightRow P t x' (-(1 + δ)) (1 + δ) := by
    refine h.cap.row.isStraightRow_profileColumn hc' hx hx' hdirP contDiff_bandProfile
      deriv_bandProfile_pos abs_bandProfile_lt ?_
    show (P.restrict B).map col = (P₁.restrict collarShell).restrict (col '' B)
    rw [RibbonPicture.restrict_restrict _ hsub, ← hci.preimage_image (s := B),
      ← RibbonPicture.restrict_map, hPmap, hci.preimage_image,
      RibbonPicture.restrict_restrict _ subset_rfl]
  have hend : ∀ i k m, M.graph.endpoint (i, k) = Sum.inr m →
      M.graph.curve (Sum.inr i) ((k : ℕ) : ℝ) ∉ ((e ∘ φ₁) ∘ col) '' B :=
    fun i k m hk ⟨z, _, hz⟩ =>
      IsCubeFamily.notMem_boundary hχ z (hz ▸ M.free_mem_boundary hk)
  have hmid : Skein.IsStraightRow P t x' (-1) 1 :=
    hrow.mono (by linarith [hδ.1]) (by linarith [hδ.1])
  refine ⟨_, hχ, fun z hz => ?_, ?_, P,
    ⟨hR, ?_, hrow.mono le_rfl (by linarith [hδ.1]), hrow.mono (by linarith [hδ.1]) le_rfl⟩⟩
  · refine congrArg (e ∘ φ₁) (show capColumn c _ = capColumn c z from congrArg _ ?_)
    have h1 : |z 1| ≤ 11 / 10 :=
      abs_le.2 ⟨by linarith [hz.2.2.1, hδ.2], by linarith [hz.2.2.2, hδ.2]⟩
    ext i
    fin_cases i <;> simp [squash_eq_self hz.1, squash_eq_self hz.2.1, bandProfile_eq_self h1]
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, ⟨_, hshell z, rfl⟩, rfl⟩
  · exact hmid.isDrawing_id (Skein.closedBox_eq_columnBox ▸ hmid.isOfArcs_of_map hχ hR
      (Skein.columnBox_subset (by linarith [hδ.1]) (by linarith [hδ.1])) hend (by norm_num))

end DecoratedCobordism.IsSphereCut

end Canon

end
