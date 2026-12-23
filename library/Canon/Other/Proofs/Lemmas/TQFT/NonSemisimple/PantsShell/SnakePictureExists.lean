import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.InSpacePlanar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.SumPlanar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.TubeCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.LowerShell
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Outside
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.PantsSide
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakePicture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Beside
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SumThroughEmpty

/-!
# The snake is a picture in space

A cylinder of lanes beside a creation picture, followed by a shell picture beside a cylinder of
lanes, fills the region of the snake: the four shells meet in three spheres, along which the
collars are the two sides of one radial map.

## Main results

* `Canon.PantsShell.exists_isSnakePicture`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.PantsShell

open RoundPants (leftCentre rightCentre)
open DecoratedSurface (gradingSphere Relabelling)
open DecoratedCobordism (IsComposite)
open Canon.Manifold

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The three spheres in the middle of the snake. -/
private abbrev Mid := UnitSphere 2 ⊕ (UnitSphere 2 ⊕ UnitSphere 2)

/-- Where the three spheres lie. -/
private def midPlace : Mid → E3 :=
  Sum.elim (fun x ↦ toShell (leftCentre + (x : E3)))
    (Sum.elim (fun x ↦ toShell (rightCentre + (x : E3)))
      fun x ↦ leftShell (3 * sphereHeight) (x : E3))

/-- The rates of the collars at the three spheres. -/
private def midRate : Mid → ℝ :=
  Sum.elim (fun _ ↦ 1 / 4) (Sum.elim (fun _ ↦ -1 / 4) fun _ ↦ 1 / 4)

/-- The radial map through the three spheres. -/
private def midCollar (p : Mid × ℝ) : E3 :=
  RadialCollar.radius (midRate p.1) 1 p.2 • midPlace p.1

private theorem contMDiff_midPlace : ContMDiff (𝓡 2) (𝓡 3) ∞ midPlace := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have key : ∀ {g : E3 → E3}, (∀ v : UnitSphere 2, ContDiffAt ℝ ∞ g (v : E3)) →
      ContMDiff (𝓡 2) (𝓡 3) ∞ fun x : UnitSphere 2 ↦ g (x : E3) := fun hg x ↦
    (hg x).contMDiffAt.comp x (contMDiff_coe_sphere x)
  have hleft : ∀ v : UnitSphere 2, ContDiffAt ℝ ∞ (fun y : E3 ↦ toShell (leftCentre + y))
      (v : E3) := fun v ↦
    (contDiffAt_toShell (left_add_ne_focus (norm_eq_of_mem_sphere v))).comp (v : E3)
      (contDiffAt_const.add contDiffAt_id)
  exact (key hleft).sumElim
    ((key fun v ↦ (contDiffAt_toShell (ne_focus_of_one_le (by
        simp))).comp (v : E3)
      (contDiffAt_const.add contDiffAt_id)).sumElim
      (key fun v ↦ (hleft v).const_smul _))

private theorem contMDiff_midCollar :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ midCollar := by
  have hk : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ midRate :=
    contMDiff_const.sumElim (contMDiff_const.sumElim contMDiff_const)
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ RadialCollar.radius q.1 1 q.2 :=
    contDiff_const.mul ((contDiff_fst.mul (contDiff_collarProfile.comp contDiff_snd)).div_const
      4).exp
  exact (h.contMDiff.comp ((hk.comp contMDiff_fst).prodMk_space contMDiff_snd)).smul
    (contMDiff_midPlace.comp contMDiff_fst)

/-- Near a sphere the radius of a rate run backwards is that of the opposite rate. -/
private theorem radius_flip (σ : ℝ) {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ 1 / 16) :
    RadialCollar.radius (-σ) 1 u = RadialCollar.radius σ 1 (-u) := by
  rw [RadialCollar.radius, RadialCollar.radius, collarProfile_of_le h,
    collarProfile_of_le (by linarith)]
  ring_nf

/-- The sphere of the height of the large one is the image of the right sphere. -/
private theorem exists_toShell_right {z : E3} (hz : ‖z‖ = 2 + √3) :
    ∃ x : UnitSphere 2, toShell (rightCentre + (x : E3)) = z := by
  set p := ofShell z with hp
  have hne : p ≠ focus := fun e ↦ by
    have h := toShell_ofShell z
    rw [← hp, e, toShell_focus] at h
    rw [← h, norm_neg, norm_middle] at hz
    linarith [Real.sqrt_nonneg 3]
  have hN : ‖p - focus‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hne
  have hT := norm_toShell_sq hne
  rw [show toShell p = z from toShell_ofShell z, hz, norm_sq (p - focus),
    norm_sq (p + focus)] at hT
  have key : ‖p - rightCentre‖ ^ 2 = 1 := by
    rw [RoundPants.norm_sq_sub_rightCentre]
    rw [norm_sq (p - focus)] at hN
    simp [focus] at hT hN ⊢
    refine mul_left_cancel₀ (show (6 + 4 * √3 : ℝ) ≠ 0 by positivity) ?_
    linear_combination hT + (-(p 0 - √3) ^ 2 - p 1 ^ 2 - p 2 ^ 2 + 8 * p 0 - 6 - 4 * √3) *
      sqrt_three_sq
  refine ⟨⟨p - rightCentre, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (key.trans (one_pow 2).symm)
  · rw [add_sub_cancel]
    exact toShell_ofShell z

/-- The images of the south poles are below. -/
private theorem midPlace_low {x : UnitSphere 2} (hx : x = SphereCurves.southPole) :
    midPlace (Sum.inl x) 2 ≤ 0 ∧ midPlace (Sum.inr (Sum.inl x)) 2 ≤ 0 ∧
      midPlace (Sum.inr (Sum.inr x)) 2 ≤ 0 := by
  have key : ∀ c : E3, c 2 = 0 → toShell (c + (x : E3)) 2 ≤ 0 := fun c hc ↦ by
    rw [toShell_apply_two]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [PiLp.add_apply, hc, hx]
    simp [SphereCurves.southPole]
  have hl : leftCentre 2 = 0 := by simp
  refine ⟨key _ hl, key _ ?_, ?_⟩
  · simp
  · show (Real.exp _ • toShell (leftCentre + (x : E3))) 2 ≤ 0
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (key _ hl)

private theorem norm_midPlace (x : UnitSphere 2) :
    ‖midPlace (Sum.inl x)‖ = Real.exp (-sphereHeight) ∧
      ‖midPlace (Sum.inr (Sum.inl x))‖ = Real.exp sphereHeight ∧
        ‖midPlace (Sum.inr (Sum.inr x))‖ = Real.exp (3 * sphereHeight) :=
  ⟨(norm_toShell_left (norm_eq_of_mem_sphere x)).trans exp_neg_sphereHeight.symm,
    (norm_toShell_right x).trans exp_sphereHeight.symm,
    norm_leftShell _ (norm_eq_of_mem_sphere x)⟩

/-- A property near a point of a part holds near it in the whole. -/
private theorem eventually_part {X : Type} [TopologicalSpace X] {f : X → Mid}
    (hf : IsOpenEmbedding f) {P : Mid × EuclideanHalfSpace 1 → Prop} {x : X}
    (h : ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), P (f p.1, p.2)) :
    ∀ᶠ p in 𝓝 (f x, (0 : EuclideanHalfSpace 1)), P p :=
  Filter.Eventually.filter_mono
    ((hf.prodMap IsOpenEmbedding.id).map_nhds_eq (x, (0 : EuclideanHalfSpace 1))).ge
    (eventually_map.2 h)

variable {r : ℕ} [r.AtLeastTwo] {l : ℤ}

private theorem basePoint_inl (T U : DecoratedSurface r) (i : Fin T.numComponents) :
    (T.disjointUnion U).basePoint (finSumFinEquiv (Sum.inl i)) = Sum.inl (T.basePoint i) :=
  congrArg (Sum.map T.basePoint U.basePoint) (finSumFinEquiv.symm_apply_apply _)

private theorem basePoint_inr (T U : DecoratedSurface r) (i : Fin U.numComponents) :
    (T.disjointUnion U).basePoint (finSumFinEquiv (Sum.inr i)) = Sum.inr (U.basePoint i) :=
  congrArg (Sum.map T.basePoint U.basePoint) (finSumFinEquiv.symm_apply_apply _)

/-- What a disjoint sum covers along two maps into space. -/
private theorem disjointSum_picture {S T S' T' : DecoratedSurface r}
    (A : DecoratedCobordism S T) (B : DecoratedCobordism S' T') {f : A.Carrier → E3}
    {g : B.Carrier → E3}
    (h : MDifferentiable (collarModel 2) (𝓡 3) (Sum.elim f g : A.Carrier ⊕ B.Carrier → E3)) :
    Sum.elim f g '' (A.disjointSum B).graph.image = f '' A.graph.image ∪ g '' B.graph.image ∧
      (A.disjointSum B).graph.couponsAlong (Sum.elim f g) =
        A.graph.couponsAlong f ∪ B.graph.couponsAlong g ∧
      (A.disjointSum B).graph.strandsAlong (𝓡 3) (Sum.elim f g) univ =
        A.graph.strandsAlong (𝓡 3) f univ ∪ B.graph.strandsAlong (𝓡 3) g univ :=
  ⟨(congrArg (image (Sum.elim f g)) (A.graph.image_disjointSum B.graph)).trans
      ((image_union _ _ _).trans (congrArg₂ (· ∪ ·) (image_image _ _ _) (image_image _ _ _))),
    A.graph.couponsAlong_disjointSum_sumElim B.graph (Sum.elim f g), by
    show (A.graph.disjointSum B.graph).strandsAlong (𝓡 3) (Sum.elim f g ∘ id) univ =
      A.graph.strandsAlong (𝓡 3) (Sum.elim f g ∘ Sum.inl) univ ∪
        B.graph.strandsAlong (𝓡 3) (Sum.elim f g ∘ Sum.inr) univ
    rw [EmbeddedRibbonGraph.strandsAlong_comp_eq_image
        fun _ _ _ _ ↦ ⟨mdifferentiableAt_id, h _⟩,
      EmbeddedRibbonGraph.strandsAlong_disjointSum, image_union,
      EmbeddedRibbonGraph.strandsAlong_comp_eq_image
        fun _ _ _ _ ↦ ⟨mdifferentiableAt_inl _, h _⟩,
      EmbeddedRibbonGraph.strandsAlong_comp_eq_image
        fun _ _ _ _ ↦ ⟨mdifferentiableAt_inr _, h _⟩]⟩

/-- The round shell between two heights. -/
private abbrev band (a b : ℝ) : Set E3 := {y | ‖y‖ ∈ Icc (Real.exp a) (Real.exp b)}

private theorem snakeRegion_closed : snakeRegion.closed = band snakeLow snakeHigh := by
  ext y
  rw [RoundRegion.mem_closed]
  simp [snakeRegion, and_comm]

private theorem shellRegion_eq : shellRegion = band (-sphereHeight) sphereHeight := by
  rw [band, exp_neg_sphereHeight, exp_sphereHeight]
  rfl

private theorem disjoint_band {a b c d : ℝ} (h : b < c) : Disjoint (band a b) (band c d) :=
  disjoint_left.2 fun _ hy hy' ↦ (hy.2.trans_lt (Real.exp_lt_exp.2 h)).not_ge hy'.1

private theorem band_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    band a b ∪ band b c = band a c :=
  shell_union_shell (Real.exp_le_exp.2 hab) (Real.exp_le_exp.2 hbc)

private theorem low_le : snakeLow + 1 / 16 ≤ -sphereHeight := by
  linarith [snakeLow_lt]

/-- The three spheres have no first cohomology. -/
private theorem subsingleton_mid (k l m : ℤ) : Subsingleton (RealFirstCohomology
    ((gradingSphere r k).disjointUnion
      ((gradingSphere r l).disjointUnion (gradingSphere r m))).surface.carrier) := by
  have hs : Subsingleton (RealFirstCohomology (UnitSphere 2)) := by
    have : Subsingleton (singularHomology 1 (UnitSphere 2)) :=
      subsingleton_singularHomology_sphere (m := 2) finrank_euclideanSpace_fin one_ne_zero
        (by norm_num)
    exact ⟨fun u v ↦ AddMonoidHom.ext fun z ↦ by
      rw [Subsingleton.elim (α := singularHomology 1 (UnitSphere 2)) z 0, map_zero, map_zero]⟩
  exact ⟨fun _ _ ↦ RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap (hs.elim _ _)
    (RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap (hs.elim _ _) (hs.elim _ _))⟩

private theorem high_le : 3 * sphereHeight + 1 / 16 ≤ snakeHigh := by
  linarith [lt_snakeHigh]

section

variable {R : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
    (DecoratedSurface.empty r)}
  {E : DecoratedCobordism (DecoratedSurface.empty r)
    ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))}
  {ιR : R.Carrier → E3} {ιE : E.Carrier → E3}

/-- The lanes below beside the creation. -/
private abbrev firstHalf (E : DecoratedCobordism (DecoratedSurface.empty r)
    ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) :=
  ((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
    (Relabelling.sumEmpty (gradingSphere r l) (DecoratedSurface.empty r)).symm

/-- The shell beside the lanes above. -/
private abbrev secondHalf
    (R : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (DecoratedSurface.empty r)) :=
  (R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
    (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l)) (gradingSphere r l)).symm

private abbrev firstMap (ιE : E.Carrier → E3) : (firstHalf E).Carrier → E3 :=
  Sum.elim (cylinderMap snakeLow (-sphereHeight)) ιE

private abbrev secondMap (ιR : R.Carrier → E3) : (secondHalf R).Carrier → E3 :=
  Sum.elim ιR (cylinderMap (3 * sphereHeight) snakeHigh)

private theorem isPlanarIn_first (hE : IsCreationPicture E ιE) : (firstHalf E).IsPlanarIn
    (band snakeLow (-sphereHeight) ∪ band sphereHeight (3 * sphereHeight)) (firstMap ιE) :=
  ((isPlanarIn_cylinderMap low_le l).disjointSum hE.isPlanarIn
    (disjoint_band (by linarith [sphereHeight_pos]))).relabelIn _

private theorem isPlanarIn_second (hR : IsShellPicture R ιR) : (secondHalf R).IsPlanarIn
    (band (-sphereHeight) sphereHeight ∪ band (3 * sphereHeight) snakeHigh) (secondMap ιR) :=
  shellRegion_eq ▸ ((hR.isPlanarIn.disjointSum (isPlanarIn_cylinderMap high_le l)
    (shellRegion_eq ▸ disjoint_band (by linarith [sphereHeight_pos]))).relabelIn _)

private theorem firstMap_outFace (hE : IsCreationPicture E ιE) (y : Mid) :
    firstMap ιE ((firstHalf E).bordism.outFace y) = midPlace y := by
  rcases y with x | x | x
  · refine (cylinderMap_collarTop snakeLow (-sphereHeight) x).self_of_nhds.trans ?_
    rw [halfLineCoord_zero, RadialCollar.radius_zero, one_smul, leftShell_neg_sphereHeight]
    rfl
  · exact hE.outFace_inl x
  · exact hE.outFace_inr x

private theorem secondMap_inFace (hR : IsShellPicture R ιR) (y : Mid) :
    secondMap ιR ((secondHalf R).bordism.inFace y) = midPlace y := by
  rcases y with x | x | x
  · exact hR.inFace_left x
  · exact hR.inFace_right x
  · refine (cylinderMap_collarBot (3 * sphereHeight) snakeHigh x).self_of_nhds.trans ?_
    rw [halfLineCoord_zero, RadialCollar.radius_zero, one_smul]
    rfl

/-- The halves meet in the three spheres alone. -/
private theorem exists_outFace_of_meet (hR : IsShellPicture R ιR) (hE : IsCreationPicture E ιE)
    (p : (firstHalf E).Carrier) (q : (secondHalf R).Carrier)
    (h : firstMap ιE p = secondMap ιR q) : ∃ y, p = (firstHalf E).bordism.outFace y := by
  have hA := (isPlanarIn_cylinderMap (r := r) low_le l).2.2.2.2.1
  have hZ := (isPlanarIn_cylinderMap (r := r) high_le l).2.2.2.2.1
  have hS := shellRegion_eq ▸ hR.isPlanarIn.2.2.2.2.1
  have hU : range ιE = band sphereHeight (3 * sphereHeight) := hE.isPlanarIn.2.2.2.2.1
  rcases p with a | e <;> rcases q with c | b
  · have hn : ‖cylinderMap snakeLow (-sphereHeight) a‖ = Real.exp (-sphereHeight) :=
      le_antisymm (hA.subset ⟨a, rfl⟩).2
        ((hS.subset ⟨c, rfl⟩).1.trans_eq (congrArg norm h).symm)
    replace hn := Real.exp_injective ((norm_cylinderMap _ _ a).symm.trans hn)
    have ht : (a.2 : ℝ) = 1 :=
      (strictMono_shellHeight low_le).injective (hn.trans (shellHeight_one _ _).symm)
    refine ⟨Sum.inl a.1, congrArg Sum.inl ?_⟩
    show a = (gradingSphere r l).identityBordism.outCollar (a.1, 0)
    exact Eq.trans (b := (a.1, ⟨1, by norm_num⟩)) (Prod.ext rfl (Subtype.ext ht))
      ((gradingSphere r l).identityBordism_outFace a.1).symm
  · exact absurd h ((disjoint_band (by linarith [sphereHeight_pos])).ne_of_mem
      (hA.subset ⟨a, rfl⟩) (hZ.subset ⟨b, rfl⟩))
  · have hn : ‖ιE e‖ = 2 + √3 :=
      (le_antisymm ((congrArg norm h).trans_le (hS.subset ⟨c, rfl⟩).2)
        (hU.subset ⟨e, rfl⟩).1).trans exp_sphereHeight
    obtain ⟨x, hx⟩ := exists_toShell_right hn
    exact ⟨Sum.inr (Sum.inl x), congrArg Sum.inr
      (hE.isPlanarIn.2.1 ((hx.symm.trans (hE.outFace_inl x).symm)))⟩
  · have hn : ‖cylinderMap (3 * sphereHeight) snakeHigh b‖ = Real.exp (3 * sphereHeight) :=
      le_antisymm ((congrArg norm h).symm.trans_le (hU.subset ⟨e, rfl⟩).2)
        (hZ.subset ⟨b, rfl⟩).1
    replace hn := Real.exp_injective ((norm_cylinderMap _ _ b).symm.trans hn)
    refine ⟨Sum.inr (Sum.inr b.1), congrArg Sum.inr (hE.isPlanarIn.2.1 ?_)⟩
    refine h.trans (Eq.trans ?_ (hE.outFace_inr b.1).symm)
    show leftShell (shellHeight (3 * sphereHeight) snakeHigh b.2) (Subtype.val b.1) = _
    rw [hn]

private theorem eventually_firstMap_collar (hE : IsCreationPicture E ιE) (y : Mid) :
    ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      firstMap ιE ((firstHalf E).bordism.outCollar p) = midCollar (p.1, -halfLineCoord p.2) := by
  have hsmall : ∀ x : UnitSphere 2, ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)),
      halfLineCoord p.2 ≤ 1 / 16 := fun x ↦
    ((contMDiff_halfLineCoord (n := 0)).continuous.comp continuous_snd).continuousAt.eventually
      (Iic_mem_nhds (show halfLineCoord (0 : EuclideanHalfSpace 1) < 1 / 16 by
        rw [halfLineCoord_zero]; norm_num))
  rcases y with x | x | x
  · refine eventually_part (f := Sum.inl) IsOpenEmbedding.inl ?_
    filter_upwards [cylinderMap_collarTop snakeLow (-sphereHeight) x, hsmall x] with p hp hs
    refine hp.trans ?_
    rw [neg_div, radius_flip _ (halfLineCoord_nonneg _) hs, leftShell_neg_sphereHeight]
    rfl
  · refine eventually_part (f := Sum.inr ∘ Sum.inl)
      (IsOpenEmbedding.inr.comp IsOpenEmbedding.inl) ?_
    filter_upwards [hE.outCollar_inl x, hsmall x] with p hp hs
    refine hp.trans ?_
    rw [← neg_neg (1 / 4 : ℝ), radius_flip _ (halfLineCoord_nonneg _) hs, ← neg_div]
    rfl
  · refine eventually_part (f := Sum.inr ∘ Sum.inr)
      (IsOpenEmbedding.inr.comp IsOpenEmbedding.inr) ?_
    filter_upwards [hE.outCollar_inr x, hsmall x] with p hp hs
    refine hp.trans ?_
    rw [neg_div, radius_flip _ (halfLineCoord_nonneg _) hs]
    rfl

private theorem eventually_secondMap_collar (hR : IsShellPicture R ιR) (y : Mid) :
    ∀ᶠ p in 𝓝 (y, (0 : EuclideanHalfSpace 1)),
      secondMap ιR ((secondHalf R).bordism.inCollar p) = midCollar (p.1, halfLineCoord p.2) := by
  rcases y with x | x | x
  · exact eventually_part (f := Sum.inl) IsOpenEmbedding.inl (hR.inCollar_left x)
  · exact eventually_part (f := Sum.inr ∘ Sum.inl)
      (IsOpenEmbedding.inr.comp IsOpenEmbedding.inl) (hR.inCollar_right x)
  · exact eventually_part (f := Sum.inr ∘ Sum.inr)
      (IsOpenEmbedding.inr.comp IsOpenEmbedding.inr)
      (cylinderMap_collarBot (3 * sphereHeight) snakeHigh x)

/-- Any gluing of the halves is planar in the region of the snake. -/
private theorem exists_planar_snake {S : DecoratedCobordism (gradingSphere r l)
      ((DecoratedSurface.empty r).disjointUnion (gradingSphere r l))}
    {φ : ((firstHalf E).bordism.comp (secondHalf R).bordism).carrier
      ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ S.Carrier}
    (hC : DecoratedCobordism.IsCollarGluing (firstHalf E) (secondHalf R) S φ)
    (hR : IsShellPicture R ιR) (hE : IsCreationPicture E ιE) :
    ∃ ι : S.Carrier → E3,
      (∀ p, ι (φ (((firstHalf E).bordism.gluing (secondHalf R).bordism).inl p)) =
        firstMap ιE p) ∧
      (∀ q, ι (φ (((firstHalf E).bordism.gluing (secondHalf R).bordism).inr q)) =
        secondMap ιR q) ∧
      S.IsPlanarIn snakeRegion.closed ι := by
  set H := sphereHeight with hH
  have hpos := sphereHeight_pos
  have hlow := snakeLow_lt
  have hhigh := lt_snakeHigh
  rw [← hH] at hpos hlow hhigh
  have hunion : (band snakeLow (-H) ∪ band H (3 * H)) ∪
      (band (-H) H ∪ band (3 * H) snakeHigh) =
      snakeRegion.closed := by
    rw [union_union_union_comm, snakeRegion_closed, band_union, band_union, band_union] <;>
      linarith
  let T := (gradingSphere r l).disjointUnion
    ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))
  let south := SphereCurves.southPole
  obtain ⟨iA, hiA⟩ : ∃ i, T.basePoint i = Sum.inl south :=
    ⟨_, basePoint_inl _ _ (0 : Fin 1)⟩
  obtain ⟨iB, hiB⟩ : ∃ i, T.basePoint i = Sum.inr (Sum.inl south) :=
    ⟨_, (basePoint_inr _ _ _).trans (congrArg Sum.inr (basePoint_inl _ _ (0 : Fin 1)))⟩
  obtain ⟨iC, hiC⟩ : ∃ i, T.basePoint i = Sum.inr (Sum.inr south) :=
    ⟨_, (basePoint_inr _ _ _).trans (congrArg Sum.inr (basePoint_inr _ _ (0 : Fin 1)))⟩
  have hbase : ∀ i, T.basePoint i = Sum.inl south ∨ T.basePoint i = Sum.inr (Sum.inl south) ∨
      T.basePoint i = Sum.inr (Sum.inr south) := fun i ↦ by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · exact Or.inl (basePoint_inl _ _ i)
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · exact Or.inr (Or.inl ((basePoint_inr _ _ _).trans
        (congrArg Sum.inr (basePoint_inl _ _ i))))
    · exact Or.inr (Or.inr ((basePoint_inr _ _ _).trans
        (congrArg Sum.inr (basePoint_inr _ _ i))))
  obtain ⟨nA, nB, nC⟩ := norm_midPlace south
  obtain ⟨lA, lB, lC⟩ := midPlace_low (x := south) rfl
  rw [← hH] at nA nB nC
  have hmem : ∀ {u a b : ℝ} {y : E3}, ‖y‖ = Real.exp u → a ≤ u → u ≤ b → y ∈ band a b :=
    fun {u a b y} e h h' ↦ by
      show ‖y‖ ∈ Icc (Real.exp a) (Real.exp b)
      rw [e]
      exact ⟨Real.exp_le_exp.2 h, Real.exp_le_exp.2 h'⟩
  have hjoin : ∀ {a b : ℝ} {s : Set E3} {x y x' y' : E3}, band a b ⊆ s → x = x' → y = y' →
      x' ∈ band a b → x' 2 ≤ 0 → y' ∈ band a b → y' 2 ≤ 0 →
      JoinedIn (s ∩ {v : E3 | v 2 ≤ 0}) x y := fun {a b s x y x' y'} hs e e' h h2 h' h2' ↦ by
    rw [e, e']
    exact (joinedIn_lowerShell (Real.exp_pos _) h h2 h' h2').mono (inter_subset_inter_left _ hs)
  have hout : ∀ {i y}, T.basePoint i = y →
      firstMap ιE ((firstHalf E).bordism.outFace (T.basePoint i)) = midPlace y :=
    fun e ↦ (firstMap_outFace hE _).trans (congrArg midPlace e)
  have hin : ∀ {i y}, T.basePoint i = y →
      secondMap ιR ((secondHalf R).bordism.inFace (T.basePoint i)) = midPlace y :=
    fun e ↦ (secondMap_inFace hR _).trans (congrArg midPlace e)
  have hA := (isPlanarIn_cylinderMap (r := r) low_le l).2.2.2.2.1
  have hZ := (isPlanarIn_cylinderMap (r := r) high_le l).2.2.2.2.1
  have hS : range ιR = band (-H) H := hR.isPlanarIn.2.2.2.2.1.trans shellRegion_eq
  have hU : range ιE = band H (3 * H) := hE.isPlanarIn.2.2.2.2.1
  -- the two lower spheres are joined in the shell, the two upper ones in the creation
  have hmiddle : ∀ i,
      (JoinedIn ((band snakeLow (-H) ∪ band H (3 * H)) ∩ {v : E3 | v 2 ≤ 0})
          (firstMap ιE ((firstHalf E).bordism.outFace (T.basePoint i)))
          (firstMap ιE ((firstHalf E).bordism.outFace (T.basePoint iB)))) ∨
        JoinedIn ((band (-H) H ∪ band (3 * H) snakeHigh) ∩ {v : E3 | v 2 ≤ 0})
          (secondMap ιR ((secondHalf R).bordism.inFace (T.basePoint i)))
          (secondMap ιR ((secondHalf R).bordism.inFace (T.basePoint iB))) := fun i ↦ by
    rcases hbase i with e | e | e
    · exact Or.inr (hjoin subset_union_left (hin e) (hin hiB)
        (hmem nA le_rfl (by linarith)) lA (hmem nB (by linarith) le_rfl) lB)
    · exact Or.inr (hjoin subset_union_left (hin e) (hin hiB)
        (hmem nB (by linarith) le_rfl) lB (hmem nB (by linarith) le_rfl) lB)
    · exact Or.inl (hjoin subset_union_right (hout e) (hout hiB)
        (hmem nC (by linarith) le_rfl) lC (hmem nB le_rfl (by linarith)) lB)
  obtain ⟨ι, hl, hr, hι⟩ := hC.exists_isPlanarIn_union (isPlanarIn_first hE) (isPlanarIn_second hR)
    (by
      rw [hunion, snakeRegion_closed]
      exact isSimplyConnected_lowerShell (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith)))
    (fun p _ hp ↦ by
      rcases p with a | e
      · exact ⟨iA, hjoin subset_union_left rfl (hout hiA) (hA.subset ⟨a, rfl⟩) hp
          (hmem nA (by linarith) le_rfl) lA⟩
      · exact ⟨iB, hjoin subset_union_right rfl (hout hiB) (hU.subset ⟨e, rfl⟩) hp
          (hmem nB le_rfl (by linarith)) lB⟩)
    (fun q _ hq ↦ by
      rcases q with c | b
      · exact ⟨iA, hjoin subset_union_left rfl (hin hiA) (hS.subset ⟨c, rfl⟩) hq
          (hmem nA le_rfl (by linarith)) lA⟩
      · exact ⟨iC, hjoin subset_union_right rfl (hin hiC) (hZ.subset ⟨b, rfl⟩) hq
          (hmem nC le_rfl (by linarith)) lC⟩)
    (fun i j _ _ ↦ Relation.ReflTransGen.trans (.single (hmiddle i))
      (.single ((hmiddle j).imp JoinedIn.symm JoinedIn.symm)))
    (exists_outFace_of_meet hR hE) (fun y ↦ contMDiff_midCollar (y, 0))
    (eventually_firstMap_collar hE) (eventually_secondMap_collar hR)
  exact ⟨ι, hl, hr, hunion ▸ hι⟩

end

/-- A cylinder beside a creation picture followed by a shell picture beside a cylinder is a snake
picture, of weight zero when the weight of the creation undoes that of the shell. -/
theorem exists_isSnakePicture
    {R : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (DecoratedSurface.empty r)}
    {E : DecoratedCobordism (DecoratedSurface.empty r)
      ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))}
    {ιR : R.Carrier → E3} {ιE : E.Carrier → E3}
    (hR : IsShellPicture R ιR) (hE : IsCreationPicture E ιE) (hw : E.weight = -R.weight) :
    ∃ (S : DecoratedCobordism (gradingSphere r l)
        ((DecoratedSurface.empty r).disjointUnion (gradingSphere r l))) (ι : S.Carrier → E3),
      IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
          (Relabelling.sumEmpty (gradingSphere r l) (DecoratedSurface.empty r)).symm)
        ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
          (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
            (gradingSphere r l)).symm) S ∧
      IsSnakePicture S ι ∧ S.weight = 0 := by
  let D := gradingSphere r l
  obtain ⟨S, φ, hC⟩ := DecoratedCobordism.exists_isCollarGluing (firstHalf E) (secondHalf R)
    ((D.hasAdaptedCollar_identityCylinder.disjointSum hE.hasAdaptedCollar).relabelIn _)
    ((hR.hasAdaptedInCollar.disjointSum D.hasAdaptedInCollar_identityCylinder).relabelIn _)
  obtain ⟨ι, hl, hr, hι⟩ := exists_planar_snake hC hR hE
  -- the picture
  obtain ⟨hpic, hcoup, hstr⟩ :=
    DecoratedCobordism.IsCollarGluing.picture_inSpace hC (hι.1.mdifferentiable (by simp)) hl hr
  obtain ⟨himg₁, hcp₁, hs₁⟩ := disjointSum_picture D.identityCylinder E
    ((isPlanarIn_first hE).1.mdifferentiable (by simp))
  obtain ⟨himg₂, hcp₂, hs₂⟩ := disjointSum_picture R D.identityCylinder
    ((isPlanarIn_second hR).1.mdifferentiable (by simp))
  have hlanes : ∀ {a b : ℝ}, a + 1 / 16 ≤ b →
      D.identityCylinder.graph.strandsAlong (𝓡 3) (cylinderMap a b) univ =
        {q | ∃ i, ∃ w ∈ Icc a b, q = laneStrand l i w} := fun h ↦ strandsAlong_cylinderMap h l
  have hweight : S.weight = 0 := by
    have := subsingleton_mid (r := r) l (-l) l
    rw [hC.weight, Subsingleton.elim ((firstHalf E).bordism.pushLagrangian D.lagrangian)
        (D.disjointUnion ((gradingSphere r (-l)).disjointUnion D)).lagrangian,
      maslovIndex_self (ClosedOrientedManifold.cupForm_isAlt _)]
    show (0 + E.weight) + (R.weight + 0) - 0 = 0
    omega
  refine ⟨S, ι, ⟨_, _, S, DecoratedCobordism.isDiffeomorphic_refl _,
      DecoratedCobordism.isDiffeomorphic_refl _, DecoratedCobordism.isDiffeomorphic_refl S,
      hC.isGluing⟩, ⟨hι,
    hC.hasAdaptedCollar ((DecoratedCobordism.HasAdaptedCollar.disjointSum
      (DecoratedCobordism.hasAdaptedCollar_of_empty R)
      D.hasAdaptedCollar_identityCylinder).relabelIn _),
    hC.hasAdaptedInCollar ((D.hasAdaptedInCollar_identityCylinder.disjointSum
      (DecoratedCobordism.hasAdaptedInCollar_of_empty E)).relabelIn _),
    ?_, ?_, ?_, ?_, ?_, ?_⟩, hweight⟩
  · intro x z
    rw [hC.inCollar]
    exact hl _
  · intro x z
    rw [hC.outCollar]
    exact hr _
  · refine (hpic.trans (congrArg₂ (· ∪ ·)
      (himg₁.trans (congrArg₂ (· ∪ ·) (image_cylinderMap low_le l r) hE.image_eq))
      (himg₂.trans (congrArg₂ (· ∪ ·) hR.image_eq (image_cylinderMap high_le l r))))).trans ?_
    rw [image_union slicePoint (shellNet l) (turnSlice '' shellNet l)]
    ext y
    constructor
    · rintro ((⟨w, hw, _, ⟨i, rfl⟩, rfl⟩ | h) | h | ⟨w, hw, _, ⟨i, rfl⟩, rfl⟩)
      exacts [Or.inl (mem_iUnion.2 ⟨i, w, Or.inl hw, rfl⟩), Or.inr (Or.inr h), Or.inr (Or.inl h),
        Or.inl (mem_iUnion.2 ⟨i, w, Or.inr hw, rfl⟩)]
    · rintro (h | h | h)
      · obtain ⟨i, w, hw | hw, rfl⟩ := mem_iUnion.1 h
        exacts [Or.inl (Or.inl ⟨w, hw, _, ⟨i, rfl⟩, rfl⟩),
          Or.inr (Or.inr ⟨w, hw, _, ⟨i, rfl⟩, rfl⟩)]
      exacts [Or.inr (Or.inl h), Or.inl (Or.inr h)]
  · have hnone : ∀ g : D.identityCylinder.Carrier → E3,
        D.identityCylinder.graph.couponsAlong g = ∅ := fun g ↦
      eq_empty_of_forall_notMem (by rintro _ ⟨c, -⟩; exact c.elim0)
    refine (hcoup.trans (congrArg₂ (· ∪ ·)
      (hcp₁.trans (congrArg₂ (· ∪ ·) (hnone _) hE.coupons_eq))
      (hcp₂.trans (congrArg₂ (· ∪ ·) hR.coupons_eq (hnone _))))).trans ?_
    rw [empty_union, union_empty, union_comm, singleton_union]
  · intro i w hw
    refine hstr.ge ?_
    exact hw.elim (fun h ↦ Or.inl (hs₁.ge (Or.inl ((hlanes low_le).ge ⟨i, w, h, rfl⟩))))
      fun h ↦ Or.inr (hs₂.ge (Or.inr ((hlanes high_le).ge ⟨i, w, h, rfl⟩)))
  · intro q hq
    rcases hstr.le hq with h | h
    · rcases hs₁.le h with h | h
      · obtain ⟨i, w, hw, rfl⟩ := (hlanes low_le).le h
        exact Or.inl ⟨i, w, Or.inl hw, rfl⟩
      · exact Or.inr (Or.inr (hE.strands q h))
    · rcases hs₂.le h with h | h
      · exact Or.inr (Or.inl (hR.strands q h))
      · obtain ⟨i, w, hw, rfl⟩ := (hlanes high_le).le h
        exact Or.inl ⟨i, w, Or.inr hw, rfl⟩

end Canon.PantsShell

end
