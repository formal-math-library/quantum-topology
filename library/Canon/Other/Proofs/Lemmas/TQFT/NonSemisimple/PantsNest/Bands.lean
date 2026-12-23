import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Branches
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Pieces
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Spokes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bands of the two nestings

The picture of either nesting consists of two squares and of arcs in the plane `y = 0` with their
fields: the branchlets of the outer pants, those of the inner pants shrunk into their hole, and
the radii of the shell in the other hole.

## Main definitions

* `Canon.RoundPants.nestPicture`: the picture of either nesting.
* `Canon.RoundPants.bandCurve`, `Canon.RoundPants.bandField`, `Canon.RoundPants.bandPoint`.

## Main results

* `Canon.RoundPants.mem_ribbons_nestPicture`, `Canon.RoundPants.coupons_nestPicture`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (RibbonPicture RibbonPoint SpacePicture)
open Skein.RibbonExamples (framedPoint)
open DecoratedSurface (gradingSphere gradingColour gradingPoint)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The shell -/

theorem hasDerivAt_shellLog (t : ℝ) :
    HasDerivAt shellLog (1 / 16 + deriv step t * (Real.log 4 - 1 / 16)) t := by
  have h := hasDerivAt_step t
  have hi := hasDerivAt_id' t
  exact (((h.const_sub 1).mul ((hi.div_const 16).sub_const (Real.log 4))).add
    (h.mul ((hi.sub_const 1).div_const 16))).congr_deriv (by ring)

theorem one_sixteenth_lt_log_four : (1 : ℝ) / 16 < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_le_exp.2 (show (1 : ℝ) / 16 ≤ 1 by norm_num)
  linarith [Real.exp_one_lt_three]

theorem exists_deriv_shellRadius (t : ℝ) : ∃ b, 0 < b ∧ HasDerivAt shellRadius b t :=
  ⟨_, mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (deriv_step_nonneg t) (sub_nonneg.2 one_sixteenth_lt_log_four.le))),
    (hasDerivAt_shellLog t).exp⟩

theorem contDiff_shellRadius : ContDiff ℝ ∞ shellRadius := by
  have := contDiff_step
  unfold shellRadius shellLog
  fun_prop

theorem shellRadius_ends : shellRadius 0 = 1 / 4 ∧ shellRadius 1 = 1 := by
  simp [shellRadius, shellLog, Real.exp_neg, Real.exp_log]

theorem shellRadius_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : shellRadius t ∈ Icc (1 / 4 : ℝ) 1 := by
  have hm : StrictMono shellRadius := strictMono_of_hasDerivAt_pos
    (fun t ↦ (exists_deriv_shellRadius t).choose_spec.2)
    fun t ↦ (exists_deriv_shellRadius t).choose_spec.1
  exact ⟨shellRadius_ends.1 ▸ hm.monotone ht.1, shellRadius_ends.2 ▸ hm.monotone ht.2⟩

theorem contMDiff_shellMap (c : ℝ) :
    ContMDiff (collarModel 2) (𝓡 3) ∞ (shellMap c) := by
  have h : ContMDiff (collarModel 2) 𝓘(ℝ) ∞
      fun q : UnitSphere 2 × Icc (0 : ℝ) 1 ↦ shellRadius q.2 :=
    contDiff_shellRadius.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hp : ContMDiff (collarModel 2) (𝓡 3) ∞
      fun q : UnitSphere 2 × Icc (0 : ℝ) 1 ↦ (q.1 : E3) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  exact contMDiff_const.add (h.smul hp)

/-- The differential of the shell on vectors along the sphere. -/
theorem differential_shellMap_left (c : ℝ) (p : UnitSphere 2) (s : Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    differential (collarModel 2) (𝓡 3) (shellMap c) (p, s) (v, (0 : EuclideanSpace ℝ (Fin 1))) =
      shellRadius s • sphereIncl p v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hg : MDifferentiableAt (𝓡 2) (collarModel 2) (fun x : UnitSphere 2 ↦ (x, s)) p :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h := mfderiv_comp p ((contMDiff_shellMap c).mdifferentiable (by simp) (p, s)) hg
  have hA : HasFDerivAt (fun x : E3 ↦ planePoint c 0 + shellRadius s • x)
      (shellRadius s • ContinuousLinearMap.id ℝ E3) (p : E3) :=
    ((hasFDerivAt_id (p : E3)).const_smul (shellRadius s)).const_add (planePoint c 0)
  have e := (hA.hasMFDerivAt.comp p (f := (Subtype.val : UnitSphere 2 → E3))
    ((contMDiff_coe_sphere (m := ∞) (E := E3) (n := 2) p).mdifferentiableAt
      (by simp)).hasMFDerivAt).mfderiv
  rw [mfderiv_prod_left] at h
  exact DFunLike.congr_fun (h.symm.trans e) v

/-! ### The bands -/

variable (σ : Bool) (k l p : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The degree of the sphere in the shell. -/
def shellDegree : ℤ := bif σ then p else k

/-- The picture of either nesting. -/
def nestPicture :
    SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  bif σ then nestLeftPicture k l p r else nestRightPicture k l p r

/-- The bands: branchlets of the inner (`true`) or outer pants, and radii in the shell. -/
abbrev NestBand : Type := (Bool × Fin 7) ⊕ Fin 3

/-- The first parameter of a band. -/
def bandLo : NestBand → ℝ
  | .inl f => if f.2 = 4 then 1 / 2 else 0
  | .inr _ => 0

/-- The last parameter of a band. -/
def bandHi : NestBand → ℝ
  | .inl f => if f.2 = 2 then 1 / 2 else 1
  | .inr _ => 1

theorem bandLo_lt_bandHi (q : NestBand) : bandLo q < bandHi q := by
  rcases q with ⟨b, j⟩ | m <;> simp only [bandLo, bandHi]
  · split_ifs with h h' <;> first | (subst h; exact absurd h' (by decide)) | norm_num
  · norm_num

theorem Icc_band_subset (q : NestBand) : Icc (bandLo q) (bandHi q) ⊆ Icc (0 : ℝ) 1 := by
  refine Icc_subset_Icc ?_ ?_ <;> rcases q with ⟨b, j⟩ | m <;> simp only [bandLo, bandHi] <;>
    first | (split_ifs <;> norm_num) | norm_num

theorem mem_span_of_band {b : Bool} {j : Fin 7} {t : ℝ}
    (ht : t ∈ Icc (bandLo (.inl (b, j))) (bandHi (.inl (b, j)))) : t ∈ span j := by
  obtain ⟨h0, h1⟩ := ht
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
    simp [bandLo, bandHi] at h0 h1 <;> simp [span] <;> constructor <;> linarith

/-- The degree of a band. -/
def bandDegree : NestBand → ℤ
  | .inl f => branchletDegree σ k l p f
  | .inr m => if m = 1 then shellDegree σ k p else 1

/-- The colour of a band. -/
def bandColour : NestBand → UnrolledWeightModule r
  | .inl f => branchletColour σ k l p r f
  | .inr m => gradingColour r (shellDegree σ k p) m

/-- The parameter of the shell at a time of one of its radii. -/
def shellTime (m : Fin 3) (t : ℝ) : ℝ := if ![true, true, false] m then 1 - t else t

/-- The core of a band. -/
def bandCurve : NestBand → ℝ → EuclideanSpace ℝ (Fin 3)
  | .inl (false, j), t => core (outerOffset σ k l p) (arcAt j) t
  | .inl (true, i), t => shrink (holeCentre σ) (core (innerOffset σ k l p) (arcAt i) t)
  | .inr m, t => planePoint (-holeCentre σ) 0 + shellRadius (shellTime m t) • markDir m

/-- The field of a band. -/
def bandField : NestBand → ℝ → EuclideanSpace ℝ (Fin 3)
  | .inl (false, j), t => field (outerOffset σ k l p) (arcAt j) t
  | .inl (true, i), t => (1 / 4 : ℝ) • field (innerOffset σ k l p) (arcAt i) t
  | .inr m, t => shellRadius (shellTime m t) • markVector m

/-- The velocity of a band. -/
def bandSpeed (q : NestBand) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  deriv (bandCurve σ k l p q) t

theorem contDiff_shrink (c : ℝ) : ContDiff ℝ ∞ (shrink c) :=
  contDiff_const.add (contDiff_id.const_smul _)

theorem contDiff_bandCurve (q : NestBand) : ContDiff ℝ ∞ (bandCurve σ k l p q) := by
  rcases q with ⟨b | b, j⟩ | m
  · exact contDiff_core _ _
  · exact (contDiff_shrink _).comp (contDiff_core _ _)
  · have h : ContDiff ℝ ∞ (shellTime m) := by unfold shellTime; split_ifs <;> fun_prop
    exact contDiff_const.add ((contDiff_shellRadius.comp h).smul contDiff_const)

theorem contDiff_bandField (q : NestBand) : ContDiff ℝ ∞ (bandField σ k l p q) := by
  rcases q with ⟨b | b, j⟩ | m
  · exact contDiff_field _ _
  · exact (contDiff_field _ _).const_smul _
  · have h : ContDiff ℝ ∞ (shellTime m) := by unfold shellTime; split_ifs <;> fun_prop
    exact (contDiff_shellRadius.comp h).smul contDiff_const

theorem bandSpeed_pants (j : Fin 7) (t : ℝ) :
    bandSpeed σ k l p (.inl (false, j)) t = speed (outerOffset σ k l p) (arcAt j) t ∧
      bandSpeed σ k l p (.inl (true, j)) t =
        (1 / 4 : ℝ) • speed (innerOffset σ k l p) (arcAt j) t :=
  ⟨(hasDerivAt_core _ _ t).deriv,
    (((hasDerivAt_core _ _ t).const_smul (1 / 4 : ℝ)).const_add (planePoint _ 0)).deriv⟩

/-- The velocity of a radius in the shell. -/
theorem exists_bandSpeed_shell (m : Fin 3) (t : ℝ) :
    ∃ a, 0 < a ∧ bandSpeed σ k l p (.inr m) t = (a * markSign m) • markDir m := by
  obtain ⟨b, hb, hd⟩ := exists_deriv_shellRadius (shellTime m t)
  have hs : HasDerivAt (shellTime m) (markSign m) t := by
    unfold shellTime
    fin_cases m <;> simp [markSign]
    exacts [(hasDerivAt_id' t).const_sub 1, (hasDerivAt_id' t).const_sub 1, hasDerivAt_id' t]
  exact ⟨b, hb, (((hd.comp t hs).smul_const (markDir m)).const_add _).deriv⟩

/-- The decorated point of a band at a parameter with a multiple of the velocity. -/
def bandPoint (q : NestBand) (t a : ℝ) :
    RibbonPoint (UnrolledWeightModule r) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (framedPoint (bandCurve σ k l p q t) (bandField σ k l p q t),
    framedPoint (bandCurve σ k l p q t) (a • bandSpeed σ k l p q t), bandColour σ k l p r q)

section Edges

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The picture in space of a graph without loops, read off from the cores and fields of its arcs
there. -/
private theorem mem_map_ofGraph (T : EmbeddedRibbonGraph κ Coupon I M) (hT : T.numLoops = 0)
    {f : M → E3} (hf : ContMDiff I (𝓡 3) ∞ f) (γ F : Fin T.numEdges → ℝ → E3)
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hp : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, f (T.edge i t).proj = γ i t)
    (hF : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      differential I (𝓡 3) f (T.edge i t).proj (T.edge i t).2 = F i t)
    {d : RibbonPoint κ (𝓡 3) E3} :
    d ∈ ((RibbonPicture.ofGraph T).map f).ribbons ↔
      ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧ d = (framedPoint (γ i t) (F i t),
        framedPoint (γ i t) (a • deriv (γ i) t), T.edgeColour i) := by
  have hv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      differential I (𝓡 3) f (T.edge i t).proj (T.velocity (Sum.inr i) t) = deriv (γ i) t := by
    intro i t ht
    have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) t ht
    have hc : MDifferentiableWithinAt 𝓘(ℝ) I (fun u ↦ (T.edge i u).proj) (Icc 0 1) t :=
      (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp_contMDiffOn
        (T.smooth_edge i)) t ht).mdifferentiableWithinAt (by simp)
    have h := mfderiv_comp_mfderivWithin t (hf.mdifferentiable (by simp) _) hc
      hu.uniqueMDiffWithinAt
    rw [mfderivWithin_congr (f := γ i) (f₁ := f ∘ fun u ↦ (T.edge i u).proj)
      (fun u hu' ↦ hp i u hu') (hp i t ht), mfderivWithin_eq_fderivWithin] at h
    refine (DFunLike.congr_fun h (1 : ℝ)).symm.trans ?_
    show fderivWithin ℝ (γ i) (Icc 0 1) t (1 : ℝ) = deriv (γ i) t
    exact fderivWithin_derivWithin.trans
      (((hγ i).differentiable (by simp) t).derivWithin hu)
  have key : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ,
      ((tangentMap I (𝓡 3) f (T.edge i t), tangentMap I (𝓡 3) f
          (⟨(T.edge i t).proj, a • T.velocity (Sum.inr i) t⟩ : TangentBundle I M),
          T.edgeColour i) : RibbonPoint κ (𝓡 3) E3) =
        (framedPoint (γ i t) (F i t), framedPoint (γ i t) (a • deriv (γ i) t),
          T.edgeColour i) := fun i t ht a ↦ by
    refine Prod.ext (Bundle.TotalSpace.ext (hp i t ht) (heq_of_eq (hF i t ht)))
      (Prod.ext (Bundle.TotalSpace.ext (hp i t ht) (heq_of_eq ?_)) rfl)
    exact ((differential I (𝓡 3) f (T.edge i t).proj).map_smul a _).trans
      (congrArg (a • ·) (hv i t ht))
  constructor
  · rintro ⟨_, ⟨e | i, t, ht, a, ha, rfl⟩, rfl⟩
    · exact (Fin.cast hT e).elim0
    · exact ⟨i, t, ht, a, ha, key i t ht a⟩
  · rintro ⟨i, t, ht, a, ha, rfl⟩
    exact ⟨_, ⟨Sum.inr i, t, ht, a, ha, rfl⟩, key i t ht a⟩

end Edges

theorem arcAt_surj {i : Fin 6} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (b : Bool) :
    ∃ j, arcAt j = i ∧ t ∈ Icc (bandLo (.inl (b, j))) (bandHi (.inl (b, j))) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
  · exact ⟨0, rfl, by simpa [bandLo, bandHi] using ht⟩
  · rcases le_total t (1 / 2) with h | h
    · exact ⟨2, rfl, by simpa [bandLo, bandHi] using And.intro ht.1 h⟩
    · exact ⟨4, rfl, by simpa [bandLo, bandHi] using And.intro h ht.2⟩
  · exact ⟨6, rfl, by simpa [bandLo, bandHi] using ht⟩
  · exact ⟨3, rfl, by simpa [bandLo, bandHi] using ht⟩
  · exact ⟨1, rfl, by simpa [bandLo, bandHi] using ht⟩
  · exact ⟨5, rfl, by simpa [bandLo, bandHi] using ht⟩

theorem mem_ribbons_shrunk (K L : ℤ) (c : ℝ)
    {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ ((RibbonPicture.ofGraph (graph K L r)).map (shrink c ∘ domain.val)).ribbons ↔
      ∃ i ∈ slots K L, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
        d = (framedPoint (shrink c (core (offset K L) i t))
            ((1 / 4 : ℝ) • field (offset K L) i t),
          framedPoint (shrink c (core (offset K L) i t))
            (a • deriv (fun t ↦ shrink c (core (offset K L) i t)) t), colour K L r i) := by
  have hf : ContMDiff (collarModel 2) (𝓡 3) ∞ (shrink c ∘ domain.val) :=
    (contDiff_shrink c).contMDiff.comp domain.contMDiff_val
  have hs : ∀ v, HasFDerivAt (shrink c) ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ E3) v := fun v ↦
    ((hasFDerivAt_id v).const_smul (1 / 4 : ℝ)).const_add (planePoint c 0)
  refine (mem_map_ofGraph (graph K L r) rfl hf
    (fun i t ↦ shrink c (core (offset K L) (slot K L i) t))
    (fun i t ↦ (1 / 4 : ℝ) • field (offset K L) (slot K L i) t)
    (fun i ↦ (contDiff_shrink c).comp (contDiff_core _ _)) (fun i t ht ↦ ?_) fun i t ht ↦ ?_).trans
    ⟨fun ⟨i, h⟩ ↦ ⟨_, slot_mem K L i, h⟩, fun ⟨i, hi, h⟩ ↦ ?_⟩
  · exact congrArg (shrink c) (val_band (offset_mem K L) ht)
  · have h := mfderiv_comp (band (offset K L) (slot K L i) t).proj
      (hs _).differentiableAt.mdifferentiableAt
      (domain.contMDiff_val.mdifferentiable (by simp) _)
    refine (DFunLike.congr_fun h _).trans ?_
    rw [mfderiv_eq_fderiv, (hs _).fderiv]
    exact congrArg ((1 / 4 : ℝ) • ·) (differential_val_band (offset_mem K L) ht)
  · obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hi
    exact ⟨n, h⟩

theorem mem_ribbons_pants (K L : ℤ) {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ ((RibbonPicture.ofGraph (graph K L r)).map domain.val).ribbons ↔
      ∃ i ∈ slots K L, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
        d = (framedPoint (core (offset K L) i t) (field (offset K L) i t),
          framedPoint (core (offset K L) i t) (a • deriv (core (offset K L) i) t),
          colour K L r i) := by
  refine (mem_map_ofGraph (graph K L r) rfl domain.contMDiff_val
    (fun i ↦ core (offset K L) (slot K L i)) (fun i ↦ field (offset K L) (slot K L i))
    (fun i ↦ contDiff_core _ _) (fun i t ht ↦ val_band (offset_mem K L) ht)
    fun i t ht ↦ differential_val_band (offset_mem K L) ht).trans
    ⟨fun ⟨i, h⟩ ↦ ⟨_, slot_mem K L i, h⟩, fun ⟨i, hi, h⟩ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hi
  exact ⟨n, h⟩

theorem mem_ribbons_shell (j : ℤ) (c : ℝ)
    {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ ((RibbonPicture.ofGraph (gradingSphere r j).identityCylinder.graph).map
        fun q : (gradingSphere r j).identityCylinder.Carrier ↦ shellMap c q).ribbons ↔
      ∃ m ∈ DecoratedSurface.gradingSlots j, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
        d = (framedPoint (planePoint c 0 + shellRadius (shellTime m t) • markDir m)
            (shellRadius (shellTime m t) • markVector m),
          framedPoint (planePoint c 0 + shellRadius (shellTime m t) • markDir m)
            (a • deriv (fun t ↦ planePoint c 0 + shellRadius (shellTime m t) • markDir m) t),
          gradingColour r j m) := by
  have hγ : ∀ m : Fin 3, ContDiff ℝ ∞
      fun t ↦ planePoint c 0 + shellRadius (shellTime m t) • markDir m := fun m ↦ by
    have h : ContDiff ℝ ∞ (shellTime m) := by unfold shellTime; split_ifs <;> fun_prop
    exact contDiff_const.add ((contDiff_shellRadius.comp h).smul contDiff_const)
  have hh : ∀ m : Fin 3, ∀ t ∈ Icc (0 : ℝ) 1,
      ((segmentHeight (![true, true, false] m) t : Icc (0 : ℝ) 1) : ℝ) = shellTime m t :=
    fun m t ht ↦ coe_segmentHeight _ ht
  refine (mem_map_ofGraph (gradingSphere r j).identityCylinder.graph rfl (contMDiff_shellMap c)
    (fun i t ↦ planePoint c 0 + shellRadius (shellTime
      ((DecoratedSurface.gradingSlots j).get i) t) • markDir
        ((DecoratedSurface.gradingSlots j).get i))
    (fun i t ↦ shellRadius (shellTime ((DecoratedSurface.gradingSlots j).get i) t) •
      markVector ((DecoratedSurface.gradingSlots j).get i))
    (fun i ↦ hγ _) (fun i t ht ↦ ?_) fun i t ht ↦ ?_).trans
    ⟨fun ⟨i, h⟩ ↦ ⟨_, List.get_mem _ i, h⟩, fun ⟨m, hm, h⟩ ↦ ?_⟩
  · rw [← hh _ t ht, markDir_eq]
    rfl
  · refine (differential_shellMap_left c _ _ _).trans ?_
    rw [← hh _ t ht, markVector_eq]
    exact congrArg (shellRadius _ • ·) (map_smul (sphereIncl _) _ _)
  · obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hm
    exact ⟨n, h⟩

/-- The ribbons of a nesting are the decorated points of its bands. -/
theorem mem_ribbons_nestPicture {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ (nestPicture σ k l p r).ribbons ↔ ∃ q, bandDegree σ k l p q ≠ 0 ∧
      ∃ t ∈ Icc (bandLo q) (bandHi q), ∃ a : ℝ, 0 < a ∧ d = bandPoint σ k l p r q t a := by
  have hu : ∀ P Q : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)),
      (P.union Q).ribbons = P.ribbons ∪ Q.ribbons := fun _ _ ↦ rfl
  have hmain : d ∈ (nestPicture σ k l p r).ribbons ↔
      d ∈ ((RibbonPicture.ofGraph (graph (innerDegrees σ k l p).1 (innerDegrees σ k l p).2 r)).map
          (shrink (holeCentre σ) ∘ domain.val)).ribbons ∨
        d ∈ ((RibbonPicture.ofGraph
            (gradingSphere r (shellDegree σ k p)).identityCylinder.graph).map
          fun q : (gradingSphere r (shellDegree σ k p)).identityCylinder.Carrier ↦
            shellMap (-holeCentre σ) q).ribbons ∨
        d ∈ ((RibbonPicture.ofGraph (graph (outerDegrees σ k l p).1 (outerDegrees σ k l p).2 r)).map
          domain.val).ribbons := by
    cases σ
    · simp only [nestPicture, cond_false, nestRightPicture, hu, Set.mem_union, innerDegrees,
        outerDegrees, shellDegree, holeCentre]
      exact ⟨fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ .inr (.inl h)) .inl) fun h ↦ .inr (.inr h),
        fun h ↦ h.elim (fun h ↦ .inl (.inr h))
          fun h ↦ h.elim (fun h ↦ .inl (.inl h)) .inr⟩
    · simp only [nestPicture, cond_true, nestLeftPicture, hu, Set.mem_union, innerDegrees,
        outerDegrees, shellDegree, holeCentre, neg_neg]
      exact or_assoc
  rw [hmain, mem_ribbons_shrunk, mem_ribbons_shell, mem_ribbons_pants]
  constructor
  · rintro (⟨i, hi, t, ht, a, ha, rfl⟩ | ⟨m, hm, t, ht, a, ha, rfl⟩ | ⟨i, hi, t, ht, a, ha, rfl⟩)
    · obtain ⟨j, rfl, hj⟩ := arcAt_surj (i := i) ht true
      exact ⟨.inl (true, j), (mem_slots _ _).1 hi, t, hj, a, ha, rfl⟩
    · refine ⟨.inr m, ?_, t, ht, a, ha, rfl⟩
      rw [mem_gradingSlots] at hm
      simp only [bandDegree]
      split_ifs with h
      exacts [hm h, one_ne_zero]
    · obtain ⟨j, rfl, hj⟩ := arcAt_surj (i := i) ht false
      exact ⟨.inl (false, j), (mem_slots _ _).1 hi, t, hj, a, ha, rfl⟩
  · rintro ⟨⟨b | b, j⟩ | m, hq, t, ht, a, ha, rfl⟩
    · exact .inr (.inr ⟨_, (mem_slots _ _).2 hq, t, Icc_band_subset _ ht, a, ha, rfl⟩)
    · exact .inl ⟨_, (mem_slots _ _).2 hq, t, Icc_band_subset _ ht, a, ha, rfl⟩
    · refine .inr (.inl ⟨m, mem_gradingSlots.2 fun h ↦ ?_, t, ht, a, ha, rfl⟩)
      simpa [bandDegree, h] using hq

/-- The two coupons of a nesting. -/
theorem coupons_nestPicture :
    (nestPicture σ k l p r).coupons =
      {((fun q : Icc (0 : ℝ × ℝ) 1 ↦ shrink (holeCentre σ) (couponPoint q)), innerLabel σ k l p r),
        ((fun q : Icc (0 : ℝ × ℝ) 1 ↦ couponPoint q), outerLabel σ k l p r)} := by
  have hp : ∀ K L, ((RibbonPicture.ofGraph (graph K L r)).map domain.val :
      SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).coupons =
        {((fun q : Icc (0 : ℝ × ℝ) 1 ↦ couponPoint q), label K L r)} := fun K L ↦ by
    simp only [RibbonPicture.map, RibbonPicture.ofGraph, RibbonPicture.coupons, ← range_comp]
    refine range_unique.trans (congrArg _ (Prod.ext (funext fun q ↦ ?_) rfl))
    exact val_coupon q
  have hs : ∀ K L c, ((RibbonPicture.ofGraph (graph K L r)).map (shrink c ∘ domain.val) :
      SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).coupons =
        {((fun q : Icc (0 : ℝ × ℝ) 1 ↦ shrink c (couponPoint q)), label K L r)} := fun K L c ↦ by
    simp only [RibbonPicture.map, RibbonPicture.ofGraph, RibbonPicture.coupons, ← range_comp]
    refine range_unique.trans (congrArg _ (Prod.ext (funext fun q ↦ ?_) rfl))
    exact congrArg (shrink c) (val_coupon q)
  have hc : ∀ j c, ((RibbonPicture.ofGraph (gradingSphere r j).identityCylinder.graph).map
      (fun q : (gradingSphere r j).identityCylinder.Carrier ↦ shellMap c q) :
        SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).coupons =
          ∅ := fun j c ↦ by
    simp [RibbonPicture.map, RibbonPicture.ofGraph, RibbonPicture.coupons]
  have hu : ∀ P Q : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)),
      (P.union Q).coupons = P.coupons ∪ Q.coupons := fun _ _ ↦ rfl
  cases σ
  · simp only [nestPicture, cond_false, nestRightPicture, hu, hp, hs, hc, Set.empty_union,
      Set.singleton_union, holeCentre]
    rfl
  · simp only [nestPicture, cond_true, nestLeftPicture, hu, hp, hs, hc, Set.union_empty,
      Set.singleton_union, holeCentre]
    rfl

end Canon.RoundPants
