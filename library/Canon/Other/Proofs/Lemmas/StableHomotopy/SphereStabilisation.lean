import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelHomotopies
import Canon.Other.Proofs.Lemmas.StableHomotopy.StageDatum

/-!
# The sphere dies under stabilisation

Over a group that contains the whole group of the family of spheres no rotation of frames is
needed, and the shell around each sphere can be pushed outwards through radii beyond every
support: an equivariant null-homotopy of the sphere's class after stabilisation, and of every family
of spheres over a stage after passing to the next.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Set
section Sweep

open scoped unitInterval

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- The normal coordinates with the radial one moved outwards by twice the time. -/
def sweepVector (p : (I × Frame ι q) × OnePoint (Ambient ι q)) : OnePoint (Ambient ι (q + 1)) :=
  OnePoint.elim p.2 ∞ fun x => appendVector q
    (radial (frameRadius p.1.2 x + 2 * (p.1.1 : ℝ)), (perp p.1.2 x : OnePoint (Ambient ι q)))

theorem sweepVector_coe (t : I) (f : Frame ι q) (x : Ambient ι q) :
    sweepVector ((t, f), (x : OnePoint (Ambient ι q))) =
      appendVector q (radial (frameRadius f x + 2 * (t : ℝ)), (perp f x : OnePoint _)) := rfl

theorem sweepVector_zero (f : Frame ι q) (v : OnePoint (Ambient ι q)) :
    sweepVector (((0 : I), f), v) = collapseVector (f, v) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe x => simp [sweepVector_coe, collapseVector_coe]

theorem sweepVector_one (f : Frame ι q) (v : OnePoint (Ambient ι q)) :
    sweepVector (((1 : I), f), v) = ∞ := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe x =>
    rw [sweepVector_coe]
    refine appendVector_collapse q _ _ (.inr (.inl (Set.projIcc_of_right_le _ ?_)))
    have h : 0 ≤ frameRadius f x := Real.sqrt_nonneg _
    simp only [Set.Icc.coe_one]
    linarith

theorem sweepVector_smul (A : Matrix.orthogonalGroup ι ℝ) (t : I) (f : Frame ι q)
    (v : OnePoint (Ambient ι q)) : sweepVector ((t, A • f), v) = sweepVector ((t, f), v) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe x =>
    simp only [sweepVector_coe, ThomDatum.SphereFibration.frameRadius_smul,
      ThomDatum.SphereFibration.perp_smul]

/-- A point with bounded normal part and bounded radial parameter is bounded. -/
theorem norm_le_of_perp (f : Frame ι q) (x : Ambient ι q) :
    ‖x‖ ≤ ‖perp f x‖ + Fintype.card ι * frameRadius f x := by
  have hx : x = perp f x + ∑ i, frameCoord f x i • f.1 i := by simp [perp]
  conv_lhs => rw [hx]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  refine (Finset.sum_le_card_nsmul _ _ (frameRadius f x) fun i _ => ?_).trans_eq (by simp)
  have hc : |frameCoord f x i| ≤ frameRadius f x := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ => sq_nonneg (frameCoord f x j)) (Finset.mem_univ i))
  have hf : ‖f.1 i‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    have h := f.2 i i
    rw [if_pos rfl] at h
    have h' : f.1 i k * f.1 i k ≤ 1 :=
      h ▸ Finset.single_le_sum (fun k _ => mul_self_nonneg (f.1 i k)) (Finset.mem_univ k)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans hc

theorem continuous_sweepVector :
    Continuous (sweepVector : (I × Frame ι q) × OnePoint (Ambient ι q) → _) := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨z, v⟩
  induction v using OnePoint.rec with
  | coe x =>
    let c : (I × Frame ι q) × Ambient ι q → (I × Frame ι q) × OnePoint (Ambient ι q) :=
      Prod.map id (↑)
    have hc : IsOpenEmbedding c := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    have hr : Continuous fun p : (I × Frame ι q) × Ambient ι q => (p.1.2, p.2) :=
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
    have hg : Continuous (sweepVector ∘ c) :=
      (continuous_collapseMap (isOpenEmbedding_appendChart q)).comp
        ((continuous_projIcc.comp (((continuous_frameRadius.comp hr).add
          (continuous_const.mul (continuous_subtype_val.comp
            (continuous_fst.comp continuous_fst)))).sub continuous_const)).prodMk
          (OnePoint.continuous_coe.comp (continuous_perp.comp hr)))
    exact (hc.continuousAt_iff (x := (z, x))).1 hg.continuousAt
  | infty =>
    intro s hs
    obtain ⟨K, ⟨-, hK⟩, hKs⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hs
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    let B : Set (Ambient ι q) := Metric.closedBall 0 (R + Fintype.card ι * 2)
    have hB : IsClosed ((↑) '' B : Set (OnePoint (Ambient ι q))) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    refine Filter.mem_map.2 (mem_nhds_iff.2 ⟨univ ×ˢ ((↑) '' B)ᶜ, ?_,
      isOpen_univ.prod hB.isOpen_compl, ⟨mem_univ _, fun h => by simp at h⟩⟩)
    rintro ⟨⟨t, f⟩, w⟩ ⟨-, hw⟩
    refine hKs ?_
    induction w using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      rw [sweepVector_coe]
      rcases intervalChart_cases (radial (frameRadius f x + 2 * (t : ℝ))) with h | h | ⟨τ, hτ⟩
      · exact Or.inr (appendVector_collapse q _ _ (.inl h))
      · exact Or.inr (appendVector_collapse q _ _ (.inr (.inl h)))
      rw [← hτ, appendVector_chart]
      refine Or.inl ⟨_, fun hy => hw ⟨x, ?_, rfl⟩, rfl⟩
      have hy' : ‖(splitLast q).symm (τ, perp f x)‖ ≤ R := hR _ hy
      have hp : ‖perp f x‖ ≤ R := by
        refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hy')).2 fun k => ?_
        refine le_trans ?_ ((norm_le_pi_norm _ (k.map id Fin.castSucc)).trans hy')
        rcases k with k | k <;> simp [splitLast]
      have ht : frameRadius f x ≤ 2 := by
        by_contra hlt
        have h1 : radial (frameRadius f x + 2 * (t : ℝ)) = 1 :=
          Set.projIcc_of_right_le _ (by linarith [not_le.1 hlt, t.2.1])
        have h1' := congrArg Subtype.val (hτ.trans h1)
        simp only [intervalChart, Set.Icc.coe_one] at h1'
        linarith [(orderIsoIooNegOneOne ℝ τ).2.2]
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_of_perp f x).trans (add_le_add hp
        (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)))

/-- Suspension commutes with the sweep. -/
theorem sweepVector_suspendVector (t s : I) (f : Frame ι q) (v : OnePoint (Ambient ι q)) :
    sweepVector ((t, f.raise), suspendVector q (s, v)) =
      suspendVector (q + 1) (s, sweepVector ((t, f), v)) := by
  have hinf : ∀ g : Frame ι (q + 1), sweepVector ((t, g), ∞) = ∞ := fun _ => rfl
  induction v using OnePoint.rec with
  | infty =>
    rw [suspendVector_collapse q s ∞ (.inr (.inr rfl))]
    exact (suspendVector_collapse _ s _ (.inr (.inr rfl))).symm
  | coe x =>
    rw [sweepVector_coe, ← appendVector_suspendVector]
    rcases intervalChart_cases s with rfl | rfl | ⟨y, rfl⟩
    · rw [suspendVector_collapse q 0 _ (.inl rfl), suspendVector_collapse q 0 _ (.inl rfl), hinf,
        appendVector_collapse _ _ ∞ (.inr (.inr rfl))]
    · rw [suspendVector_collapse q 1 _ (.inr (.inl rfl)),
        suspendVector_collapse q 1 _ (.inr (.inl rfl)), hinf,
        appendVector_collapse _ _ ∞ (.inr (.inr rfl))]
    rw [suspendVector_chart, sweepVector_coe, suspendVector_chart]
    have hc : ∀ i, frameCoord f.raise ((splitFirst q).symm (y, x)) i = frameCoord f x i :=
      fun i => by
        simp [frameCoord, Frame.raise, splitFirst, Fintype.sum_sum_type, Fin.sum_univ_succ]
    have hr : frameRadius f.raise ((splitFirst q).symm (y, x)) = frameRadius f x := by
      simp [frameRadius, hc]
    have hp : perp f.raise ((splitFirst q).symm (y, x)) = (splitFirst q).symm (y, perp f x) := by
      ext (k | k)
      · simp only [perp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hc]
        simp [Frame.raise, splitFirst]
      · simp only [perp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hc]
        induction k using Fin.cases <;> simp [Frame.raise, splitFirst]
    rw [hr, hp]

theorem sum_append_sweepVector (t : I) (f : Frame ι q) (v : OnePoint (Ambient ι q))
    (w : Ambient ι (q + 1)) (hw : sweepVector ((t, f), v) = (w : OnePoint _)) (i : ι) :
    ∑ k, f.append.1 i k * w k = 0 := by
  induction v using OnePoint.rec with
  | infty => exact absurd hw.symm (coe_ne_infty w)
  | coe x =>
    rw [sweepVector_coe] at hw
    rcases intervalChart_cases (radial (frameRadius f x + 2 * (t : ℝ))) with h | h | ⟨τ, hτ⟩
    · rw [appendVector_collapse q _ _ (.inl h)] at hw
      exact absurd hw.symm (coe_ne_infty w)
    · rw [appendVector_collapse q _ _ (.inr (.inl h))] at hw
      exact absurd hw.symm (coe_ne_infty w)
    · rw [← hτ, appendVector_chart] at hw
      obtain rfl := OnePoint.coe_injective hw
      refine Eq.trans ?_ (sum_mul_perp f x i)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
      simp [Frame.append, splitLast]

namespace ThomDatum.SphereFibration

variable {D : ThomDatum ι} (S : D.SphereFibration) (N' : Subgroup D.K)
  (hN' : IsClosed (N' : Set D.K))

/-- The datum with the subgroup replaced by `N'`. -/
abbrev widened : ThomDatum ι where
  K := D.K
  ρ := D.ρ
  continuous_ρ := D.continuous_ρ
  N := N'
  isClosed_N := hN'

/-- The point at a time of the sweep. -/
def sweepPoint (p : I × D.SpherePoint q) : (widened (D := D) N' hN').Point (q + 1) :=
  ⟨(p.2.1, p.2.2.1.append, sweepVector ((p.1, p.2.2.1), p.2.2.2)), fun w hw i =>
    sum_append_sweepVector p.1 p.2.2.1 p.2.2.2 w hw i⟩

theorem continuous_sweepPoint : Continuous (sweepPoint (D := D) (q := q) N' hN') :=
  Continuous.subtype_mk
    ((continuous_fst.comp continuous_snd).prodMk
      ((Frame.continuous_append.comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_sweepVector.comp ((continuous_fst.prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))))) _

theorem sweepPoint_smul (g : D.K) (t : I) (a : D.SpherePoint q) :
    sweepPoint N' hN' (t, D.smulSpherePoint g a) = g • sweepPoint N' hN' (t, a) :=
  Subtype.ext (Prod.ext rfl (Prod.ext (Frame.append_smul _ _) (sweepVector_smul _ _ _ _)))

variable {S} (hle : S.group ≤ N')

/-- The class at a time of the sweep. -/
def sweepClass (p : I × Quotient (S.sphereSetoid q)) :
    (widened (D := D) N' hN').ThomSpace (q + 1) :=
  Quotient.lift (fun a => Quotient.mk _ (sweepPoint N' hN' (p.1, a))) (fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
    · exact Quotient.sound (Or.inl
        ⟨congrArg (fun v => sweepVector ((p.1, a.2.1), v)) ha,
          congrArg (fun v => sweepVector ((p.1, b.2.1), v)) hb⟩)
    · exact Quotient.sound (Or.inr ⟨g, hle hg, (sweepPoint_smul N' hN' g p.1 a).symm⟩)) p.2

theorem continuous_sweepClass : Continuous (sweepClass (q := q) N' hN' hle) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := sweepClass N' hN' hle)
    (continuous_quotient_mk'.comp (continuous_sweepPoint N' hN'))

/-- The sweep in each level. -/
def sweepLevel : ∀ k, C(S.SphereSpace k, C(I, (widened (D := D) N' hN').madsenTillmann.space k))
  | 0 => ContinuousMap.const _ (ContinuousMap.const _ ((widened (D := D) N' hN').basePoint 0))
  | _ + 1 => ⟨fun x => ⟨fun t => sweepClass N' hN' hle (t, x),
      (continuous_sweepClass N' hN' hle).comp (continuous_id.prodMk continuous_const)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _
      ((continuous_sweepClass N' hN' hle).comp (continuous_snd.prodMk continuous_fst))⟩

/-- The sweep, as a homotopy of maps of spectra. -/
def sweep : S.sphereSource ⟶ (widened (D := D) N' hN').madsenTillmann.paths where
  app := sweepLevel N' hN' hle
  map_base k := by
    rcases k with _ | q
    · rfl
    · exact ContinuousMap.ext fun _ => Quotient.sound (Or.inl ⟨rfl, rfl⟩)
  comm k t := by
    rcases k with _ | q
    · intro _
      refine ContinuousMap.ext fun s => ?_
      exact (Quotient.sound (Or.inl ⟨rfl, rfl⟩) : _ = (widened (D := D) N' hN').basePoint 1).trans
        ((widened (D := D) N' hN').madsenTillmann.structureMap_collapse 0 t _
          (.inr (.inr rfl))).symm
    · intro x
      induction (x : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
      | _ a =>
        refine ContinuousMap.ext fun s => congrArg (Quotient.mk _) ?_
        exact Subtype.ext (Prod.ext rfl (Prod.ext (Frame.append_raise _)
          (sweepVector_suspendVector s t _ _)))

/-- The quotient map to the spectrum of the larger subgroup. -/
def widen (h : D.N ≤ N') : D.madsenTillmann ⟶ (widened (D := D) N' hN').madsenTillmann where
  app k := ⟨Quotient.map id fun a b e => by
    rcases e with e | ⟨g, hg, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨g, h hg, e⟩, continuous_id.quotient_map' _⟩
  map_base _ := rfl
  comm k t x := by
    induction x using Quotient.inductionOn with
    | _ a => rfl

variable (hD : D.N ≤ N')

/-- At time zero the sweep is the collapse followed by the quotient map. -/
theorem sweep_pathsEval_zero :
    sweep N' hN' hle ≫ Spectrum.pathsEval _ 0 = S.sphereMap ≫ widen N' hN' hD := by
  refine Spectrum.Hom.ext (funext fun k => ContinuousMap.ext ?_)
  rcases k with _ | q
  · intro _; rfl
  intro x
  induction (x : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
  | _ a =>
    obtain ⟨h, hh⟩ := S.exists_rotated a
    change Quotient.mk _ (sweepPoint N' hN' ((0 : I), a)) =
      (widen N' hN' hD).app (q + 1) (S.sphereClass (Quotient.mk _ a))
    rw [S.sphereClass_mk hh]
    exact Quotient.sound (Or.inr ⟨(h : D.K), hle h.2, Subtype.ext (Prod.ext rfl (Prod.ext rfl
      (sweepVector_zero a.2.1 a.2.2)))⟩)

/-- At time one the sweep is the constant map. -/
theorem sweep_pathsEval_one :
    sweep N' hN' hle ≫ Spectrum.pathsEval _ 1 = Spectrum.trivialMap _ _ := by
  refine Spectrum.Hom.ext (funext fun k => ContinuousMap.ext ?_)
  rcases k with _ | q
  · intro _; rfl
  intro x
  induction (x : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
  | _ a => exact Quotient.sound (Or.inl ⟨sweepVector_one a.2.1 a.2.2, rfl⟩)

end ThomDatum.SphereFibration

end Sweep

namespace StableSymmetryType.Splitting

variable {P : StableSymmetryType} {n : ℕ} (j : ℕ) (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- The subgroup of sign one over the coordinates of stage `j + 1`. -/
abbrev stageSubgroup (P : StableSymmetryType) (n j : ℕ) : Subgroup (P.stageDatum n j).K :=
  (P.extendedDatum (stageCoords n (j + 1)) n (disjoint_stageCoords n (j + 1))).N

theorem isClosed_stageSubgroup :
    IsClosed (stageSubgroup P n j : Set (P.stageDatum n j).K) :=
  (P.extendedDatum (stageCoords n (j + 1)) n (disjoint_stageCoords n (j + 1))).isClosed_N

theorem group_le_stageSubgroup : (P.stageFibration n j hn).group ≤ stageSubgroup P n j :=
  fun _ hg => (congrArg signToTwo (MonoidHom.mem_ker.1 hg)).trans (map_one _)

theorem stageSubgroup_le_group : stageSubgroup P n j ≤ (P.stageFibration n j hn).group :=
  fun _ hg => MonoidHom.mem_ker.2
    (signToTwo_injective ((MonoidHom.mem_ker.1 hg).trans (map_one _).symm))

theorem datum_le_stageSubgroup : (P.stageDatum n j).N ≤ stageSubgroup P n j := fun _ hg =>
  (congrArg signToTwo hg.1).trans (map_one _)

/-- A symmetry of the spheres and an element of the same sign act alike on the next stage. -/
theorem stage_smulHom_eq (g : TwoGroup) :
    (P.extendedDatum (stageCoords n (j + 1)) n (disjoint_stageCoords n (j + 1))).smulHom
        (σ.stageSymmetry j hn g).1 =
      (P.reflectionSpectrum (disjoint_stageCoords n (j + 1))
        (last_mem_stageCoords hn (j + 1))).ρ g :=
  (P.extendedDatum (stageCoords n (j + 1)) n (disjoint_stageCoords n (j + 1))).smulHom_congr rfl
    ((σ.sign_stageSymmetry j hn g).trans (surjInv_sign (P.sign _ n) _ g).symm)

/-- The action on the next stage translates the classes by the symmetry. -/
theorem stage_rho_mk (g : TwoGroup) (q : ℕ)
    (b : (P.extendedDatum (stageCoords n (j + 1)) n (disjoint_stageCoords n (j + 1))).Point q) :
    (((P.bulkSequence hn).obj (j + 1)).ρ g).app q (Quotient.mk _ b : (P.extendedDatum
        (stageCoords n (j + 1)) n (disjoint_stageCoords n (j + 1))).ThomSpace q) =
      ((P.extendedDatum (stageCoords n (j + 1)) n (disjoint_stageCoords n (j + 1))).smulHom
        (σ.stageSymmetry j hn g).1).app q (Quotient.mk _ b : (P.extendedDatum
        (stageCoords n (j + 1)) n (disjoint_stageCoords n (j + 1))).ThomSpace q) :=
  congrArg (fun φ : (P.extendedDatum (stageCoords n (j + 1)) n
      (disjoint_stageCoords n (j + 1))).madsenTillmann ⟶ (P.extendedDatum (stageCoords n (j + 1))
      n (disjoint_stageCoords n (j + 1))).madsenTillmann =>
    φ.app q (Quotient.mk _ b : (P.extendedDatum (stageCoords n (j + 1)) n
      (disjoint_stageCoords n (j + 1))).ThomSpace q)) (σ.stage_smulHom_eq j hn g).symm

/-- The quotient map of the target of the spheres of stage `j + 1` onto that stage. -/
def stageToNext :
    (P.stageFibration n j hn).borelTarget (σ.stageSymmetry j hn) ⟶
      (P.bulkSequence hn).obj (j + 1) where
  hom := ThomDatum.SphereFibration.widen (D := P.stageDatum n j) (stageSubgroup P n j)
    (isClosed_stageSubgroup j) (datum_le_stageSubgroup j)
  comm g := by
    refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
    induction x using Quotient.inductionOn with
    | _ b => exact (σ.stage_rho_mk j hn g q b).symm

/-- The stabilisation of a stage factors through the target of the next family of spheres. -/
theorem toStageTarget_comp_stageToNext :
    σ.toStageTarget j hn ≫ σ.stageToNext j hn =
      (P.bulkSequence hn).map (homOfLE (Nat.le_succ j)) := by
  refine Action.Hom.ext (Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_))
  induction x using Quotient.inductionOn with
  | _ b => rfl

/-- The equivariant sweep of the family of spheres. -/
def stageSweep :
    (P.stageFibration n j hn).borelSource (σ.stageSymmetry j hn) ⟶
      borelPaths ((P.bulkSequence hn).obj (j + 1)) where
  hom := ThomDatum.SphereFibration.sweep (D := P.stageDatum n j) (S := P.stageFibration n j hn)
    (stageSubgroup P n j) (isClosed_stageSubgroup j) (group_le_stageSubgroup j hn)
  comm g := by
    refine Spectrum.Hom.ext (funext fun k => ContinuousMap.ext ?_)
    rcases k with _ | q
    · intro _
      exact ContinuousMap.ext fun _ => ((P.reflectionSpectrum (disjoint_stageCoords n (j + 1))
        (last_mem_stageCoords hn (j + 1))).ρ g).map_base 0 |>.symm
    intro x
    induction (x : Quotient ((P.stageFibration n j hn).sphereSetoid q)) using
      Quotient.inductionOn with
    | _ a =>
      refine ContinuousMap.ext fun t => Eq.trans ?_ (σ.stage_rho_mk j hn g (q + 1)
        (ThomDatum.SphereFibration.sweepPoint (D := P.stageDatum n j) (stageSubgroup P n j)
          (isClosed_stageSubgroup j) (t, a))).symm
      exact congrArg (Quotient.mk _)
        (ThomDatum.SphereFibration.sweepPoint_smul (D := P.stageDatum n j) _ _ _ t a)

/-- The quotient map of the sphere's model onto the first stage, which stabilises it. -/
abbrev sphereToStage :
    (P.sphereFibration n hn).borelTarget (σ.sphereSymmetry hn) ⟶ (P.bulkSequence hn).obj 1 :=
  σ.stageToNext 0 hn

/-- The sphere dies under stabilisation. -/
theorem Q_sphereClass_comp_sphereToStage :
    (borelEquivalences TwoGroup).Q.map (σ.sphereClass hn ≫ σ.sphereToStage hn) =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _) :=
  borel_Q_map_eq_of_homotopy (σ.stageSweep 0 hn)
    (ThomDatum.SphereFibration.sweep_pathsEval_zero (D := P.stageDatum n 0)
      (S := P.stageFibration n 0 hn) _ _ _ (datum_le_stageSubgroup 0))
    (ThomDatum.SphereFibration.sweep_pathsEval_one _ _ _)

/-- The stabilisation factors through the model of the sphere. -/
theorem toSphereTarget_comp_sphereToStage :
    σ.toSphereTarget hn ≫ σ.sphereToStage hn =
      (P.reflectionMap (disjoint_range_auxiliary n) (disjoint_stageCoords n 1)
        (last_mem_range hn) (last_mem_stageCoords hn 1) (range_subset_stageCoords n 1) :
        P.reflectionSpectrum (disjoint_range_auxiliary n) (last_mem_range hn) ⟶
          (P.bulkSequence hn).obj 1) := by
  refine Action.Hom.ext (Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_))
  induction x using Quotient.inductionOn with
  | _ b => rfl

/-- The stabilisation of the bulk is the map to the first stage followed by its inclusion. -/
theorem stabilisation_bulk_eq :
    (σ.stabilisation hn).bulk =
      σ.toSphereTarget hn ≫ σ.sphereToStage hn ≫ borelColimitInclusion (P.bulkSequence hn) 1 := by
  refine Eq.trans ?_ ((congrArg (· ≫ borelColimitInclusion (P.bulkSequence hn) 1)
    (σ.toSphereTarget_comp_sphereToStage hn)).symm.trans (Category.assoc _ _ _))
  refine Action.Hom.ext (Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_))
  refine Quotient.sound ⟨1, Nat.zero_le 1, le_rfl, ?_⟩
  refine Eq.trans ?_ (Spectrum.transition_refl _ 1 q _).symm
  exact DFunLike.congr_fun (congrArg (fun φ : _ ⟶ _ => Spectrum.Hom.app φ q)
    (ThomDatum.Map.spectrumMap_comp
      (P.extendedDatumMap n (disjoint_range_auxiliary n) (disjoint_stageCoords n 0)
        (range_subset_stageCoords n 0))
      (P.extendedDatumMap n (disjoint_stageCoords n 0) (disjoint_stageCoords n 1)
        (stageCoords_mono n (Nat.zero_le 1)))
      (P.extendedDatumMap n (disjoint_range_auxiliary n) (disjoint_stageCoords n 1)
        (range_subset_stageCoords n 1))
      (fun _ => Subtype.ext rfl)
      (fun g => (P.extendedMap_comp n (range_subset_stageCoords n 0)
        (stageCoords_mono n (Nat.zero_le 1)) g).symm))) x

/-- A stable theory has Type P: restriction along the stabilisation gives the trivial value on
the sphere. -/
theorem isTypeP_stabilisation {J : Spectrum}
    (u : BorelHomotopyClasses (P.stableReflectionSpectrum hn)
      (gammaTwist (trivialBorel TwoGroup (J.shift (n + 1))))) :
    σ.IsTypeP hn ((borelEquivalences TwoGroup).Q.map (σ.stabilisation hn).bulk ≫ u) := by
  have hc : (borelEquivalences TwoGroup).Q.map (σ.stabilisation hn).bulk =
      (σ.sphereTargetIso hn).hom ≫ (borelEquivalences TwoGroup).Q.map
        (σ.sphereToStage hn ≫ borelColimitInclusion (P.bulkSequence hn) 1) :=
    (congrArg _ (σ.stabilisation_bulk_eq hn)).trans (Functor.map_comp _ _ _)
  refine (congrArg (fun z => (borelEquivalences TwoGroup).Q.map (σ.sphereClass hn) ≫
    (σ.sphereTargetIso hn).inv ≫ z ≫ u) hc).trans ?_
  refine (congrArg ((borelEquivalences TwoGroup).Q.map (σ.sphereClass hn) ≫ ·)
    ((congrArg ((σ.sphereTargetIso hn).inv ≫ ·) (Category.assoc _ _ _)).trans
      (Iso.inv_hom_id_assoc _ _))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) ?_).trans (Q_trivialBorelMap_comp u))
  refine (Functor.map_comp _ _ _).symm.trans ((congrArg _ (Category.assoc _ _ _).symm).trans ?_)
  refine (Functor.map_comp _ _ _).trans ?_
  exact (congrArg (· ≫ _) (σ.Q_sphereClass_comp_sphereToStage hn)).trans
    (Q_trivialBorelMap_comp _)

end StableSymmetryType.Splitting

end StableHomotopy

end Canon

end
