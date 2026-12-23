import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CutMorphism
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelChain

/-!
# Level products at the ends and bordisms without critical points

Near either end the collar of a standard Morse function is a level product. It extends as far as
there is no critical value, and when there is none at all the bordism is the cylinder of a
diffeomorphism.

## Main results

* `exists_levelProduct_inCollar`, `exists_levelProduct_outCollar`: the products from the ends;
* `exists_ofDiffeomorph_of_noCriticalPoint`: a bordism without critical points is a cylinder.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

variable {X Y L M : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ} {a b : ℝ}

/-- A diffeomorphism of the levels turns a level product into another. -/
theorem LevelProduct.exists_comp (P : LevelProduct W f L a b)
    (σ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L.carrier)
    (hσ : IsOrientationPreserving M.orientation L.orientation σ) :
    ∃ Q : LevelProduct W f M a b, ∀ y t, Q.toFun (y, t) = P.toFun (σ y, t) := by
  set g : M.carrier × ℝ → L.carrier × ℝ := Prod.map σ id
  have hg : ∀ p : M.carrier × ℝ,
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ g p := fun p =>
    (σ.isLocalDiffeomorph p.1).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.2)
  have hgo : IsOrientationPreserving (M.orientation.prod ManifoldOrientation.real)
      (L.orientation.prod ManifoldOrientation.real) g :=
    hσ.prodMap (isOrientationPreserving_id _) (σ.mdifferentiable (by simp)) mdifferentiable_id
  refine ⟨⟨P.toFun ∘ g, fun p hp => P.apply_toFun (g p) ⟨trivial, hp.2⟩,
    P.bijOn.comp ⟨fun p hp => ⟨trivial, hp.2⟩, (σ.injective.prodMap injective_id).injOn,
      fun q hq => ⟨(σ.symm q.1, q.2), ⟨trivial, hq.2⟩, Prod.ext (σ.apply_symm_apply _) rfl⟩⟩,
    fun p => (hg p.1).comp _ _ (P.isLocalDiffeomorphOn ⟨g p.1, trivial, p.2.2⟩),
    fun p hp => PreservesOrientationAt.comp (P.preservesOrientation (g p) ⟨trivial, hp.2⟩)
      (hgo p) ((P.isLocalDiffeomorphOn ⟨g p, trivial, hp.2⟩).mdifferentiableAt (by simp))
      ((hg p).mdifferentiableAt (by simp))⟩, fun y t => rfl⟩

/-- A map of the line which is positive at a point, read as a map to the half-line, preserves
orientation there when it does so as a map to the line. -/
theorem preservesOrientationAt_halfLineMk_comp {g : ℝ → ℝ} {t : ℝ} {o : ManifoldOrientation 𝓘(ℝ) ℝ}
    (hg : PreservesOrientationAt ManifoldOrientation.real o g t) (hgs : ContDiff ℝ ∞ g)
    {o' : ManifoldOrientation (𝓡∂ 1) (EuclideanHalfSpace 1)}
    (ho : PreservesOrientationAt o' o halfLineCoord (halfLineMk (g t))) (ht : 0 < g t) :
    PreservesOrientationAt ManifoldOrientation.real o' (halfLineMk ∘ g) t := by
  have hev : halfLineCoord ∘ halfLineMk ∘ g =ᶠ[𝓝 t] g :=
    eventually_of_mem ((isOpen_Ioi.preimage hgs.continuous).mem_nhds ht)
      fun s (hs : 0 < g s) => max_eq_left hs.le
  exact PreservesOrientationAt.of_comp_left ho (hg.congr hev)
    (contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero)
    (((isLocalDiffeomorphAt_halfLineMk (n := ∞) ht).mdifferentiableAt (by simp)).comp t
      (hgs.contMDiff.mdifferentiable (by simp) t))

/-- The incoming collar of a standard Morse function is a level product near the value `0`. -/
theorem exists_levelProduct_zero (hf : IsStandardMorse W f) :
    ∃ ε > 0, ∃ P : LevelProduct W f X 0 ε,
      ∀ x t, P.toFun (x, t) = W.inCollar (x, halfLineMk t) := by
  obtain ⟨δ, hδ, hδeq⟩ : ∃ δ > 0, ∀ x s, halfLineCoord s < δ →
      f (W.inCollar (x, s)) = halfLineCoord s := by
    obtain ⟨δ, hδ, h⟩ := exists_collar_subset (M := X.carrier) (c := id) continuous_id
      (isOpen_interior (s := {p : X.Collar | f (W.inCollar p) = halfLineCoord p.2}))
      fun x => mem_interior_iff_mem_nhds.2 (hf.eq_inCollar x)
    exact ⟨δ, hδ, fun x s hs => (interior_subset (h x s hs) :
      (x, s) ∈ {p : X.Collar | f (W.inCollar p) = halfLineCoord p.2})⟩
  set O := W.inCollar '' {p | halfLineCoord p.2 < δ}
  have hO : IsOpen O := W.isOpenEmbedding_inCollar.isOpenMap _
    (isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd))
  have hcl : IsClosed (f '' Oᶜ) :=
    (hO.isClosed_compl.isCompact.image hf.adapted.isMorse.1.continuous).isClosed
  have h0 : (0 : ℝ) ∈ (f '' Oᶜ)ᶜ := by
    rintro ⟨w, hw, hw0⟩
    obtain ⟨x, rfl⟩ := hf.adapted.preimage_zero.le hw0
    exact hw ⟨(x, 0), by simpa using hδ, rfl⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 h0
  set e := min ε δ
  have he : 0 < e := lt_min hε hδ
  set g : X.carrier × ℝ → X.Collar := Prod.map id halfLineMk
  have hg : ∀ p : X.carrier × ℝ, 0 < p.2 →
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ g p := fun p hp =>
    ((Diffeomorph.refl (𝓡 1) X.carrier ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorphAt_halfLineMk hp)
  have happ : ∀ p ∈ (univ : Set X.carrier) ×ˢ Ioo 0 e, f (W.inCollar (g p)) = p.2 := fun p hp => by
    have h : halfLineCoord (halfLineMk p.2) = p.2 := max_eq_left hp.2.1.le
    exact (hδeq p.1 _ (h.symm ▸ hp.2.2.trans_le (min_le_right _ _))).trans h
  refine ⟨e, he, ⟨W.inCollar ∘ g, happ, ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun w hw => ?_⟩,
    fun p => (hg p.1 p.2.2.1).comp _ _ (W.isLocalDiffeomorph_inCollar _), fun p hp => ?_⟩,
    fun _ _ => rfl⟩
  · show f (W.inCollar (g p)) ∈ Ioo 0 e
    rw [happ p hp]
    exact hp.2
  · have h' := W.isOpenEmbedding_inCollar.injective h
    exact Prod.ext (congrArg Prod.fst h' :)
        ((happ p hp).symm.trans ((congrArg f h).trans (happ q hq)))
  · obtain ⟨⟨x, s⟩, hs, rfl⟩ : w ∈ O := not_not.1 fun h => hεsub (a := f w) (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw.1]
      exact hw.2.trans_le (min_le_left _ _)) ⟨w, h, rfl⟩
    refine ⟨(x, halfLineCoord s), ⟨trivial, ?_⟩, by simp [g]⟩
    rw [← hδeq x s hs]
    exact hw
  · obtain ⟨x, t⟩ := p
    have hline : PreservesOrientationAt ManifoldOrientation.real (ManifoldOrientation.halfSpace 1)
        halfLineMk t :=
      preservesOrientationAt_halfLineMk_comp (g := id) (preservesOrientationAt_id t) contDiff_id
        (isOrientationPreserving_halfLineCoord _) hp.2.1
    exact PreservesOrientationAt.comp (W.isOrientationPreserving_inCollar (g (x, t)))
      ((preservesOrientationAt_id (o := X.orientation) x).prodMap hline mdifferentiableAt_id
        ((isLocalDiffeomorphAt_halfLineMk (n := ∞) hp.2.1).mdifferentiableAt (by simp)))
      (W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) _)
      ((hg _ hp.2.1).mdifferentiableAt (by simp))

/-- The outgoing collar of a standard Morse function is a level product near the value `1`. -/
theorem exists_levelProduct_one (hf : IsStandardMorse W f) :
    ∃ ε > 0, ∃ P : LevelProduct W f Y (1 - ε) 1,
      ∀ y t, P.toFun (y, t) = W.outCollar (y, halfLineMk (1 - t)) := by
  obtain ⟨δ, hδ, hδeq⟩ : ∃ δ > 0, ∀ y s, halfLineCoord s < δ →
      f (W.outCollar (y, s)) = 1 - halfLineCoord s := by
    obtain ⟨δ, hδ, h⟩ := exists_collar_subset (M := Y.carrier) (c := id) continuous_id
      (isOpen_interior (s := {p : Y.Collar | f (W.outCollar p) = 1 - halfLineCoord p.2}))
      fun y => mem_interior_iff_mem_nhds.2 (hf.eq_outCollar y)
    exact ⟨δ, hδ, fun y s hs => (interior_subset (h y s hs) :
      (y, s) ∈ {p : Y.Collar | f (W.outCollar p) = 1 - halfLineCoord p.2})⟩
  set O := W.outCollar '' {p | halfLineCoord p.2 < δ}
  have hO : IsOpen O := W.isOpenEmbedding_outCollar.isOpenMap _
    (isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd))
  have hcl : IsClosed (f '' Oᶜ) :=
    (hO.isClosed_compl.isCompact.image hf.adapted.isMorse.1.continuous).isClosed
  have h1 : (1 : ℝ) ∈ (f '' Oᶜ)ᶜ := by
    rintro ⟨w, hw, hw1⟩
    obtain ⟨y, rfl⟩ := hf.adapted.preimage_one.le hw1
    exact hw ⟨(y, 0), by simpa using hδ, rfl⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 1 h1
  set e := min ε δ
  have he : 0 < e := lt_min hε hδ
  set l : ℝ → ℝ := fun t => 1 - t
  have hls : ContDiff ℝ ∞ l := contDiff_const.sub contDiff_id
  set g : Y.carrier × ℝ → Y.Collar := Prod.map id (halfLineMk ∘ l)
  have hg : ∀ p : Y.carrier × ℝ, p.2 < 1 →
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ g p := fun p hp =>
    ((Diffeomorph.refl (𝓡 1) Y.carrier ∞).isLocalDiffeomorph p.1).prodMap
      ((((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph p.2).comp
        (K := 𝓘(ℝ)) (P := ℝ) (isLocalDiffeomorphAt_line (g := fun u => 1 + u)
          (contDiff_const.add contDiff_id) (fun r => by simp) _)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => by simp [l, sub_eq_add_neg]) |>.comp
          (K := 𝓡∂ 1) (P := EuclideanHalfSpace 1)
          (isLocalDiffeomorphAt_halfLineMk (show 0 < l p.2 by simpa [l] using hp)))
  have happ : ∀ p ∈ (univ : Set Y.carrier) ×ˢ Ioo (1 - e) 1, f (W.outCollar (g p)) = p.2 :=
    fun p hp => by
      have h : halfLineCoord (halfLineMk (l p.2)) = l p.2 :=
        max_eq_left (show 0 ≤ l p.2 by simp [l, hp.2.2.le])
      have hlt : l p.2 < δ := by
        show 1 - p.2 < δ
        linarith [hp.2.1, min_le_right ε δ]
      refine (hδeq p.1 _ (h.trans_lt hlt)).trans ?_
      show 1 - halfLineCoord (halfLineMk (l p.2)) = p.2
      rw [h]
      simp [l]
  refine ⟨e, he, ⟨W.outCollar ∘ g, happ, ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun w hw => ?_⟩,
    fun p => (hg p.1 p.2.2.2).comp _ _ (W.isLocalDiffeomorph_outCollar _), fun p hp => ?_⟩,
    fun _ _ => rfl⟩
  · show f (W.outCollar (g p)) ∈ Ioo (1 - e) 1
    rw [happ p hp]
    exact hp.2
  · have h' := W.isOpenEmbedding_outCollar.injective h
    exact Prod.ext (congrArg Prod.fst h' :)
        ((happ p hp).symm.trans ((congrArg f h).trans (happ q hq)))
  · obtain ⟨⟨y, s⟩, hs, rfl⟩ : w ∈ O := not_not.1 fun h => hεsub (a := f w) (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hw.2])]
      linarith [hw.1, min_le_left ε δ]) ⟨w, h, rfl⟩
    refine ⟨(y, 1 - halfLineCoord s), ⟨trivial, ?_⟩, by simp [g, l]⟩
    rw [← hδeq y s hs]
    exact hw
  · obtain ⟨y, t⟩ := p
    have ht : 0 < l t := by simpa [l] using hp.2.2
    have hline : PreservesOrientationAt ManifoldOrientation.real
        (-ManifoldOrientation.halfSpace 1) (halfLineMk ∘ l) t :=
      preservesOrientationAt_halfLineMk_comp
        (preservesOrientationAt_line_of_deriv_neg (by simp [l])) hls
        (preservesOrientationAt_neg_neg_iff.2 (isOrientationPreserving_halfLineCoord _)) ht
    have hprod : PreservesOrientationAt (Y.orientation.prod ManifoldOrientation.real)
        (Y.orientation.prod (-ManifoldOrientation.halfSpace 1)) g (y, t) :=
      (preservesOrientationAt_id (o := Y.orientation) y).prodMap hline mdifferentiableAt_id
        (((isLocalDiffeomorphAt_halfLineMk (n := ∞) ht).mdifferentiableAt (by simp)).comp t
          (hls.contMDiff.mdifferentiable (by simp) t))
    rw [← ManifoldOrientation.neg_prod_right] at hprod
    exact PreservesOrientationAt.comp
      (preservesOrientationAt_neg_left_iff.2 (W.isOrientationReversing_outCollar (g (y, t))))
      hprod (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _)
      ((hg _ hp.2.2).mdifferentiableAt (by simp))

/-- Below all critical values the incoming collar extends to a level product. -/
theorem exists_levelProduct_inCollar (hf : IsStandardMorse W f) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ z, IsCriticalPoint (collarModel 1) f z → b < f z) :
    ∃ P : LevelProduct W f X 0 b, ∃ d > 0, ∀ x, ∀ t ∈ Ioo 0 d,
      P.toFun (x, t) = W.inCollar (x, halfLineMk t) := by
  obtain ⟨ε, hε, P, hP⟩ := exists_levelProduct_zero hf
  obtain ⟨n, u, v, hu, hv, ⟨Q⟩⟩ := exists_levelProduct hf.adapted hb fun z hz => (hreg z hz).ne'
  set d := min ε b / 2 with hd_def
  have hd : 0 < d := by have := lt_min hε hb.1; positivity
  have hdε : d < ε := by linarith [min_le_left ε b]
  have hdb : d < b := by linarith [min_le_right ε b, hb.1]
  obtain ⟨-, -, R, hR, -⟩ := P.exists_chain hf.adapted Q ⟨hd, hdε⟩ ⟨hu, hv⟩ hdb hd.le hb.2
    fun z hz h => (hreg z hz).not_ge h.2
  exact ⟨R.restrict le_rfl hv.le, d, hd, fun x t ht => (hR x t ht.2.le).trans (hP x t)⟩

/-- Above all critical values the outgoing collar extends to a level product. -/
theorem exists_levelProduct_outCollar (hf : IsStandardMorse W f) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ z, IsCriticalPoint (collarModel 1) f z → f z < b) :
    ∃ P : LevelProduct W f Y b 1, ∃ d > 0, ∀ y, ∀ t ∈ Ioo 0 d,
      P.toFun (y, 1 - t) = W.outCollar (y, halfLineMk t) := by
  obtain ⟨ε, hε, Q, hQ⟩ := exists_levelProduct_one hf
  obtain ⟨n, u, v, hu, hv, ⟨P⟩⟩ := exists_levelProduct hf.adapted hb fun z hz => (hreg z hz).ne
  set d := min ε (1 - b) / 2 with hd_def
  have hd : 0 < d := by have := lt_min hε (sub_pos.2 hb.2); positivity
  have hdε : d < ε := by linarith [min_le_left ε (1 - b)]
  have hdb : d < 1 - b := by linarith [min_le_right ε (1 - b), hb.2]
  obtain ⟨σ, hσ, R, -, hR⟩ := P.exists_chain hf.adapted Q (a := b) (b := 1 - d) ⟨hu, hv⟩
    ⟨by linarith, by linarith⟩ (by linarith) hb.1.le (by linarith)
    fun z hz h => (hreg z hz).not_gt h.1
  obtain ⟨R', hR'⟩ := R.exists_comp σ.symm (IsOrientationPreserving.symm_diffeomorph hσ)
  refine ⟨R'.restrict hu.le le_rfl, d, hd, fun y t ht => ?_⟩
  show R'.toFun (y, 1 - t) = _
  rw [hR', hR _ _ (by linarith [ht.2]), hQ, σ.apply_symm_apply, sub_sub_cancel]

/-- A bordism with a standard Morse function without critical points is the cylinder of an
orientation-preserving diffeomorphism of its ends. -/
theorem exists_ofDiffeomorph_of_noCriticalPoint (hf : IsStandardMorse W f)
    (hnc : ∀ z, ¬IsCriticalPoint (collarModel 1) f z) :
    ∃ (σ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
      (hσ : IsOrientationPreserving X.orientation Y.orientation σ),
      Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W = Bord.ofDiffeomorph (X := ⟨X⟩) (Y := ⟨Y⟩) σ hσ := by
  obtain ⟨ε₀, hε₀, P, hP⟩ := exists_levelProduct_zero hf
  obtain ⟨ε₁, hε₁, Q, hQ⟩ := exists_levelProduct_one hf
  set a := min ε₀ (1 / 2) / 2 with ha_def
  set b := 1 - min ε₁ (1 / 2) / 2 with hb_def
  have ha : 0 < a := by have := lt_min hε₀ one_half_pos; positivity
  have ha' : a < ε₀ := by linarith [min_le_left ε₀ (1 / 2)]
  have hb : b < 1 := by linarith [lt_min hε₁ (one_half_pos (α := ℝ))]
  have hb' : 1 - ε₁ < b := by linarith [min_le_left ε₁ (1 / 2)]
  have hab : a < b := by linarith [min_le_right ε₀ (1 / 2), min_le_right ε₁ (1 / 2)]
  obtain ⟨σ, hσ, R, hR₀, hR₁⟩ := P.exists_chain hf.adapted Q ⟨ha, ha'⟩ ⟨hb', hb⟩ hab ha.le hb
    fun z hz => absurd hz (hnc z)
  refine ⟨σ, hσ, (Bord.homMk_sound ?_).symm⟩
  set Φ : X.carrier × Icc (0 : ℝ) 1 → W.carrier := fun p =>
    if (p.2 : ℝ) ≤ a then W.inCollar (p.1, halfLineMk p.2)
    else if (p.2 : ℝ) < b then R.toFun (p.1, p.2)
    else W.outCollar (σ p.1, halfLineMk (1 - p.2))
  set v : X.carrier × Icc (0 : ℝ) 1 → X.carrier × ℝ := Prod.map id Subtype.val
  have hΦR : ∀ p, (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 → Φ p = R.toFun (v p) := fun p hp => by
    simp only [Φ]
    split_ifs with h₁ h₂
    · exact ((hR₀ p.1 _ h₁).trans (hP _ _)).symm
    · rfl
    · exact ((hR₁ p.1 _ (not_lt.1 h₂)).trans (hQ _ _)).symm
  have hΦf : ∀ p, f (Φ p) = p.2 := fun p => by
    rcases p.2.2.1.eq_or_lt with h | h
    · simp only [Φ, ← h, ha.le, if_true, halfLineMk_of_nonpos le_rfl]
      exact hf.adapted.preimage_zero.ge (show W.inCollar (p.1, 0) ∈ W.inBoundary from ⟨p.1, rfl⟩)
    rcases p.2.2.2.eq_or_lt with h' | h'
    · simp only [Φ, h', not_le.2 (hab.trans hb), not_lt.2 hb.le, if_false, sub_self,
        halfLineMk_of_nonpos le_rfl]
      exact hf.adapted.preimage_one.ge
        (show W.outCollar (σ p.1, 0) ∈ W.outBoundary from ⟨σ p.1, rfl⟩)
    rw [hΦR p ⟨h, h'⟩]
    exact R.apply_toFun (v p) ⟨trivial, h, h'⟩
  have hin : ∀ x : X.carrier, Φ ∘ cylinderCollarBot X.carrier =ᶠ[𝓝 (x, 0)] W.inCollar := by
    intro x
    filter_upwards [(continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds (show (halfLineCoord ∘ Prod.snd) ((x, 0) : X.Collar) < min a (1 / 16) by
        simpa using ha))] with q (hq : halfLineCoord q.2 < min a (1 / 16))
    have hval : ((cylinderCollarBot X.carrier q).2 : ℝ) = halfLineCoord q.2 :=
      (coe_intervalCollar _).trans (collarProfile_of_le (hq.le.trans (min_le_right _ _)))
    simp only [comp_apply, Φ, hval, hq.le.trans (min_le_left _ _), if_true, halfLineMk_coord]
    rfl
  have hout : ∀ y : Y.carrier,
      Φ ∘ (cylinderCollarTop X.carrier ∘ Prod.map σ.symm id) =ᶠ[𝓝 (y, 0)] W.outCollar := by
    intro y
    filter_upwards [(continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds (show (halfLineCoord ∘ Prod.snd) ((y, 0) : Y.Collar) <
        min (1 - b) (1 / 16) by simpa using hb))] with q
      (hq : halfLineCoord q.2 < min (1 - b) (1 / 16))
    have hval : ((cylinderCollarTop X.carrier (Prod.map σ.symm id q)).2 : ℝ) =
        1 - halfLineCoord q.2 := by
      show ((intervalFlip (intervalCollar q.2) : Icc (0 : ℝ) 1) : ℝ) = _
      rw [coe_intervalFlip_apply, coe_intervalCollar,
        collarProfile_of_le (hq.le.trans (min_le_right _ _))]
    have hle : halfLineCoord q.2 < 1 - b := hq.trans_le (min_le_left _ _)
    simp only [comp_apply, Φ, hval, if_neg (not_le.2 (show a < 1 - halfLineCoord q.2 by linarith)),
      if_neg (not_lt.2 (show b ≤ 1 - halfLineCoord q.2 by linarith)), sub_sub_cancel,
      halfLineMk_coord]
    show W.outCollar (σ (σ.symm q.1), q.2) = _
    rw [σ.apply_symm_apply]
  have hev : ∀ p, (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 → Φ =ᶠ[𝓝 p] R.toFun ∘ v := fun p hp =>
    eventually_of_mem ((isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds
      (show (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 from hp)) hΦR
  have hvl : ∀ p, (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 →
      IsLocalDiffeomorphAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ v p := fun p hp =>
    ((Diffeomorph.refl (𝓡 1) X.carrier ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        (Icc_isInteriorPoint_interior hp) univ_mem contMDiff_subtypeVal_Icc.contMDiffOn
        (isOrientationPreserving_intervalVal p.2).bijective)
  have hΦl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ Φ := by
    rintro ⟨x, t⟩
    rcases t.2.1.eq_or_lt with h | h
    · have hzero : cylinderCollarBot X.carrier (x, 0) = (x, t) := Prod.ext rfl <| Subtype.ext <| by
        show ((intervalCollar 0 : Icc (0 : ℝ) 1) : ℝ) = t
        rw [coe_intervalCollar, halfLineCoord_zero, collarProfile_of_le (by norm_num)]
        exact h
      rw [← hzero]
      exact (isLocalDiffeomorph_cylinderCollarBot (x, 0)).of_comp_right
        ((W.isLocalDiffeomorph_inCollar _).congr_of_eventuallyEq (hin x))
    rcases t.2.2.eq_or_lt with h' | h'
    · have hone : cylinderCollarTop X.carrier (Prod.map σ.symm id (σ x, 0)) = (x, t) :=
        Prod.ext (σ.symm_apply_apply x) <| Subtype.ext <| by
          show ((intervalFlip (intervalCollar 0) : Icc (0 : ℝ) 1) : ℝ) = t
          rw [coe_intervalFlip_apply, coe_intervalCollar, halfLineCoord_zero,
            collarProfile_of_le (by norm_num), h', sub_zero]
      rw [← hone]
      exact ((Bordism.cylinder σ hσ).isLocalDiffeomorph_outCollar (σ x, 0)).of_comp_right
        ((W.isLocalDiffeomorph_outCollar _).congr_of_eventuallyEq (hout (σ x)))
    exact ((hvl (x, t) ⟨h, h'⟩).comp _ _
      (R.isLocalDiffeomorphOn ⟨(x, t), trivial, h, h'⟩)).congr_of_eventuallyEq
      (hev (x, t) ⟨h, h'⟩)
  have hbij : Bijective Φ := by
    refine ⟨fun p q h => ?_, fun w => ?_⟩
    · have ht : p.2 = q.2 := Subtype.ext ((hΦf p).symm.trans ((congrArg f h).trans (hΦf q)))
      refine Prod.ext ?_ ht
      rcases p.2.2.1.eq_or_lt with h0 | h0
      · have h0' : (q.2 : ℝ) = 0 := ht ▸ h0.symm
        simp only [Φ, ← h0, h0', ha.le, if_true] at h
        exact (congrArg Prod.fst (W.isOpenEmbedding_inCollar.injective h) :)
      rcases p.2.2.2.eq_or_lt with h1 | h1
      · have h1' : (q.2 : ℝ) = 1 := ht ▸ h1
        simp only [Φ, h1, h1', not_le.2 (hab.trans hb), not_lt.2 hb.le, if_false] at h
        exact σ.injective (congrArg Prod.fst (W.isOpenEmbedding_outCollar.injective h) :)
      rw [hΦR p ⟨h0, h1⟩, hΦR q (ht ▸ ⟨h0, h1⟩)] at h
      exact (congrArg Prod.fst (R.bijOn.injOn (show v p ∈ _ from ⟨trivial, h0, h1⟩)
        (show v q ∈ _ from ⟨trivial, show (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1 from ht ▸ ⟨h0, h1⟩⟩) h) :)
    · rcases (hf.adapted.mem_Icc w).1.eq_or_lt with h0 | h0
      · obtain ⟨x, rfl⟩ := hf.adapted.preimage_zero.le (show w ∈ f ⁻¹' {0} from h0.symm)
        exact ⟨(x, 0), by simp [Φ, ha.le, halfLineMk_of_nonpos]⟩
      rcases (hf.adapted.mem_Icc w).2.eq_or_lt with h1 | h1
      · obtain ⟨y, rfl⟩ := hf.adapted.preimage_one.le (show w ∈ f ⁻¹' {1} from h1)
        exact ⟨(σ.symm y, 1), by simp [Φ, not_le.2 (hab.trans hb), not_lt.2 hb.le,
          halfLineMk_of_nonpos]⟩
      obtain ⟨⟨x, t⟩, ht, rfl⟩ := R.bijOn.surjOn (show w ∈ f ⁻¹' Ioo 0 1 from ⟨h0, h1⟩)
      exact ⟨(x, ⟨t, ht.2.1.le, ht.2.2.le⟩), hΦR _ ht.2⟩
  refine ⟨hΦl.diffeomorphOfBijective hbij, fun p => ?_, hin, hout⟩
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  set m : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : (m : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [m], by norm_num [m]⟩
  refine PreservesOrientationAt.of_isPreconnected
    (s := range fun t : Icc (0 : ℝ) 1 => (p.1, t))
    (isPreconnected_range (continuous_const.prodMk continuous_id))
    (fun q _ => (hΦl q).contMDiffAt.of_le (by simp))
    (fun q _ => bijective_differential (hΦl q) (by simp))
    ⟨m, rfl⟩ ?_ ⟨p.2, rfl⟩
  refine PreservesOrientationAt.congr ?_ (hev (p.1, m) hm)
  exact PreservesOrientationAt.comp (R.preservesOrientation (v (p.1, m)) ⟨trivial, hm⟩)
    (((isOrientationPreserving_id X.orientation).prodMap isOrientationPreserving_intervalVal
      mdifferentiable_id (contMDiff_subtypeVal_Icc.mdifferentiable (n := 1) one_ne_zero)) (p.1, m))
    ((R.isLocalDiffeomorphOn ⟨v (p.1, m), trivial, hm⟩).mdifferentiableAt (by simp))
    ((hvl (p.1, m) hm).mdifferentiableAt (by simp))

end Canon.TQFT
