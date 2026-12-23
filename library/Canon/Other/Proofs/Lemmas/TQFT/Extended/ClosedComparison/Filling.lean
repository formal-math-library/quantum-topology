import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.CollaredEmbedding
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Slab
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SignedGlue

/-!
# Straight fillings of bordisms

A bordism between the curves of two closed Moore bordisms, embedded straight near its ends in the
heights from `0` to `12`, is continued by the two cylinders to a 2-bordism, with it as a straight
slab: for every signed surface with the points of the embedding between these heights which
agrees near the ends with the cylinders.

## Main definitions

* `IsStraightFilling W F`: the embedding `F` of `W` is straight near the ends.

## Main results

* `UnorientedBordism.exists_isStraightFilling`;
* `IsStraightFilling.exists_twoBordism`, `IsStraightFilling.exists_diffeomorph`.
-/

open Set Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold SignedSubmanifold TwoBordism

variable {ε : Type} [InvolutiveNeg ε]
  {M N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}
  {W : UnorientedBordism M.curve N.curve} {F : W.carrier → SurfaceAmbient}

/-- The points strictly between the heights `0` and `12`. -/
def fillingBand : Set SurfaceAmbient := {q | q.1 ∈ Ioo (0 : ℝ) 12}

theorem isOpen_fillingBand : IsOpen fillingBand := isOpen_Ioo.preimage continuous_fst

/-- Where an embedded surface is a collar running straight through the curve of a closed Moore
bordism, its points are those of the cylinder on the curve. -/
theorem mem_range_iff_mem_cylinder
    {L : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty} {W : Type}
    {F : W → SurfaceAmbient} {c : L.toSubmanifold.Space × EuclideanHalfSpace 1 → W} {h : ℝ → ℝ}
    (hform : ∀ p, halfLineCoord p.2 ≤ 1 → F (c p) =
      (h (halfLineCoord p.2), L.toSubmanifold.incl p.1))
    {U : Set SurfaceAmbient} (hlow : ∀ w, F w ∈ U → ∃ p, halfLineCoord p.2 < 1 ∧ c p = w)
    (hsurj : ∀ q ∈ U, ∃ r : EuclideanHalfSpace 1, halfLineCoord r ≤ 1 ∧ h (halfLineCoord r) = q.1)
    {q : SurfaceAmbient} (hq : q ∈ U) :
    q ∈ range F ↔ q ∈ L.toSubmanifold.cylinder.carrier := by
  refine ⟨?_, fun hqL ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hlow w hq
    rw [hform p hp.le]
    exact ⟨trivial, L.toSubmanifold.incl_mem _⟩
  · obtain ⟨r, hr, hrq⟩ := hsurj q hq
    exact ⟨c (L.toSubmanifold.point _ hqL.2, r), by rw [hform _ hr]; exact Prod.ext hrq rfl⟩

/-- An embedding of a bordism between the curves of two closed Moore bordisms into the heights from
`0` to `12`, at positive times, which runs straight near the ends and only there reaches the
heights below `1` and above `11`. -/
structure IsStraightFilling (W : UnorientedBordism M.curve N.curve)
    (F : W.carrier → SurfaceAmbient) : Prop where
  contMDiff : ContMDiff (collarModel 1) 𝓘(ℝ, SurfaceAmbient) ∞ F
  isEmbedding : IsEmbedding F
  injective_differential : ∀ w, Injective (differential (collarModel 1) 𝓘(ℝ, SurfaceAmbient) F w)
  mem_range : ∀ w, (F w).1 ∈ Icc (0 : ℝ) 12 ∧ 0 < (F w).2.1
  inCollar : ∀ p, halfLineCoord p.2 ≤ 1 →
    F (W.inCollar p) = (halfLineCoord p.2, M.toSubmanifold.incl p.1)
  outCollar : ∀ p, halfLineCoord p.2 ≤ 1 →
    F (W.outCollar p) = (12 - halfLineCoord p.2, N.toSubmanifold.incl p.1)
  low : ∀ w, (F w).1 < 1 → ∃ p, halfLineCoord p.2 < 1 ∧ W.inCollar p = w
  high : ∀ w, 11 < (F w).1 → ∃ p, halfLineCoord p.2 < 1 ∧ W.outCollar p = w

/-- Every bordism between the curves has a straight filling. -/
theorem UnorientedBordism.exists_isStraightFilling (W : UnorientedBordism M.curve N.curve) :
    ∃ F, IsStraightFilling W F := by
  have hd1 : ∀ (L : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty)
      (x : L.toSubmanifold.Space), 0 < (L.toSubmanifold.incl x).1 := fun L x ↦
    (L.time_mem_Ioo (L.toSubmanifold.incl_mem x)).1
  obtain ⟨F, hFs, hFe, hFd, hFrange, hFin, hFout, hFlow, hFhigh⟩ :=
    W.exists_collaredEmbedding M.toSubmanifold.contMDiff_incl M.toSubmanifold.incl_injective
      M.toSubmanifold.injective_tangentMap (hd1 M) N.toSubmanifold.contMDiff_incl
      N.toSubmanifold.incl_injective N.toSubmanifold.injective_tangentMap (hd1 N)
  exact ⟨F, hFs, hFe, hFd, hFrange, hFin, hFout, hFlow, hFhigh⟩

namespace IsStraightFilling

variable (hF : IsStraightFilling W F)

/-- The part of the bordism strictly between the ends. -/
def band : Opens W.carrier :=
  ⟨F ⁻¹' fillingBand, isOpen_fillingBand.preimage hF.contMDiff.continuous⟩

include hF in
theorem isInteriorPoint {w : W.carrier} (hw : F w ∈ fillingBand) :
    (collarModel 1).IsInteriorPoint w := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : w ∈ (collarModel 1).boundary W.carrier := hb
  rw [W.boundary_eq] at hb'
  rcases hb' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · have h0 : halfLineCoord p.2 = 0 := halfLineCoord_eq_zero.2 hp
    have hw' : (F (W.inCollar p)).1 ∈ Ioo (0 : ℝ) 12 := hw
    rw [hF.inCollar p (by linarith), h0] at hw'
    exact lt_irrefl (0 : ℝ) hw'.1
  · have h0 : halfLineCoord p.2 = 0 := halfLineCoord_eq_zero.2 hp
    have hw' : (F (W.outCollar p)).1 ∈ Ioo (0 : ℝ) 12 := hw
    rw [hF.outCollar p (by linarith), h0, sub_zero] at hw'
    exact lt_irrefl (12 : ℝ) hw'.2

theorem contMDiff_band :
    ContMDiff (collarModel 1) 𝓘(ℝ, SurfaceAmbient) ∞ (fun z : hF.band ↦ F z) :=
  hF.contMDiff.comp contMDiff_subtype_val

theorem injective_differential_band (z : hF.band) :
    Injective (differential (collarModel 1) 𝓘(ℝ, SurfaceAmbient) (fun z : hF.band ↦ F z) z) := by
  rw [show (fun z : hF.band ↦ F z) = F ∘ Subtype.val from rfl,
    differential_comp ((hF.contMDiff _).mdifferentiableAt (by simp))
      ((hF.band.isLocalDiffeomorph_val (n := ∞) z).mdifferentiableAt (by simp))]
  exact (hF.injective_differential _).comp
    (bijective_differential (hF.band.isLocalDiffeomorph_val (n := ∞) z) (by simp)).1

theorem isInteriorPoint_band (z : hF.band) : (collarModel 1).IsInteriorPoint z :=
  ((hF.band.isLocalDiffeomorph_val (n := ∞) z).isInteriorPoint_iff (by simp)).2
    (hF.isInteriorPoint z.2)

variable {P : SignedSubmanifold ε 2 SurfaceAmbient}

theorem mem_iff_of_range_band (hP : P.carrier = range fun z : hF.band ↦ F z) {q : SurfaceAmbient}
    (hq : q ∈ fillingBand) : q ∈ P.carrier ↔ q ∈ range F := by
  rw [hP]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz⟩,
    fun ⟨w, hw⟩ ↦ ⟨⟨w, show F w ∈ fillingBand from hw.symm ▸ hq⟩, hw⟩⟩

include hF in
/-- Near the lower end a signed surface with the points of a straight filling has those of the
cylinder. -/
theorem mem_iff_low (hPF : ∀ q ∈ fillingBand, q ∈ P.carrier ↔ q ∈ range F)
    {q : SurfaceAmbient} (hq : q ∈ belowHeight 1 ∩ fillingBand) :
    q ∈ P.carrier ↔ q ∈ M.toSubmanifold.cylinder.carrier :=
  (hPF q hq.2).trans <| mem_range_iff_mem_cylinder (h := fun r ↦ r) hF.inCollar
    (U := belowHeight 1 ∩ fillingBand) (fun w hw ↦ hF.low w hw.1) (fun q hq ↦ by
      refine ⟨halfLineMk q.1, ?_, ?_⟩ <;> rw [halfLineCoord_mk, max_eq_left hq.2.1.le]
      exact le_of_lt hq.1) hq

include hF in
/-- Near the upper end a signed surface with the points of a straight filling has those of the
cylinder. -/
theorem mem_iff_high (hPF : ∀ q ∈ fillingBand, q ∈ P.carrier ↔ q ∈ range F)
    {q : SurfaceAmbient} (hq : q ∈ fillingBand ∩ aboveHeight 11) :
    q ∈ P.carrier ↔ q ∈ N.toSubmanifold.cylinder.carrier :=
  (hPF q hq.1).trans <| mem_range_iff_mem_cylinder (h := fun r ↦ 12 - r) hF.outCollar
    (U := fillingBand ∩ aboveHeight 11) (fun w hw ↦ hF.high w hw.2) (fun q hq ↦ by
      have h1 : q.1 < 12 := hq.1.2
      have h2 : 11 < q.1 := hq.2
      refine ⟨halfLineMk (12 - q.1), ?_, ?_⟩ <;> rw [halfLineCoord_mk, max_eq_left (by linarith)]
      · linarith
      · ring) hq

include hF in
/-- A signed surface with the points of a straight filling between the ends, agreeing near them
with the cylinders, is continued by these to a 2-bordism. -/
theorem exists_twoBordism (hPF : ∀ q ∈ fillingBand, q ∈ P.carrier ↔ q ∈ range F)
    (hPA : AgreeOn (belowHeight 1 ∩ fillingBand) P M.toSubmanifold.cylinder)
    (hPB : AgreeOn (fillingBand ∩ aboveHeight 11) P N.toSubmanifold.cylinder) :
    ∃ S : TwoBordism M N, S.IsStraight 0 12 ∧ AgreeOn fillingBand S.toSubmanifold P ∧
      (∀ w, F w ∈ S.toSubmanifold.carrier) ∧
      ∀ q ∈ S.toSubmanifold.carrier, q.1 ∈ Icc (0 : ℝ) 12 → q ∈ range F := by
  classical
  set A := M.toSubmanifold.cylinder
  set B := N.toSubmanifold.cylinder
  -- glue
  set G₁ := glue A P (isOpen_belowHeight 1) isOpen_fillingBand hPA.symm
  have hG₁A : AgreeOn (belowHeight 1) G₁ A := agreeOn_glue_left _ _ _
  have hG₁P : AgreeOn fillingBand G₁ P := agreeOn_glue_right _ _ _
  have hover : AgreeOn (belowHeight 12 ∩ aboveHeight 11) G₁ B := by
    have hsub : belowHeight 12 ∩ aboveHeight 11 ⊆ fillingBand ∩ aboveHeight 11 := fun q hq ↦ by
      have h1 : q.1 < 12 := hq.1
      have h2 : 11 < q.1 := hq.2
      exact ⟨⟨by linarith, h1⟩, h2⟩
    exact ((hG₁P.mono fun q hq ↦ hq.1).trans hPB).mono hsub
  set G := glue G₁ B (isOpen_belowHeight 12) (isOpen_aboveHeight 11) hover
  have hGA : AgreeOn (belowHeight 1) G A :=
    (AgreeOn.mono (U' := belowHeight 1) (agreeOn_glue_left _ _ _) fun q (hq : q.1 < 1) ↦
      show q.1 < 12 by linarith).trans hG₁A
  have hGB : AgreeOn (aboveHeight 11) G B := agreeOn_glue_right _ _ _
  have hGP : AgreeOn fillingBand G P :=
    (AgreeOn.mono (U' := fillingBand) (agreeOn_glue_left _ _ _) fun q hq ↦ hq.2).trans hG₁P
  have hcarrier : ∀ q, q ∈ G.carrier ↔ (q.1 ≤ 0 ∧ q.2 ∈ M.toSubmanifold.carrier) ∨ q ∈ range F ∨
      (12 ≤ q.1 ∧ q.2 ∈ N.toSubmanifold.carrier) := by
    intro q
    rcases le_or_gt q.1 0 with h0 | h0
    · rw [(hGA q (show q.1 < 1 by linarith)).1]
      refine ⟨fun h ↦ .inl ⟨h0, h.2⟩, ?_⟩
      rintro (h | ⟨w, rfl⟩ | h)
      · exact ⟨trivial, h.2⟩
      · obtain ⟨p, hp, rfl⟩ := hF.low w (h0.trans_lt one_pos)
        rw [hF.inCollar p hp.le]
        exact ⟨trivial, M.toSubmanifold.incl_mem _⟩
      · linarith [h.1]
    rcases le_or_gt 12 q.1 with h12 | h12
    · rw [(hGB q (show 11 < q.1 by linarith)).1]
      refine ⟨fun h ↦ .inr (.inr ⟨h12, h.2⟩), ?_⟩
      rintro (h | ⟨w, rfl⟩ | h)
      · linarith [h.1]
      · obtain ⟨p, hp, rfl⟩ := hF.high w (by linarith)
        rw [hF.outCollar p hp.le]
        exact ⟨trivial, N.toSubmanifold.incl_mem _⟩
      · exact ⟨trivial, h.2⟩
    rw [(hGP q ⟨h0, h12⟩).1, hPF q ⟨h0, h12⟩]
    exact ⟨fun h ↦ .inr (.inl h),
      fun h ↦ h.elim (fun h ↦ absurd h.1 h0.not_ge) fun h ↦ h.resolve_right fun h ↦ h12.not_ge h.1⟩
  -- the times are bounded and positive
  set K₀ : Set (ℝ × BordismAmbient) :=
    M.toSubmanifold.carrier ∪ (Prod.snd '' range F ∪ N.toSubmanifold.carrier)
  have hK₀ : IsCompact K₀ := M.isCompact_carrier.union
    (((isCompact_range hF.contMDiff.continuous).image continuous_snd).union N.isCompact_carrier)
  have hGK : ∀ q ∈ G.carrier, q.2 ∈ K₀ := fun q hq ↦ by
    rcases (hcarrier q).1 hq with h | h | h
    exacts [.inl h.2, .inr (.inl ⟨q, h, rfl⟩), .inr (.inr h.2)]
  obtain ⟨δ, hδ, hδ'⟩ := hK₀.exists_forall_le' continuous_fst.continuousOn (a := (0 : ℝ))
      fun q hq ↦ by
    rcases hq with h | ⟨_, ⟨w, rfl⟩, rfl⟩ | h
    exacts [(M.time_mem_Ioo h).1, (hF.mem_range w).2, (N.time_mem_Ioo h).1]
  obtain ⟨R, hR⟩ := (hK₀.image continuous_fst).bddAbove
  have hempty : ∀ {U : Set SurfaceAmbient}, IsOpen U → (∀ q ∈ U, q ∉ G.carrier) →
      AgreeOn U G (BordismPoints.empty (ε := ε)).sheet := fun hU h ↦
    agreeOn_of_hasSign hU (fun q hq ↦ iff_of_false (h q hq) fun hs ↦ hs.2.2)
      fun q hq hqG ↦ absurd hqG (h q hq)
  let S : TwoBordism M N :=
    { toSubmanifold := G
      isCompact_inter := fun K hK ↦ by
        obtain ⟨r, hr⟩ := (hK.image continuous_fst).isBounded.subset_closedBall 0
        have hcl : IsClosed G.carrier := by
          rw [show G.carrier = Iic (0 : ℝ) ×ˢ M.toSubmanifold.carrier ∪ (range F ∪
            Ici (12 : ℝ) ×ˢ N.toSubmanifold.carrier) from Set.ext hcarrier]
          exact (isClosed_Iic.prod M.isCompact_carrier.isClosed).union
            ((isCompact_range hF.contMDiff.continuous).isClosed.union
              (isClosed_Ici.prod N.isCompact_carrier.isClosed))
        refine ((isCompact_Icc (a := -r) (b := r)).prod hK₀).of_isClosed_subset
          (hcl.inter (hK.isClosed.preimage continuous_heightTime)) fun q hq ↦ ⟨?_, hGK q hq.1⟩
        have := hr (mem_image_of_mem Prod.fst hq.2)
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at this
        exact this
      exists_bottom := ⟨1, by rw [iio_prod_univ_eq]; exact hGA⟩
      exists_top := ⟨11, by rw [ioi_prod_univ_eq]; exact hGB⟩
      exists_left := ⟨δ, hδ, hempty (isOpen_univ.prod (isOpen_Iio.prod isOpen_univ))
        fun q hq hqG ↦ (hδ' _ (hGK q hqG)).not_gt hq.2.1⟩
      exists_right := ⟨R, hempty (isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ))
        fun q hq hqG ↦ (hR (mem_image_of_mem Prod.fst (hGK q hqG))).not_gt hq.2.1⟩ }
  have hst : S.IsStraight 0 12 := ⟨by norm_num, by norm_num; exact hGA, by norm_num; exact hGB⟩
  refine ⟨S, hst, hGP, fun w ↦ (hcarrier _).2 (.inr (.inl (mem_range_self w))), fun q hq hh ↦ ?_⟩
  rcases (hcarrier q).1 hq with h | h | h
  · exact ⟨W.inCollar (M.toSubmanifold.point _ h.2, 0), by
      rw [hF.inCollar _ (by simp)]
      exact Prod.ext (by simpa using le_antisymm hh.1 h.1) rfl⟩
  · exact h
  · exact ⟨W.outCollar (N.toSubmanifold.point _ h.2, 0), by
      rw [hF.outCollar _ (by simp)]
      exact Prod.ext (by simpa using le_antisymm h.1 hh.2) rfl⟩

include hF in
/-- A straight slab with the points of a straight filling is diffeomorphic over it to the bordism,
respecting the collars. -/
theorem exists_diffeomorph {S : TwoBordism M N} (hst : S.IsStraight 0 12)
    (hFS : ∀ w, F w ∈ S.toSubmanifold.carrier)
    (hSF : ∀ q ∈ S.toSubmanifold.carrier, q.1 ∈ Icc (0 : ℝ) 12 → q ∈ range F) :
    ∃ φ : W.carrier ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ hst.slabPiece.Space,
      (∀ w, S.surfaceVal (hst.slabPiece.val (φ w)) = F w) ∧
      (∀ x, φ ∘ W.inCollar =ᶠ[𝓝 (x, 0)] hst.slabPiece.inIncl) ∧
      ∀ y, φ ∘ W.outCollar =ᶠ[𝓝 (y, 0)] hst.slabPiece.outIncl := by
  let j : W.carrier → S.toSubmanifold.Space := fun w ↦ S.toSubmanifold.point (F w) (hFS w)
  have hj : ContMDiff (collarModel 1) (𝓡 2) ∞ j := S.toSubmanifold.contMDiff_of_incl hF.contMDiff
  have hval : ∀ w, S.surfaceVal (S.surfaceEquiv (j w)) = F w := fun w ↦
    S.surfaceVal_surfaceEquiv _
  let Φ : W.carrier → hst.slabPiece.Space := fun w ↦ ⟨S.surfaceEquiv (j w), by
    show (S.surfaceVal _).1 ∈ Icc (0 : ℝ) 12
    rw [hval]
    exact (hF.mem_range w).1⟩
  have hΦc : Continuous Φ :=
    (S.surfaceEquiv.continuous.comp hj.continuous).subtype_mk _
  have hshrink : ∀ {r : EuclideanHalfSpace 1}, halfLineCoord r < 1 / 32 →
      halfLineCoord (shrink (1 / 4) r) = halfLineCoord r := fun hr ↦ by
    rw [shrink_eq_self (by norm_num) (by linarith)]
  have hgermIn : ∀ x, Φ ∘ W.inCollar =ᶠ[𝓝 (x, 0)] hst.slabPiece.inIncl := fun x ↦ by
    filter_upwards [(isOpen_Iio.preimage
      (continuous_halfLineCoord.comp continuous_snd)).mem_nhds
      (show halfLineCoord ((x, (0 : EuclideanHalfSpace 1)) : M.curve.Collar).2 < 1 / 32 by
        simp)] with p hp
    have hp' : halfLineCoord p.2 < 1 / 32 := hp
    refine hst.slabPiece.val_injective (S.isEmbedding_surfaceVal.injective ?_)
    show S.surfaceVal (S.surfaceEquiv (j (W.inCollar p))) = S.surfaceVal (endCollar _ _ _ p)
    rw [hval, surfaceVal_climb hst, hF.inCollar p (by linarith), climb, hshrink hp', zero_add]
  have hgermOut : ∀ y, Φ ∘ W.outCollar =ᶠ[𝓝 (y, 0)] hst.slabPiece.outIncl := fun y ↦ by
    filter_upwards [(isOpen_Iio.preimage
      (continuous_halfLineCoord.comp continuous_snd)).mem_nhds
      (show halfLineCoord ((y, (0 : EuclideanHalfSpace 1)) : N.curve.Collar).2 < 1 / 32 by
        simp)] with p hp
    have hp' : halfLineCoord p.2 < 1 / 32 := hp
    refine hst.slabPiece.val_injective (S.isEmbedding_surfaceVal.injective ?_)
    show S.surfaceVal (S.surfaceEquiv (j (W.outCollar p))) = S.surfaceVal (endCollar _ _ _ p)
    rw [hval, surfaceVal_descend hst, hF.outCollar p (by linarith), descend, hshrink hp']
  have hloc : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ Φ := by
    intro w
    by_cases hw : F w ∈ fillingBand
    · have hjd : MDifferentiableAt (collarModel 1) (𝓡 2) j w := (hj w).mdifferentiableAt (by simp)
      have hinj : Injective (differential (collarModel 1) (𝓡 2) j w).toLinearMap :=
        fun u v huv ↦ hF.injective_differential w <| by
          show mfderiv (collarModel 1) 𝓘(ℝ, SurfaceAmbient) (S.toSubmanifold.incl ∘ j) w u =
            mfderiv (collarModel 1) 𝓘(ℝ, SurfaceAmbient) (S.toSubmanifold.incl ∘ j) w v
          rw [mfderiv_comp w ((S.toSubmanifold.contMDiff_incl _).mdifferentiableAt (by simp)) hjd]
          exact congrArg (S.toSubmanifold.tangentMap (j w)) huv
      have hjl : IsLocalDiffeomorphAt (collarModel 1) (𝓡 2) ∞ j w :=
        isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint (hF.isInteriorPoint hw)
          univ_mem (fun z _ ↦ (hj z).contMDiffWithinAt)
          ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (K := ℝ) (V := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
            (V₂ := EuclideanSpace ℝ (Fin 2))
            (f := (differential (collarModel 1) (𝓡 2) j w).toLinearMap)
            (by simp)).1 hinj⟩
      have hin : hst.slabPiece.val (Φ w) ∈ hst.slabPiece.inner := hst.mem_inner_slabPiece (by
        show (S.surfaceVal (S.surfaceEquiv (j w))).1 ∈ Ioo (0 : ℝ) 12
        rw [hval]
        exact hw)
      exact IsLocalDiffeomorphAt.of_comp (f := hst.slabPiece.val)
        (hst.slabPiece.isLocalDiffeomorphAt_val hin) hΦc.continuousAt
        (hjl.comp (K := collarModel 1) (P := S.Surface) (S.surfaceEquiv.isLocalDiffeomorph _))
    rcases le_or_gt (F w).1 0 with h0 | h0
    · obtain ⟨⟨x, t⟩, hp, rfl⟩ := hF.low w (h0.trans_lt one_pos)
      rw [hF.inCollar _ hp.le] at h0
      obtain rfl : t = 0 := halfLineCoord_eq_zero.1 (le_antisymm h0 (halfLineCoord_nonneg _))
      exact (W.isLocalDiffeomorph_inCollar (x, 0)).of_comp_right
        ((hst.slabPiece.isLocalDiffeomorph_inIncl _).congr_of_eventuallyEq (hgermIn x))
    · have h12 : 12 ≤ (F w).1 := le_of_not_gt fun h ↦ hw ⟨h0, h⟩
      obtain ⟨⟨y, t⟩, hp, rfl⟩ := hF.high w (by linarith)
      rw [hF.outCollar _ hp.le] at h12
      obtain rfl : t = 0 := halfLineCoord_eq_zero.1
        (le_antisymm (by linarith) (halfLineCoord_nonneg _))
      exact (W.isLocalDiffeomorph_outCollar (y, 0)).of_comp_right
        ((hst.slabPiece.isLocalDiffeomorph_outIncl _).congr_of_eventuallyEq (hgermOut y))
  have hb : Bijective Φ := by
    refine ⟨fun u v huv ↦ hF.isEmbedding.injective ?_, fun q ↦ ?_⟩
    · rw [← hval u, ← hval v]
      exact congrArg (S.surfaceVal ∘ hst.slabPiece.val) huv
    · obtain ⟨w, hw⟩ := hSF _ (S.range_surfaceVal ▸ mem_range_self (hst.slabPiece.val q))
        (hst.slabPiece.val_mem q)
      exact ⟨w, hst.slabPiece.val_injective
        (S.isEmbedding_surfaceVal.injective ((hval w).trans hw))⟩
  exact ⟨Manifold.diffeomorphOfBijectiveLocal Φ hloc hb, hval, hgermIn, hgermOut⟩

end IsStraightFilling

end Canon
