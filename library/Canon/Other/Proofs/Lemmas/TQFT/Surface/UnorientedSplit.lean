import Canon.Other.Proofs.Lemmas.Manifold.OddRegularFunction
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.OrientationDouble
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleFolding
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Cut
import Canon.Other.Proofs.Lemmas.TQFT.Surface.MorseExistence

/-!
# Splitting an unoriented surface

On the orientation cover of a bordism from the empty manifold an odd function, one on the chosen
lift of the boundary, has regular zeros. Its positive part is an oriented bordism, and the
unoriented one is this with annuli and Möbius bands glued to the circles of zeros.

## Main results

* `LevelProduct.exists_div`: a level product for the function divided by a positive number;
* `exists_isEquivalent_fold_comp`: the splitting.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

/-- A level product is one for the function divided by a positive number. -/
theorem LevelProduct.exists_div {X Y L : ClosedOrientedManifold 1} {W : Bordism X Y}
    {f : W.carrier → ℝ} {a b : ℝ} (P : LevelProduct W f L a b) {k : ℝ} (hk : 0 < k) :
    ∃ Q : LevelProduct W (fun w ↦ f w / k) L (a / k) (b / k),
      ∀ x t, Q.toFun (x, t) = P.toFun (x, k * t) := by
  set s : L.carrier × ℝ → L.carrier × ℝ := Prod.map id fun t ↦ k * t
  have hl : ∀ t, IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t ↦ k * t) t :=
    isLocalDiffeomorphAt_line (contDiff_const.mul contDiff_id) fun _ ↦ by simpa using hk
  have hs : ∀ p, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ s p := fun p ↦
    ((Diffeomorph.refl (𝓡 1) L.carrier ∞).isLocalDiffeomorph p.1).prodMap (hl p.2)
  have hso : IsOrientationPreserving (L.orientation.prod ManifoldOrientation.real)
      (L.orientation.prod ManifoldOrientation.real) s :=
    (isOrientationPreserving_id _).prodMap
      (fun t ↦ preservesOrientationAt_line_of_deriv_pos (g := fun t ↦ k * t) (by simpa using hk))
      mdifferentiable_id ((contDiff_const.mul contDiff_id).contMDiff.mdifferentiable (n := ∞)
        (by simp))
  have hm : ∀ {p : L.carrier × ℝ}, p ∈ (univ : Set L.carrier) ×ˢ Ioo (a / k) (b / k) ↔
      s p ∈ (univ : Set L.carrier) ×ˢ Ioo a b := fun {p} ↦ by
    simp [s, div_lt_iff₀ hk, lt_div_iff₀ hk, mul_comm]
  refine ⟨⟨P.toFun ∘ s, fun p hp ↦ ?_, ⟨fun p hp ↦ ?_, fun p hp q hq h ↦ ?_, fun w hw ↦ ?_⟩,
    fun p ↦ (hs p.1).comp _ _ (P.isLocalDiffeomorphOn ⟨s p.1, hm.1 p.2⟩),
    fun p hp ↦ PreservesOrientationAt.comp (P.preservesOrientation (s p) (hm.1 hp))
      (hso p) ((P.isLocalDiffeomorphOn ⟨s p, hm.1 hp⟩).mdifferentiableAt (by simp))
      ((hs p).mdifferentiableAt (by simp))⟩, fun _ _ ↦ rfl⟩
  · show f (P.toFun (s p)) / k = p.2
    rw [P.apply_toFun _ (hm.1 hp)]
    exact mul_div_cancel_left₀ _ hk.ne'
  · have h := P.bijOn.mapsTo (hm.1 hp)
    exact ⟨(div_lt_div_iff_of_pos_right hk).2 h.1, (div_lt_div_iff_of_pos_right hk).2 h.2⟩
  · have h' := P.bijOn.injOn (hm.1 hp) (hm.1 hq) h
    exact Prod.ext (congrArg Prod.fst h' :) (mul_left_cancel₀ hk.ne' (congrArg Prod.snd h' :))
  · obtain ⟨⟨x, t⟩, hxt, rfl⟩ := P.bijOn.surjOn (show w ∈ f ⁻¹' Ioo a b from
      ⟨(div_lt_div_iff_of_pos_right hk).1 hw.1, (div_lt_div_iff_of_pos_right hk).1 hw.2⟩)
    have hst : s (x, t / k) = (x, t) := Prod.ext rfl (mul_div_cancel₀ t hk.ne')
    exact ⟨(x, t / k), hm.2 (hst ▸ hxt), congrArg P.toFun hst⟩

variable {Y₀ : ClosedOrientedManifold 1}

/-- An unoriented bordism from the empty manifold to an orientable end is an oriented one glued
to annuli and Möbius bands. -/
theorem exists_isEquivalent_fold_comp
    (W : UnorientedBordism (ClosedManifold.empty 1) Y₀.forget) :
    ∃ (n : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i)
      (V : Bordism (circlePower n).manifold Y₀),
      UnorientedBordism.IsEquivalent W ((circleFolding σ hσ).foldBordism.comp V.forget) := by
  set D := W.orientationDouble
  set τ : D.carrier ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ D.carrier :=
    OrientationCover.flipDiffeomorph (collarModel 1) W.carrier ∞
  have hτD : ∀ p, τ (D.outCollar p) = D.outCollar (Y₀.forget.collarFlip p) := fun p ↦
    (liftedCollar_flip W.isLocalDiffeomorph_outCollar
      (isOrientationPreserving_neg_neg_iff.2 ClosedManifold.isOrientationReversing_collarFlip)
      p).symm
  have hIn : ∀ p : (ClosedManifold.empty 1).orientationDouble.Collar, False := fun p ↦
    isEmptyElim (α := (ClosedManifold.empty 1).carrier) p.1.base
  have hbd : ∀ w ∈ (collarModel 1).boundary D.carrier,
      ∃ y, D.outCollar (y, 0) = w := fun w hw ↦ by
    rw [D.boundary_eq] at hw
    rcases hw with ⟨p, -, -⟩ | ⟨⟨y, t⟩, ht, rfl⟩
    · exact (hIn p).elim
    · exact ⟨y, by rw [show t = 0 from ht]⟩
  -- the chosen sheet over the boundary
  have hid : ∀ y : Y₀.carrier, Bijective (differential (𝓡 1) (𝓡 1) (id : Y₀.carrier → _) y) :=
    fun y ↦ bijective_differential ((Diffeomorph.refl (𝓡 1) Y₀.carrier ∞).isLocalDiffeomorph y)
      (by simp)
  set sY : Y₀.carrier → Y₀.forget.orientationDouble.carrier :=
    OrientationCover.lift Y₀.orientation id hid
  have hsl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ sY := fun y ↦
    OrientationCover.isLocalDiffeomorphAt_lift (by simp) contMDiff_id
      ((Diffeomorph.refl (𝓡 1) Y₀.carrier ∞).isLocalDiffeomorph y)
  have hso : IsOrientationPreserving Y₀.orientation Y₀.forget.orientationDouble.orientation sY :=
    OrientationCover.isOrientationPreserving_lift contMDiff_id
  have hsinj : Injective sY := OrientationCover.injective_lift injective_id
  have hsor : ∀ q : Y₀.forget.orientationDouble.carrier,
      q ∈ range sY ↔ OrientationCover.flip q ∉ range sY := fun q ↦ by
    have hd := OrientationCover.disjoint_range_lift_flip (o := Y₀.orientation) (hb := hid)
      injective_id
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨y, rfl⟩ h'
      exact disjoint_left.1 hd h' ⟨y, rfl⟩
    · rcases OrientationCover.eq_lift_or_eq_flip_lift (o := Y₀.orientation) (hb := hid)
          (q := q) (x := q.base) rfl with e | e
      · exact ⟨_, e.symm⟩
      · exact absurd ⟨q.base, by rw [e]; exact (OrientationCover.flip_flip _).symm⟩ h
  classical
  let sgn : Y₀.forget.orientationDouble.carrier → ℝ := fun q ↦ if q ∈ range sY then 1 else -1
  have hsgn : ∀ q, sgn q = 1 ∨ sgn q = -1 := fun q ↦ by
    simp only [sgn]
    split_ifs <;> simp
  have hsgnf : ∀ q, sgn (OrientationCover.flip q) = -sgn q := fun q ↦ by
    by_cases h : q ∈ range sY
    · simp only [sgn]
      rw [if_pos h, if_neg ((hsor q).1 h)]
    · have h' : OrientationCover.flip q ∈ range sY := not_not.1 fun h' ↦ h ((hsor q).2 h')
      simp only [sgn]
      rw [if_neg h, if_pos h', neg_neg]
  have hsgns : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ sgn := fun q ↦ by
    by_cases h : q ∈ range sY
    · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        (hsl.isOpenMap.isOpen_range.mem_nhds h) fun x hx ↦ if_pos hx)
    · refine contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        ((hsl.isOpenMap.isOpen_range.preimage OrientationCover.continuous_flip).mem_nhds
          (not_not.1 fun h' ↦ h ((hsor q).2 h') : OrientationCover.flip q ∈ range sY))
        fun x hx ↦ if_neg fun hx' ↦ (hsor x).1 hx' hx)
  -- the odd function
  let h₀ : Y₀.forget.orientationDouble.Collar → ℝ :=
    fun p ↦ sgn p.1 * Bordism.endCutoff (halfLineCoord p.2)
  have hh₀ : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ h₀ :=
    (hsgns.comp contMDiff_fst).mul ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).contMDiff.comp
        (contMDiff_halfLineCoord.comp contMDiff_snd))
  set g₀ : D.carrier → ℝ := Function.extend D.outCollar h₀ fun _ ↦ 0
  have hg₀ : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ g₀ :=
    contMDiff_extend_zero D.isOpenEmbedding_outCollar D.isLocalDiffeomorph_outCollar hh₀
      Bordism.isCompact_collar_le_half fun p hp ↦ by
      simp only [h₀]
      rw [Bordism.endCutoff_eq_zero (not_le.1 fun h ↦ hp ⟨mem_univ _, h⟩).le, mul_zero]
  have hg₀C : ∀ p, g₀ (D.outCollar p) = h₀ p :=
    D.isOpenEmbedding_outCollar.injective.extend_apply h₀ _
  have hodd₀ : ∀ w, g₀ (τ w) = -g₀ w := fun w ↦ by
    by_cases hw : w ∈ range D.outCollar
    · obtain ⟨p, rfl⟩ := hw
      rw [hτD, hg₀C, hg₀C]
      show sgn (OrientationCover.flip p.1) * Bordism.endCutoff (halfLineCoord p.2) = _
      rw [hsgnf, neg_mul]
    · have hw' : τ w ∉ range D.outCollar := fun ⟨p, hp⟩ ↦ hw
        ⟨Y₀.forget.collarFlip p, ((hτD p).symm.trans (congrArg τ hp)).trans
          (OrientationCover.flip_flip w)⟩
      simp [g₀, Function.extend_apply' _ _ _ hw, Function.extend_apply' _ _ _ hw']
  have hg₀0 : ∀ y, g₀ (D.outCollar (y, 0)) = sgn y := fun y ↦ by
    simp [hg₀C, h₀, Bordism.endCutoff_eq_one]
  have hb₀ : ∀ w ∈ (collarModel 1).boundary D.carrier, g₀ w ≠ 0 := fun w hw ↦ by
    obtain ⟨y, rfl⟩ := hbd w hw
    rw [hg₀0]
    rcases hsgn y with h | h <;> simp [h]
  obtain ⟨g, hg, hodd, hreg, hgb⟩ := exists_odd_regularZeros_eq_near_boundary τ
    OrientationCover.flip_flip OrientationCover.flip_ne hg₀ hodd₀ hb₀
  obtain ⟨n, σ, δ, P₀, hδ, hσ, hPτ₀⟩ := exists_oddLevelProduct τ hg (fun w h ↦ (hreg w h).1)
    (fun w h ↦ (hreg w h).2) OrientationCover.flip_flip OrientationCover.flip_ne
    OrientationCover.isOrientationReversing_flip hodd
  -- the band is scaled to width one
  set k := min δ 1
  have hk : 0 < k := lt_min hδ one_pos
  have hk1 : 1 ≤ 1 / k := by rw [le_div_iff₀ hk, one_mul]; exact min_le_right _ _
  have hkδ : 1 ≤ δ / k := by rw [le_div_iff₀ hk, one_mul]; exact min_le_left _ _
  obtain ⟨P, hP⟩ := P₀.exists_div hk
  let f : D.carrier → ℝ := fun w ↦ g w / k
  have hf : Continuous f := hg.continuous.div_const k
  have hfodd : ∀ w, f (τ w) = -f w := fun w ↦ by simp only [f, hodd, neg_div]
  have hband : ∀ {x : (circlePower n).manifold.carrier} {t : ℝ}, |t| < 1 →
      ((x, t) : _ × ℝ) ∈ (univ : Set (circlePower n).manifold.carrier) ×ˢ Ioo (-δ / k) (δ / k) :=
    fun {x t} ht ↦ ⟨mem_univ _, by rw [neg_div]; linarith [(abs_lt.1 ht).1],
      by linarith [(abs_lt.1 ht).2]⟩
  have hPτ : ∀ x, ∀ t, |t| < 1 →
      τ (P.toFun (x, t)) = P.toFun ((circleFolding σ hσ).toDiffeomorph x, -t) := fun x t ht ↦ by
    obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
    rw [hP, hP, circleFolding_incl, mul_neg]
    obtain ⟨h1, h2⟩ := (hband (x := circlePowerIncl n i z) ht).2
    rw [neg_div, ← neg_div, div_lt_iff₀ hk, mul_comm] at h1
    rw [lt_div_iff₀ hk, mul_comm] at h2
    exact hPτ₀ i z _ ⟨h1, h2⟩
  -- near the zero section the function is the sign
  obtain ⟨ε, hε, hεg⟩ := exists_collar_subset (M := Y₀.forget.orientationDouble.carrier) (c := id)
    continuous_id (isOpen_interior
      (s := {p : Y₀.forget.orientationDouble.Collar | g (D.outCollar p) = sgn p.1})) fun y ↦ by
    have hy : D.outCollar (y, 0) ∈ (collarModel 1).boundary D.carrier := by
      rw [D.boundary_eq]
      exact .inr ⟨(y, 0), rfl, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [D.isOpenEmbedding_outCollar.continuous.continuousAt.eventually (hgb _ hy),
      (continuous_halfLineCoord.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show halfLineCoord ((y, (0 : EuclideanHalfSpace 1)).2) < 1 / 4 by
          rw [halfLineCoord_zero]; norm_num))] with p hp hp'
    show g (D.outCollar p) = sgn p.1
    rw [hp, hg₀C]
    show sgn p.1 * Bordism.endCutoff (halfLineCoord p.2) = sgn p.1
    rw [Bordism.endCutoff_eq_one (show halfLineCoord p.2 ≤ 1 / 4 from le_of_lt hp'), mul_one]
  have hfC : ∀ y s, halfLineCoord s < ε → f (D.outCollar (y, s)) = sgn y / k := fun y s hs ↦
    congrArg (· / k) (interior_subset (hεg y s hs) :
      (y, s) ∈ {p : Y₀.forget.orientationDouble.Collar | g (D.outCollar p) = sgn p.1})
  -- the collar on the chosen sheet
  set c : Y₀.Collar → D.carrier := D.outCollar ∘ Prod.map sY (shrink ε)
  have hm : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ (Prod.map sY (shrink ε)) :=
    hsl.prodMap (isLocalDiffeomorph_shrink hε)
  have hcl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ c :=
    IsLocalDiffeomorph.comp D.isLocalDiffeomorph_outCollar hm
  have hci : Injective c :=
    D.isOpenEmbedding_outCollar.injective.comp (hsinj.prodMap (injective_shrink hε))
  have hcf : ∀ p, f (c p) = 1 / k := fun p ↦ by
    refine (hfC (sY p.1) (shrink ε p.2) ((range_shrink hε).le (mem_range_self _))).trans ?_
    simp [sgn]
  set l := P.lowerEnd hf (t := 1 / 2) (m := 3 / 4) (η := 1 / 4) (by norm_num)
    (by rw [neg_div]; linarith) (by linarith) (by norm_num)
  have hl0 : l.map '' {p | p.2 = 0} = f ⁻¹' {1 / 2} :=
    Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact (l.map_eq_iff p).2 hp) l.level_subset
  set Pc : D.Piece (circlePower n).manifold Y₀ :=
    { carrier := f ⁻¹' Ici (1 / 2)
      inMap := l.map
      outMap := c
      isCompact_carrier := (isClosed_Ici.preimage hf).isCompact
      inMap_mem := fun p ↦ (l.map_mem p).1
      outMap_mem := fun p ↦ show (1 / 2 : ℝ) ≤ f (c p) by rw [hcf]; linarith
      isOpenEmbedding_inMap := l.isOpenEmbedding_map
      isOpenEmbedding_outMap := by
        refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
          (hcl.isOpenEmbedding hci).isEmbedding, ?_⟩
        convert (hcl.isOpenEmbedding hci).isOpen_range.preimage
          (continuous_subtype_val (p := (· ∈ f ⁻¹' Ici (1 / 2)))) using 1
        ext ⟨w, hw⟩
        exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩
      contMDiff_inMap := l.contMDiff_map
      contMDiff_outMap := hcl.contMDiff
      isLocalDiffeomorphAt_inMap := l.isLocalDiffeomorphAt_map
      isLocalDiffeomorphAt_outMap := fun p _ ↦ hcl p
      isOrientationPreserving_inMap := l.isOrientationPreserving_map
      isOrientationReversing_outMap :=
        IsOrientationPreserving.comp D.isOrientationReversing_outCollar
          (hso.prodMap (isOrientationPreserving_shrink hε) (hsl.mdifferentiable (by simp))
            ((isLocalDiffeomorph_shrink hε).mdifferentiable (by simp)))
          (D.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)) (hm.mdifferentiable (by simp))
      disjoint_maps := disjoint_left.2 fun w ⟨p, hp⟩ ⟨q, hq⟩ ↦ by
        have h1 : f (l.map p) < 3 / 4 := (l.map_mem p).2
        rw [show l.map p = c q from hp.trans hq.symm, hcf] at h1
        linarith
      isOpen_inner := by
        have hzero : IsClosed (c '' {p | p.2 = 0}) := by
          have : c '' {p | p.2 = 0} = range fun y ↦ c (y, 0) :=
            Subset.antisymm (by rintro _ ⟨⟨y, s⟩, hs, rfl⟩; exact ⟨y, by rw [show s = 0 from hs]⟩)
              (by rintro _ ⟨y, rfl⟩; exact ⟨(y, 0), rfl, rfl⟩)
          rw [this]
          exact (isCompact_range
            (hcl.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
        convert ((isOpen_Ioi (a := (1 / 2 : ℝ))).preimage hf).inter hzero.isOpen_compl using 1
        · rfl
        rw [hl0]
        ext w
        simp only [Set.mem_sdiff, mem_preimage, mem_Ici, mem_union, mem_singleton_iff, not_or,
          mem_inter_iff, mem_Ioi, mem_compl_iff]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm h2), h3⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1.le, h1.ne', h2⟩⟩
      isInteriorPoint := fun w hw ↦ by
        refine ((collarModel 1).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun hb ↦ ?_
        obtain ⟨y, rfl⟩ := hbd w hb
        have h0 : halfLineCoord (0 : EuclideanHalfSpace 1) < ε := by rwa [halfLineCoord_zero]
        have h1 : (1 / 2 : ℝ) ≤ f (D.outCollar (y, 0)) := hw.1
        rw [hfC y 0 h0] at h1
        have hy : y ∈ range sY := by
          by_contra hy
          simp only [sgn, if_neg hy] at h1
          rw [neg_div] at h1
          linarith
        obtain ⟨y₀, rfl⟩ := hy
        exact hw.2 (.inr ⟨(y₀, 0), rfl, by simp [c, shrink_zero hε]⟩) }
  refine ⟨n, σ, hσ, Pc.toBordism, UnorientedBordism.IsEquivalent.symm ?_⟩
  let N := (circleFolding σ hσ).foldBordism
  let G := N.gluing Pc.toBordism.forget
  let band : (circlePower n).manifold.carrier × Icc (0 : ℝ) 1 → D.carrier :=
    fun a ↦ P.toFun (a.1, 1 / 2 - (a.2 : ℝ))
  have hu : ∀ u : Icc (0 : ℝ) 1, |1 / 2 - (u : ℝ)| ≤ 1 / 2 := fun u ↦
    abs_le.2 ⟨by linarith [u.2.2], by linarith [u.2.1]⟩
  have hband' : ∀ a, τ (band a) = band ((circleFolding σ hσ).turn a) := fun a ↦ by
    refine (hPτ a.1 _ ((hu a.2).trans_lt (by norm_num))).trans ?_
    show P.toFun (_, -(1 / 2 - (a.2 : ℝ))) = P.toFun (_, 1 / 2 - ((intervalFlip a.2 : _) : ℝ))
    rw [coe_intervalFlip_apply]
    congr 2
    ring
  let f₁ : (circleFolding σ hσ).Space → W.carrier := Quotient.lift (fun a ↦ (band a).base)
      fun a b hab ↦ by
    rcases hab with rfl | rfl
    · rfl
    · rw [← hband']
      rfl
  let f₂ : Pc.Space → W.carrier := fun q ↦ (Pc.val q).base
  have hzero : ∀ y, f₁ (N.outCollar (y, 0)) = f₂ (Pc.inIncl (y, 0)) := fun y ↦ by
    show (band (cylinderCollarBot _ (y, 0))).base = (l.map (y, 0)).base
    show (P.toFun (y, 1 / 2 - _)).base = (P.toFun (y, 1 / 2 + _)).base
    simp [shrink_zero, cylinderCollarBot_zero]
  let Φ : G.Space → W.carrier := G.desc f₁ f₂ hzero
  have hbandc : Continuous band :=
    continuous_iff_continuousAt.2 fun a ↦ ContinuousAt.comp (g := P.toFun)
      (P.isLocalDiffeomorphOn ⟨_, hband (x := a.1) ((hu a.2).trans_lt (by norm_num))⟩
        ).contMDiffAt.continuousAt
      (continuous_fst.prodMk (continuous_const.sub
        (continuous_subtype_val.comp continuous_snd))).continuousAt
  have hbase : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞
      (OrientationCover.base : D.carrier → W.carrier) := OrientationCover.isLocalDiffeomorph_base
  have hc₁ : Continuous f₁ := (hbase.contMDiff.continuous.comp hbandc).quotient_lift _
  have hc₂ : Continuous f₂ := hbase.contMDiff.continuous.comp Pc.continuous_val
  have hΦc : Continuous Φ := G.continuous_desc hc₁ hc₂
  -- away from the seam
  have h₁ : ∀ q ∈ G.away₁, IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ f₁ q := by
    intro q hq
    obtain ⟨⟨x, u⟩, rfl⟩ := (circleFolding σ hσ).surjective_fold q
    have hu0 : 0 < (u : ℝ) := u.2.1.lt_of_ne fun h ↦ hq ⟨x, by
      show (circleFolding σ hσ).collar (x, 0) = _
      rw [(circleFolding σ hσ).collar_zero]
      exact congrArg _ (Prod.ext rfl (Subtype.ext h))⟩
    have hu1 : (u : ℝ) < 1 := u.2.2.lt_of_ne fun h ↦ hq
      ⟨(circleFolding σ hσ).toDiffeomorph x, by
        show (circleFolding σ hσ).collar (_, 0) = _
        rw [(circleFolding σ hσ).collar_zero, ← (circleFolding σ hσ).fold_turn (x, u)]
        refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
        show (0 : ℝ) = (intervalFlip u : _)
        rw [coe_intervalFlip_apply, h, sub_self]⟩
    refine ((circleFolding σ hσ).isLocalDiffeomorph_fold (x, u)).of_comp_right (h := f₁) ?_
    have hline : IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) ∞
        (fun v : Icc (0 : ℝ) 1 ↦ 1 / 2 - (v : ℝ)) u := by
      refine (((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph _).comp _ _
        (isLocalDiffeomorphAt_line (g := fun r ↦ 1 / 2 + r) (contDiff_const.add contDiff_id)
          (fun r ↦ by simp) _)).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ ?_) |> fun h ↦
          ((isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
            (Icc_isInteriorPoint_interior ⟨hu0, hu1⟩) univ_mem
            contMDiff_subtypeVal_Icc.contMDiffOn
                (ManifoldOrientation.bijective_differential_Icc_val u)).comp
              (K := 𝓘(ℝ)) (P := ℝ) h).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      simp [sub_eq_add_neg]
    exact (((Diffeomorph.refl (𝓡 1) _ ∞).isLocalDiffeomorph x).prodMap hline).comp _ _
      ((P.isLocalDiffeomorphOn ⟨_, hband (x := x) ((hu u).trans_lt (by norm_num))⟩).comp _ _
        (hbase _))
  have h₂ : ∀ q ∈ G.away₂, IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ f₂ q := by
    intro q hq
    by_cases hi : Pc.val q ∈ Pc.inner
    · exact (Pc.isLocalDiffeomorphAt_val hi).comp _ _ (hbase _)
    obtain ⟨(w | ⟨y, t⟩) | ⟨z, t⟩, rfl⟩ := Pc.surjective_cover q
    · exact absurd w.2 hi
    · obtain rfl : t = 0 := Pc.inMap_notMem_inner_iff.1 hi
      exact absurd ⟨y, rfl⟩ hq
    · exact (Pc.isLocalDiffeomorph_outIncl _).of_comp_right ((hcl _).comp _ _ (hbase _))
  -- the seam
  have h₃ : ∀ y, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (collarModel 1) ∞ (Φ ∘ G.seam) (y, 0) := by
    intro y
    have hshift : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r : ℝ ↦ 1 / 2 + r) 0 :=
      isLocalDiffeomorphAt_line (contDiff_const.add contDiff_id) (fun r ↦ by simp) 0
    refine ((((Diffeomorph.refl (𝓡 1) _ ∞).isLocalDiffeomorph y).prodMap hshift).comp _ _
      ((P.isLocalDiffeomorphOn ⟨_, hband (x := y) (t := 1 / 2 + 0) (by norm_num)⟩).comp _ _
        (hbase _))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show (-(1 / 32) : ℝ) < (y, (0 : ℝ)).2 by norm_num)
        (show ((y, (0 : ℝ)).2 : ℝ) < 1 / 32 by norm_num))] with p hp
    show Φ (G.seam p) = (P.toFun (p.1, 1 / 2 + p.2)).base
    rcases le_or_gt p.2 0 with h | h
    · rw [G.seam_of_nonpos h]
      show (P.toFun (p.1, 1 / 2 - (intervalCollar (halfLineMk (-p.2)) : ℝ))).base = _
      rw [coe_intervalCollar, halfLineCoord_mk, max_eq_left (by linarith),
        collarProfile_of_le (by linarith [hp.1])]
      ring_nf
    · rw [G.seam_of_nonneg h.le]
      show (P.toFun (p.1, 1 / 2 + halfLineCoord (shrink (1 / 4) (halfLineMk p.2)))).base = _
      rw [shrink_eq_self (by norm_num)
          (by rw [halfLineCoord_mk, max_eq_left h.le]; linarith [hp.2]),
        halfLineCoord_mk, max_eq_left h.le]
  have hΦl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ Φ := fun z ↦ by
    rcases G.exists_away_or_zero z with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
    · exact (G.isLocalDiffeomorphAt_inl hw).of_comp_right (h₁ w hw)
    · exact (G.isLocalDiffeomorphAt_inr hw).of_comp_right (h₂ w hw)
    · exact (G.isLocalDiffeomorph_seam (y, 0)).of_comp_right (h₃ y)
  -- it is bijective
  have hfband : ∀ a, f (band a) = 1 / 2 - (a.2 : ℝ) := fun a ↦
    P.apply_toFun _ (hband ((hu a.2).trans_lt (by norm_num)))
  have hf₂ : ∀ q : Pc.Space, (1 / 2 : ℝ) ≤ f (Pc.val q) := Pc.val_mem
  have hkey : ∀ (a : _) (b : Pc.Space), (band a).base = (Pc.val b).base →
      G.inl ((circleFolding σ hσ).fold a) = G.inr b := by
    intro a b hab
    obtain ⟨a', hfold, hval⟩ : ∃ a', (circleFolding σ hσ).fold a' = (circleFolding σ hσ).fold a ∧
        band a' = Pc.val b := by
      rcases OrientationCover.eq_or_eq_flip hab.symm with e | e
      · exact ⟨a, rfl, e.symm⟩
      · exact ⟨_, (circleFolding σ hσ).fold_turn a, ((hband' a).symm.trans e.symm)⟩
    have h0 : (a'.2 : ℝ) = 0 := by
      have h1 := hf₂ b
      rw [← hval, hfband] at h1
      linarith [a'.2.2.1]
    refine (congrArg G.inl hfold.symm).trans (G.inl_eq_inr_iff.2 ⟨a'.1, ?_, Pc.val_injective ?_⟩)
    · show _ = (circleFolding σ hσ).collar (a'.1, 0)
      rw [(circleFolding σ hσ).collar_zero]
      exact congrArg _ (Prod.ext rfl (Subtype.ext h0))
    · show Pc.val b = l.map (a'.1, 0)
      rw [← hval]
      show P.toFun (a'.1, 1 / 2 - _) = P.toFun (a'.1, 1 / 2 + _)
      simp [shrink_zero, h0]
  have hΦb : Bijective Φ := by
    refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
    · rcases G.exists_inl_or_inr u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases G.exists_inl_or_inr v with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · obtain ⟨a, rfl⟩ := (circleFolding σ hσ).surjective_fold a
        obtain ⟨b, rfl⟩ := (circleFolding σ hσ).surjective_fold b
        have hab : (band a).base = (band b).base := huv
        have hinj : ∀ a b, band a = band b → a = b := fun a b h ↦ by
          have := P.bijOn.injOn (hband (x := a.1) ((hu a.2).trans_lt (by norm_num)))
            (hband (x := b.1) ((hu b.2).trans_lt (by norm_num))) h
          exact Prod.ext (congrArg Prod.fst this :)
            (Subtype.ext (sub_right_injective (congrArg Prod.snd this :)))
        rcases OrientationCover.eq_or_eq_flip hab with e | e
        · rw [hinj _ _ e]
        · rw [hinj a ((circleFolding σ hσ).turn b) (e.trans (hband' b)),
            (circleFolding σ hσ).fold_turn]
      · obtain ⟨a, rfl⟩ := (circleFolding σ hσ).surjective_fold a
        exact hkey a b huv
      · obtain ⟨b, rfl⟩ := (circleFolding σ hσ).surjective_fold b
        exact (hkey b a huv.symm).symm
      · have hab : (Pc.val a).base = (Pc.val b).base := huv
        rcases OrientationCover.eq_or_eq_flip hab with e | e
        · rw [Pc.val_injective e]
        · exfalso
          have h1 := hf₂ a
          have h2 := hf₂ b
          rw [e, show OrientationCover.flip (Pc.val b) = τ (Pc.val b) from rfl, hfodd] at h1
          linarith
    · obtain ⟨q, rfl⟩ : ∃ q : D.carrier, q.base = w :=
        ⟨⟨w, (Module.finBasis ℝ _).orientation⟩, rfl⟩
      rcases le_or_gt (1 / 2) (f q) with h | h
      · exact ⟨G.inr ⟨q, h⟩, rfl⟩
      rcases le_or_gt (f q) (-(1 / 2)) with h' | h'
      · exact ⟨G.inr ⟨τ q, show (1 / 2 : ℝ) ≤ f (τ q) by rw [hfodd]; linarith⟩, rfl⟩
      obtain ⟨⟨x, t⟩, hxt, rfl⟩ := P.bijOn.surjOn (show q ∈ f ⁻¹' Ioo (-δ / k) (δ / k) from
        ⟨by rw [neg_div]; linarith, by linarith⟩)
      have hft : f (P.toFun (x, t)) = t := P.apply_toFun _ hxt
      rw [hft] at h h'
      refine ⟨G.inl ((circleFolding σ hσ).fold (x, ⟨1 / 2 - t, by linarith, by linarith⟩)), ?_⟩
      show (P.toFun (x, 1 / 2 - (1 / 2 - t))).base = _
      rw [sub_sub_cancel]
  refine ⟨Manifold.diffeomorphOfBijectiveLocal Φ hΦl hΦb, fun x ↦ isEmptyElim x, fun y ↦ ?_⟩
  filter_upwards [(prodShrink_eventuallyEq (M := Y₀.carrier) hε y)] with p hp
  show (c p).base = W.outCollar p
  exact congrArg W.outCollar hp

end Canon.TQFT
