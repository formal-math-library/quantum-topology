import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundVanishing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeColour
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeTwist.CollarTurn
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeTwist.RoundTwist
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.TwistPowers
import Canon.Other.Proofs.TQFT.BHMV.Representation

/-!
# The twist operator of a longitude

At a primitive `4r`-th root of unity the twist polynomial in an operator adding a longitude pairs
with an outer link as the identity does with that link turned above a slit, and beside a skein
added near the boundary that skein is turned too. So it has finite order and conjugates the
skeins of the boundary surface by the Dehn twist along the longitude on the upper sheet.

## Main results

* `Canon.BHMVPlanar.aeval_twistPolynomial_pow_eq_one`: the operator has finite order;
* `Canon.BHMVPlanar.aeval_twistPolynomial_mul`: it carries a skein to its twist.
-/

noncomputable section

open Set Function Filter Polynomial
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open LongitudeColour
open StandardSurface (sqDist innerRadius outerRadius)
open HandlebodyProfile (Surface)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Moved to the hole `k`, the turn about the round tube is the turn about the hole. -/
lemma slitTurn_place (k : ℕ) (n : ℤ) (h : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : E3) :
    slitTurn k h n (place (3 * ((k : ℝ) + 1)) h hδ.ne' p) =
      place (3 * ((k : ℝ) + 1)) h hδ.ne' (slitTurn 0 (1 / 2) n p) := by
  have hiff : h < place (3 * ((k : ℝ) + 1)) h hδ.ne' p 2 ↔ 1 / 2 < p 2 := by
    simp only [place_apply, Matrix.cons_val]
    constructor <;> intro h' <;> nlinarith
  by_cases hp : 1 / 2 < p 2
  · rw [slitTurn, if_pos (hiff.2 hp), slitTurn, if_pos hp]
    have ha : StandardSurface.angle k (k + 1) n (place (3 * ((k : ℝ) + 1)) h hδ.ne' p 0,
        place (3 * ((k : ℝ) + 1)) h hδ.ne' p 1) =
        StandardSurface.angle 0 (0 + 1) n (p 0, p 1) := by
      simp only [StandardSurface.angle, sqDist, innerRadius, outerRadius,
        StandardSurface.centreBetween, place_apply, Matrix.cons_val, Nat.cast_add, Nat.cast_one,
        Nat.cast_zero]
      congr 2
      ring
    simp only [StandardSurface.turn, ha]
    ext i
    fin_cases i <;>
      simp only [place_apply, StandardSurface.centreBetween, Matrix.cons_val, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring
  · rw [slitTurn, if_neg (hiff.not.2 hp), slitTurn, if_neg hp]

/-- A point of the slit is in every slab at its height. -/
lemma mem_slitCompl_of_notMem_slab {k : ℕ} {h δ : ℝ} (hδ : 0 ≤ δ) {q : E3}
    (hq : q ∉ slab (3 * ((k : ℝ) + 1)) h δ) : q ∈ slitCompl k h := by
  by_contra hc
  change ¬(_ ∨ _ ∨ _) at hc
  simp only [not_or, not_lt, not_not] at hc
  obtain ⟨hz, h1, h2⟩ := hc
  simp only [sqDist, innerRadius, outerRadius, StandardSurface.centreBetween, Nat.cast_add,
    Nat.cast_one] at h1 h2
  ring_nf at h1 h2
  refine hq ⟨by nlinarith, by nlinarith, ?_⟩
  rw [hz, sub_self, abs_zero]
  positivity

/-- Near a point outside the handlebody the height of the slit does not matter. -/
lemma slitTurn_eventuallyEq {G k : ℕ} (hk : k < G) (n : ℤ) {h h' : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (hh' : h' ∈ Ioo (0 : ℝ) 1) {q : E3} (hq : q ∉ standardHandlebodyUnion [G]) :
    slitTurn k h n =ᶠ[𝓝 q] slitTurn k h' n := by
  let C : Set E3 := {p | p 2 ∈ uIcc h h' ∧ innerRadius k (k + 1) ^ 2 ≤ sqDist k (k + 1) (p 0, p 1) ∧
    sqDist k (k + 1) (p 0, p 1) ≤ outerRadius k (k + 1) ^ 2}
  have hd : Continuous fun p : E3 => sqDist k (k + 1) (p 0, p 1) := by
    unfold StandardSurface.sqDist; fun_prop
  have hC : IsClosed C := (isClosed_Icc.preimage (by fun_prop)).inter
    ((isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const))
  have hqC : q ∉ C := fun ⟨h2, h0, h1⟩ => hq <| by
    refine HandlebodyProfile.mem_handlebody.2 ⟨?_, (lt_min hh.1 hh'.1).trans_le h2.1,
      h2.2.trans_lt (max_lt hh.2 hh'.2)⟩
    exact HandlebodyProfile.profile_pos_iff.2 fun l =>
      one_half_pos.trans (StandardCollar.half_lt_factor_of_annulus hk h0 h1 rfl rfl l)
  filter_upwards [hC.isOpen_compl.mem_nhds hqC] with p hp
  by_cases ha : sqDist k (k + 1) (p 0, p 1) ≤ innerRadius k (k + 1) ^ 2 ∨
      outerRadius k (k + 1) ^ 2 ≤ sqDist k (k + 1) (p 0, p 1)
  · rw [slitTurn_eq_self ha, slitTurn_eq_self ha]
  · simp only [not_or, not_le] at ha
    have hz : p 2 ∉ uIcc h h' := fun hz => hp ⟨hz, ha.1.le, ha.2.le⟩
    rw [mem_uIcc] at hz
    simp only [slitTurn, show h < p 2 ↔ h' < p 2 from ⟨fun h0 => by
      by_contra hn; exact hz (.inl ⟨h0.le, not_lt.1 hn⟩), fun h0 => by
      by_contra hn; exact hz (.inr ⟨h0.le, not_lt.1 hn⟩)⟩]

/-- Points outside the handlebody stay outside under the turn. -/
lemma slitTurn_notMem {G k : ℕ} (hk : k < G) (n : ℤ) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {q : E3}
    (hq : q ∉ standardHandlebodyUnion [G]) :
    slitTurn k h n q ∉ standardHandlebodyUnion [G] := fun hm => by
  have he : slitTurn k h n q = q := by
    by_cases hz : h < q 2
    · by_contra hne
      obtain ⟨h0, h1⟩ : innerRadius k (k + 1) ^ 2 ≤ sqDist k (k + 1) (q 0, q 1) ∧
          sqDist k (k + 1) (q 0, q 1) ≤ outerRadius k (k + 1) ^ 2 := by
        constructor <;> by_contra hn <;> exact hne (slitTurn_eq_self (by
          first | exact .inl (not_le.1 hn).le | exact .inr (not_le.1 hn).le))
      refine hq (HandlebodyProfile.mem_handlebody.2 ⟨HandlebodyProfile.profile_pos_iff.2 fun l =>
        one_half_pos.trans (StandardCollar.half_lt_factor_of_annulus hk h0 h1 rfl rfl l),
        hh.1.trans hz, ?_⟩)
      simpa using (HandlebodyProfile.mem_handlebody.1 hm).2.2
    · exact slitTurn_of_le (not_lt.1 hz)
  exact hq (he ▸ hm)

/-- Below the slit the turn fixes the framed points. -/
lemma tangentMap_slitTurn_of_lt {k : ℕ} {n : ℤ} {h : ℝ} {v : TangentBundle (𝓡 3) E3}
    (hv : v.proj 2 < h) : tangentMap (𝓡 3) (𝓡 3) (slitTurn k h n) v = v := by
  rw [tangentMap_eq_of_eventuallyEq (g := id) ?_, tangentMap_id]
  · rfl
  · filter_upwards [(isOpen_lt (show Continuous fun p : E3 => p 2 by fun_prop)
      continuous_const).mem_nhds hv] with p (hp : p 2 < h) using slitTurn_of_le hp.le

/-- The framed points of a union in the handlebodies, seen in space. -/
lemma support_inSpace_union {genera : List ℕ}
    (L L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) (d : Disjoint L.image L'.image) :
    (inSpace (L.union L' d)).support = tangentMap (𝓡 3) (𝓡 3)
      (Subtype.val : standardHandlebodyUnion genera → E3) '' L.support ∪
        (inSpace L').support := by
  rw [inSpace, FramedLink.support_map, FramedLink.support_union, image_union, inSpace,
    FramedLink.support_map]

/-- Near the boundary the turn above a slit carries the collar of the twisted framed points to the
collar of the framed points. -/
lemma tangentMap_slitTurn_collar {G k : ℕ} (hk : k < G) {h : ℝ} (hh : 1 / 2 ≤ h)
    {b : openUnitInterval} (hb : ∀ s, b ≤ s → h < StandardCollar.topHeight G s)
    {v : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (Surface G × openUnitInterval)} (hv : b < v.proj.2) :
    tangentMap (𝓡 3) (𝓡 3) (slitTurn k h 1) (tangentMap (𝓡 3) (𝓡 3)
      (Subtype.val : standardHandlebodyUnion [G] → E3)
        (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (StandardCollar.collar G)
          (tangentMap ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
            (Prod.map (StandardSurface.twist G k.lt_succ_self hk (-1)) id) v))) =
      tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [G] → E3)
        (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (StandardCollar.collar G) v) := by
  set τ := StandardSurface.twist G k.lt_succ_self hk (-1)
  have hc := StandardCollar.contMDiff_collar G
  have hcv : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (Subtype.val ∘ StandardCollar.collar G : Surface G × openUnitInterval → E3) :=
    contMDiff_subtype_val.comp hc
  have hth := Skein.contMDiff_thicken τ.contMDiff
  have hin := StandardCollar.collar_mem_slitCompl hk hh (τ v.proj.1) (hb v.proj.2 hv.le)
  rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)),
    ← tangentMap_comp_at v (hcv.mdifferentiableAt (by simp)) (hth.mdifferentiableAt (by simp)),
    ← tangentMap_comp_at v ((contMDiffAt_slitTurn hin).mdifferentiableAt (by simp))
      ((hcv.comp hth).mdifferentiableAt (by simp)),
    ← tangentMap_comp_at v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
  refine tangentMap_eq_of_eventuallyEq ?_
  filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
    (show v.proj ∈ univ ×ˢ Ioi b from ⟨mem_univ _, hv⟩)] with p hp
  show slitTurn k h 1 (StandardCollar.collar G (τ p.1, p.2)).1 = (StandardCollar.collar G p).1
  rw [StandardCollar.slitTurn_collar hk 1 hh _ (hb p.2 hp.2.le)]
  refine congrArg (fun x => (StandardCollar.collar G x).1) (Prod.ext ?_ rfl)
  exact StandardSurface.twistMap_neg_twistMap k.lt_succ_self hk (-1) p.1

/-- Over a link of the handlebody there is a slab which misses it. -/
lemma exists_slab_above {G k : ℕ} (hk : k < G)
    (L₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [G])) :
    ∃ h δ : ℝ, 0 < δ ∧ 3 / 8 * δ < h ∧ h + 3 / 8 * δ < 1 ∧ 1 / 2 ≤ h ∧
      (∀ q ∈ (inSpace L₀).image, q 2 < h - 3 / 8 * δ) ∧
        slab (3 * ((k : ℝ) + 1)) h δ ⊆ standardHandlebodyUnion [G] := by
  obtain ⟨δ, hδ, hδ2, hmargin⟩ := exists_margin (0 : Fin [G].length)
    (⟨k, hk⟩ : Fin [G][((0 : Fin [G].length) : ℕ)])
    (FramedLink.isCompact_image (inSpace L₀)) (image_inSpace_subset L₀)
  refine ⟨1 - δ / 2, δ, hδ, by linarith, by linarith, by linarith, fun q hq => ?_, ?_⟩
  · have := (hmargin q hq (by
      simpa using (HandlebodyProfile.mem_handlebody.1 (image_inSpace_subset L₀ hq)).2)).1.2
    simp at this
    linarith
  · exact slab_subset (0 : Fin [G].length) (⟨k, hk⟩ : Fin [G][((0 : Fin [G].length) : ℕ)])
      fun y hy => by
        obtain ⟨h1, h2⟩ := abs_le.1 hy
        constructor <;> simp <;> linarith

variable {𝕜 : Type*} [Field 𝕜] {A : 𝕜ˣ} {r : ℕ}

/-- A link missing a slab, turned above its middle. -/
lemma exists_slitTurn_eq (k : ℕ) {h δ : ℝ} (hδ : 0 < δ)
    (Z : FramedLink (𝓡 3) E3) (hZ : Disjoint Z.image (slab (3 * ((k : ℝ) + 1)) h δ)) :
    ∃ W : FramedLink (𝓡 3) E3,
      W.support = tangentMap (𝓡 3) (𝓡 3) (slitTurn k h 1) '' Z.support := by
  obtain ⟨Z', hZ'⟩ := FramedLink.exists_map_eq (contMDiff_subtype_val (U := slitCompl k h))
    Subtype.val_injective (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _) Z
    (by rw [Subtype.range_coe_subtype]
        exact fun q hq => mem_slitCompl_of_notMem_slab hδ.le (disjoint_left.1 hZ hq))
  refine ⟨Z'.map (contMDiff_slitTurn_comp (n := 1) contMDiff_subtype_val fun x => x.2)
    (slitTurn_injective.comp Subtype.val_injective) (injective_mfderiv_slitTurn_comp
      contMDiff_subtype_val (fun x => x.2) fun x =>
        (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _ x).injective), ?_⟩
  rw [FramedLink.support_map, ← hZ', FramedLink.support_map, image_image]
  exact image_congr' fun v => tangentMap_comp_at v
    ((contMDiffAt_slitTurn v.proj.2).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

/-- An outer link of the handlebody turned above a slit is an outer link. -/
lemma exists_outer_turn {G k : ℕ} (hk : k < G) (X : FramedLink (𝓡 3) E3)
    (hX : Disjoint X.image (standardHandlebodyUnion [G] : Set E3)) :
    ∃ X' : FramedLink (𝓡 3) E3, Disjoint X'.image (standardHandlebodyUnion [G] : Set E3) ∧
      X'.support = tangentMap (𝓡 3) (𝓡 3) (slitTurn k (1 / 2) 1) '' X.support := by
  obtain ⟨X', hs⟩ := exists_slitTurn_eq k (h := 1 / 2) (δ := 1 / 4) (by norm_num) X
    (hX.mono_right (slab_subset (0 : Fin [G].length)
      (⟨k, hk⟩ : Fin [G][((0 : Fin [G].length) : ℕ)]) fun y hy => by
        obtain ⟨h1, h2⟩ := abs_le.1 hy
        constructor <;> simp <;> linarith))
  refine ⟨X', disjoint_left.2 fun q hq => ?_, hs⟩
  rw [FramedLink.image, hs, image_image] at hq
  obtain ⟨v, hv, rfl⟩ := hq
  exact slitTurn_notMem hk 1 ⟨by norm_num, by norm_num⟩
    (disjoint_left.1 hX (mem_image_of_mem _ hv))

variable {G k : ℕ} (hk : k < G)
  {T : Module.End 𝕜 (bhmvStateSpace 𝕜 A [G])}
  (hT : (longitudeKind (genera := [G]) 0 (⟨k, hk⟩ : Fin [G][((0 : Fin [G].length) : ℕ)])).Adds T)

include hT in
/-- A linear map which sends stacks over a link to stacks beside another sends the twist
polynomial in the longitude at the vector of the link to the other link turned. -/
lemma map_twist_vector (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) (hrr : (r : 𝕜) ≠ 0)
    {h δ : ℝ} (hδ : 0 < δ) (hlo : 3 / 8 * δ < h) (hhi : h + 3 / 8 * δ < 1)
    {L₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [G])}
    (hL₀ : ∀ q ∈ (inSpace L₀).image, q 2 < h - 3 / 8 * δ)
    {Z : FramedLink (𝓡 3) E3} (hZ : Disjoint Z.image (slab (3 * ((k : ℝ) + 1)) h δ))
    {W : FramedLink (𝓡 3) E3}
    (hW : W.support = tangentMap (𝓡 3) (𝓡 3) (slitTurn k h 1) '' Z.support)
    {f : bhmvStateSpace 𝕜 A [G] →ₗ[𝕜] SkeinModule (standardOrientation 3) 𝕜 A}
    (hf : ∀ (n : ℕ) (L : FramedLink (𝓡 3) (standardHandlebodyUnion [G])),
      (inSpace L).support = stackSupport 0 (⟨k, hk⟩ : Fin [G][((0 : Fin [G].length) : ℕ)]) h δ n ∪
          (inSpace L₀).support →
        ∃ U : FramedLink (𝓡 3) E3, U.support =
            stackSupport 0 (⟨k, hk⟩ : Fin [G][((0 : Fin [G].length) : ℕ)]) h δ n ∪ Z.support ∧
          f (bhmvStateSpace.vector 𝕜 A L) = SkeinModule.mk _ 𝕜 A U) :
    f (aeval T (Skein.twistPolynomial A r) (bhmvStateSpace.vector 𝕜 A L₀)) =
      SkeinModule.mk _ 𝕜 A W := by
  obtain ⟨rest, hrest⟩ := exists_place_eq _ h hδ Z hZ
  have hc : holeX (0 : Fin [G].length) (⟨k, hk⟩ : Fin [G][((0 : Fin [G].length) : ℕ)]) =
      3 * ((k : ℝ) + 1) := rfl
  rw [map_aeval_apply_vector hT hδ (fun y hy => by
      obtain ⟨h1, h2⟩ := abs_le.1 hy
      constructor <;> simp <;> linarith)
    (fun q hq _ => hL₀ q hq) (by rw [hc]; exact hZ) hrest hf]
  simp only [placedUnion, LinearMap.comp_apply, LinearMap.flip_apply, hc]
  rw [RoundTube.mk_twist_union hA hr hrr, SkeinModule.map_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  rw [FramedLink.support_map, FramedLink.support_map, hW, ← hrest, image_image, image_image,
    image_image]
  refine image_congr' fun v => ?_
  have hp := (contMDiff_place (3 * ((k : ℝ) + 1)) h hδ.ne').mdifferentiable (by simp)
  have hv := (contMDiff_subtype_val (I := 𝓡 3) (U := RoundTube.outside) (n := ∞)).mdifferentiableAt
    (x := v.proj) (by simp)
  have hin : place (3 * ((k : ℝ) + 1)) h hδ.ne' v.proj.1 ∈ slitCompl k h := by
    have := RoundTube.mem_slitCompl_of_mem_outside v.proj.2
    change _ ∨ _ ∨ _
    simp only [place_apply, sqDist, innerRadius, outerRadius, StandardSurface.centreBetween,
      Matrix.cons_val]
    rcases this with h0 | h0 | h0
    · exact .inl fun e => h0 (mul_left_cancel₀ hδ.ne' (by linarith))
    · refine .inr (.inl ?_)
      convert h0 using 1 <;>
        simp [sqDist, innerRadius, StandardSurface.centreBetween] <;> ring
    · refine .inr (.inr ?_)
      convert h0 using 1 <;>
        simp [sqDist, outerRadius, StandardSurface.centreBetween] <;> ring
  rw [← tangentMap_comp_at v (hp _) (RoundTube.contMDiff_turnOutside.mdifferentiableAt (by simp)),
    ← tangentMap_comp_at v (hp _) hv,
    ← tangentMap_comp_at v ((contMDiffAt_slitTurn hin).mdifferentiableAt (by simp))
      ((hp _).comp _ hv)]
  exact congrArg (fun φ => tangentMap (𝓡 3) (𝓡 3) φ v)
    (funext fun p => (slitTurn_place k 1 h hδ p.1).symm)

include hT in
/-- The twist polynomial in the longitude pairs with an outer link as the identity with that link
turned. -/
theorem outerPairing_twist (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) (hrr : (r : 𝕜) ≠ 0)
    {X X' : FramedLink (𝓡 3) E3}
    (hX : Disjoint X.image (standardHandlebodyUnion [G] : Set E3))
    (hX' : Disjoint X'.image (standardHandlebodyUnion [G] : Set E3))
    (hs : X'.support = tangentMap (𝓡 3) (𝓡 3) (slitTurn k (1 / 2) 1) '' X.support)
    (v : bhmvStateSpace 𝕜 A [G]) :
    outerPairing 𝕜 A X hX (aeval T (Skein.twistPolynomial A r) v) =
      outerPairing 𝕜 A X' hX' v := by
  suffices h : (outerPairing 𝕜 A X hX).comp (aeval T (Skein.twistPolynomial A r)) =
      outerPairing 𝕜 A X' hX' from LinearMap.congr_fun h v
  refine Submodule.linearMap_qext _ (SkeinModule.hom_ext fun L₀ => ?_)
  change outerPairing 𝕜 A X hX (aeval T _ (bhmvStateSpace.vector 𝕜 A L₀)) =
    outerPairing 𝕜 A X' hX' (bhmvStateSpace.vector 𝕜 A L₀)
  obtain ⟨h, δ, hδ, h1, h2, hh, hlow, hU⟩ := exists_slab_above hk L₀
  have hh1 : h ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hd : Disjoint (inSpace L₀).image X.image :=
    (hX.mono_right (image_inSpace_subset L₀)).symm
  have hd' : Disjoint (inSpace L₀).image X'.image :=
    (hX'.mono_right (image_inSpace_subset L₀)).symm
  have hZ : Disjoint ((inSpace L₀).union X hd).image (slab (3 * ((k : ℝ) + 1)) h δ) := by
    rw [FramedLink.image_union, disjoint_union_left]
    refine ⟨disjoint_left.2 fun q hq hq' => ?_, hX.mono_right hU⟩
    have := (abs_le.1 hq'.2.2).1
    linarith [hlow q hq]
  rw [outerPairing_vector, Skein.joinClass_eq 𝕜 A hd']
  refine map_twist_vector hk hT hA hr hrr hδ (by linarith) (by linarith) hlow hZ ?_
    fun n L hL => ?_
  · rw [FramedLink.support_union, FramedLink.support_union, image_union, hs]
    congr 1
    · refine (image_congr fun v hv => tangentMap_slitTurn_of_lt ?_).trans (image_id' _) |>.symm
      have hp : v.proj ∈ (inSpace L₀).image := mem_image_of_mem _ hv
      exact (hlow _ hp).trans
        (by linarith)
    · refine image_congr fun v hv => tangentMap_eq_of_eventuallyEq ?_
      exact slitTurn_eventuallyEq hk 1 ⟨by norm_num, by norm_num⟩ hh1
        (disjoint_left.1 hX (mem_image_of_mem _ hv))
  · have hdL : Disjoint (inSpace L).image X.image :=
      (hX.mono_right (image_inSpace_subset L)).symm
    refine ⟨(inSpace L).union X hdL, ?_, by rw [outerPairing_vector, Skein.joinClass_eq 𝕜 A hdL]⟩
    rw [FramedLink.support_union, hL, FramedLink.support_union, union_assoc]

include hT in
/-- The colour `r - 1` on the longitude is zero. -/
theorem aeval_colour_eq_zero (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) :
    aeval T (Chebyshev.S 𝕜 ((r : ℤ) - 1)) = 0 := by
  have hspan : Submodule.span 𝕜 (insert (1 : SkeinAlgebra Skein.Torus.orientation 𝕜 A)
      (range fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2)) = ⊤ := by
    refine top_le_iff.1 ((Skein.Torus.top_le_span_threadedFamily A).trans (Submodule.span_mono ?_))
    rintro _ ⟨_ | v, rfl⟩
    exacts [mem_insert _ _, mem_insert_of_mem _ ⟨v.1, rfl⟩]
  have hvec := aeval_apply_vector_eq_zero hT (spanSpace 𝕜 A) (Chebyshev.S 𝕜 ((r : ℤ) - 1))
    fun ε hε x => RoundTube.colour_union_eq_zero hspan ε hε (fun y hy =>
      (mul_eq_zero.1 hy).resolve_left fun h => ?_) (by omega) hA.pow_eq_one x
  · exact Submodule.linearMap_qext _ (SkeinModule.hom_ext fun L => hvec L)
  · have h4 : A ^ 4 = 1 := by
      have h2 : A ^ (2 : ℤ) = A ^ (-2 : ℤ) := Units.ext (sub_eq_zero.1 h)
      calc A ^ 4 = A ^ (2 : ℤ) * A ^ (2 : ℤ) := by rw [← zpow_add]; rfl
        _ = 1 := by nth_rw 2 [h2]; rw [← zpow_add, add_neg_cancel, zpow_zero]
    have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 4 h4)
    omega

include hT in
/-- The twist operator has finite order. -/
theorem aeval_twistPolynomial_pow_eq_one (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) :
    aeval T (Skein.twistPolynomial A r) ^ (4 * r) = 1 :=
  Skein.aeval_twistPolynomial_pow hA (by omega) (aeval_colour_eq_zero hk hT hA hr)

variable (𝕜 A) in
/-- The skeins of the boundary surface carried by a twist round the hole on the upper sheet. -/
def twistSkein (n : ℤ) :
    SkeinAlgebra (StandardCollar.orientation G) 𝕜 A →ₐ[𝕜]
      SkeinAlgebra (StandardCollar.orientation G) 𝕜 A :=
  SkeinAlgebra.inducedMap 𝕜 A (StandardSurface.twist G k.lt_succ_self hk n).contMDiff
    (StandardSurface.twist G k.lt_succ_self hk n).injective
    (StandardSurface.isOrientationPreserving_of_eventuallyEq_id _ _
      (StandardSurface.twist_eventuallyEq_id k.lt_succ_self hk n))

/-- The twist of the skein of a link is that of the twisted link. -/
theorem exists_twistSkein_mk (n : ℤ)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface G × openUnitInterval)) :
    ∃ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface G × openUnitInterval),
      twistSkein 𝕜 A hk n (SkeinAlgebra.mk _ 𝕜 A L) = SkeinAlgebra.mk _ 𝕜 A L' ∧
        L'.support = tangentMap ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
          (Prod.map (StandardSurface.twist G k.lt_succ_self hk n) id) '' L.support ∧
        ∀ b : openUnitInterval, L.image ⊆ univ ×ˢ Ioi b → L'.image ⊆ univ ×ˢ Ioi b := by
  refine ⟨_, SkeinAlgebra.inducedMap_mk 𝕜 A _ _ _ L, FramedLink.support_map _ _ _ _, fun b hL => ?_⟩
  rw [FramedLink.image_map]
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨mem_univ _, (hL hp).2⟩

/-- Opposite twists of skeins undo each other. -/
theorem twistSkein_neg_apply (n : ℤ) (y : SkeinAlgebra (StandardCollar.orientation G) 𝕜 A) :
    twistSkein 𝕜 A hk (-n) (twistSkein 𝕜 A hk n y) = y := by
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmk c L =>
    rw [map_smul, map_smul, twistSkein, twistSkein, SkeinAlgebra.inducedMap_mk,
      SkeinAlgebra.inducedMap_mk]
    refine congrArg (c • ·) (SkeinAlgebra.mk_eq_of_isIsotopic _ 𝕜 A
      (FramedLink.isIsotopic_of_support_eq ?_))
    rw [FramedLink.support_map, FramedLink.support_map, image_image]
    refine (image_congr' fun v => ?_).trans (image_id' _)
    rw [← tangentMap_comp_at v
      ((Skein.contMDiff_thicken
        (StandardSurface.twist G k.lt_succ_self hk (-n)).contMDiff).mdifferentiableAt (by simp))
      ((Skein.contMDiff_thicken
        (StandardSurface.twist G k.lt_succ_self hk n).contMDiff).mdifferentiableAt (by simp)),
            show (Prod.map (StandardSurface.twist G k.lt_succ_self hk (-n)) id ∘
        Prod.map (StandardSurface.twist G k.lt_succ_self hk n) id) = id from funext fun p =>
          Prod.ext (StandardSurface.twistMap_neg_twistMap k.lt_succ_self hk n p.1) rfl,
      tangentMap_id]
    rfl

/-- Vectors with equal pairings with all outer links are equal. -/
lemma eq_of_forall_outerPairing_eq {genera : List ℕ} {v w : bhmvStateSpace 𝕜 A genera}
    (h : ∀ (X : FramedLink (𝓡 3) E3)
      (hX : Disjoint X.image (standardHandlebodyUnion genera : Set E3)),
      outerPairing 𝕜 A X hX v = outerPairing 𝕜 A X hX w) : v = w := by
  rw [← sub_eq_zero]
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (v - w)
  rw [← hz, Submodule.Quotient.mk_eq_zero]
  refine mem_pairingRadical.2 fun X hX => ?_
  have hXU : Disjoint X.image (standardHandlebodyUnion genera : Set E3) := by simpa using hX
  have := h X hXU
  rw [← sub_eq_zero, ← map_sub, ← hz] at this
  exact this

/-- The slab is compact. -/
lemma isCompact_slab (c h δ : ℝ) : IsCompact (slab c h δ) := by
  have hρ : Continuous fun q : E3 => (q 0 - c) ^ 2 + q 1 ^ 2 := by fun_prop
  have hz : Continuous fun q : E3 => |q 2 - h| := by fun_prop
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const hρ).inter
    ((isClosed_le hρ continuous_const).inter (isClosed_le hz continuous_const))) ?_
  refine (Metric.isBounded_closedBall (x := (!₂[c, 0, h] : E3))
    (r := √(39 / 10 + (3 / 8 * δ) ^ 2))).subset fun q hq => ?_
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  have := pow_le_pow_left₀ (abs_nonneg _) hq.2.2 2
  rw [sq_abs] at this
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  linarith [hq.2.1]

include hT in
/-- Beside the twisted framed points near the boundary, the twist polynomial pairs with an outer
link as the framed points themselves with that link turned. -/
lemma outerPairing_twist_collar (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) (hrr : (r : 𝕜) ≠ 0)
    {L₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [G])} {h δ : ℝ} (hδ : 0 < δ)
    (hlo : 3 / 8 * δ < h) (hhi : h + 3 / 8 * δ < 1) (hh : 1 / 2 ≤ h)
    (hlow : ∀ q ∈ (inSpace L₀).image, q 2 < h - 3 / 8 * δ)
    (hU : slab (3 * ((k : ℝ) + 1)) h δ ⊆ standardHandlebodyUnion [G]) {b : openUnitInterval}
    (hb : Disjoint (L₀.image ∪ Subtype.val ⁻¹' slab (3 * ((k : ℝ) + 1)) h δ)
      (StandardCollar.collar G '' (univ ×ˢ Ici b)))
    (hb₂ : ∀ s, b ≤ s → h < StandardCollar.topHeight G s)
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface G × openUnitInterval)}
    (hL : L.image ⊆ univ ×ˢ Ioi b) (hL' : L'.image ⊆ univ ×ˢ Ioi b)
    (hLL' : L'.support = tangentMap ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map (StandardSurface.twist G k.lt_succ_self hk (-1)) id) '' L.support)
    {X X' : FramedLink (𝓡 3) E3}
    (hX : Disjoint X.image (standardHandlebodyUnion [G] : Set E3))
    (hs : X'.support = tangentMap (𝓡 3) (𝓡 3) (slitTurn k (1 / 2) 1) '' X.support)
    {M : FramedLink (𝓡 3) (standardHandlebodyUnion [G])}
    (hM : M.support = tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (StandardCollar.collar G) '' L.support ∪
      L₀.support) (d : Disjoint (inSpace M).image X'.image) :
    outerPairing 𝕜 A X hX (bhmvRepresentation 𝕜 A (StandardCollar.isBoundaryCollar G)
        (SkeinAlgebra.mk _ 𝕜 A L') (aeval T (Skein.twistPolynomial A r)
          (bhmvStateSpace.vector 𝕜 A L₀))) =
      SkeinModule.mk _ 𝕜 A ((inSpace M).union X' d) := by
  have hc := StandardCollar.isBoundaryCollar G
  have hh1 : h ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hup : (L'.map hc.contMDiff hc.injective hc.injective_mfderiv).image ⊆
      StandardCollar.collar G '' (univ ×ˢ Ici b) := by
    rw [FramedLink.image_map]
    exact image_mono (hL'.trans (prod_mono Subset.rfl Ioi_subset_Ici_self))
  have d' : Disjoint (L'.map hc.contMDiff hc.injective hc.injective_mfderiv).image L₀.image :=
    ((hb.mono_left subset_union_left).mono_right hup).symm
  set M' := (L'.map hc.contMDiff hc.injective hc.injective_mfderiv).union L₀ d'
  have hdM' : Disjoint (inSpace M').image X.image :=
    (hX.mono_right (image_inSpace_subset M')).symm
  have hupZ : Disjoint (inSpace M').image (slab (3 * ((k : ℝ) + 1)) h δ) := by
    rw [inSpace, FramedLink.image_map, FramedLink.image_union, image_union, disjoint_union_left]
    refine ⟨disjoint_left.2 ?_, disjoint_left.2 fun q hq hq' => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩ hq'
      exact disjoint_left.1 hb (Or.inr hq') (hup hq)
    · linarith [(abs_le.1 hq'.2.2).1, hlow q (by rwa [inSpace, FramedLink.image_map])]
  refine map_twist_vector hk hT hA hr hrr hδ hlo hhi hlow
    (f := (outerPairing 𝕜 A X hX).comp (bhmvRepresentation 𝕜 A hc (SkeinAlgebra.mk _ 𝕜 A L')))
    (Z := (inSpace M').union X hdM') ?_ ?_ fun n L₂ hL₂ => ?_
  · rw [FramedLink.image_union, disjoint_union_left]
    exact ⟨hupZ, hX.mono_right hU⟩
  · rw [FramedLink.support_union, FramedLink.support_union, image_union, hs]
    congr 1
    · rw [support_inSpace_union, inSpace, FramedLink.support_map, hM, image_union, image_union]
      congr 1
      · rw [FramedLink.support_map, hLL', image_image, image_image, image_image, image_image]
        refine image_congr fun v hv => (tangentMap_slitTurn_collar hk hh hb₂ ?_).symm
        exact (hL (mem_image_of_mem _ hv)).2
      · rw [inSpace, FramedLink.support_map]
        refine (image_congr fun v hv => tangentMap_slitTurn_of_lt ?_).trans (image_id' _) |>.symm
        refine (hlow _ ?_).trans (by linarith)
        rw [FramedLink.image, inSpace, FramedLink.support_map]
        exact mem_image_of_mem _ hv
    · refine image_congr fun v hv => tangentMap_eq_of_eventuallyEq ?_
      exact slitTurn_eventuallyEq hk 1 ⟨by norm_num, by norm_num⟩ hh1
        (disjoint_left.1 hX (mem_image_of_mem _ hv))
  · have hsub : (inSpace L₂).image ⊆ (inSpace L₀).image ∪ slab (3 * ((k : ℝ) + 1)) h δ := by
      rw [FramedLink.image, hL₂, image_union, union_comm]
      refine union_subset_union_right _ ?_
      rw [stackSupport, image_iUnion, iUnion_subset_iff]
      intro i q hq
      rw [LoopKind.proj_support] at hq
      obtain ⟨p, ⟨u, w, huw, p0, p1, p2⟩, rfl⟩ := hq
      simp only [circleShape] at p0 p1 p2
      have e : holeX (0 : Fin [G].length) (⟨k, hk⟩ : Fin [G][((0 : Fin [G].length) : ℕ)]) =
          3 * ((k : ℝ) + 1) := rfl
      refine ⟨?_, ?_, ?_⟩ <;> show _ <;> simp only [longitudeKind, id_eq, p0, p1, p2, e]
      · ring_nf; nlinarith
      · ring_nf; nlinarith
      · exact abs_stackHeight_sub_le h hδ i
    have hL₂b : Disjoint L₂.image (StandardCollar.collar G '' (univ ×ˢ Ici b)) := by
      refine hb.mono_left fun q hq => ?_
      have := hsub (show (q : E3) ∈ (inSpace L₂).image by
        rw [inSpace, FramedLink.image_map]; exact mem_image_of_mem _ hq)
      rcases this with hq' | hq'
      · rw [inSpace, FramedLink.image_map, Subtype.val_injective.mem_set_image] at hq'
        exact .inl hq'
      · exact .inr hq'
    have d₂ : Disjoint (L'.map hc.contMDiff hc.injective hc.injective_mfderiv).image L₂.image :=
      (hL₂b.mono_right hup).symm
    rw [LinearMap.comp_apply, isTQFTOperator_bhmvRepresentation 𝕜 A hc L' b L₂ hL' hL₂b d₂,
      outerPairing_vector]
    set N := (L'.map hc.contMDiff hc.injective hc.injective_mfderiv).union L₂ d₂
    have hdN : Disjoint (inSpace N).image X.image :=
      (hX.mono_right (image_inSpace_subset N)).symm
    refine ⟨(inSpace N).union X hdN, ?_, Skein.joinClass_eq 𝕜 A hdN⟩
    rw [FramedLink.support_union, FramedLink.support_union, support_inSpace_union,
      support_inSpace_union, hL₂, union_left_comm, union_assoc]

/-- Above some height the collar misses a link and a slab and is above the slit. -/
lemma exists_collar_level {h δ : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hU : slab (3 * ((k : ℝ) + 1)) h δ ⊆ standardHandlebodyUnion [G])
    (L₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [G])) :
    ∃ b : openUnitInterval, Disjoint (L₀.image ∪ Subtype.val ⁻¹' slab (3 * ((k : ℝ) + 1)) h δ)
        (StandardCollar.collar G '' (univ ×ˢ Ici b)) ∧
      ∀ s, b ≤ s → h < StandardCollar.topHeight G s := by
  obtain ⟨t₁, ht₁⟩ := (StandardCollar.isBoundaryCollar G).exists_disjoint
    (L₀.image ∪ Subtype.val ⁻¹' slab (3 * ((k : ℝ) + 1)) h δ)
    ((FramedLink.isCompact_image L₀).union (Topology.IsEmbedding.subtypeVal.isCompact_preimage'
      (isCompact_slab _ _ _) (by rwa [Subtype.range_coe_subtype])))
  obtain ⟨t₂, ht₂⟩ := StandardCollar.exists_lt_topHeight G h0 h1
  obtain ⟨b, hb₁, hb₂⟩ : ∃ b : openUnitInterval, t₁ < b ∧ t₂ < b :=
    ⟨⟨(1 + max (t₁ : ℝ) t₂) / 2, by linarith [t₁.2.1, le_max_left (t₁ : ℝ) t₂],
      by linarith [max_lt t₁.2.2 t₂.2.2]⟩,
      show (t₁ : ℝ) < _ by linarith [le_max_left (t₁ : ℝ) t₂, max_lt t₁.2.2 t₂.2.2],
      show (t₂ : ℝ) < _ by linarith [le_max_right (t₁ : ℝ) t₂, max_lt t₁.2.2 t₂.2.2]⟩
  exact ⟨b, ht₁.mono_right (image_mono (prod_mono (subset_refl univ) (Ici_subset_Ioi.2 hb₁))),
    fun s hs => ht₂ s (hb₂.trans_le hs)⟩

/-- A link of the thickened surface can be pushed above any height. -/
lemma exists_mk_eq_above (b : openUnitInterval)
    (L₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface G × openUnitInterval)) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface G × openUnitInterval),
      SkeinAlgebra.mk (StandardCollar.orientation G) 𝕜 A L₁ = SkeinAlgebra.mk _ 𝕜 A L ∧
        L.image ⊆ univ ×ˢ Ioi b := by
  let J : Skein.Subinterval := ⟨b, 1, b.2.1.le, b.2.2, le_rfl⟩
  refine ⟨_, (SkeinAlgebra.mk_eq_of_isIsotopic _ 𝕜 A
    (FramedLink.isIsotopic_map_vmap J L₁)).symm, ?_⟩
  rw [FramedLink.image_map]
  rintro _ ⟨p, -, rfl⟩
  exact ⟨mem_univ _, J.lo_lt_toFun p.2⟩

include hT in
/-- The twist operator carries a link added near the boundary to its twist, at each vector of a
link. -/
lemma aeval_twistPolynomial_apply_vector (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : 𝕜) ≠ 0)
    (L₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface G × openUnitInterval))
    (L₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [G])) :
    aeval T (Skein.twistPolynomial A r)
        (bhmvRepresentation 𝕜 A (StandardCollar.isBoundaryCollar G)
          (SkeinAlgebra.mk _ 𝕜 A L₁) (bhmvStateSpace.vector 𝕜 A L₀)) =
      bhmvRepresentation 𝕜 A (StandardCollar.isBoundaryCollar G)
        (twistSkein 𝕜 A hk (-1) (SkeinAlgebra.mk _ 𝕜 A L₁))
          (aeval T (Skein.twistPolynomial A r) (bhmvStateSpace.vector 𝕜 A L₀)) := by
  have hc := StandardCollar.isBoundaryCollar G
  obtain ⟨h, δ, hδ, hlo, hhi, hh, hlow, hU⟩ := exists_slab_above hk L₀
  obtain ⟨b, hb, hb₂⟩ := exists_collar_level (by linarith) (by linarith) hU L₀
  obtain ⟨L, hiso, hL⟩ := exists_mk_eq_above (𝕜 := 𝕜) (A := A) b L₁
  obtain ⟨L', hmk, hLL', hL'⟩ := exists_twistSkein_mk (𝕜 := 𝕜) (A := A) hk (-1) L
  rw [hiso, hmk]
  have hK : Disjoint L₀.image (StandardCollar.collar G '' (univ ×ˢ Ici b)) :=
    hb.mono_left subset_union_left
  have d : Disjoint (L.map hc.contMDiff hc.injective hc.injective_mfderiv).image L₀.image := by
    rw [FramedLink.image_map]
    exact (hK.mono_right (image_mono (hL.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))).symm
  refine eq_of_forall_outerPairing_eq fun X hX => ?_
  obtain ⟨X', hX', hs⟩ := exists_outer_turn hk X hX
  rw [outerPairing_twist hk hT hA hr hrr hX hX' hs,
    isTQFTOperator_bhmvRepresentation 𝕜 A hc L b L₀ hL hK d, outerPairing_vector,
    Skein.joinClass_eq 𝕜 A ((hX'.mono_right (image_inSpace_subset _)).symm)]
  refine (outerPairing_twist_collar hk hT hA hr hrr hδ hlo hhi hh hlow hU hb hb₂ hL (hL' b hL)
    hLL' hX hs ?_ _).symm
  rw [FramedLink.support_union, FramedLink.support_map]

include hT in
/-- The twist operator carries each skein of the boundary surface to its twist. -/
theorem aeval_twistPolynomial_mul (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : 𝕜) ≠ 0) (y : SkeinAlgebra (StandardCollar.orientation G) 𝕜 A) :
    aeval T (Skein.twistPolynomial A r) *
        bhmvRepresentation 𝕜 A (StandardCollar.isBoundaryCollar G) y =
      bhmvRepresentation 𝕜 A (StandardCollar.isBoundaryCollar G) (twistSkein 𝕜 A hk (-1) y) *
        aeval T (Skein.twistPolynomial A r) := by
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | hmk c L₁ =>
    simp only [map_smul, mul_smul_comm, smul_mul_assoc]
    refine congrArg (c • ·) (Submodule.linearMap_qext _ (SkeinModule.hom_ext fun L₀ => ?_))
    exact aeval_twistPolynomial_apply_vector hk hT hA hr hrr L₁ L₀

include hT in
/-- The inverse of the twist operator carries each skein to its twist the other way. -/
theorem aeval_twistPolynomial_pow_mul (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : 𝕜) ≠ 0) (y : SkeinAlgebra (StandardCollar.orientation G) 𝕜 A) :
    aeval T (Skein.twistPolynomial A r) ^ (4 * r - 1) *
        bhmvRepresentation 𝕜 A (StandardCollar.isBoundaryCollar G) y =
      bhmvRepresentation 𝕜 A (StandardCollar.isBoundaryCollar G) (twistSkein 𝕜 A hk 1 y) *
        aeval T (Skein.twistPolynomial A r) ^ (4 * r - 1) := by
  set U := aeval T (Skein.twistPolynomial A r) with hUdef
  have hpow : U ^ (4 * r - 1) * U = 1 := by
    rw [← pow_succ, show 4 * r - 1 + 1 = 4 * r by omega]
    exact aeval_twistPolynomial_pow_eq_one hk hT hA hr
  have hpow' : U * U ^ (4 * r - 1) = 1 := by rwa [← pow_succ', pow_succ]
  have h := aeval_twistPolynomial_mul hk hT hA hr hrr (twistSkein 𝕜 A hk 1 y)
  rw [twistSkein_neg_apply, ← hUdef] at h
  calc U ^ (4 * r - 1) * bhmvRepresentation 𝕜 A (StandardCollar.isBoundaryCollar G) y
      = U ^ (4 * r - 1) * (bhmvRepresentation 𝕜 A (StandardCollar.isBoundaryCollar G) y * U) *
          U ^ (4 * r - 1) := by rw [mul_assoc, mul_assoc, hpow', mul_one]
    _ = _ := by rw [← h, ← mul_assoc (U ^ (4 * r - 1)) U, hpow, one_mul]

end Canon.BHMVPlanar

end
