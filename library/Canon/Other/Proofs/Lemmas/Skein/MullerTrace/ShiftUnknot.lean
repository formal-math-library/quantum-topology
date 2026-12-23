import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.DiscParam
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneWindow
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftKauffman
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftProduct
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftSplit
import Canon.Other.Proofs.Lemmas.Skein.Stated.Circle
import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators

/-!
# The values of unknots

A simple loop around a disc without marked points is a flat circle in a window, so its slid tangle
is a trivial loop and removing it multiplies the value of a link by `-(q² + q⁻²)`, where `q = v²`.

## Main declarations

* `Canon.MarkedSurface.ShiftBoxes.shiftValue_unknotRemoval`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein

variable {S : MarkedSurface}

/-- A loop around a disc without marked points is a circle about the origin in a window. -/
lemma CurveDiagram.exists_circle_window {D : CurveDiagram S} {i : Fin D.numCurves}
    (hi : D.isArc i = false) (hd : D.BoundsDisc i 0) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → S.carrier, IsPlanarWindow S φ ∧
      φ '' {z | z 0 ^ 2 + z 1 ^ 2 = 1 / 4} = D.component i := by
  obtain ⟨f, hf, hfe, hk⟩ := hd
  have hopen : IsOpen ({x | (𝓡∂ 2).IsInteriorPoint x} \ (S.marked : Set S.carrier)) :=
    (ModelWithCorners.isOpen_interior (I := 𝓡∂ 2) (n := ∞) (M := S.carrier) (by simp)).sdiff
      S.marked.finite_toSet.isClosed
  obtain ⟨g, hg, -, hgC, hgU⟩ := D.exists_disc_param hi hf hfe hopen (fun x hx => by
    refine ⟨CurveDiagram.range_subset_interior hi hf hfe hx, fun hm => ?_⟩
    rw [range_disc_eq] at hx
    rcases hx with hx | hx
    · exact ((ncard_eq_zero (S.marked.finite_toSet.subset inter_subset_right)).1 hk).le ⟨hx, hm⟩
    · obtain ⟨t, ht, rfl⟩ := hfe.le hx
      exact D.isTransverse.notMem_marked (t := t) (by simp [hi, innerDomain]) hm)
  let L := Complex.orthonormalBasisOneI.repr
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (2 : ℝ) • (L.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
  have hA : ∀ z, A z = (2 : ℝ) • L.symm z := fun z => rfl
  have hAi : Function.Injective A := fun x y e =>
    L.symm.injective (smul_right_injective ℂ two_ne_zero (by simpa [hA] using e))
  set ψ : EuclideanSpace ℝ (Fin 2) → S.carrier := g ∘ A
  have hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ := hg.contMDiff.comp A.contMDiff
  have hψC : ψ '' {z | z 0 ^ 2 + z 1 ^ 2 = 1 / 4} = D.component i := by
    rw [← hgC, image_comp]
    congr 1
    have hn : ∀ z : EuclideanSpace ℝ (Fin 2), ‖A z‖ ^ 2 = 4 * (z 0 ^ 2 + z 1 ^ 2) := fun z => by
      rw [hA, norm_smul, L.symm.norm_map, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      norm_num
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have := hn z
      simp only [mem_ofPred_eq] at hz
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (A z)]
    · intro hw
      refine ⟨L ((2 : ℝ)⁻¹ • w), ?_, by simp [hA]⟩
      have := hn (L ((2 : ℝ)⁻¹ • w))
      rw [hA, L.symm_apply_apply, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
        mem_sphere_zero_iff_norm.1 hw] at this
      show _ = _
      linarith
  rcases isPlanarWindow_or_swap hψ (hg.injective.comp hAi) (fun z => by
      rw [mfderiv_comp z ((hg.contMDiff _).mdifferentiableAt (by simp))
        A.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, A.fderiv]
      exact (hg.injective_mfderiv _).comp hAi)
      (fun z => hgU (mem_range_self _)) with h | h
  · exact ⟨ψ, h, hψC⟩
  · refine ⟨_, h, ?_⟩
    rw [image_comp, ← hψC]
    congr 1
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [swapPlane, add_comm] using hz
    · exact fun hw => ⟨swapPlane w, by simpa [swapPlane, add_comm] using hw, swapPlane_swapPlane w⟩

namespace ShiftBoxes

variable (B : ShiftBoxes S) {R : Type*} [CommRing R] (v : Rˣ) {L L' : Link S}

/-- An unknot has the value `-(q² + q⁻²)`, where `q = v²`. -/
theorem shiftValue_loop (hn : L.numCurves = 1) {i : Fin L.numCurves} (hi : L.isArc i = false)
    (hs : ∀ s t, L.curve i s = L.curve i t → ∃ k : ℤ, t = s + k)
    (hd : L.toCurveDiagram.BoundsDisc i 0) :
    B.shiftValue v L =
      (-((v ^ (4 : ℤ) : Rˣ) : R) - ((v ^ (-4 : ℤ) : Rˣ) : R)) • 1 := by
  obtain ⟨φ, hφ, hφC⟩ := CurveDiagram.exists_circle_window hi hd
  have hsub : Subsingleton (Fin L.numCurves) := Fin.subsingleton_iff_le_one.2 hn.le
  have hloop : ∀ j, L.isArc j = false := fun j => Subsingleton.elim i j ▸ hi
  have hno : ∀ a : L.ends, False := fun a =>
    Bool.noConfusion ((CurveDiagram.isArc_of_mem_ends a).symm.trans (hloop a.1.1))
  have himage : L.image = φ '' {z | z 0 ^ 2 + z 1 ^ 2 = 1 / 4} :=
    Subset.antisymm (iUnion_subset fun j => (Subsingleton.elim j i ▸ hφC.ge))
      (hφC.trans_subset (subset_iUnion L.component i))
  have hsq : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 ^ 2 + z 1 ^ 2 = 1 / 4 → z ∈ modelSquare :=
    fun z hz k => abs_lt.2 (by fin_cases k <;> constructor <;> simp <;> nlinarith)
  have hG : IsLineField S fun _ _ => (0 : ℝ) :=
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => contDiffOn_const⟩
  have F : IsShiftField B L fun _ _ => 0 := by
    refine ⟨⟨hG, fun x _ u w ho => ?_⟩, fun p u hu => ?_⟩
    · obtain ⟨a, s, -, b, t, -, ha, hb, hlt, -, -⟩ := ho
      rw [Subsingleton.elim a i] at ha hlt
      rw [Subsingleton.elim b i] at hb hlt
      obtain ⟨k, rfl⟩ := hs _ _ (ha.trans hb.symm)
      exact absurd ((L.periodic_height i hi).int_mul k s) (by simpa using hlt.ne)
    · obtain ⟨a, t, -, hx, -⟩ := hu
      exact absurd (hx ▸ p.2) (L.isTransverse.notMem_marked (i := a) (t := t)
        (by simp [hloop a, innerDomain]))
  set T := B.shiftTangle L (fieldHeight (fun _ _ => 0) L) F.isShiftHeight.toIsLinkHeight
  have hout : B.slidOutside φ L (fieldHeight (fun _ _ => 0) L) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨a, t, ⟨ht, hx⟩, -⟩ := mem_iUnion.1 hq
    obtain ⟨z, hz, e⟩ := himage.le (CurveDiagram.apply_mem_image a ht)
    exact hx ⟨z, hsq z hz, e⟩
  have hsup : T.support = columnPiece (B.slideWindow hφ ∘ Skein.planePoint) (1 / 2) (1 / 4)
      (unknotModel ∩ modelBox) := by
    refine (support_shiftTangle_eq hφ F.isShiftHeight.toIsLinkHeight hG (M := unknotModel)
      (fun z hz u hu => ?_) fun q ⟨hq, _⟩ => ?_).trans (by rw [hout, empty_union])
    · obtain ⟨a, t, ht, e, -⟩ := hu
      obtain ⟨y, hy, ey⟩ := himage.le (e ▸ CurveDiagram.apply_mem_image a ht)
      obtain rfl := hφ.2.1 ey
      rw [Real.arctan_zero]
      exact ⟨⟨by simpa using hy, rfl⟩, modelPoint_mem_modelBox.2 ⟨hz 0, hz 1, by simp⟩⟩
    · have hp : φ (Skein.planePoint q) ∈ L.image :=
        himage.ge (mem_image_of_mem φ (by simpa [Skein.planePoint] using hq.1))
      obtain ⟨a, t, ht, e⟩ := CurveDiagram.mem_image.1 hp
      exact ⟨_, ⟨a, t, ht, e, CurveDiagram.isStrandDirection_smul
        (by simp [hloop a, innerDomain]) one_ne_zero⟩, by rw [Real.arctan_zero, hq.2]⟩
  have hends : T.statedEnds = ∅ := by
    rw [show T.statedEnds = _ from B.statedEnds_shiftTangle F.isShiftHeight.toIsLinkHeight]
    refine eq_empty_iff_forall_notMem.2 fun q ⟨a, _, ha, _⟩ => ?_
    simp [hloop a] at ha
  have htriv : IsStatedTrivialLoop S.puncturedOrientation (StatedTangle.empty S.punctured) T := by
    refine ⟨B.slideWindow hφ, 1 / 2, 1 / 4, B.isPositivePlaneChart_slideWindow hφ,
      ⟨by norm_num, by norm_num, by norm_num, by simp [StatedTangle.support_empty]⟩, ?_, ?_⟩
    · rw [hsup, StatedTangle.support_empty, empty_union]
    · rw [hends, StatedTangle.statedEnds_empty]
      simp [columnEnds]
  have hN : L.numEndPairs = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun p _ => hno p.1)
  have hT : L.endpointTwist = 0 := by
    rw [Link.endpointTwist_eq_sum]
    exact Finset.sum_eq_zero fun a _ => (hno a).elim
  rw [B.shiftValue_eq_smul_mk_of_order v F.isShiftHeight, hN, hT, ReducedStatedSkeinAlgebra.mk,
    StatedSkeinAlgebra.mk_trivialLoop htriv, map_smul, ← ReducedStatedSkeinAlgebra.mk,
    ReducedStatedSkeinAlgebra.mk_empty, smul_smul]
  congr 1
  rw [Nat.cast_zero, sub_zero, zpow_zero, Units.val_one, one_mul, zpow_neg, zpow_ofNat,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← inv_pow, ← inv_pow, ← pow_mul,
    ← pow_mul]
  abel

/-- Removing an unknot multiplies the value by `-(q² + q⁻²)`, where `q = v²`. -/
theorem shiftValue_unknotRemoval (h : L.IsUnknotRemoval L') :
    B.shiftValue v L =
      (-((v ^ (4 : ℤ) : Rˣ) : R) - ((v ^ (-4 : ℤ) : Rˣ) : R)) • B.shiftValue v L' := by
  obtain ⟨hrem, hov⟩ := h
  obtain ⟨i, hi, hsimple, hoff, himg, hd⟩ := hrem.exists_component
  let e₂ := ⇑((Finset.univ.erase i).orderEmbOfFin rfl)
  have hr : range e₂ = (range fun _ : Fin 1 => i)ᶜ := by
    rw [Finset.range_orderEmbOfFin, range_const]; ext; simp
  set X := L.selectLink (fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  set Y := L.selectLink e₂ (RelEmbedding.injective _)
  have hne : ∀ b, e₂ b ≠ i := fun b e => hr.le (mem_range_self b) ⟨0, e.symm⟩
  have hsup : Link.IsSuperposition X Y L := Link.isSuperposition_selectLink _ _ hr
    fun _ s hs b t ht e => absurd (mem_image_of_mem (L.curve i) hs)
      (disjoint_left.1 (hoff _ (hne b)) ⟨t, ht, e.symm⟩)
  have hYimg : Y.image = L'.image := by
    rw [Link.selectLink_image, himg]
    refine Subset.antisymm (iUnion_subset fun b x hx => ⟨mem_iUnion.2 ⟨_, hx⟩, fun hxi =>
      disjoint_left.1 (hoff _ (hne b)) hx hxi⟩) fun x ⟨hx, hxi⟩ => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨b, rfl⟩ := hr.ge (show j ∈ (range fun _ : Fin 1 => i)ᶜ from
      fun ⟨_, e⟩ => hxi ((show i = j from e).symm ▸ hj))
    exact mem_iUnion.2 ⟨b, hj⟩
  have hYov : Y.IsOver = L'.IsOver := by
    rw [hov]
    funext x u w
    refine propext ⟨fun h => (hsup.2 x u w).2 (.inr (.inl h)), fun h => ?_⟩
    rcases (hsup.2 x u w).1 h with ⟨_, s, _, _, t, _, hs, ht, hlt, -⟩ | h | ⟨⟨_, s, hs, e, -⟩,
      ⟨b, t, ht, e', -⟩⟩
    · obtain ⟨k, rfl⟩ := hsimple s t (hs.trans ht.symm)
      exact absurd ((L.periodic_height i hi).int_mul k s)
        (by simpa [X, Link.selectLink] using hlt.ne)
    · exact h
    · exact absurd (mem_image_of_mem (L.curve i) hs)
        (disjoint_left.1 (hoff _ (hne b)) ⟨t, ht, e'.trans e.symm⟩)
  rw [← B.shiftValue_eq_of_isHomotopic v (.of_eq hYimg hYov), ← B.shiftValue_mul v hsup,
    B.shiftValue_loop v (L := X) rfl (i := (0 : Fin 1)) hi hsimple hd, smul_mul_assoc, one_mul]

end ShiftBoxes

end Canon.MarkedSurface

end
