import Canon.TangleGeneral.Higher.Proofs.Birth.ShiftRoom

/-!
# Flattening families onto the squeezed boxes

With room for a shift, a family about a star fold flattened along its profile less the shift is
pulled back from the family before the squeeze into the boxes at its end, its profile moved by the
magnification times the shift.  It keeps all cuts: the moved profile avoids the intervals of the
axis in the window and has no critical point at the levels, and off the fold the axis and the last
time are submersive.  The result is natural in the family.

## Main definitions

* `TangleGeneral.Higher.flattenSqueezed`: the flattened family.

## Main results

* `TangleGeneral.Higher.flattenSqueezed_spatial`: naturality.
* `TangleGeneral.Higher.flattenSqueezed_zero`: without magnification it is the squeezed family.
* `TangleGeneral.Higher.squeezedEnd_spatial`: the squeezed intervals are natural.
-/

open Set HigherBord HigherTangle CobordismLow
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Generation (AmbientMove)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val contDiff_simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l)
  (C : FoldStar σ.toPBordSimplex) (hn : 0 < n) (hc : HasMemberCharts σ.toPBordSimplex p)
  {Λ : (Fin (l + 1) → ℝ) → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (h0 : ∀ w, 0 ≤ Λ w)
  {e : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ)

/-- The boxes at the end of the squeeze. -/
abbrev squeezedEnd : ∀ i, IntSimplex (K i) l :=
  foldIntervals C.toProfile C.isSmooth fun _ ↦ 1

/-- The flattening along the profile less the shift. -/
abbrev squeezedMove : AmbientMove 0 (k + (n + 1)) l :=
  flattenAmbient (axisDir_ne_last hn) hR.contDiff_shiftedLevel hΛ h0

/-- The squeezed boxes come from the old ones. -/
theorem pullback_squeezedMove_mem (x : Total 0 (k + (n + 1)) l)
    (hx : x.2 ∈ boxFamily (squeezedEnd σ C)) :
    ((squeezedMove σ C hn hΛ h0 hR).pullback x).2 ∈ boxFamily σ.I :=
  pullback_flattenAmbient_mem _ _ _ _ (boxFamily_foldIntervals_subset _ _ _ hn)
    (fun s X hX ↦ by
      simpa [FoldStar.shiftedLevel, profileFunction, simplexPoint_val] using hR.levels s X hX) x hx

include hc in
/-- **All cuts are kept.** -/
theorem isCutInto_squeezedMove :
    (squeezedMove σ C hn hΛ h0 hR).IsCutInto σ.toPBordSimplex (squeezedEnd σ C) := by
  intro i j x hx hbox h₁ h₂
  set φ := squeezedMove σ C hn hΛ h0 hR
  set y := φ.pullback x with hy
  have hne := axisDir_ne_last (k := k) hn
  have hpb := pullback_flattenAmbient hne hR.contDiff_shiftedLevel hΛ h0 x
  have hs : y.2.2 = x.2.2 := rfl
  have hco : ∀ a : Fin (k + (n + 1)), a ≠ Fin.last (k + n) → y.2.1 a = x.2.1 a := fun a ha ↦ by
    simp [hy, φ, hpb, unflatten, ha]
  have hlast : y.2.1 (Fin.last (k + n)) = (x.2.1 (Fin.last (k + n)) +
      Λ x.2.2.1 * C.shiftedLevel e (x.2.1 (axisDir k n), x.2.2.1)) /
        (1 + Λ x.2.2.1) := by
    simp [hy, φ, hpb, unflatten]
  have hsuffix : ∀ {i : Fin (k + (n + 1))}, i ≠ Fin.last (k + n) → ∀ z z' : Total 0 (k + (n + 1)) l,
      z.2.2 = z'.2.2 →
      ((∀ a, i ≤ a → z.2.1 a = z'.2.1 a) ↔
        ∀ a, i ≤ a → (φ.pullback z).2.1 a = (φ.pullback z').2.1 a) := by
    intro i hi z z' hzz
    have hX := le_axisDir hi
    constructor
    · intro h a ha
      obtain rfl | ha' := eq_or_ne a (Fin.last (k + n))
      · simp [φ, pullback_flattenAmbient, unflatten, h _ ha, h _ hX, hzz]
      · simpa [φ, pullback_flattenAmbient, unflatten, ha'] using h a ha
    · intro h a ha
      have hX' : z.2.1 (axisDir k n) = z'.2.1 (axisDir k n) := by
        simpa [φ, pullback_flattenAmbient, unflatten, hne] using h _ hX
      obtain rfl | ha' := eq_or_ne a (Fin.last (k + n))
      · have h' := h _ ha
        have : (1 + Λ z'.2.2.1) ≠ 0 := by linarith [h0 z'.2.2.1]
        simpa [φ, pullback_flattenAmbient, unflatten, hX', hzz, this] using h'
      · simpa [φ, pullback_flattenAmbient, unflatten, ha'] using h a ha
  have hmoved : IsFoldTangent σ.M y → x.2.1 (axisDir k n) ∈ C.toProfile.foldSet x.2.2 ∧
      x.2.1 (Fin.last (k + n)) =
        C.shiftedProfile e (Λ x.2.2.1) x.2.2 (x.2.1 (axisDir k n)) := fun hfold ↦ by
    obtain ⟨hX, hμ⟩ := C.isFold y hx hfold
    change y.2.1 (axisDir k n) ∈ C.toProfile.foldSet x.2.2 at hX
    change y.2.1 (Fin.last (k + n)) = C.toProfile.profile (y.2.1 (axisDir k n), x.2.2) at hμ
    rw [hco _ hne] at hX hμ
    have hpos : (1 + Λ x.2.2.1) ≠ 0 := by linarith [h0 x.2.2.1]
    rw [hlast, FoldStar.shiftedLevel, profileFunction, simplexPoint_val, div_eq_iff hpos] at hμ
    exact ⟨hX, by rw [FoldStar.shiftedProfile]; linarith⟩
  have hI : Λ x.2.2.1 ∈ Icc (0 : ℝ) (Λ x.2.2.1) := ⟨h0 _, le_rfl⟩
  by_cases e₁ : i = Fin.last (k + n)
  · subst e₁
    obtain ⟨v, hv, hv'⟩ := exists_vertical_flattened hn hc C
      (g := C.shiftedLevel e) (h0 x.2.2.1) hx fun hfold ↦ by
        obtain ⟨hX, hμ⟩ := hmoved hfold
        rw [hco _ hne, hs, hR.slope_eq]
        exact hR.rise x.2.2 _ hI _ hX j ⟨hμ ▸ h₁, hμ ▸ h₂⟩
    rw [hco _ hne, hs] at hv'
    exact isSubmersiveOnAt_cutProj_flattenAmbient_last _ Fin.le_last _ _ h0 _ hx hv hv'
  refine φ.isSubmersiveOnAt_cutProj_pullback _ (hsuffix e₁) ?_
  by_cases e₀ : i = axisDir k n
  · subst e₀
    refine isSubmersiveOnAt_cutProj_axisDir _ hx fun hfold ↦ ?_
    obtain ⟨hX, hμ⟩ := hmoved hfold
    exact hR.avoid x.2.2 _ hI _ hX (hμ ▸ hbox (Fin.last (k + n))) j ⟨h₁, h₂⟩
  rw [squeezedEnd, foldIntervals_of_ne _ _ _ e₀ e₁, ← hco i e₁] at h₁ h₂
  exact σ.cut_submersive i j y hx h₁ h₂

/-- **The family flattened onto the squeezed boxes**, values following by an action. -/
def flattenSqueezed (α : TwistAction k (n + 1) V) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l :=
  (squeezedMove σ C hn hΛ h0 hR).moveLabelled σ (squeezedEnd σ C)
    (pullback_squeezedMove_mem σ C hn hΛ h0 hR) (isCutInto_squeezedMove σ C hn hc hΛ h0 hR)
    ((squeezedMove σ C hn hΛ h0 hR).followValue α)

variable (α : TwistAction k (n + 1) V)

/-- **Without magnification it is the squeezed family.** -/
theorem flattenSqueezed_zero (hz : ∀ s : ExtSimplex l, Λ s.1 = 0) :
    flattenSqueezed σ C hn hc hΛ h0 hR α =
      squeezeFold σ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1 := by
  have hT : ∀ s t v, (squeezedMove σ C hn hΛ h0 hR).toFun s t v = v := fun s t v ↦
    flattenAmbient_toFun_of_eq_zero _ _ _ _ (hz s) t v
  have hpb : ∀ x : Total 0 (k + (n + 1)) l, (squeezedMove σ C hn hΛ h0 hR).pullback x = x :=
    fun x ↦ by simp [AmbientMove.pullback, hT]
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_)) fun q hq _ ↦ ?_
  · show (squeezedMove σ C hn hΛ h0 hR).pullback x ∈ σ.M ∧ _ ↔ _
    rw [hpb]
    rfl
  · exact ((squeezedMove σ C hn hΛ h0 hR).label_moveLabelled_of_forall_eq hT σ _ _
      (isCutInto_squeezedMove σ C hn hc hΛ h0 hR) α ⟨q, hq⟩).trans
      (σ.label_congr (Prod.ext (hT _ _ _) rfl))

/-- **It depends on the fold, the shift over it and the magnification alone**, and commutes with
maps of vertices. -/
theorem flattenSqueezed_spatial (f : Fin (m + 1) → Fin (l + 1))
    {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K m}
    (hσ : σ' = σ.spatial f) (C' : FoldStar σ'.toPBordSimplex)
    (hc' : HasMemberCharts σ'.toPBordSimplex p) {Λ' : (Fin (m + 1) → ℝ) → ℝ}
    (hΛ' : ContDiff ℝ ∞ Λ') (h0' : ∀ w, 0 ≤ Λ' w)
    {e' : ℝ × (Fin (m + 1) → ℝ) → ℝ} (hR' : IsShiftRoom C' e' Λ')
    (hnat : ∀ s : ExtSimplex m, Λ' s.1 = Λ (ExtSimplex.map f s).1)
    (hnatE : ∀ s, ∀ X ∈ C'.toProfile.foldSet s, e' (X, s.1) = e (X, (ExtSimplex.map f s).1)) :
    flattenSqueezed σ' C' hn hc' hΛ' h0' hR' α =
      (flattenSqueezed σ C hn hc hΛ h0 hR α).spatial f := by
  subst hσ
  have he := FoldStar.fold_eq (σ := (σ.spatial f).toPBordSimplex) (C.spatial f) C'
  have hI : squeezedEnd (σ.spatial f) C' = fun i ↦ (squeezedEnd σ C i).spatial f := by
    refine foldIntervals_eq C.toProfile C.isSmooth (fun _ ↦ 1) hn C'.toProfile C'.isSmooth f rfl
      (fun t ↦ (he t).1) fun t X hX ↦ (he t).2 X hX
  have hsp := flattenAmbient_spatial f (axisDir_ne_last (k := k) hn)
    hR.contDiff_shiftedLevel hΛ h0
  have hJ₁ := fun x (hx : x.2 ∈ boxFamily fun i ↦ (squeezedEnd σ C i).spatial f) ↦
    pullback_squeezedMove_mem σ C hn hΛ h0 hR (Total.map f x) hx
  have hcut₁ := (isCutInto_squeezedMove σ C hn hc hΛ h0 hR).spatial
    (pullback_squeezedMove_mem σ C hn hΛ h0 hR) f
  have hJ₂ : ∀ x : Total 0 (k + (n + 1)) m, x.2 ∈ boxFamily (squeezedEnd (σ.spatial f) C') →
      (((squeezedMove σ C hn hΛ h0 hR).spatial f).pullback x).2 ∈ boxFamily (σ.spatial f).I := by
    rw [hI]
    exact hJ₁
  have hcut₂ : ((squeezedMove σ C hn hΛ h0 hR).spatial f).IsCutInto (σ.spatial f).toPBordSimplex
      (squeezedEnd (σ.spatial f) C') := by
    rw [hI]
    exact hcut₁
  refine (moveLabelled_flattenAmbient_congr (axisDir_ne_last hn) _ _ _ _ _ _ α _ _
    (hsp ▸ hJ₂) (hsp ▸ hcut₂) (fun s ↦ hnat s) fun s x hx ↦ ?_).trans
    ((MoveChoice.moveLabelled_congr hsp.symm rfl hI _ _ hJ₁ hcut₁).trans
      ((squeezedMove σ C hn hΛ h0 hR).moveLabelled_spatial σ _
        (pullback_squeezedMove_mem σ C hn hΛ h0 hR) (isCutInto_squeezedMove σ C hn hc hΛ h0 hR)
        ((squeezedMove σ C hn hΛ h0 hR).followValue α) f hcut₁).symm)
  have hX' : x ∈ C'.toProfile.foldSet s :=
    (foldSet_of_mem_squeezed C'.toProfile C'.isSmooth hn (Ioo_subset_Icc_self hx)).1
  have hX : x ∈ C.toProfile.foldSet (ExtSimplex.map f s) := ((he s).1 ▸ hX' :)
  show C'.shiftedLevel e' (x, s.1) = C.shiftedLevel e (x, (ExtSimplex.map f s).1)
  simp only [FoldStar.shiftedLevel, profileFunction, simplexPoint_val, hnatE s x hX']
  exact congrArg (· - e (x, (ExtSimplex.map f s).1)) ((he s).2 x hX)

section

/-- **The squeezed intervals commute with maps of vertices.** -/
theorem squeezedEnd_spatial {K : Fin (k + (n + 1)) → ℕ}
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
    {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K m}
    (hn : 0 < n) (f : Fin (m + 1) → Fin (l + 1)) (hσ : σ' = σ.spatial f)
    (C : FoldStar σ.toPBordSimplex) (C' : FoldStar σ'.toPBordSimplex) :
    squeezedEnd σ' C' = fun i ↦ (squeezedEnd σ C i).spatial f := by
  subst hσ
  have he := FoldStar.fold_eq (σ := (σ.spatial f).toPBordSimplex) (C.spatial f) C'
  exact foldIntervals_eq C.toProfile C.isSmooth (fun _ ↦ 1) hn C'.toProfile C'.isSmooth f rfl
    (fun t ↦ (he t).1) fun t X hX ↦ (he t).2 X hX

end

end TangleGeneral.Higher
