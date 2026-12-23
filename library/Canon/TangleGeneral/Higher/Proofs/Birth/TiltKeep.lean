import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenMiddle
import Canon.TangleGeneral.Higher.Proofs.Birth.FormedClass
import Canon.TangleGeneral.Higher.Proofs.Birth.LegsBirth
import Canon.TangleGeneral.Higher.Proofs.Birth.StarMarks
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltMember
import Mathlib.Analysis.Calculus.Darboux

/-!
# The tilt keeps the part at the births

When the members of a family about a star profile have charts with data in the class of the
births of a pair, the members of the tilted family have them too and are stars, so the tilted
family is in the part at the births over each class with the formed tangles.  A family without
new points has a profile which rises on the squeezed span, so the tilted family has none either;
and at time one it has none whatever the profile.

## Main results

* `TangleGeneral.Higher.tiltedFamily_mem_birthPart`: the part at the births.
* `TangleGeneral.Higher.isMarkedAt_filtration_of_hasBirthFormNear`: formed members are allowed.
* `TangleGeneral.Higher.isMarkedAt_tiltedFamily`, `isMarkedAt_tiltedFamily_one`: **the tilt keeps
  the tangles of the earlier step and ends in them.**
* `TangleGeneral.Higher.unmarked_birthFirstMap_iff`: so does the first map.
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {K : Fin (k + (n + 1)) → ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}

/-- **A member with the form of the births of a pair is allowed at the end of its step.** -/
theorem isMarkedAt_filtration_of_hasBirthFormNear [Finite ι]
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) {j : ℕ} {s : ExtSimplex l}
    (h : HasBirthFormNear p (IsPairClass g j) (simplexMembers σ s)) :
    IsMarkedAt (filtrationCondition k n (j + 2)) (simplexMembers σ s) :=
  isMarkedAt_of_hasBirthFormNear hπ (isOpenCondition_isPairClass g j).isKernelDetermined
    (isGoodOffHorizontal_classCondition _ _)
    (fun _ _ w h' f hf c hc hcrit ↦ (CriticalData.isInFiltration_succ _).2
      (CriticalData.IsAllowed.congr (J := slopeData 1 (criticalData c (slopeLabels w f))) rfl rfl
        (fun _ _ ↦ rfl) (h' f hf c hc hcrit).1)) h

section Family

variable {C : FoldStar σ.toPBordSimplex} (hn : 0 < n)
  (hs : HasFoldSlopes σ.toPBordSimplex C.toProfile) (w : Fin (l + 1) → ℝ)
  (hform : ∀ s, ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
    HasMemberAxisData p (IsPairClass g p) (simplexMembers σ s) dom φ F)
include hn hform

/-- The members of the tilted family have charts. -/
theorem hasMemberCharts_tiltedFamily :
    HasMemberCharts (tiltedFamily σ C hn hs (markTwistAction k n) w).toPBordSimplex p :=
  fun s ↦ by
    obtain ⟨_, _, _, _, h, hdata⟩ := hform s
    obtain ⟨_, _, _, _, h', -⟩ := exists_memberChart_tiltedFamily hn hs w h hdata
    exact ⟨_, _, _, _, h'⟩

/-- **Its members have the form near the centred box.** -/
theorem hasBirthFormNear_tiltedFamily (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (s : ExtSimplex l) :
    HasBirthFormNear p (IsPairClass g p)
      (simplexMembers (tiltedFamily σ C hn hs (markTwistAction k n) w) s) := by
  obtain ⟨_, _, _, _, h, hdata⟩ := hform s
  obtain ⟨_, _, _, _, h', hdata', -⟩ := exists_memberChart_tiltedFamily hn hs w h hdata
  exact hasBirthFormNear_of_memberChart hπ h' hdata'

/-- **Its members are stars.** -/
theorem isStarMember_tiltedFamily (s : ExtSimplex l) :
    IsStarMember (simplexMembers (tiltedFamily σ C hn hs (markTwistAction k n) w) s) := by
  set τ := tiltedFamily σ C hn hs (markTwistAction k n) w
  exact (isStarMember_simplexMembers_iff τ τ.toPBordSimplex
    (inter_eq_left.2 fun x hx ↦ τ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn (hasMemberCharts_tiltedFamily hn hs w hform) s).2
    (isStarAt_tiltedFamily hn hs w (hform s))

/-- **On a family of the earlier step the profile rises on the squeezed span.** -/
theorem deriv_profile_pos_of_isMarkedAt [Finite ι]
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hold : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers σ s))
    {s : ExtSimplex l} {Y : ℝ}
    (hY : Y ∈ Ioo (C.toProfile.spanStart s) (C.toProfile.spanEnd s)) :
    0 < deriv (fun Z ↦ C.toProfile.profile (Z, s)) Y := by
  have hc : HasMemberCharts σ.toPBordSimplex p := fun s ↦ by
    obtain ⟨_, _, _, _, h, -⟩ := hform s
    exact ⟨_, _, _, _, h⟩
  have hall : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers σ s) :=
    fun s ↦ by
      obtain ⟨_, _, _, _, h, hdata⟩ := hform s
      exact isMarkedAt_filtration_of_hasBirthFormNear hπ
        (hasBirthFormNear_of_memberChart hπ h hdata)
  have hne := (forall_isMarkedAt_old_iff σ hn hc hall (C.isStarAt hn hc)).1 hold s
  set P := C.toProfile
  have hlt := P.points_lt s
  have h₀ : P.straightStart s ∈ Icc (P.spanStart s) (P.spanEnd s) :=
    ⟨hlt.1.le, (hlt.2.1.trans hlt.2.2).le⟩
  have hpos : 0 < deriv (fun Z ↦ P.profile (Z, s)) (P.straightStart s) := by
    rw [← (profile_span P h₀).2.2]
    exact (P.extension_left hlt.1 le_rfl).2
  have hd : ∀ Z, HasDerivAt (fun Z ↦ P.profile (Z, s)) (deriv (fun Z ↦ P.profile (Z, s)) Z) Z := by
    have hsm : ContDiff ℝ ∞ fun Z ↦ P.profile (Z, s) := by
      have e : (fun Z ↦ P.profile (Z, s)) = fun Z ↦ profileFunction P (Z, s.1) := funext fun Z ↦ by
        simp [profileFunction, simplexPoint_val]
      rw [e]
      exact (isTiltRoom_starProfile P C.isSmooth (σ.I (Fin.last (k + n))).smooth_a
        (σ.I (Fin.last (k + n))).smooth_b).smooth.comp (contDiff_id.prodMk contDiff_const)
    exact fun Z ↦ (hsm.differentiable (by simp) Z).hasDerivAt
  refine ((hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc _ _)
    (fun Z _ ↦ (hd Z).hasDerivWithinAt) (m := 0) fun Z hZ ↦ ?_).resolve_left
      fun h ↦ (h _ h₀).not_gt hpos) Y (Ioo_subset_Icc_self hY)
  have hZ' : Z ∈ foldSet σ.toPBordSimplex s :=
    C.mem_foldSet_iff_profile.2 (profile_span P hZ).1
  rw [← (C.foldValue_eventuallyEq hn hc hZ').deriv_eq]
  exact hne Z hZ'

/-- **The tilt keeps the tangles of the earlier step.** -/
theorem isMarkedAt_tiltedFamily [Finite ι]
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hold : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers σ s))
    (s : ExtSimplex l) :
    IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1))
      (simplexMembers (tiltedFamily σ C hn hs (markTwistAction k n) w) s) := by
  refine (forall_isMarkedAt_old_iff _ hn (hasMemberCharts_tiltedFamily hn hs w hform)
    (fun t ↦ isMarkedAt_filtration_of_hasBirthFormNear hπ
      (hasBirthFormNear_tiltedFamily hn hs w hform hπ t))
    fun t ↦ isStarAt_tiltedFamily hn hs w (hform t)).2 (fun t Y hY ↦ ?_) s
  exact (deriv_foldValue_tiltedFamily_pos hn hs w (hform t)
    (fun _ ↦ deriv_profile_pos_of_isMarkedAt hn hform hπ hold) hY).ne'

/-- **At time one the tilted family is of the earlier step.** -/
theorem isMarkedAt_tiltedFamily_one [Finite ι]
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (s : ExtSimplex l) :
    IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1))
      (simplexMembers (tiltedFamily σ C hn hs (markTwistAction k n) fun _ ↦ 1) s) := by
  refine (forall_isMarkedAt_old_iff _ hn (hasMemberCharts_tiltedFamily hn hs _ hform)
    (fun t ↦ isMarkedAt_filtration_of_hasBirthFormNear hπ
      (hasBirthFormNear_tiltedFamily hn hs _ hform hπ t))
    fun t ↦ isStarAt_tiltedFamily hn hs _ (hform t)).2 (fun t Y hY ↦ ?_) s
  exact (deriv_foldValue_tiltedFamily_pos_of_one hn hs _ (hform t) (tiltInstant_one t) hY).ne'

end Family

section Part

variable {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ} (hn : 0 < n)

/-- **The tilted family is in the part at the births** over each class with the formed
tangles. -/
theorem tiltedFamily_mem_birthPart (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
    {τ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
      L.unop.len}
    {D : FoldStar τ.toPBordSimplex} (hsD : HasFoldSlopes τ.toPBordSimplex D.toProfile)
    (u : Fin (L.unop.len + 1) → ℝ)
    (hτ : ∀ s, ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint τ.M s) dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g p) (simplexMembers τ s) dom φ F) :
    tiltedFamily τ D hn hsD (markTwistAction k n) u ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d).obj L :=
  mem_birthPart_of_le hB _ (hasBirthFormNear_tiltedFamily hn hsD u hτ hπ)
    (isStarMember_tiltedFamily hn hsD u hτ)

end Part

section FirstMap

variable {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (S : SimplexData (birthPart π p Q B IsStarMember d : SSet)) (h1 : 1 ≤ n)
  {G₀ : MarkCondition k (n + 1) (Mark k n)}

/-- **The first map keeps the tangles without new points** and makes no others so. -/
theorem unmarked_birthFirstMap_iff {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p Q B IsStarMember d : SSet).obj L) :
    (newMarking π G₀).unmarked.Mem ((birthFirstMap hπ hQ hB S h1).app L z) ↔
      (newMarking π G₀).unmarked.Mem z.1 := by
  rw [birthFirstMap_app]
  exact (forall₂_congr fun y s ↦ not_congr (isPoint_innerCut_iff _ _ G₀ y s)).trans
    (unmarked_trimTangle_iff _ _ _ _)

end FirstMap

end TangleGeneral.Higher
