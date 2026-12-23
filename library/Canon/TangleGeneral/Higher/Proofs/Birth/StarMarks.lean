import Canon.TangleGeneral.Higher.Proofs.Birth.MiddleData
import Canon.TangleGeneral.Higher.Proofs.Birth.StarClasses
import Canon.TangleGeneral.Higher.Proofs.Classes.Middle
import Canon.TangleGeneral.Higher.Proofs.Morse.OffHorizontal

/-!
# The classes of marked families of stars

Let the members of a marked family have aligned birth charts and let all its data be allowed at
the end of the step of an axis of index `p`.  A horizontal point is a critical point of the values
on the fold, and its data are in the middle exactly when it is not degenerate, old exactly when it
is a minimum.  So the family is in the middle when the values have no degenerate critical point;
of a family of stars it is old when they have none at all, and new in the middle when every
member descends.

## Main results

* `TangleGeneral.Higher.forall_isMarkedAt_middle_iff`: the middle.
* `TangleGeneral.Higher.forall_isMarkedAt_old_iff`: the earlier step, for stars.
* `TangleGeneral.Higher.new_middle_iff`: the new families of the middle, for stars.
-/

open Set Filter Canon.Bordism HigherBord CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

section Chart

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
  {X : ℝ} {s : ExtSimplex l} {y : Fin (k + (n + 1)) → ℝ} (hy : y ∈ foldPoints σ (X, s))
include hn hc hy

/-- A chart of a part of the family at a point of the fold reads the values on the fold. -/
theorem exists_isBirthChart_foldPoint :
    ∃ M dom φ F sh, IsBirthChart p M dom φ F sh ∧ M ⊆ σ.M ∧
      (Pi.single p X, s.1) ∈ dom ∧ φ (Pi.single p X, s.1) = y ∧
      deriv (axisRestriction (fun x ↦ F (x, s.1)) p) X =
        deriv (fun Y ↦ foldValue σ (Y, s)) X ∧
      deriv (deriv (axisRestriction (fun x ↦ F (x, s.1)) p)) X =
        iteratedDeriv 2 (fun Y ↦ foldValue σ (Y, s)) X := by
  obtain ⟨dom₀, φ₀, F₀, sh₀, h₀⟩ := id hc s
  have h' : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ univ}) dom₀ φ₀ F₀ sh₀ := by
    simpa using h₀
  obtain ⟨V, dom, φ, F, sh, -, hyV, -, hch, -, -, -, -⟩ :=
    exists_isBirthChart_near σ isOpen_univ h' isCompact_singleton (subset_univ {y})
      fun _ e ↦ (mem_singleton_iff.1 e).symm ▸ hy.1
  obtain ⟨x, hx, rfl⟩ := (hch.mem_iff y s).1 ⟨hy.1, hyV y rfl⟩
  obtain rfl : x = Pi.single p X := (hch.eq_single_of_isFoldTangent hn inter_subset_left hx
    hy.2.1).trans (congrArg _ ((hch.part_axisDir hn hx).symm.trans hy.2.2))
  have hev : axisRestriction (fun x ↦ F (x, s.1)) p =ᶠ[𝓝 X] fun Y ↦ foldValue σ (Y, s) := by
    filter_upwards [((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).tendsto X).eventually
      (hch.eventually_mem hx)] with Y hY
    have hmem : φ (Pi.single p Y, s.1) ∈ foldPoints σ (Y, s) :=
      ⟨inter_subset_left ((hch.mem_iff _ s).2 ⟨_, hY, rfl⟩),
        hch.isFoldTangent_single hn inter_subset_left hY,
        (hch.part_axisDir hn hY).trans (by simp)⟩
    exact ((hc.foldValue_eq_last hn hmem).trans (hch.last_eq _ hY)).symm
  refine ⟨_, dom, φ, F, sh, hch, inter_subset_left, hx, rfl, hev.deriv_eq, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hev.deriv.deriv_eq

end Chart

variable {T : Type} [TopologicalSpace T]
  {τ : C(T, Plane k (n + 1))}
  (σ : LabelledSimplex (r := 0) (pathStart (markProj τ (Mark k n))) K l) (hn : 1 ≤ n)
  (hc : HasMemberCharts σ.toPBordSimplex p)
  (hall : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers σ s))
include hn hc hall

omit hn hc hall in
/-- The points of the members of the family. -/
theorem mem_union_simplexMembers_iff {s : ExtSimplex l}
    {e : Canon.Bordism.Ambient (k + (n + 1))} :
    e ∈ (simplexMembers σ s).base.union ↔
      e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ σ.toPBordSimplex.M := by
  obtain ⟨e₁, y⟩ := e
  refine mem_union_stableTuple.trans (and_congr_right fun he ↦ ?_)
  obtain rfl : e₁ = 0 := he
  constructor <;> intro h <;> convert h using 0 <;> exact Iff.rfl

/-- **A condition on the data at the marks read on the fold**: it asks the property of the second
derivative at each critical point. -/
theorem forall_isMarkedAt_iff_fold {Q : CriticalData (n + 1) → Prop} (hQs : IsScaleInvariant Q)
    {P : ℝ → Prop}
    (hQ : ∀ {f : (Fin (n + 1) → ℝ) → ℝ} {X : ℝ} {N : Fin (n + 1) → Fin (n + 1) → ℝ}
      {J : CriticalData (n + 1)}, J.IsRegular → ContDiff ℝ 2 f → IsAxisFunction f p →
      LinearIndependent ℝ N → (∀ u w, J.hessian u w =
        fderiv ℝ (fderiv ℝ f) (Pi.single p X) (frameMap N u) (frameMap N w)) →
      J.IsAllowed ((p : ℕ) + 1) → (Q J ↔ P (deriv (deriv (axisRestriction f p)) X))) :
    (∀ s, IsMarkedAt (classCondition k Q hQs) (simplexMembers σ s)) ↔
      ∀ s, ∀ X ∈ foldSet σ.toPBordSimplex s,
        deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) X = 0 →
          P (iteratedDeriv 2 (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) X) := by
  have key : ∀ {s X y}, y ∈ foldPoints σ.toPBordSimplex (X, s) →
      deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) X = 0 →
      ∀ lab, (simplexMembers σ s).label (0, y) = some lab →
        ((classCondition k Q hQs).Good (simplexMembers σ s).base.union (0, y) lab.1.1.2 ↔
          P (iteratedDeriv 2 (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) X)) :=
    fun {s X y} hy hd lab hlab ↦ by
      obtain ⟨M, dom, φ, F, sh, h, hM, hx, rfl, hd₁, hd₂⟩ :=
        exists_isBirthChart_foldPoint hn hc hy
      have ha : HasFrameData (fun J ↦ J.IsAllowed ((p : ℕ) + 1))
          (simplexMembers σ s).base.union (0, φ (Pi.single p X, s.1)) lab.1.1.2 :=
        HasFrameData.mono (fun J hJ ↦ J.isInFiltration_succ.1 hJ) (hall s _ lab hlab)
      rw [← hd₂]
      refine (h.hasFrameData_axis_iff hM hx (fun e ↦ mem_union_simplexMembers_iff σ) (by simp)
        (by rw [Pi.single_eq_same]; exact hd₁.trans hd) ha (Q := Q)
          (P := P (deriv (deriv (axisRestriction (fun x ↦ F (x, s.1)) p)) X))
          fun hJ hN hH hJa ↦ ?_)
      simp only [Pi.single_eq_same] at hH ⊢
      exact hQ hJ ((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)) (h.isAxisFunction s.1) hN hH hJa
  refine ⟨fun hm s X hX hd ↦ ?_, fun hP s e lab hlab ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hX
    have he : ((0, y) : Canon.Bordism.Ambient (k + (n + 1))) ∈
        (simplexMembers σ s).base.union := (mem_union_simplexMembers_iff σ).2 ⟨rfl, hy.1⟩
    exact (key hy hd _ (label_simplexMembers_of_mem σ he)).1
      (hm s _ _ (label_simplexMembers_of_mem σ he))
  · obtain ⟨he₀, hM⟩ := (mem_union_simplexMembers_iff σ).1
      ((isTangFamily_simplexMembers σ).mem_union hlab)
    obtain ⟨e₁, y⟩ := e
    obtain rfl : e₁ = 0 := he₀
    by_cases hor : ∀ v ∈ verticalSpace σ.toPBordSimplex.M ((0 : Fin 0 → ℝ), y, s),
        v.2 (Fin.last (k + n)) = 0
    · have hf : y ∈ foldPoints σ.toPBordSimplex (y (axisDir k n), s) :=
        ⟨hM, fun v hv w hw ↦ by rw [hor v hv, hor w hw, mul_zero, mul_zero], rfl⟩
      obtain ⟨M', dom, φ, F, sh, h, hM', hx, hφ, hd₁, -⟩ :=
        exists_isBirthChart_foldPoint hn hc hf
      have hd : deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) (y (axisDir k n)) = 0 := by
        have hFd := (h.contDiff_height.comp (contDiff_id.prodMk contDiff_const :
          ContDiff ℝ ∞ fun x ↦ (x, s.1))).differentiable (by simp)
        obtain ⟨v, hv, ev⟩ : fderiv ℝ (fun x ↦ φ (x, s.1)) (Pi.single p (y (axisDir k n)))
            (Pi.single p 1) ∈ verticalCoords σ.toPBordSimplex.M
              ((0 : Fin 0 → ℝ), φ (Pi.single p (y (axisDir k n)), s.1), s) := by
          rw [h.verticalCoords_eq_range hM' hx]
          exact ⟨_, rfl⟩
        rw [hφ] at hv
        have := hor v hv
        rw [show v.2 = _ from ev, h.fderiv_coord hx _ (fun x hx ↦ h.last_eq _ hx),
          (h.isAxisFunction s.1).fderiv_single hFd] at this
        rw [← hd₁]
        simpa using this
      exact (key hf hd lab hlab).2 (hP s _ ⟨y, hf⟩ hd)
    · exact isGoodOffHorizontal_classCondition Q hQs
        (K := Opposite.op fun i ↦ SimplexCategory.mk (K i))
        (L := Opposite.op (SimplexCategory.mk l)) σ y s (fun hp ↦ hor hp.2) lab hlab

/-- **The middle of the step**: no degenerate critical point on the fold. -/
theorem forall_isMarkedAt_middle_iff :
    (∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1)) (simplexMembers σ s)) ↔
      ∀ s, ∀ X ∈ foldSet σ.toPBordSimplex s,
        deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) X = 0 →
          iteratedDeriv 2 (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) X ≠ 0 :=
  forall_isMarkedAt_iff_fold σ hn hc hall (isScaleInvariant_isBeforeBirths _) (P := (· ≠ 0))
    fun hJ hf hfold hN hH ha ↦ isBeforeBirths_iff_axis hJ hf hfold hN hH ha

variable (hstar : ∀ s, IsStarAt σ.toPBordSimplex s)
include hstar

/-- **The earlier step**, for stars: no critical point on the fold. -/
theorem forall_isMarkedAt_old_iff :
    (∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers σ s)) ↔
      ∀ s, ∀ X ∈ foldSet σ.toPBordSimplex s,
        deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) X ≠ 0 := by
  refine (forall_isMarkedAt_iff_fold σ hn hc hall (isScaleInvariant_isInFiltration _)
    (P := (0 < ·)) fun hJ hf hfold hN hH ha ↦ (CriticalData.isInFiltration_succ _).trans
      (isAllowed_iff_axis hJ hf hfold hN hH ha)).trans ?_
  exact ⟨fun h s ↦ hc.deriv_ne_zero_of_minima hn (hstar s) (h s),
    fun h s X hX hd ↦ absurd hd (h s X hX)⟩

/-- **The new families of the middle**, for stars: every member descends. -/
theorem new_middle_iff :
    ((∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1)) (simplexMembers σ s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers σ s)) ↔
      ∀ s, ∃ X ∈ foldSet σ.toPBordSimplex s,
        deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) X < 0 := by
  rw [forall_isMarkedAt_middle_iff σ hn hc hall,
    forall_isMarkedAt_old_iff σ hn hc hall hstar]
  exact hc.forall_exists_deriv_neg_iff hn hstar

end TangleGeneral.Higher
