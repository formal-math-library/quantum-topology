import Canon.CobordismGeneral.Generation.Proofs.Classes.NegativeSubspace
import Canon.TangleGeneral.Generation.Proofs.BirthPath
import Canon.TangleGeneral.Higher.Proofs.Members.BasisMarks
import Canon.TangleGeneral.Higher.Proofs.Members.CriticalPoints
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.BendProfile
import Canon.TangleGeneral.Higher.Proofs.Pairs.Cells
import Canon.TangleGeneral.Higher.Proofs.Pairs.Flattened

/-!
# The bend of the long boxes

A family of birth members over the planes through the axes of the rows, whose profile moves along
an edge of parameters, gives a map of the long box times the parameters and the edge into marked
tangles.  Over the end of the edge it has no critical point.
Over the start it has one whose Hessian is negative in the directions up to the axis, and over
neither end one at which it is not positive there and has a kernel.  This needs nothing of the
marks, which may move with the parameter, and holds for both chiralities.

## Main definitions

* `TangleGeneral.Higher.bendMap`: the map of the bend.

## Main results

* `TangleGeneral.Higher.bend_mem_of_finish`: **over the end it is in every class.**
* `TangleGeneral.Higher.not_mem_bend_start`: **over the start it is not in a class below the
  index after the axis.**
* `TangleGeneral.Higher.not_mem_bend_middle`: **over neither end it is not in a class before
  the births at the axis.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex)
open TangleGeneral.Continuous (constMark markedSub markedTangles movingValue simplexMembers)
open TangleGeneral.Labels (baseMap ofTang)
open TangleGeneral.Generation (pathEnds edgeTime edgeTime_const contDiff_edgeTime)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-! ### The signs of the Hessian at an axis point -/

section Signs

variable {n : ℕ} {p : Fin (n + 1)}

/-- The coordinates up to an axis among all. -/
def upToAxis (p : Fin (n + 1)) : (Fin ((p : ℕ) + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.pi fun b ↦
    if hb : (b : ℕ) < (p : ℕ) + 1 then LinearMap.proj ⟨b, hb⟩ else 0

/-- They are injective. -/
theorem injective_upToAxis : Function.Injective (upToAxis p) := fun x y h ↦ funext fun a ↦ by
  have e := congrFun h (a.castLE p.isLt)
  have ha : ((a.castLE p.isLt : Fin (n + 1)) : ℕ) < (p : ℕ) + 1 := a.2
  simp only [upToAxis, LinearMap.pi_apply, dif_pos ha] at e
  exact e

/-- Beyond the axis they vanish. -/
theorem upToAxis_eq_zero (x : Fin ((p : ℕ) + 1) → ℝ) {b : Fin (n + 1)} (hb : p < b) :
    upToAxis p x b = 0 := by
  simp [upToAxis, hb.not_ge]

/-- **Up to the axis a form of signed squares with a second derivative which is not positive is
not positive**, and negative where that derivative is. -/
theorem axisHessian_upToAxis {d : ℝ} (hd : d ≤ 0) (x : Fin ((p : ℕ) + 1) → ℝ) :
    let y := upToAxis p x
    (y p * y p * d + ∑ i, 2 * axisSign p i * y i * y i ≤ 0) ∧
      (d < 0 → x ≠ 0 → y p * y p * d + ∑ i, 2 * axisSign p i * y i * y i < 0) := by
  intro y
  have hterm : ∀ i, 2 * axisSign p i * y i * y i ≤ 0 := fun i ↦ by
    rcases lt_trichotomy i p with h | rfl | h
    · simp only [axisSign, if_pos h]
      nlinarith [mul_self_nonneg (y i)]
    · simp [axisSign_self]
    · simp [y, upToAxis_eq_zero x h]
  have hsq := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg (y p)) hd
  refine ⟨add_nonpos hsq (Finset.sum_nonpos fun i _ ↦ hterm i), fun hd' hx ↦ ?_⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 ((map_ne_zero_iff _ injective_upToAxis).2 hx)
  change y b ≠ 0 at hb
  rcases lt_trichotomy b p with h | rfl | h
  · refine add_neg_of_nonpos_of_neg hsq (Finset.sum_neg' (fun i _ ↦ hterm i)
      ⟨b, Finset.mem_univ b, ?_⟩)
    simp only [axisSign, if_pos h]
    nlinarith [mul_self_pos.2 hb]
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (mul_self_pos.2 hb) hd')
      (Finset.sum_nonpos fun i _ ↦ hterm i)
  · exact absurd (upToAxis_eq_zero x h) hb

/-- **With a kernel and a subspace of dimension `i` where the Hessian is not positive data are
not before the births of index `i`.** -/
theorem not_isBeforeBirths_of_kernel {i : ℕ} {J : CriticalData n} (hJ : J.IsRegular)
    {f : (Fin i → ℝ) →ₗ[ℝ] Fin n → ℝ} (hf : Function.Injective f)
    (hle : ∀ x, J.hessian (f x) (f x) ≤ 0) {v : Fin n → ℝ} (hv : v ≠ 0)
    (hker : ∀ w, J.hessian v w = 0) : ¬ J.IsBeforeBirths i := by
  rintro (⟨a, -, -, P, hP, hpos, -⟩ | ⟨a, ha, hb⟩)
  · by_cases hPv : P v = 0
    · exact (hpos v hPv hv).ne' (hker v)
    · have h := hker (P v)
      have e := (hP.orth v v).2
      rw [hJ.hessian_eq, sub_dotProduct, ← hJ.hessian_eq, ← hJ.hessian_eq, h, zero_sub,
        neg_eq_zero] at e
      exact (hP.neg v hPv).ne e
  · exact absurd (hb.le_succ_of_nonpos hf hle) (not_le.2 ha)

end Signs

/-! ### The Hessian of a member in a class at an axis point -/

variable {k m : ℕ}

namespace Member

variable {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M M' : Member k (m + 1) L.unop.len} {p : Fin (m + 2)}
  {μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ} {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
  {A : (Fin (m + 2) → ℝ) →L[ℝ] (Fin (m + 2) → ℝ)}

/-- **At an axis point in the box a class which holds there has data with the Hessian of the
signed squares and of the profile**, with any marks. -/
theorem exists_axis_data_of_good (hI : M.sheet.IsPlaced I)
    (g : C(ExtSimplex L.unop.len, Mark k (m + 1)))
    (Q : CriticalData (m + 2) → Prop) (hμ : ContDiff ℝ ∞ μ)
    (hheight : M'.height = birthHeight p μ) (hA : Function.Surjective A)
    {s : ExtSimplex L.unop.len} (hpath : ∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1))
    {X : ℝ} (hbox : (M'.sheet.path (Pi.single p X, s.1), s) ∈ boxFamily I)
    (hd : deriv (fun t ↦ μ (t, s.1)) X = 0)
    (h : ∀ z, (simplexMembers (movingValue g (((ofTang 0 k (m + 2)).app d).app L
          (M.sheet.tangle hI))) s).label
          ((0 : ℕ → ℝ), M'.sheet.path (Pi.single p X, s.1)) = some z →
      HasFrameData Q (simplexMembers (movingValue g (((ofTang 0 k (m + 2)).app d).app L
          (M.sheet.tangle hI))) s).base.union
          ((0 : ℕ → ℝ), M'.sheet.path (Pi.single p X, s.1)) z.1.1.2) :
    ∃ (J : CriticalData (m + 2)) (T : (Fin (m + 2) → ℝ) ≃ₗ[ℝ] (Fin (m + 2) → ℝ)),
      J.IsRegular ∧ Q J ∧ ∀ u u', J.hessian u u' =
        T u p * T u' p * deriv (deriv fun t ↦ μ (t, s.1)) X +
          ∑ i, 2 * axisSign p i * T u i * T u' i := by
  have h0 : M.slope (A (Pi.single p X), s.1) = 0 :=
    (Member.slope_basis_eq_zero_iff hpath hA _).2
      ((M'.slope_eq_zero_iff_axis hμ hheight _ _).2
        ⟨by rw [Pi.single_eq_same], by rwa [Pi.single_eq_same]⟩)
  obtain ⟨w, U, x, f, c, -, hU, hx, hf, hc, hcrit, hJ⟩ :=
    exists_data_of_good hI g Q (τ := A (Pi.single p X)) (s := s) (by rwa [hpath]) h0
      (by rwa [hpath])
  have hU' : ∀ y ∈ U, ∃ τ, coordVector (k := k) y = M'.point (τ, s.1) := fun y hy ↦ by
    obtain ⟨τ', hτ'⟩ := hU y hy
    obtain ⟨τ, rfl⟩ := hA τ'
    exact ⟨τ, hτ'.trans (hpath τ)⟩
  obtain ⟨X', T, hx', -, -, hH, -⟩ :=
    exists_axis_criticalData_birth hμ hheight s hU' hf hc hcrit (readLabels w f)
  obtain rfl : X' = X := by
    have e := congrArg (fun q ↦ M'.along s.1 (horizontal k (m + 1) q) p)
      (hx'.symm.trans (hx.trans (hpath (Pi.single p X))))
    simpa only [M'.along_point, Pi.single_eq_same] using
      (e.trans (congrArg (fun τ ↦ τ p) (M'.along_point (Pi.single p X) s)))
  exact ⟨_, T, Generation.isRegular_criticalData hc.contDiffAt_snd _, hJ, hH⟩

end Member

/-! ### The map -/

variable {S : SSet.{0}}

/-- The time of the bend at a simplex of parameters and of the edge. -/
def bendTime {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L) :
    (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  edgeTime L.unop (SSet.stdSimplex.objEquiv y.2)

/-- It is in the unit interval. -/
theorem bendTime_mem {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (σ : Fin (L.unop.len + 1) → ℝ) : bendTime y σ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Over a vertex of the edge it is that vertex. -/
theorem bendTime_of_const {L : SimplexCategoryᵒᵖ} {y : (S ⊗ Δ[1] : SSet.{0}).obj L} {e : Fin 2}
    (he : ∀ j, SSet.stdSimplex.asOrderHom y.2 j = e) (s : ExtSimplex L.unop.len) :
    bendTime y s.1 = ((e : ℕ) : ℝ) := by
  rw [bendTime, show SSet.stdSimplex.objEquiv y.2 = SimplexCategory.const L.unop ⦋1⦌ e from
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext he)), edgeTime_const]

variable (E : MemberFamily k (m + 1) (S ⊗ Δ[1])) {p : Fin (m + 2)} {c : Bool}
  (hE : ∀ {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L),
    (E.member y).IsFlatBirth p (pairAxisProfile c (bendTime y)))

include hE

/-- **The members of the bend are placed over the faces of the long box.** -/
theorem isPlacedOver_longIntervals {X : Local.Diagram (k + (m + 2))}
    (ρ : X ⟶ HigherCat.representable.{0} (cubeIndex (k + m + 2))) :
    E.IsPlacedOver (fun l ↦ longIntervals (k + m) l) ρ := fun _ y ↦
  (hE y).isPlaced_sheet (contDiff_pairAxisProfile c (contDiff_edgeTime _ _))
    (isPairPlaced_longIntervals _ c (bendTime_mem y))

/-- **The bend of the long boxes**, with a mark. -/
def bendMap (v : Mark k (m + 1)) :
    HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶
      markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)) :=
  E.toTang (fun f i ↦ longIntervals_spatial f i)
      (isPlacedOver_longIntervals E hE (𝟙 _)) ≫
    constMark k (m + 2) v

variable (v : Mark k (m + 1))

/-- **The zeros of the slopes of the bend** are on the axes over the critical points of the
profile, in the box of the face. -/
theorem exists_of_slope_eq_zero {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L)
    {K : Fin (k + m + 2) → SimplexCategory} (g : K ⟶ cubeIndex (k + m + 2))
    {τ : Fin (m + 2) → ℝ} {s : ExtSimplex L.unop.len}
    (hbox : ((E.member y).sheet.path (τ, s.1), s) ∈
      boxFamily fun i ↦ (longIntervals (k + m) L.unop.len i).reindex (g i).toOrderHom)
    (h0 : (E.member y).slope (τ, s.1) = 0) :
    ∃ X, deriv (fun t ↦ pairAxisProfile c (bendTime y) (t, s.1)) X = 0 ∧
      Generation.GraphInBox (m := k + m)
        (fun i ↦ (longIntervals (k + m) L.unop.len i).reindex (g i).toOrderHom) s X
        (pairAxisProfile c (bendTime y) (X, s.1)) := by
  have hμ := contDiff_pairAxisProfile c
    (contDiff_edgeTime L.unop (SSet.stdSimplex.objEquiv y.2))
  obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ := (hE y).exists_aligned hμ s
  obtain ⟨τ, rfl⟩ := hA τ
  rw [hpath] at hbox
  obtain ⟨-, hd, hg⟩ := Member.graphInBox_of_slope_eq_zero hμ hp hf hh hbox
    ((Member.slope_basis_eq_zero_iff hpath hA τ).1 h0)
  exact ⟨_, hd, hg⟩

/-- **Over the end of the edge the bend has every class of data** with any marks, on every
face. -/
theorem bend_mem_of_finish {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (S ⊗ Δ[1])).obj K).obj L)
    (hz : ∀ j, SSet.stdSimplex.asOrderHom z.2.2 j = 1)
    (g : C(ExtSimplex L.unop.len, Mark k (m + 1)))
    (Q : CriticalData (m + 2) → Prop) (hQ : IsScaleInvariant Q) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (m + 2))).Mem
      (K := K) (l := L) (movingValue g (((ofTang 0 k (m + 2)).app K).app L
        ((E.member z.2).sheet.tangle (isPlacedOver_longIntervals E hE (𝟙 _) z.1 z.2)))) := by
  refine Member.movingValue_mem_of_slope_ne_zero _ g Q hQ fun τ s hbox h0 ↦ ?_
  obtain ⟨X, hd, -⟩ := exists_of_slope_eq_zero E hE z.2 z.1.down hbox h0
  exact pairAxisProfile_finish (by simpa using bendTime_of_const hz s) X hd

/-- The data in a class over a critical point of the profile of the bend on the whole box. -/
theorem exists_axis_data_bend {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (g : C(ExtSimplex L.unop.len, Mark k (m + 1)))
    (Q : CriticalData (m + 2) → Prop) (hQ : IsScaleInvariant Q)
    (h : (markedSub (classCondition k Q hQ) (baseMap 0 k (m + 2))).Mem
      (K := op (cubeIndex (k + m + 2))) (l := L)
      (movingValue g (((ofTang 0 k (m + 2)).app (op (cubeIndex (k + m + 2)))).app L
        ((E.member y).sheet.tangle
          (isPlacedOver_longIntervals E hE (𝟙 _) (ULift.up (𝟙 _)) y)))))
    {s : ExtSimplex L.unop.len} {X : ℝ}
    (hd : deriv (fun t ↦ pairAxisProfile c (bendTime y) (t, s.1)) X = 0) :
    ∃ (J : CriticalData (m + 2)) (T : (Fin (m + 2) → ℝ) ≃ₗ[ℝ] (Fin (m + 2) → ℝ)),
      J.IsRegular ∧ Q J ∧ ∀ u u', J.hessian u u' =
        T u p * T u' p * deriv (deriv fun t ↦ pairAxisProfile c (bendTime y) (t, s.1)) X +
          ∑ i, 2 * axisSign p i * T u i * T u' i := by
  have hμ := contDiff_pairAxisProfile c
    (contDiff_edgeTime L.unop (SSet.stdSimplex.objEquiv y.2))
  obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ := (hE y).exists_aligned hμ s
  exact Member.exists_axis_data_of_good _ g Q hμ hh hA hpath
    (Member.axis_mem_longBox hp hf hh (bendTime_mem y) s hd) hd fun z hz ↦ h s _ z hz

/-- **Over the start of the edge the bend is in no class below the index after the axis**, with
any marks. -/
theorem not_mem_bend_start {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (hy : ∀ j, SSet.stdSimplex.asOrderHom y.2 j = 0)
    (g : C(ExtSimplex L.unop.len, Mark k (m + 1)))
    (Q : CriticalData (m + 2) → Prop) (hQ : IsScaleInvariant Q)
    (hQp : ∀ J, Q J → J.IsInFiltration ((p : ℕ) + 1)) :
    ¬ (markedSub (classCondition k Q hQ) (baseMap 0 k (m + 2))).Mem
      (K := op (cubeIndex (k + m + 2))) (l := L)
      (movingValue g (((ofTang 0 k (m + 2)).app (op (cubeIndex (k + m + 2)))).app L
        ((E.member y).sheet.tangle
          (isPlacedOver_longIntervals E hE (𝟙 _) (ULift.up (𝟙 _)) y)))) := by
  intro h
  let s : ExtSimplex L.unop.len := ⟨Pi.single 0 1, by simp⟩
  obtain ⟨hd, hd'⟩ := pairAxisProfile_start (c := c) (T := bendTime y) (σ := s.1)
    (by simpa using bendTime_of_const hy s)
  obtain ⟨J, T, -, hJ, hH⟩ := exists_axis_data_bend E hE y g Q hQ h hd
  refine CriticalData.not_isInFiltration_of_neg (f := T.symm.toLinearMap ∘ₗ upToAxis p)
    (T.symm.injective.comp injective_upToAxis) (fun x hx ↦ ?_) (hQp J hJ)
  rw [hH]
  simpa using (axisHessian_upToAxis hd'.le x).2 hd' hx

/-- **Over neither end the bend is in no class before the births at the axis**, with any
marks. -/
theorem not_mem_bend_middle {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (hy : y ∉ (pathEnds S).obj L)
    (g : C(ExtSimplex L.unop.len, Mark k (m + 1)))
    (Q : CriticalData (m + 2) → Prop) (hQ : IsScaleInvariant Q)
    (hQp : ∀ J, Q J → J.IsBeforeBirths ((p : ℕ) + 1)) :
    ¬ (markedSub (classCondition k Q hQ) (baseMap 0 k (m + 2))).Mem
      (K := op (cubeIndex (k + m + 2))) (l := L)
      (movingValue g (((ofTang 0 k (m + 2)).app (op (cubeIndex (k + m + 2)))).app L
        ((E.member y).sheet.tangle
          (isPlacedOver_longIntervals E hE (𝟙 _) (ULift.up (𝟙 _)) y)))) := by
  intro h
  rw [Generation.BirthPath.mem_pathEnds_iff, not_exists] at hy
  have hsurj : ∀ e, ∃ i, SSet.stdSimplex.asOrderHom y.2 i = e := fun e ↦ by
    by_contra he
    refine hy (1 - e) fun i ↦ ?_
    have hi := not_exists.1 he i
    revert hi
    generalize SSet.stdSimplex.asOrderHom y.2 i = x
    fin_cases x <;> fin_cases e <;> simp
  obtain ⟨i, hi⟩ := hsurj 0
  obtain ⟨j, hj⟩ := hsurj 1
  obtain ⟨s, hs⟩ := Generation.BirthPath.exists_edgeTime_eq_half
    (φ := SSet.stdSimplex.objEquiv y.2) hi hj
  obtain ⟨hd, hd', -⟩ := pairAxisProfile_middle (c := c) (T := bendTime y) (σ := s.1) hs
  obtain ⟨J, T, hreg, hJ, hH⟩ := exists_axis_data_bend E hE y g Q hQ h hd
  refine not_isBeforeBirths_of_kernel hreg (f := T.symm.toLinearMap ∘ₗ upToAxis p)
    (T.symm.injective.comp injective_upToAxis) (fun x ↦ ?_) (v := T.symm (Pi.single p 1))
    ((map_ne_zero_iff _ T.symm.injective).2 (by simp)) (fun u ↦ ?_) (hQp J hJ)
  · rw [hH, hd']
    simpa using (axisHessian_upToAxis (p := p) le_rfl x).1
  · rw [hH, hd', mul_zero, zero_add, T.apply_symm_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i p with rfl | hi
    · simp [axisSign_self]
    · simp [Pi.single_eq_of_ne hi]

/-! ### With a constant mark -/

/-- **Over the start of the edge the bend is in no class below the index after the axis.** -/
theorem not_mem_bendMap_start {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (hy : ∀ j, SSet.stdSimplex.asOrderHom y.2 j = 0)
    (Q : CriticalData (m + 2) → Prop) (hQ : IsScaleInvariant Q)
    (hQp : ∀ J, Q J → J.IsInFiltration ((p : ℕ) + 1)) :
    ¬ (markedSub (classCondition k Q hQ) (baseMap 0 k (m + 2))).Mem
      (((bendMap E hE v).app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), y)) :=
  not_mem_bend_start E hE y hy (ContinuousMap.const _ v) Q hQ hQp

end TangleGeneral.Higher
