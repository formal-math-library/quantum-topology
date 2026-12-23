import Canon.TangleGeneral.Higher.Proofs.Meets.LinearMove
import Canon.TangleGeneral.Higher.Proofs.Members.CriticalPoints

/-!
# Members with linearly moved points

When at each parameter the points of a member are the images of those of another by an invertible
linear map of the coordinates, the horizontal points in the boxes coming from points in the boxes,
near such a point the first member is the image of the second.  So its tangle with moving marks
meets a class of data as soon as at each point the class asks of the image what the class of the
second asks of the point, whatever the turns: off the horizontal points it asks nothing.

## Main results

* `TangleGeneral.Higher.Member.tangle_movingMark_mem_of_linearImage`: **classes of linear images.**
* `TangleGeneral.Higher.Member.tangle_movingMark_mem_classCondition_of_linearImage`: classes kept
  when the last time stays.
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap ofTang)
open scoped Topology Matrix

noncomputable section

namespace TangleGeneral.Higher.Member

variable {k n : ℕ} {d d' : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M M' : Member k n L.unop.len} {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
  {J : ∀ i, IntSimplex (d'.unop i).len L.unop.len} {V : Type} [TopologicalSpace V]
  (hI : M.sheet.IsPlaced I) (hJ : M'.sheet.IsPlaced J)
  {B : ExtSimplex L.unop.len → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  (hu : ∀ s, IsUnit (B s))
  (hpath : ∀ τ (s : ExtSimplex L.unop.len),
    M'.sheet.path (τ, s.1) = B s (M.sheet.path (τ, s.1)))
  (hbox : ∀ τ (s : ExtSimplex L.unop.len), (M'.sheet.path (τ, s.1), s) ∈ boxFamily J →
    (M.sheet.path (τ, s.1), s) ∈ boxFamily I ∨ M'.slope (τ, s.1) ≠ 0)

include hu hpath hbox

omit hbox in
/-- **Near a point of the image over one in the box the tangles are carried into each other.** -/
theorem eventually_mem_union_iff_of_linearImage (v : C(ExtSimplex L.unop.len, V))
    (v' : C(ExtSimplex L.unop.len, Mark k n)) {s : ExtSimplex L.unop.len}
    {e : Canon.Bordism.Ambient (k + (n + 1))} (hebox : (e.2, s) ∈ boxFamily J)
    {τ : Fin (n + 1) → ℝ} (hτ : e.2 = M'.sheet.path (τ, s.1))
    (hI₀ : (M.sheet.path (τ, s.1), s) ∈ boxFamily I) :
    ∀ᶠ y in 𝓝 e,
      y ∈ linearPointTime (LinearMap.toMatrix' (B s).toLinearMap) 0 '' (simplexMembers
        (movingValue v (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI)) :
          LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) V))
            (fun i ↦ (d.unop i).len) L.unop.len) s).base.union ↔
      y ∈ (simplexMembers
        (movingValue v' (((ofTang 0 k (n + 1)).app d').app L (M'.sheet.tangle hJ)) :
          LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))
            (fun i ↦ (d'.unop i).len) L.unop.len) s).base.union := by
  let ρ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
    movingValue v (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI))
  let C := LinearMap.toMatrix' (B s).toLinearMap
  have hC : ∀ y, C *ᵥ y = B s y := fun y ↦ LinearMap.toMatrix'_mulVec _ y
  have hforth : ∀ y, Ring.inverse (B s) (B s y) = y := fun y ↦
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu s)) y
  have hfib : ∀ {y : Canon.Bordism.Ambient (k + (n + 1))}, y.1 = 0 →
      ∀ τ', y.2 = M.sheet.path (τ', s.1) → (M.sheet.path (τ', s.1), s) ∈ boxFamily I →
        y ∈ (simplexMembers ρ s).base.union := fun {y} hy₁ τ' hy hyb ↦
    mem_union_stableTuple.2 ⟨hy₁, (Higher.Sheet.mem_carrier_iff _).2
      ⟨show (y.2, s) ∈ boxFamily I from hy ▸ hyb, τ', hy⟩⟩
  have hJo : ∀ᶠ y in 𝓝 e, toEuclid (k + (n + 1)) y ∈
      {u | ((fun i ↦ u (Sum.inr i)), s) ∈ boxFamily J} :=
    (toEuclid (k + (n + 1))).continuous.continuousAt.eventually
      ((isOpen_setOf_mem_boxFamily 0 J s).mem_nhds hebox)
  have hIo : ∀ᶠ y in 𝓝 e, (Ring.inverse (B s) y.2, s) ∈ boxFamily I := by
    have hc : Continuous fun y : Canon.Bordism.Ambient (k + (n + 1)) ↦
        toEuclid (k + (n + 1)) (y.1, Ring.inverse (B s) y.2) :=
      (toEuclid (k + (n + 1))).continuous.comp
        (continuous_fst.prodMk ((Ring.inverse (B s)).continuous.comp continuous_snd))
    refine hc.continuousAt.eventually ((isOpen_setOf_mem_boxFamily 0 I s).mem_nhds ?_)
    show (Ring.inverse (B s) e.2, s) ∈ boxFamily I
    rw [hτ, hpath, hforth]
    exact hI₀
  filter_upwards [hJo, hIo] with y hy hyI
  constructor
  · rintro ⟨y₀, hy₀, rfl⟩
    obtain ⟨h₁, h₂⟩ := mem_union_stableTuple.1 hy₀
    obtain ⟨-, τ', hτ'⟩ := (Higher.Sheet.mem_carrier_iff _).1 h₂
    change y₀.2 = M.sheet.path (τ', s.1) at hτ'
    refine mem_union_stableTuple.2 ⟨h₁, (Higher.Sheet.mem_carrier_iff _).2 ⟨hy, τ', ?_⟩⟩
    show C *ᵥ y₀.2 + 0 = M'.sheet.path (τ', s.1)
    rw [add_zero, hC, hτ', hpath]
  · intro hy'
    obtain ⟨h₁, h₂⟩ := mem_union_stableTuple.1 hy'
    obtain ⟨hyb, τ', hτ'⟩ := (Higher.Sheet.mem_carrier_iff _).1 h₂
    change y.2 = M'.sheet.path (τ', s.1) at hτ'
    refine ⟨(y.1, M.sheet.path (τ', s.1)), hfib h₁ τ' rfl (hforth (M.sheet.path (τ', s.1)) ▸
        hpath τ' s ▸ hτ' ▸ hyI),
      Prod.ext rfl ?_⟩
    show C *ᵥ M.sheet.path (τ', s.1) + 0 = y.2
    rw [add_zero, hC, ← hpath, hτ']

/-- **Classes of linear images**, one point at a time. -/
theorem tangle_movingMark_mem_of_linearImage (v : C(ExtSimplex L.unop.len, V))
    (v' : C(ExtSimplex L.unop.len, Mark k n)) {G₀ : MarkCondition k (n + 1) V}
    {Q : CobordismGeneral.CriticalData (n + 1) → Prop} {hQ : IsScaleInvariant Q}
    (hG : ∀ (s : ExtSimplex L.unop.len) U e, G₀.Good U e (v s) →
      HasFrameData Q (linearPointTime (LinearMap.toMatrix' (B s).toLinearMap) 0 '' U)
        (linearPointTime (LinearMap.toMatrix' (B s).toLinearMap) 0 e) (v' s))
    (hM : (markedSub G₀ (baseMap 0 k (n + 1))).Mem (K := d) (l := L)
      (movingValue v (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI)))) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem (K := d') (l := L)
      (movingValue v' (((ofTang 0 k (n + 1)).app d').app L (M'.sheet.tangle hJ))) := by
  intro s e z hz
  let ρ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
    movingValue v (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI))
  let ν : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))
      (fun i ↦ (d'.unop i).len) L.unop.len :=
    movingValue v' (((ofTang 0 k (n + 1)).app d').app L (M'.sheet.tangle hJ))
  let C := LinearMap.toMatrix' (B s).toLinearMap
  have hC : ∀ y, C *ᵥ y = B s y := fun y ↦ LinearMap.toMatrix'_mulVec _ y
  have he : e ∈ (simplexMembers ν s).base.union :=
    (isTangFamily_simplexMembers ν).mem_union hz
  obtain ⟨he₁, heM⟩ := mem_union_stableTuple.1 he
  obtain ⟨hebox, τ, hτ⟩ := (Higher.Sheet.mem_carrier_iff _).1 heM
  change e.2 = M'.sheet.path (τ, s.1) at hτ
  let e₀ : Canon.Bordism.Ambient (k + (n + 1)) := (e.1, M.sheet.path (τ, s.1))
  have hbox' : (M'.sheet.path (τ, s.1), s) ∈ boxFamily J := hτ ▸ hebox
  obtain hI₀ | h0 := hbox τ s hbox'
  swap
  · refine hasFrameData_of_not_horizontal ν he (fun hh ↦ h0 ?_) Q _
    rw [hτ] at hh
    exact (M'.verticalSpace_horizontal_iff hJ hbox').1 hh
  have he₀ : e₀ ∈ (simplexMembers ρ s).base.union :=
    mem_union_stableTuple.2 ⟨he₁, (Higher.Sheet.mem_carrier_iff _).2 ⟨hI₀, τ, rfl⟩⟩
  have hgood := hG s _ e₀ (hM s e₀ _ (label_simplexMembers_of_mem ρ he₀))
  have hCe : linearPointTime C 0 e₀ = e :=
    Prod.ext rfl (show C *ᵥ M.sheet.path (τ, s.1) + 0 = e.2 by rw [add_zero, hC, ← hpath, hτ])
  rw [label_simplexMembers_of_mem ν he] at hz
  obtain rfl := Option.some_injective _ hz
  rw [hCe] at hgood
  show HasFrameData Q _ e (v' s)
  exact hgood.congr_nhds
    (eventually_mem_union_iff_of_linearImage hI hJ hu hpath v v' hebox hτ hI₀)

/-- **A class of scale invariant data holds of linear images** keeping the last time, with the
marks carried. -/
theorem tangle_movingMark_mem_classCondition_of_linearImage
    {Q : CobordismGeneral.CriticalData (n + 1) → Prop} {hQ : IsScaleInvariant Q}
    (hlast : ∀ s y, B s y (Fin.natAdd k (Fin.last n)) = y (Fin.natAdd k (Fin.last n)))
    (v v' : C(ExtSimplex L.unop.len, Mark k n))
    (hv : ∀ s, v' s = (markTwistAction k n).act (timesEuclid (B s)) (v s))
    (hM : (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem (K := d) (l := L)
      (movingValue v (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI)))) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem (K := d') (l := L)
      (movingValue v' (((ofTang 0 k (n + 1)).app d').app L (M'.sheet.tangle hJ))) :=
  tangle_movingMark_mem_of_linearImage hI hJ hu hpath hbox v v'
    (fun s U e h ↦ (hv s).symm ▸ good_classCondition_linearPointTime (hu s) (hlast s) U e (v s) h)
    hM

end TangleGeneral.Higher.Member
