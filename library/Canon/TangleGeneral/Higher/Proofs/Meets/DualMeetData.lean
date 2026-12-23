import Canon.TangleGeneral.Higher.Proofs.Birth.DualEndBound
import Canon.TangleGeneral.Higher.Proofs.Birth.DualValueData
import Canon.TangleGeneral.Higher.Proofs.Meets.EndAllowed
import Canon.TangleGeneral.Higher.Proofs.Meets.EndCorners
import Canon.TangleGeneral.Higher.Proofs.Meets.SlopeMatrixRows

/-!
# The data along the axes of moves to the chosen maps of a meet

For moves of framings whose factors at the start are one more than values which the margins allow
and which end at the models of the chosen maps of a meet, the graphs with moving values have their
data along the axes in the class of the slopes of the meet, when the second derivatives of the
profiles in the box stay below the bound of the margins and this, in the coordinates before the
map, below the bound of the cone times the factor at the end.

## Main results

* `TangleGeneral.Higher.IsMeetEndAt.isSlopeForm_endModel`: the models at the ends allow them.
* `TangleGeneral.Higher.IsMeetEndAt.exists_hasMemberAxisData`: **the data along the axes.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismGeneral.Generation (rowDir)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {a₀ : ι} (hp : (p : ℕ) ≤ m)
  (ha₀ : g a₀ = 1) {L : SimplexCategoryᵒᵖ} {D : DualEnds k (m + 1) (p : ℕ) L.unop.len}
  {z : (meetFrameSet p g : SSet.{0}).obj L} {s : ExtSimplex L.unop.len}

include hp in
/-- **At the ends at the chosen maps the slopes allow the models at the ends** with second
derivatives along the axis above minus the bound of the cone times the factor, in the coordinates
before the map. -/
theorem IsMeetEndAt.isSlopeForm_endModel (he : IsMeetEndAt ⟨a₀, ha₀⟩ D z s)
    (h : IsDualEnds (fun a ↦ slopeMatrix p (g a)) a₀ D) {τ : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hc1 : DualEnds.rowClock τ s.1 = 1) {c : ℝ}
    (hc : -(meetConeBound * D.endFactor s.1) ≤
      c * axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1)) ^ 2) (b : ι) :
    let F := D.fieldsAt τ (fun a ↦ slopeMatrix p (g a)) a₀
    let r := F.readSlopes (fun a ↦ slopeMatrix p (g a)) s.1 a₀ (Fin.last (p : ℕ))
    IsSlopeForm (F.readSlopes (fun a ↦ slopeMatrix p (g a)) s.1 b) (F.readRows s.1)
      (D.endFactor s.1 • birthModelForm (D.endScale s.1) (F.readRows s.1)
          (dualRow (F.readRows s.1) (Fin.last (p : ℕ))) + c • vecMulVec r r) := by
  have hε : ((3 : ℝ) * ((m : ℝ) + 2))⁻¹ ≤ meetConeBound :=
    (inv_le_one_of_one_le₀ (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).trans
      (by norm_num [meetConeBound])
  rw [he.scale]
  exact h.isSlopeForm_meetEnd hp ⟨a₀, ha₀⟩ (smoothPoint z s).2 (by simp [ha₀]) hc1 he.framing
    he.product (b := b) (a := b) rfl (by positivity) hε (h.endFactor_pos _) hc

variable {X : SSet.{0}} {x : X.obj L} {ax : Fin (k + (m + 1))}
  {E : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → DualEnds k (m + 1) (p : ℕ) L.unop.len}
  {ℓ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
    ExtSimplex L.unop.len → ℝ → Fin (m + 1 + 1) → Fin (k + (m + 1)) → ℝ}
  (hE : ∀ ⦃L⦄ (x : X.obj L), IsDualEnds (fun a ↦ slopeMatrix p (g a)) a₀ (E x))
  (hℓ : ∀ ⦃L⦄ (x : X.obj L), Continuous fun q : ExtSimplex L.unop.len × ℝ ↦ ℓ x q.1 q.2)
  (hmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
    (E (X.map f x)).fixed s.1 = (E x).fixed (ExtSimplex.map f.unop.toOrderHom s).1 ∧
      ℓ (X.map f x) s = ℓ x (ExtSimplex.map f.unop.toOrderHom s))
  (hzero : ∀ ⦃L⦄ (x : X.obj L) s, ∀ τ ∈ Icc (0 : ℝ) 1,
    ((s, τ), (0 : ℝ)) ∈ dualBoundSet (fun a ↦ slopeMatrix p (g a)) a₀ ax g E ℓ x)
  (bd : NaturalFunction X)
  {Y : Type} [TopologicalSpace Y] {π : C(Y, Plane k (m + 1 + 1))}
  {kk kk' : Fin (k + (m + 1 + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := m + 1 + 1) (pathStart (markProj π (Mark k (m + 1))))
    kk' L.unop.len}
  {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 1 + 1))))}
  (ho : ∀ s, o s ∈ fibre ρ.M s) (m₁ : C(ExtSimplex L.unop.len, Mark k (m + 1)))

include hp in
/-- **The data along the axes of the graphs with moving values.** -/
theorem IsMeetEndAt.exists_hasMemberAxisData (he : IsMeetEndAt ⟨a₀, ha₀⟩ (E x) z s)
    (hax : (ax : ℕ) + 1 = k + (m + 1))
    (hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k (m + 1)) ≠ 0)
    {w : Fin (L.unop.len + 1) → ℝ} {J : ∀ a, IntSimplex (kk a) L.unop.len}
    (hJ : IsPlanePlaced ((E x).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).centre
      ((E x).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).plane
      (((E x).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).timedHeight ax fun _ ↦ 0) J)
    (hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane ((E x).plane u.1) ax
      (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ExtSimplex L.unop.len → ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ y, (E x).plane s.1 y = y ∧
        euclidVectorL (k + (m + 1 + 1)) (slopeLift ax (a s) *ᵥ y) = v)
    (hwt₀ : (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = 0) (hwt₁ : (m₁ s).2.2 = 0)
    (hcov : ℓ x = (E x).sourceCovectors (fun a ↦ slopeMatrix p (g a)) a₀ ax ho m₁ a)
    {Λ : ℝ} (hΛ : (dualMargins E ℓ hE hℓ hmap hzero bd).Allows x s Λ)
    (hΛ' : (dualEndMargins E hE (fun _ _ f x s ↦ (hmap f x s).1) bd).Allows x s Λ)
    (hΛ₀ : 0 < 1 + Λ) (hfactor : (E x).startFactor s.1 = 1 + Λ)
    (hbd : ∀ Y, (((E x).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).axisPoint ax 0 Y s.1, s) ∈
        boxFamily J →
      |deriv (deriv fun X ↦
        ((E x).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).profile (X, s.1)) Y| ≤ bd.value x s)
    (hbound : bd.value x s * axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1)) ^ 2 ≤
      meetConeBound * (E x).endFactor s.1) :
    ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (dualGraph (hE x) (markTwistAction k (m + 1)) hJ
          (changeValues ((E x).valueMap (hE x) ho hv m₁ w) ρ) o ho hU).M s) dom φ G sh ∧
      HasMemberAxisData p (IsPairClass g (p : ℕ))
        (simplexMembers (dualGraph (hE x) (markTwistAction k (m + 1)) hJ
          (changeValues ((E x).valueMap (hE x) ho hv m₁ w) ρ) o ho hU) s) dom φ G := by
  have hτ : StraightFrame.moveTime w s.1 ∈ Icc (0 : ℝ) 1 := by
    have h := acrossScale_mem w s.1
    exact ⟨by simp only [StraightFrame.moveTime]; linarith [h.2],
      by simp only [StraightFrame.moveTime]; linarith [h.1]⟩
  refine (hE x).exists_hasMemberAxisData_valueMap ho m₁ rfl (Nat.succ_pos m) hax
    (fun a r ha hr y ↦ ?_) hv (fun a y b _ ↦ slopeMatrix_mulVec_rowDir hp (g a) b y) hJ hU hsrc
    hwt₀ hwt₁ hbd (fun _ c hc ↦ ?_) fun hc1 c hc _ b ↦ ⟨?_, ?_⟩
  · rw [ha₀]
    exact slopeMatrix_one_mulVec hp a hr y
  · rw [hfactor]
    have := mem_boundSet_of_dualMargins E ℓ hE hℓ hmap hzero bd hΛ hc hτ
    rwa [hcov] at this
  · rw [hfactor]
    exact isSlopeForm_of_dualEndMargins E hE (fun _ _ f x s ↦ (hmap f x s).1) bd hΛ' hΛ₀ hc hc1 b
  · refine he.isSlopeForm_endModel hp ha₀ (hE x) hc1 ?_ b
    nlinarith [neg_abs_le c, sq_nonneg (axisEntry (meetMap p ⟨a₀, ha₀⟩
      (startDir (smoothPoint z s).1)))]

end TangleGeneral.Higher
