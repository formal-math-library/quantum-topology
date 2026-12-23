import Canon.TangleGeneral.Higher.Proofs.Birth.LegSetting
import Canon.TangleGeneral.Higher.Proofs.Birth.SqueezeAgain

/-!
# Halving the intervals of the tangles at the births

Charts with steep rows only cover the boxes a twelfth of the end intervals inside.  Halving all
intervals about their middles, the values at the vertices telling how far, leads into these boxes.
It keeps the part at the births and with it each part closed under equal new points, it keeps the
forms and it commutes with maps of vertices.

## Main definitions

* `TangleGeneral.Higher.halvedTangle σ w`: the tangle with halved intervals.
* `TangleGeneral.Higher.halveStage`: the deformation.

## Main results

* `TangleGeneral.Higher.boxFamily_halved_subset_legCore`: the halved boxes are in the core.
* `TangleGeneral.Higher.toSimplex_halveStage_zero`: it starts at the identity.
* `TangleGeneral.Higher.hasBirthForm_halveStage`: it keeps the forms.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Excision (trimLo trimHi)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Tangle

variable {k n l m : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} (σ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart π) K l)
  (w : Fin (l + 1) → ℝ)

/-- **The tangle with intervals halved about their middles**, as far as the values at the vertices
tell. -/
def halvedTangle : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart π) K l :=
  trimTangle σ (rampRate w fun _ ↦ 1 / 2) (isSmooth_rampRate w (ExtSimplex.isSmooth_const _))
    fun _ ↦ rampRate_mem w ⟨by norm_num, by norm_num⟩

/-- With the values zero nothing changes. -/
theorem halvedTangle_zero : halvedTangle σ (fun _ ↦ 0) = σ :=
  trimTangle_of_forall_eq_one _ _ _ _ fun s ↦ rampRate_zero _ s

/-- It commutes with maps of vertices. -/
theorem halvedTangle_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (halvedTangle σ w).spatial f = halvedTangle (σ.spatial f) (w ∘ f) :=
  (trimTangle_spatial σ _ _ _ f).trans
    (trimTangle_congr _ _ _ _ rfl (funext fun s ↦ rampRate_map f w _ s))

/-- The halved intervals lie in the given ones, a twelfth inside at the end. -/
theorem halvedTangle_I (i : Fin (k + n)) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    let L := (σ.I i).b j s - (σ.I i).a j s
    (σ.I i).a j s ≤ ((halvedTangle σ w).I i).a j s ∧
      ((halvedTangle σ w).I i).b j s ≤ (σ.I i).b j s ∧
      ((∀ v, w v = 1) → (σ.I i).a j s + 1 / 12 * L ≤ ((halvedTangle σ w).I i).a j s ∧
        ((halvedTangle σ w).I i).b j s ≤ (σ.I i).b j s - 1 / 12 * L) := by
  intro L
  have hL : 0 < L := sub_pos.2 ((σ.I i).lt j s)
  set R := rampRate w (fun _ ↦ 1 / 2) s
  have hR : R ∈ Ioc (0 : ℝ) 1 := rampRate_mem w ⟨by norm_num, by norm_num⟩
  obtain ⟨ea, eb⟩ := rateTimes_eq (rampRate w fun _ ↦ 1 / 2)
    (isSmooth_rampRate w (ExtSimplex.isSmooth_const _))
    (fun _ ↦ rampRate_mem w ⟨by norm_num, by norm_num⟩) σ.I i j s
  change ((halvedTangle σ w).I i).a j s = _ at ea
  change ((halvedTangle σ w).I i).b j s = _ at eb
  simp only [trimLo, trimHi] at ea eb
  refine ⟨?_, ?_, fun hw ↦ ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hR.2) hL.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 hR.2) hL.le]
  · have e : R = 1 / 2 := by
      show rampRate w (fun _ ↦ 1 / 2) s = _
      rw [show w = fun _ ↦ 1 from funext hw]
      exact rampRate_one _ s
    rw [show rampRate w (fun _ ↦ 1 / 2) s = 1 / 2 from e] at ea eb
    constructor <;> linarith

end Tangle

/-- **The halved boxes are in the core.** -/
theorem boxFamily_halved_subset_legCore {k n l : ℕ} {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l) :
    boxFamily (halvedTangle σ fun _ ↦ 1).I ⊆ legCore σ.I := fun q hq i ↦
  ⟨((halvedTangle_I σ _ i 0 q.2).2.2 fun _ ↦ rfl).1.trans (hq i).1.le,
    (hq i).2.le.trans ((halvedTangle_I σ _ i (Fin.last _) q.2).2.2 fun _ ↦ rfl).2⟩

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex} (S : SimplexData (Z : SSet))
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B) (hn : 1 ≤ n)
  (hZ : IsBirthSubpart π p Q B Z)

include hB hn hZ in
/-- The halved tangles are in the part. -/
theorem halvedTangle_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L) :
    halvedTangle (z.1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len) w ∈ Z.obj L :=
  hZ.mem_of_points z.2 (mem_birthPart_of_le hB _
    (fun s ↦ hasBirthFormNear_trimTangle _ _ _ _ s ((hZ.le L z.2).1.1 s))
    fun s ↦ (isStarMember_trimTangle_iff _ _ _ _ hn s).2 ((hZ.le L z.2).2 s))
    fun _ y s ↦ isPoint_trimTangle_iff z.1 _ _ _ y s

/-- **The halving as a deformation** of data of the part. -/
def halveStage : S.Stage where
  deform w D := S.choose ⟨_, halvedTangle_mem hB hn hZ w (S.toSimplex D)⟩
  congr w _ _ h := by rw [h]
  natural f w D :=
    ((S.toSimplex_choose _).trans (Subtype.ext ((congrArg
      (fun z : (Z : SSet).obj _ ↦ halvedTangle (z.1 : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) _) (w ∘ f.unop.toOrderHom))
      (S.toSimplex_comap f D)).trans (halvedTangle_spatial _ w f.unop.toOrderHom).symm))).trans
        (congrArg ((Z : SSet).map f) (S.toSimplex_choose _).symm)

/-- Its values are the halved tangles. -/
theorem toSimplex_halveStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    (S.toSimplex ((halveStage S hB hn hZ).deform w D)).1 =
      halvedTangle ((S.toSimplex D).1 : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) w :=
  congrArg Subtype.val (S.toSimplex_choose _)

/-- **It starts at the identity**, so after a stage at the end of it. -/
theorem toSimplex_halveStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((halveStage S hB hn hZ).deform (fun _ ↦ 0) D) = S.toSimplex D :=
  Subtype.ext ((toSimplex_halveStage S hB hn hZ _ D).trans (halvedTangle_zero _))

/-- **It keeps the form.** -/
theorem hasBirthForm_halveStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (s : ExtSimplex L.unop.len)
    (h : HasBirthForm p Q (simplexMembers ((S.toSimplex D).1 : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s)) :
    HasBirthForm p Q (simplexMembers
      ((S.toSimplex ((halveStage S hB hn hZ).deform w D)).1 :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
          L.unop.len) s) := by
  rw [toSimplex_halveStage]
  exact Eq.subst (motive := HasBirthForm p Q) (simplexMembers_trimTangle _ _ _ _ s).symm
    (h.regrid _ _)

end TangleGeneral.Higher
