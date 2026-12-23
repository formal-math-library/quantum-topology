import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossStage
import Canon.TangleGeneral.Higher.Proofs.Birth.SqueezeAgain

/-!
# The contraction across the axis after squeezing again

The families at the end of a stage of a part within the part at the births on inner intervals have
room to contract across their axes into their squeezed boxes.  So where their cuts and planes allow
it and the contracted families stay in the part, contracting them deforms the data from the end of
the second squeeze.

## Main definitions

* `TangleGeneral.Higher.acrossAgainIntervals`: the squeezed boxes.
* `TangleGeneral.Higher.acrossAgainStage`: the contraction.

## Main results

* `TangleGeneral.Higher.toSimplex_acrossAgainStage_zero`: it starts where the squeeze ends.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- The squeezed boxes about the families a map reaches are natural. -/
theorem squeezedEnd_map {k n : ℕ} {X V : Type} [TopologicalSpace X] [TopologicalSpace V]
    {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {Z : ((Labels.Labelled (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π V))).obj d).Subcomplex}
    (r : (Z : SSet) ⟶ (Labels.Labelled (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π V))).obj d) (hn : 0 < n)
    (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
    {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L) :
    squeezedEnd (r.app L' ((Z : SSet).map f z) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π V)) _ _) (hfold ((Z : SSet).map f z)).some =
      fun i ↦ (squeezedEnd (r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π V)) _ _) (hfold z).some i).spatial f.unop.toOrderHom := by
  let σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
    (fun i ↦ (d.unop i).len) L.unop.len := r.app L z
  let σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
    (fun i ↦ (d.unop i).len) L'.unop.len := r.app L' ((Z : SSet).map f z)
  have hσ : σ' = σ.spatial f.unop.toOrderHom := ConcreteCategory.congr_hom (r.naturality f) z
  exact squeezedEnd_spatial hn f.unop.toOrderHom hσ (hfold z).some (hfold _).some

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hZ : IsBirthSubpart π p Q B Z) (S : SimplexData (Z : SSet)) (hn : 1 ≤ n) (last : S.Stage)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))

include hZ hn hform in
/-- **The squeezed boxes of the families at the end of the stage.** -/
def acrossAgainIntervals {L : SimplexCategoryᵒᵖ}
    (z : (Z : SSet).obj L) :
    ∀ i, IntSimplex (d.unop i).len L.unop.len :=
  squeezedEnd ((squeezeAgainMap S last).app L z : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
    (nonempty_foldStar_squeezeAgainMap hZ S hn last hform z).some

/-- They are natural. -/
theorem acrossAgainIntervals_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (Z : SSet).obj L) :
    acrossAgainIntervals hZ S hn last hform
        ((Z : SSet).map f z) =
      fun i ↦ (acrossAgainIntervals hZ S hn last hform z i).spatial f.unop.toOrderHom :=
  squeezedEnd_map (squeezeAgainMap S last) hn (nonempty_foldStar_squeezeAgainMap hZ S hn last hform)
    f z

/-- **The families have room there.** -/
theorem isAcrossRoom_acrossAgainIntervals {L : SimplexCategoryᵒᵖ}
    (z : (Z : SSet).obj L) :
    IsAcrossRoom p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))
      (acrossAgainIntervals hZ S hn last hform z) :=
  isAcrossRoom_squeezeAgainMap S hn last hform z _

variable
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L),
    HasAcrossCuts p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))
      (acrossScale w) (acrossAgainIntervals hZ S hn last hform z))
  (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L),
    MissesVertical p ((squeezeAgainMap S last).app L z : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
      (acrossScale w) (acrossAgainIntervals hZ S hn last hform z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L),
    acrossImage (squeezeAgainMap S last) hn (acrossAgainIntervals hZ S hn last hform)
      (isAcrossRoom_acrossAgainIntervals hZ S hn last hform) hcut hmiss w z ∈
        Z.obj L)

/-- **The contraction across the axis after squeezing again.** -/
def acrossAgainStage : S.Stage :=
  acrossStage S (squeezeAgainMap S last) hn (acrossAgainIntervals hZ S hn last hform)
    (acrossAgainIntervals_map hZ S hn last hform)
    (isAcrossRoom_acrossAgainIntervals hZ S hn last hform) hcut hmiss hmem

/-- **It starts where the second squeeze ends.** -/
theorem toSimplex_acrossAgainStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((acrossAgainStage hZ S hn last hform hcut hmiss hmem).deform (fun _ ↦ 0) D) =
      S.toSimplex ((squeezeAgainStage hB hZ S hn last hform).deform (fun _ ↦ 1) D) :=
  Subtype.ext ((toSimplex_acrossStage_zero S _ hn _
      (acrossAgainIntervals_map hZ S hn last hform)
      (isAcrossRoom_acrossAgainIntervals hZ S hn last hform) hcut hmiss hmem D
      (nonempty_foldStar_squeezeAgainMap hZ S hn last hform (S.toSimplex D)).some rfl).trans
    (toSimplex_squeezeAgainStage hB hZ S hn last hform _ D _).symm)

end TangleGeneral.Higher
