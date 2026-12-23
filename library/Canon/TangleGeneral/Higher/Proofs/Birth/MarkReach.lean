import Canon.TangleGeneral.Higher.Proofs.Birth.MarkCentre
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach

/-!
# Moving the marks keeps reached deformations

Moving the marks starts where the contraction along the axis ends, so it keeps reached
deformations.  From the marks at the centres it keeps the form of a birth where the second
derivatives of the profiles are allowed on the way.

## Main results

* `TangleGeneral.Higher.toSimplex_markStage_zero`: the join.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.markMove`: **it is reached.**
* `TangleGeneral.Higher.hasBirthFormNear_movedImage_centre`: **the form from the centre marks.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (α : TwistAction k (n + 1) (Mark k n)) (hn : 1 ≤ n)
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ∀ i, IntSimplex (d.unop i).len L.unop.len)
  (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    J ((Z : SSet).map f z) = fun i ↦ (J z i).spatial f.unop.toOrderHom)
  (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (ζ z))
  (hζn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    ζ ((Z : SSet).map f z) s.1 = ζ z (ExtSimplex.pushforward f.unop.toOrderHom s.1))
  (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsAlongRoom p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    AlongCuts p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z) (alongScale w))
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))

section Reach

variable (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    movedImage r α hn J ζ hζ hroom hcut b w z ∈ Z.obj L)
  (halong : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    alongImage r α hn J ζ hζ hroom hcut w z ∈ Z.obj L)

/-- **Moving the marks starts where the contraction ends.** -/
theorem toSimplex_markStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((alongStage S r α hn J hJ ζ hζ hζn hroom hcut halong).deform (fun _ ↦ 1) D) =
      S.toSimplex ((markStage S r α hn J hJ ζ hζ hζn hroom hcut b hb hmem).deform
        (fun _ ↦ 0) D) :=
  Subtype.ext (((toSimplex_alongStage S r α hn J hJ ζ hζ hζn hroom hcut halong _ D).trans
    (movedImage_zero r α hn J ζ hζ hroom hcut b _).symm).trans
      (toSimplex_markStage S r α hn J hJ ζ hζ hζn hroom hcut b hb hmem _ D).symm)

/-- **So moving the marks keeps reached deformations.** -/
theorem SimplexData.Stage.IsReached.markMove {f₀ : S.Stage}
    (hlast : SimplexData.Stage.IsReached f₀
      (alongStage S r α hn J hJ ζ hζ hζn hroom hcut halong)) :
    SimplexData.Stage.IsReached f₀ (markStage S r α hn J hJ ζ hζ hζn hroom hcut b hb hmem) :=
  hlast.step fun _ D ↦ toSimplex_markStage_zero r α hn J hJ ζ hζ hζn hroom hcut b hb hmem halong D

end Reach

/-- **Moving the marks from those at the centres keeps the form of a birth**, where the second
derivatives of the profiles are allowed on the way. -/
theorem hasBirthFormNear_movedImage_centre {ι : Type*}
    {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ} {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hc : HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
    (hmem₀ : ∀ s : ExtSimplex L.unop.len,
      ζ z s.1 ∈ foldSet (LabelledSimplex.toPBordSimplex (r.app L z)) s)
    {s : ExtSimplex L.unop.len} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart (l := 0) p
      (memberOverPoint (LabelledSimplex.toPBordSimplex (r.app L z)).M s) D ψ G sg)
    (hdata : ∀ Y, (Pi.single p Y, pointParam) ∈ D →
      Y ∈ Ioo ((J z (axisDir k n)).a 0 s) ((J z (axisDir k n)).b (Fin.last _) s) →
      (s, deriv (deriv (axisRestriction (fun y ↦ G (y, pointParam)) p)) Y) ∈
        segmentValueSet p (IsPairClass A j) (LabelledSimplex.toPBordSimplex (r.app L z))
          (fun t ↦ ζ z t.1) (foldCentreMark hn hc (ζ := fun t ↦ ζ z t.1)
            ((hζ z).continuous.comp continuous_subtype_val) hmem₀) (b z)) :
    HasBirthFormNear p (IsPairClass A j)
      (simplexMembers (movedImage r (markTwistAction k n) hn J ζ hζ hroom hcut b w z) s) :=
  have hX : (Pi.single p (ζ z s.1), pointParam) ∈ D := (mem_foldSet_iff hn g).1 (hmem₀ s)
  hasBirthFormNear_movedImage r hn J ζ hζ hroom hcut b w z hπ g hX
    (fun _ h ↦ value_label_foldCentre hn hc _ hmem₀ g hX h) hdata

end TangleGeneral.Higher

end
