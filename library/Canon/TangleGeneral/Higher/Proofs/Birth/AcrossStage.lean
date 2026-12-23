import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossBordism
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.Chain
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenSqueezed

/-!
# The contraction across the axis as a deformation

When a first map of a part of the marked tangles reaches families with room to contract across
their axes into natural intervals, whose cuts and planes allow it at all the scales of the times
at the vertices, contracting them by these scales, the labels following by the shears, deforms any
data of the part from the first map cut down to these intervals.  For the intervals at the end of
the squeeze about star folds it starts at the squeezed families.

## Main definitions

* `TangleGeneral.Higher.acrossFamily`: a contracted labelled family.
* `TangleGeneral.Higher.acrossStage`: the deformation.

## Main results

* `TangleGeneral.Higher.acrossFamily_of_eq_one`: at scale `1` it is the family cut down.
* `TangleGeneral.Higher.toSimplex_acrossStage`: its values are the contracted families.
* `TangleGeneral.Higher.toSimplex_acrossStage_zero`: it starts at the squeezed families.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}

section Family

variable {l m : ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
  {J : ∀ i, IntSimplex (K i) l}
  {T : (Fin (l + 1) → ℝ) → ℝ} (hn : 1 ≤ n) (hroom : IsAcrossRoom p σ.toPBordSimplex J)
  (hT : ContDiff ℝ ∞ T) (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
  (hcut : HasAcrossCuts p σ.toPBordSimplex T J) (hmiss : MissesVertical p σ T J)

/-- **The contracted labelled family.** -/
def acrossFamily :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l :=
  acrossLabelled hn hroom hT (ν := acrossBordism hroom hn hT hT01 hcut) rfl hmiss

/-- **It restricts along maps of vertices.** -/
theorem acrossFamily_spatial (f : Fin (m + 1) → Fin (l + 1))
    {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K m}
    {J' : ∀ i, IntSimplex (K i) m} {T' : (Fin (m + 1) → ℝ) → ℝ} (hσ : σ' = σ.spatial f)
    (hJ : J' = fun i ↦ (J i).spatial f) (hTT : T' = T ∘ ExtSimplex.pushforward f)
    (hroom' : IsAcrossRoom p σ'.toPBordSimplex J') (hT' : ContDiff ℝ ∞ T')
    (hT01' : ∀ s : ExtSimplex m, T' s.1 ∈ Icc (0 : ℝ) 1)
    (hcut' : HasAcrossCuts p σ'.toPBordSimplex T' J') (hmiss' : MissesVertical p σ' T' J') :
    acrossFamily hn hroom' hT' hT01' hcut' hmiss' =
      (acrossFamily hn hroom hT hT01 hcut hmiss).spatial f := by
  subst hσ hJ hTT
  exact (acrossLabelled_congr hn hroom' hT' (ν := acrossBordism hroom' hn hT' hT01' hcut') rfl
    hmiss' (hroom.spatial f) hT'
    (ν' := (acrossBordism hroom hn hT hT01 hcut).spatial f) rfl hmiss' rfl (fun _ ↦ rfl)
    ((acrossBordism_spatial hroom hn hT hT01 hcut f hT' hT01' hcut').symm.trans rfl)).trans
      (acrossLabelled_spatial hn hroom hT _ hmiss f (hroom.spatial f) hT' rfl hmiss').symm

/-- **At scale `1` it is the family cut down to the new intervals.** -/
theorem acrossFamily_of_eq_one (h1 : ∀ s : ExtSimplex l, T s.1 = 1)
    {τ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
    (hI : τ.I = J) (hM : τ.M = σ.M ∩ Prod.snd ⁻¹' boxFamily J)
    (hlabel : ∀ q (hq : q.1 ∈ fibre τ.M q.2) (hq' : q.1 ∈ fibre σ.M q.2),
      τ.label ⟨q, hq⟩ = σ.label ⟨q, hq'⟩) :
    acrossFamily hn hroom hT hT01 hcut hmiss = τ :=
  LabelledSimplex.ext_label
    (PBordSimplex.ext hI.symm ((hroom.acrossSet_of_eq_one hn h1).trans hM.symm)) fun q hq hq' ↦
      (label_acrossLabelled_of_eq_one hn hroom hT (ν := acrossBordism hroom hn hT hT01 hcut) rfl
        hmiss ⟨q, hq⟩ (h1 q.2) (hM.subset hq').1).trans (hlabel q hq' _).symm

end Family

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hn : 1 ≤ n)
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ∀ i, IntSimplex (d.unop i).len L.unop.len)
  (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    J ((Z : SSet).map f z) = fun i ↦ (J z i).spatial f.unop.toOrderHom)
  (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsAcrossRoom p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    HasAcrossCuts p (LabelledSimplex.toPBordSimplex (r.app L z)) (acrossScale w) (J z))
  (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    MissesVertical p (r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π V)) _ _) (acrossScale w) (J z))

/-- The image of a family contracted with the times at the vertices. -/
def acrossImage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
  acrossFamily hn (hroom z) (contDiff_acrossScale w) (fun s ↦ acrossScale_mem w s.1) (hcut w z)
    (hmiss w z)

include hJ in
/-- The contracted images commute with maps of vertices. -/
theorem acrossImage_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    acrossImage r hn J hroom hcut hmiss (w ∘ f.unop.toOrderHom) ((Z : SSet).map f z) =
      (acrossImage r hn J hroom hcut hmiss w z).spatial f.unop.toOrderHom :=
  acrossFamily_spatial hn (hroom z) (contDiff_acrossScale w) (fun s ↦ acrossScale_mem w s.1)
    (hcut w z) (hmiss w z) f.unop.toOrderHom (ConcreteCategory.congr_hom (r.naturality f) z)
    (hJ f z) (acrossScale_pushforward w f.unop.toOrderHom) (hroom _) (contDiff_acrossScale _) _
    (hcut _ _) (hmiss _ _)

variable (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
  acrossImage r hn J hroom hcut hmiss w z ∈ Z.obj L)

include hJ in
/-- **The contraction across the axis of the data** after the first map. -/
def acrossStage : S.Stage where
  deform w D := S.choose (⟨_, hmem w (S.toSimplex D)⟩ : (Z : SSet).obj _)
  congr := fun w _ _ h ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext (congrArg (acrossImage r hn J hroom hcut hmiss w) h)).trans
      (S.toSimplex_choose _).symm)
  natural := fun f w D ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext ((congrArg (acrossImage r hn J hroom hcut hmiss _) (S.toSimplex_comap f D)).trans
        (acrossImage_map r hn J hJ hroom hcut hmiss f w (S.toSimplex D)))).trans
      (congrArg ((Z : SSet).map f) (S.toSimplex_choose _)).symm)

/-- **Its values are the contracted images.** -/
theorem toSimplex_acrossStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    (S.toSimplex ((acrossStage S r hn J hJ hroom hcut hmiss hmem).deform w D)).1 =
      acrossImage r hn J hroom hcut hmiss w (S.toSimplex D) :=
  congrArg Subtype.val (S.toSimplex_choose _)

/-- **In the squeezed intervals it starts at the squeezed families.** -/
theorem toSimplex_acrossStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex D))))
    (hC : J (S.toSimplex D) = squeezedEnd
      (r.app L (S.toSimplex D) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π V)) _ _) C) :
    (S.toSimplex ((acrossStage S r hn J hJ hroom hcut hmiss hmem).deform (fun _ ↦ 0) D)).1 =
      squeezeFold (r.app L (S.toSimplex D) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π V)) _ _) C.toProfile C.isFold C.isSmooth hn (fun _ ↦ 1) :=
  (toSimplex_acrossStage S r hn J hJ hroom hcut hmiss hmem _ D).trans
    (acrossFamily_of_eq_one hn (hroom _) _ _ _ _ (fun s ↦ acrossScale_zero (s := s)) hC.symm
      (by rw [hC]; rfl) fun _ _ _ ↦ rfl)

end TangleGeneral.Higher
