import Canon.TangleGeneral.Higher.Proofs.Birth.AlongLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.Chain

/-!
# The contraction along the axis as a deformation

When a first map of a part of the marked tangles reaches families with room to contract along
their axes, about natural centres, into natural intervals which hold the axes, and the cuts allow
it at all the times at the vertices, contracting them deforms any data of the part.  Up to the
middle time the source of a point moves to the axis, then the scale along the axis goes down to
`0`, where the axes are their tangent lines at the centres.  At the times `0` the families are the
first map cut down to these intervals.

## Main definitions

* `TangleGeneral.Higher.alongStage`: the deformation.

## Main results

* `TangleGeneral.Higher.alongLabelled_of_eq_one_cut`: at scale `1` it is the family cut down.
* `TangleGeneral.Higher.toSimplex_alongStage`: its values are the contracted families.
* `TangleGeneral.Higher.toSimplex_alongStage_zero`: it starts at the families cut down.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- The scales along the axis are smooth. -/
theorem contDiff_alongScale {l : ℕ} (w : Fin (l + 1) → ℝ) :
    ContDiff ℝ ∞ (alongScale w) ∧ ContDiff ℝ ∞ (alongFactor w) :=
  ⟨contDiff_acrossScale _, contDiff_acrossScale _⟩

/-- They lie in the unit interval. -/
theorem alongScale_mem {l : ℕ} (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    alongScale w s.1 ∈ Icc (0 : ℝ) 1 ∧ alongFactor w s.1 ∈ Icc (0 : ℝ) 1 :=
  ⟨acrossScale_mem _ _, acrossScale_mem _ _⟩

/-- **The cuts depend on the centres at the parameters alone.** -/
theorem AlongCuts.congr {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
    {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K' i) l}
    {ζ ζ' T : (Fin (l + 1) → ℝ) → ℝ} (h : AlongCuts p σ J ζ T) (hζ : ContDiff ℝ ∞ ζ)
    (hζ' : ContDiff ℝ ∞ ζ') (hT : ContDiff ℝ ∞ T) (he : ∀ s : ExtSimplex l, ζ s.1 = ζ' s.1) :
    AlongCuts p σ J ζ' T := by
  intro M dom φ F sh g hM x s i j hx hbox hy
  have hx' : (x, s.1) ∈ alongDom p dom ζ T := by
    simpa [alongDom, he] using hx
  have hd : ∀ {c : (Fin (l + 1) → ℝ) → ℝ}, ContDiff ℝ ∞ c → (x, s.1) ∈ alongDom p dom c T →
      ∀ v, fderiv ℝ (fun q ↦ alongPoint p φ F (c q.2) (T q.2) q) (x, s.1) (v, 0) =
        fderiv ℝ (fun u ↦ alongPoint p φ F (c s.1) (T s.1) (u, s.1)) x v := fun {c} hc hxc v ↦ by
    have hd' := (((g.contDiffOn_alongPoint hc hT).contDiffAt
      ((g.isOpen_alongDom hc hT).mem_nhds hxc)).differentiableAt (by simp)).hasFDerivAt
    have := HasFDerivAt.comp (f := fun u : Fin (n + 1) → ℝ ↦ (u, s.1)) x hd'
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s.1 x))
    exact (DFunLike.congr_fun this.fderiv v).symm
  have := h M dom φ F sh g hM x s i j hx' (by rwa [he]) (by rwa [he])
  simpa only [hd hζ hx', hd hζ' hx, he] using this

variable {k n : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}

section Family

variable {K K' : Fin (k + (n + 1)) → ℕ} {l : ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
  {J : ∀ i, IntSimplex (K' i) l} {ζ T C : (Fin (l + 1) → ℝ) → ℝ}
  (α : TwistAction k (n + 1) V) (hn : 1 ≤ n)
  (hroom : IsAlongRoom p σ.toPBordSimplex J ζ) (hζ : ContDiff ℝ ∞ ζ)
  (hT : ContDiff ℝ ∞ T) (hT' : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
  (hC : ContDiff ℝ ∞ C) (hC' : ∀ s : ExtSimplex l, C s.1 ∈ Icc (0 : ℝ) 1)
  (hTC : ∀ s : ExtSimplex l, T s.1 = 1 ∨ C s.1 = 0)
  (hcut : AlongCuts p σ.toPBordSimplex J ζ T)

/-- **At scale `1` with factor `1` it is the family cut down to the new intervals.** -/
theorem alongLabelled_of_eq_one_cut (hT1 : ∀ s : ExtSimplex l, T s.1 = 1)
    (hC1 : ∀ s : ExtSimplex l, C s.1 = 1)
    {τ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K' l}
    (hI : τ.I = J) (hM : τ.M = σ.M ∩ Prod.snd ⁻¹' boxFamily J)
    (hlabel : ∀ q (hq : q.1 ∈ fibre τ.M q.2) (hq' : q.1 ∈ fibre σ.M q.2),
      τ.label ⟨q, hq⟩ = σ.label ⟨q, hq'⟩) :
    alongLabelled α hn hroom hζ hT hT' hC hC' hTC hcut = τ :=
  LabelledSimplex.ext_label
    (PBordSimplex.ext hI.symm ((hroom.alongSet_of_eq_one hn hT1).trans hM.symm)) fun q hq hq' ↦
      (label_alongLabelled_of_eq_one α hn hroom hζ hT hT' hC hC' hTC hcut ⟨q, hq⟩
        (hT1 q.2) (hC1 q.2) (hM.subset hq').1).trans (hlabel q hq' _).symm

end Family

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (α : TwistAction k (n + 1) V) (hn : 1 ≤ n)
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

/-- The image of a family contracted with the times at the vertices. -/
def alongImage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
  alongLabelled α hn (hroom z) (hζ z) (contDiff_alongScale w).1 (fun s ↦ (alongScale_mem w s).1)
    (contDiff_alongScale w).2 (fun s ↦ (alongScale_mem w s).2)
    (alongScale_eq_one_or_alongFactor_eq_zero w) (hcut w z)

include hJ hζn in
/-- The contracted images commute with maps of vertices. -/
theorem alongImage_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    alongImage r α hn J ζ hζ hroom hcut (w ∘ f.unop.toOrderHom) ((Z : SSet).map f z) =
      (alongImage r α hn J ζ hζ hroom hcut w z).spatial f.unop.toOrderHom := by
  have hσ : (r.app L' ((Z : SSet).map f z) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π V)) _ _) = (r.app L z : LabelledSimplex (r := 0) (e := k)
        (n := n + 1) (pathStart (markProj π V)) _ _).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  have hT := alongScale_pushforward w f.unop.toOrderHom
  have hsp : AlongCuts p ((r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π V)) _ _).spatial f.unop.toOrderHom).toPBordSimplex
      (fun i ↦ (J z i).spatial f.unop.toOrderHom)
      (ζ z ∘ ExtSimplex.pushforward f.unop.toOrderHom)
      (alongScale w ∘ ExtSimplex.pushforward f.unop.toOrderHom) := by
    have h := hcut (w ∘ f.unop.toOrderHom) ((Z : SSet).map f z)
    rw [hσ, hJ, hT] at h
    exact h.congr (hζ _) ((hζ z).comp (ExtSimplex.pushforward _).contDiff)
      ((contDiff_alongScale w).1.comp (ExtSimplex.pushforward _).contDiff) (hζn f z)
  refine Eq.trans ?_ (alongLabelled_spatial α hn (hroom z) (hζ z) _ _ _ _ _ (hcut w z)
    f.unop.toOrderHom hsp).symm
  exact alongLabelled_congr α hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hσ (hJ f z) (hζn f z)
    (fun s ↦ congrFun hT s.1) fun s ↦ congrFun (alongFactor_pushforward w f.unop.toOrderHom) s.1

variable (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
  alongImage r α hn J ζ hζ hroom hcut w z ∈ Z.obj L)

include hJ hζn in
/-- **The contraction along the axis of the data** after the first map. -/
def alongStage : S.Stage where
  deform w D := S.choose (⟨_, hmem w (S.toSimplex D)⟩ : (Z : SSet).obj _)
  congr := fun w _ _ h ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext (congrArg (alongImage r α hn J ζ hζ hroom hcut w) h)).trans
      (S.toSimplex_choose _).symm)
  natural := fun f w D ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext ((congrArg (alongImage r α hn J ζ hζ hroom hcut _)
        (S.toSimplex_comap f D)).trans
        (alongImage_map r α hn J hJ ζ hζ hζn hroom hcut f w (S.toSimplex D)))).trans
      (congrArg ((Z : SSet).map f) (S.toSimplex_choose _)).symm)

/-- **Its values are the contracted images.** -/
theorem toSimplex_alongStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    (S.toSimplex ((alongStage S r α hn J hJ ζ hζ hζn hroom hcut hmem).deform w D)).1 =
      alongImage r α hn J ζ hζ hroom hcut w (S.toSimplex D) :=
  congrArg Subtype.val (S.toSimplex_choose _)

/-- **It starts at the families cut down to the intervals.** -/
theorem toSimplex_alongStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    {τ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len}
    (hI : τ.I = J (S.toSimplex D))
    (hM : τ.M = (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex D))).M ∩
      Prod.snd ⁻¹' boxFamily (J (S.toSimplex D)))
    (hlabel : ∀ q (hq : q.1 ∈ fibre τ.M q.2)
      (hq' : q.1 ∈ fibre (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex D))).M q.2),
      τ.label ⟨q, hq⟩ = (r.app L (S.toSimplex D) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π V)) _ _).label ⟨q, hq'⟩) :
    (S.toSimplex ((alongStage S r α hn J hJ ζ hζ hζn hroom hcut hmem).deform
      (fun _ ↦ 0) D)).1 = τ :=
  (toSimplex_alongStage S r α hn J hJ ζ hζ hζn hroom hcut hmem _ D).trans
    (alongLabelled_of_eq_one_cut α hn (hroom _) _ _ _ _ _ _ _ (fun s ↦ (alongScale_zero s).1)
      (fun s ↦ (alongScale_zero s).2) hI hM hlabel)

end TangleGeneral.Higher
