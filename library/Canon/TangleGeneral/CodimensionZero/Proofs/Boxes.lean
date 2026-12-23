import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Tangle.Higher.Empty
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Framed tangles of codimension zero

An `n`-dimensional submanifold of a box in `ℝ^n` is open and closed in it, and the family of boxes
is connected, so a tangle of codimension zero is empty or the whole box.  The planes of its
framing are zero, so there is one framing.  Thus the space of these tangles is the sum of two
copies of the space of families of intervals.

## Main definitions

* `TangleGeneral.CodimensionZero.full I`: the tangle that fills its boxes.
* `TangleGeneral.CodimensionZero.fullMap n`: these tangles as a map from the families of intervals.

## Main results

* `TangleGeneral.CodimensionZero.eq_empty_or_eq_full`: there are no other tangles.
* `TangleGeneral.CodimensionZero.isColimitEmptyFull`: the tangles are the sum of the two copies.
-/

open CategoryTheory Limits Opposite Topology

noncomputable section

namespace TangleGeneral.CodimensionZero

open HigherBord HigherTangle

/-- A family of `n`-dimensional bordisms in `n` box directions and no others contains, with each
of its points, all nearby points of the family of boxes. -/
theorem image_snd_mem_nhds {n d l : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex 0 n d k l) (hd : d = n)
    {x : Total 0 d l} (hx : x ∈ σ.M) : Prod.snd '' σ.M ∈ 𝓝 x.2 := by
  obtain ⟨-, c, F, hc, ⟨hFs, -, U, hU, hxU, hMU⟩, hker, -⟩ := σ.submersion x hx
  let π : Ambient 0 d l →L[ℝ] (Fin d → ℝ) × (Fin l → ℝ) :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (Ambient.simplexChart 0 d l)
  have hΦ : HasStrictFDerivAt (fun e : Ambient 0 d l => (F e, π e))
      ((fderiv ℝ F (Total.toAmbient x)).prod π) (Total.toAmbient x) :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk π.hasStrictFDerivAt
  have hinj : Function.Injective ((fderiv ℝ F (Total.toAmbient x)).prod π).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    have hsum := (mem_simplexDirection _).1 (hker e h1)
    have h5 : ∀ i : Fin l, e.2.2 (Fin.castSucc i) = 0 := fun i => congrFun h4 i
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext h3 (funext fun i => ?_))
    induction i using Fin.lastCases with
    | last =>
      change ∑ i, e.2.2 i = 0 at hsum
      simpa [Fin.sum_univ_castSucc, h5] using hsum
    | cast i => exact h5 i
  have hrange : ((fderiv ℝ F (Total.toAmbient x)).prod π).range = ⊤ := by
    refine LinearMap.range_eq_top.2
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj)
    rw [finrank_ambient] at hc ⊢
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  have hU' : (fun e : Ambient 0 d l => (F e, π e)) '' U ∈
      𝓝 ((fun e : Ambient 0 d l => (F e, π e)) (Total.toAmbient x)) := by
    rw [← hΦ.map_nhds_eq_of_surj hrange]
    exact Filter.image_mem_map (hU.mem_nhds hxU)
  have hg : Continuous fun q : (Fin d → ℝ) × ExtSimplex l =>
      ((0 : Fin c → ℝ), q.1, fun i : Fin l => q.2.1 (Fin.castSucc i)) :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_pi fun i =>
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)))
  have hFx : F (Total.toAmbient x) = 0 :=
    ((Set.ext_iff.1 hMU (Total.toAmbient x)).1 ⟨⟨x, hx, rfl⟩, hxU⟩).1
  have hgx : ((0 : Fin c → ℝ), x.2.1, fun i : Fin l => x.2.2.1 (Fin.castSucc i)) =
      (F (Total.toAmbient x), π (Total.toAmbient x)) :=
    Prod.ext hFx.symm rfl
  filter_upwards [hg.continuousAt.preimage_mem_nhds (x := x.2) (by rw [hgx]; exact hU')]
    with q hq
  obtain ⟨e, heU, heq⟩ := hq
  obtain ⟨y, hy, rfl⟩ : e ∈ Total.toAmbient '' σ.M :=
    ((Set.ext_iff.1 hMU e).2 ⟨congrArg Prod.fst heq, heU⟩).1
  exact ⟨y, hy, Prod.ext (congrArg (fun p => p.2.1) heq)
    (ExtSimplex.ext_castSucc fun i => congrFun (congrArg (fun p => p.2.2) heq) i)⟩

/-- Such a family is empty or fills its boxes. -/
theorem eq_empty_or_eq_boxes {n d l : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex 0 n d k l)
    (hd : d = n) : σ.M = ∅ ∨ σ.M = Prod.snd ⁻¹' boxFamily σ.I := by
  refine σ.M.eq_empty_or_nonempty.imp_right fun ⟨x₀, hx₀⟩ => ?_
  refine Set.Subset.antisymm σ.subset_box fun x hx => ?_
  have hsnd : ∀ y : Total 0 d l, y.2 ∈ Prod.snd '' σ.M → y ∈ σ.M := by
    rintro y ⟨z, hz, hzy⟩
    rwa [← (Prod.ext (Subsingleton.elim _ _) hzy : z = y)]
  refine hsnd x ((isPreconnected_boxFamily σ.I).subset_of_closure_inter_subset
    (u := Prod.snd '' σ.M) (isOpen_iff_mem_nhds.2 ?_)
    ⟨x₀.2, σ.subset_box _ hx₀, x₀, hx₀, rfl⟩ ?_ hx)
  · rintro _ ⟨y, hy, rfl⟩
    exact image_snd_mem_nhds σ hd hy
  · rintro q ⟨hq, hqbox⟩
    have hcont : Continuous fun p : (Fin d → ℝ) × ExtSimplex l => ((0 : Fin 0 → ℝ), p) :=
      continuous_const.prodMk continuous_id
    refine ⟨(0, q), σ.isClosed _ (closure_mono ?_ (mem_closure_image hcont.continuousAt hq))
      hqbox, rfl⟩
    rintro _ ⟨p, ⟨y, hy, rfl⟩, rfl⟩
    exact hsnd _ ⟨y, hy, rfl⟩

variable {n l m : ℕ} {k k' : Fin (0 + n) → ℕ}

/-- The `0`-planes of a Euclidean space form a single point. -/
theorem subsingleton_grassmannian {d : ℕ} (hd : d = 0) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Subsingleton (RealGrassmannian d E) := by
  refine ⟨fun P Q => Subtype.ext ?_⟩
  have h : ∀ R : RealGrassmannian d E, R.1 = 0 := fun R => by
    have hR := Submodule.finrank_eq_zero.1 (R.2.2.trans hd)
    ext v
    exact (Submodule.eq_bot_iff _).1 hR _ ⟨v, rfl⟩
  rw [h P, h Q]

/-- Two tangles of codimension zero with the same family of bordisms are equal. -/
theorem ext_pBordSimplex {σ τ : TangSimplex 0 0 n k l}
    (h : σ.toPBordSimplex = τ.toPBordSimplex) : σ = τ :=
  TangSimplex.ext_framing h fun _ _ _ _ _ => (subsingleton_grassmannian rfl _).elim _ _

/-- The tangle that fills the boxes of the intervals `I`, with its only framing. -/
def full (I : ∀ i : Fin (0 + n), IntSimplex (k i) l) : TangSimplex 0 0 n k l where
  I := I
  M := pointSet 0 I
  subset_box _ hx := hx.2.2
  isBounded := pointSet_isBounded I
  isClosed := pointSet_isClosed I
  proper := pointSet_proper I
  submersion := pointSet_submersion I
  cut_submersive := pointSet_cut_submersive I fun _ hi => absurd hi (Nat.not_lt_zero _)
  framing s := Framing.ofEuclidean (exists_isLocalEquation_fibre_pointSet I s)
    (fun _ _ => basePoint 0 0 n) continuous_const
    (fun x => (Submodule.range_starProjection _).trans
      ((congrArg Submodule.orthogonal (tangentSpace_fibre_pointSet I s x.1 x.2)).trans
        orthogonal_ker_fibrePointMap).symm)
    fun _ => Submodule.range_starProjection _
  continuous_framing := continuous_const

/-- The manifold of `full I` is the family of boxes. -/
theorem full_M (I : ∀ i : Fin (0 + n), IntSimplex (k i) l) :
    (full I).M = Prod.snd ⁻¹' boxFamily I :=
  Set.ext fun _ => ⟨fun hx => hx.2.2, fun hx => ⟨Subsingleton.elim _ _, fun b => b.elim0, hx⟩⟩

/-- The points of `full I` are the points over the boxes. -/
theorem mem_full_M_iff {I : ∀ i : Fin (0 + n), IntSimplex (k i) l} {x : Total 0 (0 + n) l} :
    x ∈ (full I).M ↔ x.2 ∈ boxFamily I :=
  Set.ext_iff.1 (full_M I) x

/-- A tangle of codimension zero is empty or fills its boxes. -/
theorem eq_empty_or_eq_full (σ : TangSimplex 0 0 n k l) :
    σ = TangSimplex.empty 0 σ.I ∨ σ = full σ.I :=
  (eq_empty_or_eq_boxes σ.toPBordSimplex (Nat.zero_add n)).imp (σ.eq_empty_of_M_eq_empty)
    fun h => ext_pBordSimplex (PBordSimplex.ext rfl (h.trans (full_M σ.I).symm))

/-- The manifold of `full I` is not empty. -/
theorem full_M_nonempty (I : ∀ i : Fin (0 + n), IntSimplex (k i) l) : (full I).M.Nonempty := by
  let s : ExtSimplex l := ExtSimplex.vertex 0
  refine ⟨(0, fun i => ((I i).a 0 s + (I i).b 0 s) / 2, s), full_M I ▸ fun i => ?_⟩
  have h := (I i).lt 0 s
  have hb := (I i).b_mono 0 (Fin.last (k i)) (Fin.zero_le _) s
  constructor <;> linarith

/-- The filling tangles as a map from the families of intervals. -/
def fullMap (n : ℕ) : IntN (0 + n) ⟶ Tang 0 0 n where
  app K :=
    { app := fun L => TypeCat.ofHom fun I => full I
      naturality := fun L L' f => by
        ext I : 3
        exact ext_pBordSimplex (PBordSimplex.ext rfl (Set.ext fun _ =>
          mem_full_M_iff.trans mem_full_M_iff.symm)) }
  naturality K K' g := by
    ext L I : 4
    refine ext_pBordSimplex (PBordSimplex.ext rfl (Set.ext fun x => mem_full_M_iff.trans
      ⟨fun hx => ⟨mem_full_M_iff.2 fun i => ⟨?_, ?_⟩, hx⟩, And.right⟩))
    · exact ((I i).a_mono 0 _ (Fin.zero_le _) _).trans_lt (hx i).1
    · exact (hx i).2.trans_le ((I i).b_mono _ (Fin.last _) (Fin.le_last _) _)

/-- The framed point of codimension zero fills the boxes of its intervals. -/
theorem fullMap_pointIntervals (n : ℕ) :
    ((fullMap n).app _).app _ (Tang.pointIntervals 0 n) = Tang.point 0 0 n :=
  ext_pBordSimplex (PBordSimplex.ext rfl rfl)

/-- The framed tangles of codimension zero are the sum of the empty tangles and the filling
ones. -/
def isColimitEmptyFull (n : ℕ) :
    IsColimit (BinaryCofan.mk (Tang.empty 0 0 n) (fullMap n)) :=
  evaluationJointlyReflectsColimits _ fun K =>
    (isColimitMapCoconeBinaryCofanEquiv ((evaluation _ SSet.{0}).obj K) _ _).symm <|
      evaluationJointlyReflectsColimits _ fun L =>
        (isColimitMapCoconeBinaryCofanEquiv ((evaluation _ (Type)).obj L) _ _).symm <|
          Classical.choice <| (Types.binaryCofan_isColimit_iff _).2
            ⟨fun _ _ h => congrArg (fun σ : TangSimplex 0 0 n _ _ => σ.I) h,
              fun _ _ h => congrArg (fun σ : TangSimplex 0 0 n _ _ => σ.I) h, by
              constructor
              · rw [Set.disjoint_left]
                rintro _ ⟨I, rfl⟩ ⟨J, hJ⟩
                exact (full_M_nonempty J).ne_empty
                  (congrArg (fun σ : TangSimplex 0 0 n _ _ => σ.M) hJ)
              · exact codisjoint_iff.2 <| Set.eq_univ_of_forall fun σ =>
                  (eq_empty_or_eq_full (σ : TangSimplex 0 0 n _ _)).imp
                    (fun h => ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩⟩

end TangleGeneral.CodimensionZero
