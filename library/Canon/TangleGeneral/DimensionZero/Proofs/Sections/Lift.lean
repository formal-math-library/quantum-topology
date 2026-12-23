import Canon.TangleGeneral.DimensionZero.Proofs.Spread
import Canon.Lemmas.Tangle.Higher.PointCount
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Families of dimension zero consist of smooth sections

The projection of a family of bordisms of dimension zero to the extended simplex is a covering
map: it is proper and, by the inverse function theorem, a local homeomorphism.  The extended
simplex is an affine space, so through each point of the family exactly one section lies in it,
and the sections are smooth, finite in number and disjoint.

## Main definitions

* `TangleGeneral.DimensionZero.ExtCurve.point`: the point of a section over a parameter.
* `TangleGeneral.DimensionZero.ExtCurve.LiesIn`: a section stays in a set.

## Main results

* `TangleGeneral.DimensionZero.existsUnique_liesIn`: the section through a point of a family.
* `TangleGeneral.DimensionZero.finite_liesIn`: a family has finitely many sections.
-/

open Set Filter Topology HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d l : ℕ}

/-- The first `l` coordinates identify the extended simplex with `ℝ^l`. -/
def chart (l : ℕ) : ExtSimplex l ≃ₜ (Fin l → ℝ) where
  toFun s i := s.1 (Fin.castSucc i)
  invFun u := ⟨Fin.snoc u (1 - ∑ i, u i), by simp [Fin.sum_univ_castSucc]⟩
  left_inv s := ExtSimplex.ext_castSucc fun i ↦ by simp
  right_inv u := funext fun i ↦ by simp
  continuous_toFun :=
    continuous_pi fun _ ↦ (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; fun_prop
    | cast i => simp only [Fin.snoc_castSucc]; fun_prop

/-- The chart keeps the first `l` coordinates. -/
@[simp]
theorem chart_apply (s : ExtSimplex l) : chart l s = fun i ↦ s.1 (Fin.castSucc i) :=
  rfl

/-- A map on the extended simplex whose expression in the first `l` coordinates is smooth is
smooth. -/
theorem isSmooth_of_contDiff_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ExtSimplex l → F}
    (hf : ContDiff ℝ ∞ fun u ↦ f ((chart l).symm u)) : ExtSimplex.IsSmooth f :=
  ⟨fun x ↦ f ((chart l).symm fun i ↦ x (Fin.castSucc i)),
    hf.comp (contDiff_pi.2 fun _ ↦ contDiff_apply ℝ ℝ _),
    fun s ↦ by
      change f ((chart l).symm fun i ↦ s.1 (Fin.castSucc i)) = f s
      rw [← chart_apply, Homeomorph.symm_apply_apply]⟩

namespace ExtCurve

/-- A section is continuous. -/
theorem continuous (p : ExtCurve d l) : Continuous p.toFun := by
  obtain ⟨G, hG, e⟩ := p.smooth
  exact (funext e : _ = p.toFun) ▸ hG.continuous.comp continuous_subtype_val

/-- The point of a section over a parameter, in the space of families without `ℝ^r` factor. -/
def point (p : ExtCurve d l) (s : ExtSimplex l) : Total 0 d l :=
  (0, p.toFun s, s)

/-- The points of a section depend continuously on the parameter. -/
theorem continuous_point (p : ExtCurve d l) : Continuous p.point :=
  continuous_const.prodMk (p.continuous.prodMk continuous_id)

/-- A point with the coordinates of a section over its parameter is the point of the section. -/
theorem point_eq {p : ExtCurve d l} {x : Total 0 d l} (h : x.2.1 = p.toFun x.2.2) :
    p.point x.2.2 = x :=
  Prod.ext (Subsingleton.elim _ _) (Prod.ext h.symm rfl)

/-- A section lies in a set when all its points are there. -/
def LiesIn (p : ExtCurve d l) (M : Set (Total 0 d l)) : Prop :=
  ∀ s, p.point s ∈ M

end ExtCurve

variable {k : Fin d → ℕ} (σ : PBordSimplex 0 0 d k l)

/-- The parameters over which an open set meets a family of dimension zero form a neighbourhood of
the parameter of each of the points. -/
theorem eventually_exists_mem {x : Total 0 d l} (hx : x ∈ σ.M) {O : Set (Total 0 d l)}
    (hO : IsOpen O) (hxO : x ∈ O) :
    ∀ᶠ s in 𝓝 x.2.2, ∃ y ∈ σ.M, y ∈ O ∧ y.2.2 = s := by
  obtain ⟨V, -, -, hVO, hev⟩ := σ.exists_isOpen_existsUnique hx hO hxO
  filter_upwards [hev] with s hs
  obtain ⟨y, ⟨hy, hyV, hys⟩, -⟩ := hs
  exact ⟨y, hy, hVO hyV, hys⟩

/-- The projection of a family of dimension zero to the extended simplex is a covering map. -/
theorem isCoveringMap_projection : IsCoveringMap fun x : σ.M ↦ x.1.2.2 := by
  have hc : Continuous fun x : σ.M ↦ x.1.2.2 :=
    (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hloc : IsLocalHomeomorph fun x : σ.M ↦ x.1.2.2 := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro x
    obtain ⟨V, hV, hxV, -, hev⟩ := σ.exists_isOpen_existsUnique x.2 isOpen_univ (mem_univ x.1)
    obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 hev
    let W : Set σ.M := Subtype.val ⁻¹' V ∩ (fun y : σ.M ↦ y.1.2.2) ⁻¹' N
    have hW : IsOpen W := (hV.preimage continuous_subtype_val).inter (hNo.preimage hc)
    refine ⟨W, hW.mem_nhds ⟨hxV, hxN⟩,
      .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val) ?_ ?_⟩
    · rintro ⟨y, hy⟩ ⟨z, hz⟩ (h : y.1.2.2 = z.1.2.2)
      exact Subtype.ext <| Subtype.ext <|
        (hN _ hy.2).unique ⟨y.2, hy.1, rfl⟩ ⟨z.2, hz.1, h.symm⟩
    refine IsOpenMap.comp (f := (Subtype.val : W → σ.M)) (g := fun x : σ.M ↦ x.1.2.2)
      (IsOpenMap.of_nhds_le fun y U hU ↦ ?_) hW.isOpenMap_subtype_val
    rw [mem_map, nhds_subtype_eq_comap, mem_comap] at hU
    obtain ⟨U₀, hU₀, hsub⟩ := hU
    obtain ⟨O, hOU, hO, hyO⟩ := mem_nhds_iff.1 hU₀
    filter_upwards [eventually_exists_mem σ y.2 hO hyO] with s hs
    obtain ⟨z, hz, hzO, rfl⟩ := hs
    exact hsub (a := ⟨z, hz⟩) (hOU hzO)
  have hclosed : IsClosedMap fun x : σ.M ↦ x.1.2.2 := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK ↦ ?_⟩).isClosedMap
    rw [Subtype.isCompact_iff]
    have h : Subtype.val '' ((fun x : σ.M ↦ x.1.2.2) ⁻¹' K) =
        σ.M ∩ (fun x : Total 0 d l ↦ x.2.2) ⁻¹' K := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, hy⟩, fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    rw [h]
    exact σ.isCompact_inter_preimage_simplex hK
  exact isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun s _ ↦ ((σ.finite_setOf_mem s).preimage Subtype.val_injective.injOn).subset
        fun (y : σ.M) hy ↦ ⟨y.2, hy⟩)
      hloc.isLocalHomeomorphOn)

/-- A continuous choice of points of a family over all parameters is smooth near each parameter:
it is given there by the inverse function theorem. -/
theorem contDiffAt_coord {F : ExtSimplex l → Total 0 d l} (hF : Continuous F)
    (hmem : ∀ s, F s ∈ σ.M) (hproj : ∀ s, (F s).2.2 = s) (u : Fin l → ℝ) :
    ContDiffAt ℝ ∞ (fun u ↦ (F ((chart l).symm u)).2.1) u := by
  obtain ⟨-, c, G, hc, ⟨hG, hsurj, U, hU, hxU, hMU⟩, -, hT⟩ :=
    σ.submersion _ (hmem ((chart l).symm u))
  let x : Ambient 0 d l := (F ((chart l).symm u)).toAmbient
  let Φ : Ambient 0 d l → (Fin c → ℝ) × (Fin l → ℝ) :=
    fun e ↦ (G e, Ambient.simplexChart 0 d l e)
  have hΦs : ContDiffAt ℝ ∞ Φ x :=
    hG.contDiffAt.prodMk (Ambient.simplexChart 0 d l).contDiff.contDiffAt
  have hrange := range_prod_simplexChart hsurj hT
  have hfin : Module.finrank ℝ (Ambient 0 d l) =
      Module.finrank ℝ ((Fin c → ℝ) × (Fin l → ℝ)) := by
    rw [← hc]
    simp
  have hker : ((fderiv ℝ G x).prod (Ambient.simplexChart 0 d l)).ker = ⊥ :=
    LinearMap.ker_eq_bot.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2
      (LinearMap.range_eq_top.1 hrange))
  let A : Ambient 0 d l ≃L[ℝ] (Fin c → ℝ) × (Fin l → ℝ) :=
    ContinuousLinearEquiv.ofBijective _ hker hrange
  have hΦd : HasFDerivAt Φ (A : Ambient 0 d l →L[ℝ] (Fin c → ℝ) × (Fin l → ℝ)) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact ((hG.differentiable (by simp)) x).hasFDerivAt.prodMk
      (Ambient.simplexChart 0 d l).hasFDerivAt
  let ψ := (hΦs.hasStrictFDerivAt' hΦd (by simp)).localInverse
  have hψ : ContDiffAt ℝ ∞ ψ (Φ x) := hΦs.to_localInverse hΦd (by simp)
  have hleft : ∀ᶠ e in 𝓝 x, ψ (Φ e) = e :=
    (hΦs.hasStrictFDerivAt' hΦd (by simp)).eventually_left_inverse
  have hFc : Continuous fun u : Fin l → ℝ ↦ (F ((chart l).symm u)).toAmbient :=
    Total.continuous_toAmbient.comp (hF.comp (chart l).symm.continuous)
  have hzero : ∀ e ∈ U, e ∈ Total.toAmbient '' σ.M → G e = 0 := fun e he heM ↦
    ((Set.ext_iff.1 hMU e).1 ⟨heM, he⟩).1
  have hΦF : ∀ v, (F ((chart l).symm v)).toAmbient ∈ U →
      Φ (F ((chart l).symm v)).toAmbient = (0, v) := fun v hv ↦
    Prod.ext (hzero _ hv ⟨_, hmem _, rfl⟩) (by
      change (fun i ↦ (F ((chart l).symm v)).2.2.1 (Fin.castSucc i)) = v
      rw [hproj, ← chart_apply, Homeomorph.apply_symm_apply])
  have hψu : ContDiffAt ℝ ∞ (fun v ↦ (ψ ((0 : Fin c → ℝ), v)).2.1) u := by
    have h0 : ContDiffAt ℝ ∞ (fun v ↦ ψ ((0 : Fin c → ℝ), v)) u := by
      refine ContDiffAt.comp u ?_ (contDiffAt_const.prodMk contDiffAt_id)
      rwa [← hΦF u hxU]
    exact h0.snd.fst
  refine hψu.congr_of_eventuallyEq ?_
  filter_upwards [hFc.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU),
    hFc.continuousAt.eventually hleft] with v hv hinv
  rw [← hΦF v hv, hinv]
  rfl

/-- Through each point of a family exactly one section lies in it. -/
theorem existsUnique_liesIn {x : Total 0 d l} (hx : x ∈ σ.M) :
    ∃! p : ExtCurve d l, p.LiesIn σ.M ∧ p.point x.2.2 = x := by
  have : ContractibleSpace (ExtSimplex l) :=
    (chart l).contractibleSpace
  have : LocallyPathConnectedSpace (ExtSimplex l) :=
    (chart l).isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨F, ⟨h₁, h₂⟩, hu⟩ :=
    (isCoveringMap_projection σ).existsUnique_continuousMap_lifts (.id _) x.2.2 ⟨x, hx⟩ rfl
  have hproj : ∀ s, (F s).1.2.2 = s := fun s ↦ congrFun h₂ s
  let p : ExtCurve d l :=
    { toFun := fun s ↦ (F s).1.2.1
      smooth := isSmooth_of_contDiff_chart (contDiff_iff_contDiffAt.2 (contDiffAt_coord σ
        (continuous_subtype_val.comp F.continuous) (fun s ↦ (F s).2) hproj)) }
  have hp : ∀ s, p.point s = (F s).1 := fun s ↦ by
    conv_lhs => rw [← hproj s]
    exact ExtCurve.point_eq (by rw [hproj s])
  refine ⟨p, ⟨fun s ↦ (hp s).symm ▸ (F s).2, (hp _).trans (congrArg Subtype.val h₁)⟩,
    fun q ⟨hq, hqx⟩ ↦ ?_⟩
  have hG := hu ⟨fun s ↦ ⟨q.point s, hq s⟩, q.continuous_point.subtype_mk _⟩
    ⟨Subtype.ext hqx, rfl⟩
  refine ExtCurve.ext (funext fun s ↦ ?_)
  exact congrArg (fun G : C(ExtSimplex l, σ.M) ↦ (G s).1.2.1) hG

/-- Two sections in a family that meet are equal. -/
theorem liesIn_eq {p q : ExtCurve d l} (hp : p.LiesIn σ.M) (hq : q.LiesIn σ.M) {s : ExtSimplex l}
    (h : p.toFun s = q.toFun s) : p = q :=
  (existsUnique_liesIn σ (hp s)).unique ⟨hp, rfl⟩ ⟨hq, by simp [ExtCurve.point, h]⟩

/-- Finitely many sections lie in a family. -/
theorem finite_liesIn : {p : ExtCurve d l | p.LiesIn σ.M}.Finite :=
  Set.Finite.of_finite_image
    ((σ.finite_setOf_mem (ExtSimplex.vertex 0)).subset
      (image_subset_iff.2 fun p (hp : p.LiesIn σ.M) ↦
        (⟨hp _, rfl⟩ : p.point (ExtSimplex.vertex 0) ∈ σ.M ∧ _)))
    fun _ hp _ hq h ↦ liesIn_eq σ hp hq (congrArg (fun x : Total 0 d l ↦ x.2.1) h)

end TangleGeneral.DimensionZero
