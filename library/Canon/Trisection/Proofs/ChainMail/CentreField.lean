/-
The linear fields at the barycentres.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Canon.Trisection.Proofs.ChainMail.RisingField

/-!
# The linear fields at the barycentres

At the barycentre of a simplex a projection on the directions of the simplex gives in the chart
there a linear field, growing along the simplex and shrinking in the kernel.  Near the barycentre
it raises the climb, for a small multiple of the greatest coordinate; at a triangle the forms of
the height and of the mean grow along it by themselves up to small errors.

## Main definitions

* `HandleCalculus.ChainMail.IsCarrierProjection`: the projections;
* `HandleCalculus.ChainMail.centreField`: the linear field in the chart.

## Main results

* `HandleCalculus.ChainMail.exists_isCarrierProjection`;
* `HandleCalculus.ChainMail.IsCarrierProjection.isLinearZero`;
* `HandleCalculus.ChainMail.exists_climb_rising`;
* `HandleCalculus.ChainMail.exists_triangle_rates`.
-/

open Set Filter Function Topology AbstractSimplicialComplex Module
open Canon (differential IsLinearZero morseSign)
open Canon.CraneYetter (ranked height)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {T : TriangulationB M}

/-- The map `π` is a projection on the vectors whose velocities at `y₀` are directions of the
carrier. -/
structure IsCarrierProjection
    (W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ))
    (y₀ : M) (π : E4 →L[ℝ] E4) : Prop where
  /-- It is a projection. -/
  idem : ∀ x, π (π x) = π x
  /-- Its values have velocities in the carrier. -/
  supported : ∀ x j, IsTop T j → coord T y₀ ∈ closedFace j →
    ∀ i, coord T y₀ i = 0 → W j y₀ (π x) i = 0
  /-- Every direction of the carrier is the velocity of a value. -/
  onto : ∀ d : Fin T.numVertices → ℝ, (∀ i, coord T y₀ i = 0 → d i = 0) → ∑ i, d i = 0 →
    ∃ V, π V = V ∧ ∀ j, IsTop T j → coord T y₀ ∈ closedFace j → W j y₀ V = d

/-- The linear field at `y₀` in the chart there: it grows in the values of the projection and
shrinks in the kernel. -/
def centreField (y₀ : M) (π : E4 →L[ℝ] E4) (u : E4) : E4 :=
  (2 : ℝ) • π (u - extChartAt (𝓡 4) y₀ y₀) - (u - extChartAt (𝓡 4) y₀ y₀)

variable [IsManifold (𝓡 4) ∞ M]
  {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)} {y₀ : M}
  {π : E4 →L[ℝ] E4}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Every point has a projection on the directions of its carrier. -/
theorem exists_isCarrierProjection (hW : IsVelocity T W) (y₀ : M) :
    ∃ π, IsCarrierProjection W y₀ π := by
  let S : Submodule ℝ E4 :=
    { carrier := {v | ∀ j, IsTop T j → coord T y₀ ∈ closedFace j →
        ∀ i, coord T y₀ i = 0 → W j y₀ v i = 0}
      add_mem' := fun ha hb j hj hy i hi => by simp [ha j hj hy i hi, hb j hj hy i hi]
      zero_mem' := fun j hj hy i hi => by simp
      smul_mem' := fun t v hv j hj hy i hi => by simp [hv j hj hy i hi] }
  obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
  set P : E4 →ₗ[ℝ] E4 := S.subtype.comp (S.projectionOnto S' hS')
  have hP : ∀ v ∈ S, P v = v := fun v hv =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hS' ⟨v, hv⟩)
  refine ⟨P.toContinuousLinearMap, fun x => hP _ (S.projectionOnto S' hS' x).2,
    fun x j hj hy i hi => (S.projectionOnto S' hS' x).2 j hj hy i hi, fun d hd hsum => ?_⟩
  obtain ⟨V, hV⟩ := hW.carrier y₀ d hd hsum
  exact ⟨V, hP V fun j hj hy i hi => by rw [hV j hj hy]; exact hd i hi, hV⟩

/-- The velocities at a point are maps of the chart there. -/
theorem IsVelocity.eventually_norm_sub_le (hW : IsVelocity T W) {j : Finset (Fin T.numVertices)}
    (hj : IsTop T j) (hy₀ : coord T y₀ ∈ closedFace j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 y₀, coord T y ∈ closedFace j →
      ‖coord T y - coord T y₀ - W j y₀ (extChartAt (𝓡 4) y₀ y - extChartAt (𝓡 4) y₀ y₀)‖ ≤
          η * ‖extChartAt (𝓡 4) y₀ y - extChartAt (𝓡 4) y₀ y₀‖ ∧
        ∀ V, ‖W j y V - W j y₀ (differential (𝓡 4) (𝓡 4) (chartAt E4 y₀) y V)‖ ≤
          η * ‖differential (𝓡 4) (𝓡 4) (chartAt E4 y₀) y V‖ := by
  obtain ⟨A, hAc, hA, hs⟩ := hW.chart y₀ j hj hy₀
  have e : A y₀ = W j y₀ := by
    refine ContinuousLinearMap.ext fun V => ?_
    have h := hA.self_of_nhdsWithin hy₀ V
    rw [mfderiv_extChartAt_self] at h
    exact h.symm
  obtain ⟨U, hU, hUe⟩ := hs η hη
  have hc : ∀ᶠ y in 𝓝 y₀, coord T y ∈ closedFace j → ‖A y - W j y₀‖ < η := by
    rw [← e]
    simpa [dist_eq_norm] using
      eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hAc η hη)
  filter_upwards [hU, eventually_nhdsWithin_iff.1 hA, hc] with y hyU hyA hyc hyj
  refine ⟨?_, fun V => ?_⟩
  · rw [← e]
    exact hUe y hyU y₀ (mem_of_mem_nhds hU) hyj hy₀
  · rw [show W j y V = A y (differential (𝓡 4) (𝓡 4) (chartAt E4 y₀) y V) from hyA hyj V,
      ← sub_apply]
    exact ((A y - W j y₀).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hyc hyj).le (norm_nonneg _))

namespace IsCarrierProjection

variable (hπ : IsCarrierProjection W y₀ π)
include hπ

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- The rates of the coordinates off the carrier along the field are minus the coordinates. -/
theorem apply_centreField_of_eq_zero {j : Finset (Fin T.numVertices)} (hj : IsTop T j)
    (hy₀ : coord T y₀ ∈ closedFace j) {i : Fin T.numVertices} (hi : coord T y₀ i = 0) (x : E4) :
    W j y₀ ((2 : ℝ) • π x - x) i = -W j y₀ x i := by
  simp [hπ.supported x j hj hy₀ i hi]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The kernel of the projection injects into the coordinates off the carrier. -/
theorem eq_zero_of_forall (hW : IsVelocity T W) {j : Finset (Fin T.numVertices)} (hj : IsTop T j)
    (hy₀ : coord T y₀ ∈ closedFace j) {x : E4} (h₁ : W j y₀ (π x) = 0)
    (h₂ : ∀ i, coord T y₀ i = 0 → W j y₀ x i = 0) : x = 0 := by
  have hπx : π x = 0 := (hW.bijective y₀ j hj hy₀).1 (h₁.trans (map_zero _).symm)
  obtain ⟨V, hV, hVd⟩ := hπ.onto (W j y₀ x) h₂ ((hW.bijective y₀ j hj hy₀).2.1 x).2
  have hxV : x = V := (hW.bijective y₀ j hj hy₀).1 (hVd j hj hy₀).symm
  rw [hxV, ← hV, ← hxV, hπx]

/-- The values of the projection have the dimension of the carrier. -/
theorem finrank_range (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W) :
    finrank ℝ (LinearMap.range π.toLinearMap) = (carrier (coord T y₀)).card - 1 := by
  classical
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm y₀).2
  obtain ⟨j, hjf, hjc, hsj⟩ := hT.exists_top_superset
    (fun _ => BoundarylessManifold.isInteriorPoint) hs
  have hj : IsTop T j := ⟨hjf, by rw [hjc, finrank_euclideanSpace_fin]⟩
  have hy₀ : coord T y₀ ∈ closedFace j := closedFace_mono hsj hys
  set σ := carrier (coord T y₀)
  have hmem : ∀ i, i ∈ σ ↔ coord T y₀ i ≠ 0 := fun i => by
    simp [σ, carrier, ((coord_mem_stdSimplex T y₀).1 i).lt_iff_ne', eq_comm]
  obtain ⟨b, hb⟩ : σ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h0 : ∀ i, coord T y₀ i = 0 := fun i => by
      by_contra hi
      simpa [he] using (hmem i).2 hi
    simpa [h0] using (coord_mem_stdSimplex T y₀).2
  obtain ⟨P, hPin, hPs, hPv⟩ := TriangulationB.exists_edgeParametrisation hb
  let R : LinearMap.range π.toLinearMap →ₗ[ℝ] (σ.erase b → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : σ.erase b → Fin T.numVertices)).comp
      ((W j y₀).toLinearMap.comp (LinearMap.range π.toLinearMap).subtype)
  have hbij : Bijective R := by
    constructor
    · refine (injective_iff_map_eq_zero R).2 fun v hv => Subtype.ext ?_
      obtain ⟨x, hx⟩ := v.2
      have hsupp : ∀ i, i ∉ σ → W j y₀ v.1 i = 0 := fun i hi => by
        rw [← hx]
        exact hπ.supported x j hj hy₀ i (not_not.1 fun h => hi ((hmem i).2 h))
      refine (hW.bijective y₀ j hj hy₀).1 ?_
      rw [Submodule.coe_zero, map_zero, ← hPv _ hsupp ((hW.bijective y₀ j hj hy₀).2.1 v.1).2]
      exact (congrArg P hv).trans (map_zero P)
    · intro c
      obtain ⟨V, hV, hVd⟩ := hπ.onto (P c)
        (fun i hi => (hPs c).1 i fun h => (hmem i).1 h hi) (hPs c).2
      refine ⟨⟨V, V, hV⟩, funext fun i => ?_⟩
      show W j y₀ V i = c i
      rw [hVd j hj hy₀, hPin]
  rw [(LinearEquiv.ofBijective R hbij).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_coe,
    Finset.card_erase_of_mem hb]

/-- A field that is the linear one near the point has a linear zero there. -/
theorem isLinearZero (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W) {X : M → E4}
    (hX : ∀ᶠ y in 𝓝 y₀, differential (𝓡 4) (𝓡 4) (chartAt E4 y₀) y (X y) =
      centreField y₀ π (chartAt E4 y₀ y)) :
    IsLinearZero X y₀ (5 - (carrier (coord T y₀)).card) := by
  classical
  set k := finrank ℝ (LinearMap.range π.toLinearMap)
  set i := finrank ℝ (LinearMap.ker π.toLinearMap)
  have hik : i + k = 4 := by
    rw [add_comm]
    exact (π.toLinearMap.finrank_range_add_finrank_ker).trans finrank_euclideanSpace_fin
  have hcard : 5 - (carrier (coord T y₀)).card = i := by
    have h := hπ.finrank_range hT hW
    have hne : (carrier (coord T y₀)).card ≠ 0 := fun h0 => by
      have h0' : ∀ v, coord T y₀ v = 0 := fun v => le_antisymm (not_lt.1 fun hv =>
        (Finset.card_pos.2 ⟨v, by simp [carrier, hv]⟩).ne' h0)
          ((coord_mem_stdSimplex T y₀).1 v)
      simpa [h0'] using (coord_mem_stdSimplex T y₀).2
    omega
  rw [hcard]
  have hcompl : IsCompl (LinearMap.ker π.toLinearMap) (LinearMap.range π.toLinearMap) := by
    constructor
    · refine Submodule.disjoint_def.2 fun x h1 h2 => ?_
      obtain ⟨z, rfl⟩ := h2
      exact (hπ.idem z).symm.trans (LinearMap.mem_ker.1 h1)
    · refine codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)
      exact Submodule.mem_sup.2 ⟨x - π x, LinearMap.mem_ker.2 (by simp [hπ.idem]), π x,
        ⟨x, rfl⟩, sub_add_cancel x (π x)⟩
  set bk := Module.finBasis ℝ (LinearMap.ker π.toLinearMap)
  set br := Module.finBasis ℝ (LinearMap.range π.toLinearMap)
  set bas : Basis (Fin 4) ℝ E4 := ((bk.prod br).map
    (Submodule.prodEquivOfIsCompl _ _ hcompl)).reindex (finSumFinEquiv.trans (finCongr hik))
  have hfk : ∀ m : Fin 4, (m : ℕ) < i → π (bas m) = 0 := fun m hm => by
    have e : (finSumFinEquiv.trans (finCongr hik)).symm m = Sum.inl ⟨m, hm⟩ :=
      (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
    simp only [bas, Basis.reindex_apply, e, Basis.map_apply]
    simp
  have hfr : ∀ m : Fin 4, ¬(m : ℕ) < i → π (bas m) = bas m := fun m hm => by
    have e : (finSumFinEquiv.trans (finCongr hik)).symm m = Sum.inr ⟨m - i, by omega⟩ :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (by simp; omega))
    simp only [bas, Basis.reindex_apply, e, Basis.map_apply]
    obtain ⟨x, hx⟩ := (br ⟨m - i, by omega⟩).2
    simp [← hx, hπ.idem]
  obtain ⟨e, he⟩ : ∃ e : E4 ≃L[ℝ] E4, ∀ x l, e x l = bas.repr x l :=
    ⟨(bas.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm).toContinuousLinearEquiv,
      fun _ _ => rfl⟩
  have hsign : ∀ x l, e ((2 : ℝ) • π x - x) l = morseSign i l * e x l := fun x l => by
    have hlin : (Finsupp.lapply l).comp (bas.repr.toLinearMap.comp
        ((2 : ℝ) • π.toLinearMap - LinearMap.id)) =
          morseSign i l • (Finsupp.lapply l).comp bas.repr.toLinearMap := by
      refine bas.ext fun m => ?_
      show bas.repr ((2 : ℝ) • π (bas m) - bas m) l = morseSign i l * bas.repr (bas m) l
      rcases lt_or_ge (m : ℕ) i with hm | hm
      · rw [hfk m hm, smul_zero, zero_sub, map_neg, bas.repr_self]
        rcases eq_or_ne m l with rfl | hml
        · simp [morseSign, if_pos hm]
        · simp [hml]
      · rw [hfr m (not_lt.2 hm), two_smul, add_sub_cancel_right, bas.repr_self]
        rcases eq_or_ne m l with rfl | hml
        · simp [morseSign, if_neg (not_lt.2 hm)]
        · simp [hml]
    simpa [he] using LinearMap.congr_fun hlin x
  set u₀ := chartAt E4 y₀ y₀
  set τ := (Homeomorph.addRight (-u₀)).trans e.toHomeomorph
  set ψ := (chartAt E4 y₀).transHomeomorph τ
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.mem_nhds_iff.1 hX
  have hψat : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M :=
    Canon.transHomeomorph_mem_maximalAtlas_of_contDiff (IsManifold.chart_mem_maximalAtlas y₀) τ
      (e.contDiff.comp (contDiff_id.add contDiff_const))
      ((contDiff_id.add contDiff_const).comp e.symm.contDiff)
  refine ⟨by omega, ψ.restr U, Canon.restr_mem_maximalAtlas' hψat hUo, ?_, ?_, fun y hy l => ?_⟩
  · exact ⟨mem_chart_source E4 y₀, by rwa [hUo.interior_eq]⟩
  · show e (u₀ + -u₀) = 0
    simp
  · obtain ⟨hyc, hyU'⟩ := hy
    rw [hUo.interior_eq] at hyU'
    have hcd : MDifferentiableAt (𝓡 4) (𝓡 4) (chartAt E4 y₀) y :=
      mdifferentiableAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y₀) hyc
    have hτd : HasMFDerivAt (𝓡 4) (𝓡 4) (fun z : E4 => e (z + -u₀)) (chartAt E4 y₀ y)
        (e : E4 →L[ℝ] E4) :=
      hasMFDerivAt_iff_hasFDerivAt.2
        (e.hasFDerivAt.comp (chartAt E4 y₀ y) ((hasFDerivAt_id _).add_const (-u₀)))
    have hd : differential (𝓡 4) (𝓡 4) (ψ.restr U) y (X y) =
        e (differential (𝓡 4) (𝓡 4) (chartAt E4 y₀) y (X y)) :=
      DFunLike.congr_fun (hτd.comp y hcd.hasMFDerivAt).mfderiv (X y)
    rw [hd, hU hyU']
    show e ((2 : ℝ) • π (chartAt E4 y₀ y - u₀) - (chartAt E4 y₀ y - u₀)) l =
      morseSign i l * e (chartAt E4 y₀ y + -u₀) l
    rw [hsign, sub_eq_add_neg]

end IsCarrierProjection

/-- Near the point the coordinates and their rates along the field are linear up to small
errors. -/
theorem IsVelocity.eventually_near (hW : IsVelocity T W) (y₀ : M) (π : E4 →L[ℝ] E4) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ y in 𝓝 y₀, ∀ j, IsTop T j → coord T y ∈ closedFace j → coord T y₀ ∈ closedFace j ∧
      ∀ V, differential (𝓡 4) (𝓡 4) (chartAt E4 y₀) y V = centreField y₀ π (chartAt E4 y₀ y) →
        ‖coord T y - coord T y₀ -
            W j y₀ (chartAt E4 y₀ y - chartAt E4 y₀ y₀)‖ ≤
          η * ‖chartAt E4 y₀ y - chartAt E4 y₀ y₀‖ ∧
        ‖W j y V - W j y₀ ((2 : ℝ) • π (chartAt E4 y₀ y - chartAt E4 y₀ y₀) -
            (chartAt E4 y₀ y - chartAt E4 y₀ y₀))‖ ≤
          η * ‖chartAt E4 y₀ y - chartAt E4 y₀ y₀‖ := by
  have hη' : (0 : ℝ) < η / (2 * ‖π‖ + 2) := by positivity
  have hall : ∀ᶠ y in 𝓝 y₀, ∀ j, IsTop T j → coord T y ∈ closedFace j →
      coord T y₀ ∈ closedFace j := by
    refine eventually_all.2 fun j => ?_
    by_cases h : coord T y₀ ∈ closedFace j
    · exact Eventually.of_forall fun _ _ _ => h
    · exact (((continuous_coord T).tendsto y₀).eventually
        ((isClosed_closedFace j).isOpen_compl.mem_nhds h)).mono fun y hy _ h' => absurd h' hy
  have hest : ∀ᶠ y in 𝓝 y₀, ∀ j, IsTop T j → coord T y₀ ∈ closedFace j →
      coord T y ∈ closedFace j → _ := eventually_all.2 fun j => by
    by_cases h : IsTop T j ∧ coord T y₀ ∈ closedFace j
    · exact (hW.eventually_norm_sub_le h.1 h.2 hη').mono fun y hy _ _ => hy
    · exact Eventually.of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [hall, hest] with y hy he j hj hyj
  refine ⟨hy j hj hyj, fun V hV => ?_⟩
  obtain ⟨h1, h2⟩ := he j hj (hy j hj hyj) hyj
  have hle : η / (2 * ‖π‖ + 2) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg π]
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)), ?_⟩
  set x := chartAt E4 y₀ y - chartAt E4 y₀ y₀
  have h3 := h2 V
  rw [hV] at h3
  refine h3.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hη.le
  calc ‖centreField y₀ π (chartAt E4 y₀ y)‖ ≤ ‖(2 : ℝ) • π x‖ + ‖x‖ := norm_sub_le _ _
    _ ≤ 2 * (‖π‖ * ‖x‖) + ‖x‖ := by
      rw [norm_smul, Real.norm_two]
      exact add_le_add (mul_le_mul_of_nonneg_left (π.le_opNorm x) two_pos.le) le_rfl
    _ ≤ ‖x‖ * (2 * ‖π‖ + 2) := by nlinarith [norm_nonneg x]

/-- A vector with sum zero supported in a set is at most the size of the set times a bound of
its coordinates from above. -/
theorem norm_le_card_mul {ι : Type*} [Fintype ι] {s : Finset ι} (hs : s.Nonempty) {d : ι → ℝ}
    (h0 : ∀ i, i ∉ s → d i = 0) (hsum : ∑ i, d i = 0) {R : ℝ} (hR : ∀ i ∈ s, d i ≤ R) :
    ‖d‖ ≤ (s.card : ℝ) * R := by
  classical
  have hs0 : ∑ i ∈ s, d i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h0 i hi, hsum]
  have hcard : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hR0 : 0 ≤ R := by
    have h := Finset.sum_le_card_nsmul s d R hR
    rw [hs0, nsmul_eq_mul] at h
    nlinarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  by_cases hi : i ∈ s
  · refine ⟨?_, (hR i hi).trans (le_mul_of_one_le_left hR0 hcard)⟩
    have h := Finset.sum_le_card_nsmul (s.erase i) d R fun k hk =>
      hR k (Finset.mem_of_mem_erase hk)
    rw [← Finset.add_sum_erase s _ hi] at hs0
    rw [nsmul_eq_mul, Finset.card_erase_of_mem hi, Nat.cast_sub hs.card_pos, Nat.cast_one] at h
    nlinarith
  · rw [h0 i hi]
    exact ⟨by nlinarith, by positivity⟩

/-- A sum of products changes little with the factors. -/
theorem sum_mul_sub_le {ι : Type*} [Fintype ι] {a a₀ w e : ι → ℝ} {B B' δ : ℝ}
    (ha : ∀ i, |a i| ≤ 1) (hd : ∀ i, |a i - a₀ i| ≤ B) (hw : ∀ i, |w i - e i| ≤ δ)
    (he : ∀ i, |e i| ≤ B') :
    ∑ i, a₀ i * e i - (Fintype.card ι : ℝ) * (δ + B * B') ≤ ∑ i, a i * w i := by
  have h : ∀ i ∈ Finset.univ, a₀ i * e i - (δ + B * B') ≤ a i * w i := fun i _ => by
    have h3 := (abs_add_le (a i * (w i - e i)) ((a i - a₀ i) * e i)).trans (add_le_add
      ((abs_mul _ _).trans_le (mul_le_mul (ha i) (hw i) (abs_nonneg _) zero_le_one))
      ((abs_mul _ _).trans_le (mul_le_mul (hd i) (he i) (abs_nonneg _)
        ((abs_nonneg _).trans (hd i)))))
    rw [show a i * (w i - e i) + (a i - a₀ i) * e i = a i * w i - a₀ i * e i by ring] at h3
    linarith [(abs_le.1 h3).1]
  have := Finset.sum_le_sum h
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this

/-- The arithmetic of the rate of the climb. -/
theorem climb_rate_pos {b ε κ L L1 P r η N Q S w : ℝ} (hε : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1)
    (hεb : ε * (3 * L * κ + 1) ≤ b) (hL1 : 0 ≤ L1) (hP : 0 ≤ P) (hκ : 0 < κ) (hr : 0 < r)
    (hS : b * L1 - N * (η * r) * (2 * b + Q + 1) ≤ S)
    (hw : b * P - 3 * (L * κ * L1) - 3 * (η * r) ≤ w) (hr' : r ≤ κ * (P + L1))
    (hη : η * (2 * N * (2 * b + Q + 1) + 3 * ε + 1) < ε * b / (κ + 1)) (hη0 : 0 ≤ η) :
    0 < 2 * S + ε * w := by
  rw [lt_div_iff₀ (by positivity)] at hη
  have h1 := mul_le_mul_of_nonneg_left hw hε.le
  have h2 := mul_le_mul_of_nonneg_right hεb hL1
  have h3 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hε.le hL1)
  have h4 := mul_lt_mul_of_pos_right hη hr
  have h5 := mul_le_mul_of_nonneg_left hr' (mul_nonneg hε.le hb.le)
  have h6 : 0 ≤ ε * b * (P + L1) := by positivity
  have h7 := mul_nonneg hη0 hr.le
  have h8 : η * r * (2 * N * (2 * b + Q + 1) + 3 * ε + 1) < ε * b * (P + L1) := by
    refine lt_of_mul_lt_mul_right ?_ (show (0 : ℝ) ≤ κ + 1 by linarith)
    calc η * r * (2 * N * (2 * b + Q + 1) + 3 * ε + 1) * (κ + 1)
        = η * (2 * N * (2 * b + Q + 1) + 3 * ε + 1) * (κ + 1) * r := by ring
      _ < ε * b * r := h4
      _ ≤ ε * b * (κ * (P + L1)) := h5
      _ ≤ ε * b * (P + L1) * (κ + 1) := by linarith
  linarith [mul_nonneg hb.le hL1]

/-- **The climb rises.** Near a barycentre the linear field raises the climb, for a small multiple
of the greatest coordinate. -/
theorem exists_climb_rising (hW : IsVelocity T W) (hπ : IsCarrierProjection W y₀ π)
    (hc : coord T y₀ = carrierCentre (coord T y₀)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ᶠ y in 𝓝[≠] y₀, ∀ j, IsTop T j →
      coord T y ∈ closedFace j → ∀ V,
        differential (𝓡 4) (𝓡 4) (chartAt E4 y₀) y V = centreField y₀ π (chartAt E4 y₀ y) →
        ∀ v, coord T y v = ranked 0 (coord T y) →
          0 < 2 * ∑ i, coord T y i * W j y V i + ε * W j y V v := by
  classical
  set a₀ := coord T y₀ with ha₀
  set σ := carrier a₀ with hσ
  have hmem : ∀ i, i ∈ σ ↔ 0 < a₀ i := fun i => by simp [σ, carrier]
  have hout : ∀ i, i ∉ σ → a₀ i = 0 := fun i hi =>
    le_antisymm (not_lt.1 fun h => hi ((hmem i).2 h)) ((coord_mem_stdSimplex T y₀).1 i)
  set b : ℝ := ((σ.card : ℝ))⁻¹
  have hb : ∀ i ∈ σ, a₀ i = b := fun i hi => by
    rw [hc, carrierCentre, if_pos ((hmem i).1 hi)]
    rfl
  clear hc
  have hσne : 0 < σ.card := Finset.card_pos.2 (by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h0 : ∀ i, a₀ i = 0 := fun i => hout i (by simp [he])
    simpa [← ha₀, h0] using (coord_mem_stdSimplex T y₀).2)
  have hb0 : 0 < b := inv_pos.2 (by exact_mod_cast hσne)
  set J := {j : Finset (Fin T.numVertices) // IsTop T j ∧ a₀ ∈ closedFace j}
  set P : J → (E4 →L[ℝ] (Fin T.numVertices → ℝ)) := fun j => (W j.1 y₀).comp π
  set Q : J → (E4 →L[ℝ] (Fin T.numVertices → ℝ)) := fun j =>
    ContinuousLinearMap.pi fun i => if i ∈ σ then 0 else
      (ContinuousLinearMap.proj i).comp (W j.1 y₀)
  obtain ⟨κ, hκ, hκb⟩ : ∃ κ > (0 : ℝ), ∀ (j : J) x, ‖x‖ ≤ κ * (‖P j x‖ + ‖Q j x‖) := by
    have hinj : ∀ j : J, LinearMap.ker ((P j).prod (Q j)).toLinearMap = ⊥ := fun j => by
      refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj hx
      refine hπ.eq_zero_of_forall hW j.2.1 j.2.2 h1 fun i hi => ?_
      have hiσ : i ∉ σ := fun h => ((hmem i).1 h).ne' hi
      simpa [Q, hiσ] using congrFun h2 i
    choose Kc _ hKc using fun j : J => LinearMap.exists_antilipschitzWith _ (hinj j)
    refine ⟨∑ j, (Kc j : ℝ) + 1, by positivity, fun j x => ?_⟩
    have h : ‖x‖ ≤ (Kc j : ℝ) * ‖(P j x, Q j x)‖ := by
      simpa [dist_eq_norm] using (hKc j).le_mul_dist x 0
    refine h.trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · linarith [Finset.single_le_sum (f := fun j => (Kc j : ℝ)) (fun j _ => (Kc j).2)
        (Finset.mem_univ j)]
    · exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ (j : J) z, ‖W j.1 y₀ z‖ ≤ L * ‖z‖ :=
    ⟨_, Finset.sum_nonneg fun (j : J) _ => norm_nonneg (W j.1 y₀),
      fun j z => ((W j.1 y₀).le_opNorm z).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun j : J => ‖W j.1 y₀‖) (fun j _ => norm_nonneg _)
          (Finset.mem_univ j)) (norm_nonneg z))⟩
  refine ⟨b / (3 * L * κ + 1), by positivity, fun ε hε => ?_⟩
  have hεb : ε * (3 * L * κ + 1) ≤ b := (le_div_iff₀ (by positivity)).1 hε.2
  set N : ℝ := (T.numVertices : ℝ)
  set D : ℝ := 2 * N * (2 * b + (L + 1) * (L * (2 * ‖π‖ + 2)) + 1) + 3 * ε + 1
  obtain ⟨η, hη, hη1, hηb⟩ : ∃ η > (0 : ℝ), η ≤ 1 ∧ η * D < ε * b / (κ + 1) := by
    have hD : 0 < D := by have := hε.1; positivity
    have ht : 0 < ε * b / (κ + 1) := by have := hε.1; positivity
    refine ⟨min 1 (ε * b / (κ + 1) / (2 * D)), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le).trans_lt ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) ht
  have hsmall : ∀ᶠ y in 𝓝 y₀, ‖chartAt E4 y₀ y - chartAt E4 y₀ y₀‖ < η := by
    have h : ContinuousAt (fun y => chartAt E4 y₀ y - chartAt E4 y₀ y₀) y₀ :=
      ((chartAt E4 y₀).continuousAt (mem_chart_source E4 y₀)).sub continuousAt_const
    simpa using Metric.tendsto_nhds.1 (by simpa using h.tendsto :
      Tendsto (fun y => chartAt E4 y₀ y - chartAt E4 y₀ y₀) (𝓝 y₀) (𝓝 0)) η hη
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hW.eventually_near y₀ π hη, hsmall,
    ((continuous_coord T).tendsto y₀).eventually (eventually_argmax a₀),
    (chartAt E4 y₀).open_source.eventually_mem (mem_chart_source E4 y₀)]
    with y hy hxs hmax hsrc (hne : y ≠ y₀) j hj hyj V hV v hv
  obtain ⟨hj₀, hy'⟩ := hy j hj hyj
  obtain ⟨h1, h2⟩ := hy' V hV
  set x := chartAt E4 y₀ y - chartAt E4 y₀ y₀
  set A := W j y₀
  set a := coord T y
  set da := W j y V
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h =>
    hne ((chartAt E4 y₀).injOn hsrc (mem_chart_source E4 y₀) h))
  have hp : ∀ i, |a i - a₀ i - A x i| ≤ η * ‖x‖ := fun i => by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans h1
  have hq : ∀ i, |da i - A ((2 : ℝ) • π x - x) i| ≤ η * ‖x‖ := fun i => by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans h2
  have hsumA : ∀ z, ∑ i, A z i = 0 := fun z => ((hW.bijective y₀ j hj hj₀).2.1 z).2
  have hsuma : ∑ i, (a i - a₀ i) = 0 := by
    rw [Finset.sum_sub_distrib, (coord_mem_stdSimplex T y).2, (coord_mem_stdSimplex T y₀).2,
      sub_self]
  -- the first order of the sum of the squares
  set L1 := ∑ i, if i ∈ σ then 0 else |A x i|
  have hL1 : 0 ≤ L1 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hE : ∀ i, i ∉ σ → A ((2 : ℝ) • π x - x) i = -A x i := fun i hi =>
    hπ.apply_centreField_of_eq_zero hj hj₀ (hout i hi) x
  have hmain : b * L1 - 2 * b * N * (η * ‖x‖) ≤ ∑ i, a₀ i * A ((2 : ℝ) • π x - x) i := by
    have e : ∀ i, a₀ i * A ((2 : ℝ) • π x - x) i =
        b * A ((2 : ℝ) • π x - x) i + b * if i ∈ σ then 0 else A x i := fun i => by
      split_ifs with hi
      · rw [hb i hi]; ring
      · rw [hout i hi, hE i hi]; ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsumA, mul_zero, zero_add, mul_assoc 2 b N]
    have hle : ∀ i ∈ Finset.univ, ((if i ∈ σ then 0 else |A x i|) - 2 * (η * ‖x‖) : ℝ) ≤
        if i ∈ σ then 0 else A x i := fun i _ => by
      split_ifs with hi
      · have := mul_nonneg hη.le (norm_nonneg x); linarith
      · have h := (abs_le.1 (hp i)).2
        rw [hout i hi, sub_zero] at h
        have hai := (coord_mem_stdSimplex T y).1 i
        change (0 : ℝ) ≤ a i at hai
        rcases abs_cases (A x i) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
          linarith [mul_nonneg hη.le (norm_nonneg x)]
    have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) hb0.le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hsecond : ∑ i, a₀ i * A ((2 : ℝ) • π x - x) i -
      N * (η * ‖x‖) * ((L + 1) * (L * (2 * ‖π‖ + 2)) + 1) ≤ ∑ i, a i * da i := by
    have h := sum_mul_sub_le (a := a) (a₀ := a₀) (w := da)
      (e := A ((2 : ℝ) • π x - x)) (B := (L + 1) * ‖x‖) (B' := L * (2 * ‖π‖ + 2) * ‖x‖)
      (δ := η * ‖x‖) (fun i => ?_) (fun i => ?_) hq (fun i => ?_)
    · have hx1 : (L + 1) * ‖x‖ * (L * (2 * ‖π‖ + 2) * ‖x‖) ≤
          (L + 1) * (L * (2 * ‖π‖ + 2)) * (η * ‖x‖) := by
        rw [show (L + 1) * ‖x‖ * (L * (2 * ‖π‖ + 2) * ‖x‖) =
          (L + 1) * (L * (2 * ‖π‖ + 2)) * (‖x‖ * ‖x‖) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxs.le hx0.le) (by positivity)
      rw [Fintype.card_fin] at h
      linarith [mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg T.numVertices : (0 : ℝ) ≤ N)]
    · rw [abs_of_nonneg ((coord_mem_stdSimplex T y).1 i)]
      exact (mem_Icc_of_mem_stdSimplex (coord_mem_stdSimplex T y) i).2
    · have := abs_sub_abs_le_abs_sub (a i - a₀ i) (A x i)
      have hAx : |A x i| ≤ L * ‖x‖ :=
        ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans (hL ⟨j, hj, hj₀⟩ x)
      nlinarith [hp i, mul_le_mul_of_nonneg_right hη1 (norm_nonneg x)]
    · refine ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans
        ((hL ⟨j, hj, hj₀⟩ _).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hL0
      rw [norm_smul, Real.norm_two]
      nlinarith [π.le_opNorm x, norm_nonneg x]
  -- the greatest coordinate
  have hvσ : v ∈ σ := by
    obtain ⟨w, hw⟩ := Finset.card_pos.1 hσne
    by_contra hvσ
    have := hmax v hv
    rw [hout v hvσ] at this
    have : Nonempty (Fin T.numVertices) := ⟨v⟩
    linarith [(ranked_zero_spec a₀).1 w, hb w hw]
  have hD : ∀ i ∈ σ, A (π x) i ≤ A x v + 2 * (η * ‖x‖) + ‖A (x - π x)‖ := fun i hi => by
    have : Nonempty (Fin T.numVertices) := ⟨v⟩
    have h := (ranked_zero_spec (ι := Fin T.numVertices) (a := a)).1 i
    rw [← hv] at h
    have hAi : A (π x) i = A x i - A (x - π x) i := by simp
    have hAn := neg_le_abs (A (x - π x) i)
    have hAn' := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (A (x - π x)) i)
    linarith [(abs_le.1 (hp i)).1, (abs_le.1 (hp v)).2, hb i hi, hb v hvσ]
  have hPle : ‖A (π x)‖ ≤ (σ.card : ℝ) * (A x v + 2 * (η * ‖x‖) + ‖A (x - π x)‖) :=
    norm_le_card_mul (Finset.card_pos.1 hσne)
      (fun i hi => hπ.supported x j hj hj₀ i (hout i hi)) (hsumA (π x)) hD
  have hn : ‖x - π x‖ ≤ κ * L1 := by
    refine (hκb ⟨j, hj, hj₀⟩ _).trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
    have h0 : P ⟨j, hj, hj₀⟩ (x - π x) = 0 := by simp [P, hπ.idem]
    rw [h0, norm_zero, zero_add]
    refine (pi_norm_le_iff_of_nonneg hL1).2 fun i => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => if k ∈ σ then (0 : ℝ) else |A x k|)
      (fun k _ => ite_nonneg le_rfl (abs_nonneg _)) (Finset.mem_univ i))
    by_cases hi : i ∈ σ
    · simp [Q, hi]
    · simp [Q, hi, hπ.supported x j hj hj₀ i (hout i hi), A]
  have hAn : ‖A (x - π x)‖ ≤ L * κ * L1 :=
    (hL ⟨j, hj, hj₀⟩ _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn hL0)
  have hdav : A x v - 2 * ‖A (x - π x)‖ - η * ‖x‖ ≤ da v := by
    have e : A ((2 : ℝ) • π x - x) v = A x v - 2 * A (x - π x) v := by simp; ring
    linarith [(abs_le.1 (hq v)).1, le_abs_self (A (x - π x) v),
      (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (A (x - π x)) v)]
  have hPb : b * ‖A (π x)‖ ≤ A x v + 2 * (η * ‖x‖) + ‖A (x - π x)‖ := by
    refine (mul_le_mul_of_nonneg_left hPle hb0.le).trans_eq ?_
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hσne.ne'), one_mul]
  have hQ : ‖Q ⟨j, hj, hj₀⟩ x‖ ≤ L1 := by
    refine (pi_norm_le_iff_of_nonneg hL1).2 fun i => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => if k ∈ σ then (0 : ℝ) else |A x k|)
      (fun k _ => ite_nonneg le_rfl (abs_nonneg _)) (Finset.mem_univ i))
    by_cases hi : i ∈ σ <;> simp [Q, hi, A]
  have hxle : ‖x‖ ≤ κ * (‖A (π x)‖ + L1) :=
    (hκb ⟨j, hj, hj₀⟩ x).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hQ) hκ.le)
  exact climb_rate_pos hε.1 hb0 (inv_le_one_of_one_le₀ (by exact_mod_cast hσne)) hεb hL1
    (norm_nonneg (A (π x))) hκ hx0 (by linarith [hmain, hsecond]) (by linarith [hdav, hPb, hAn])
    hxle hηb hη.le

/-- **The rates at a triangle.** Near the barycentre of a triangle the forms of the height and of
the mean grow along the linear field by themselves, up to the kernel part and small errors. -/
theorem exists_triangle_rates (hW : IsVelocity T W) (hπ : IsCarrierProjection W y₀ π)
    (hc : coord T y₀ = carrierCentre (coord T y₀)) (h3 : (carrier (coord T y₀)).card = 3) :
    ∃ C > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ y in 𝓝 y₀, ∀ j, IsTop T j → coord T y ∈ closedFace j →
      ∀ V, differential (𝓡 4) (𝓡 4) (chartAt E4 y₀) y V = centreField y₀ π (chartAt E4 y₀ y) →
        ∀ p, IsRanking (coord T y) p →
          height (coord T y) -
              C * ‖chartAt E4 y₀ y - chartAt E4 y₀ y₀ - π (chartAt E4 y₀ y - chartAt E4 y₀ y₀)‖ -
              η * ‖chartAt E4 y₀ y - chartAt E4 y₀ y₀‖ ≤ rankHeight p (W j y V) ∧
          1 / 3 - topMean (coord T y) - η * ‖chartAt E4 y₀ y - chartAt E4 y₀ y₀‖ ≤
            rankMean p (W j y V) := by
  classical
  set a₀ := coord T y₀ with ha₀
  have hval : ∀ i, a₀ i = 1 / 3 ∨ a₀ i = 0 := fun i => by
    rw [hc, carrierCentre]
    split_ifs
    · exact Or.inl (by rw [show Finset.univ.filter (fun k => 0 < a₀ k) = carrier a₀ from rfl, h3]
                       norm_num)
    · exact Or.inr rfl
  clear hc
  -- the rankings of the barycentre
  have htop : ∀ p, IsRanking a₀ p → a₀ (p 0) = 1 / 3 ∧ a₀ (p 1) = 1 / 3 ∧ a₀ (p 2) = 1 / 3 ∧
      a₀ (p 3) = 0 ∧ ∀ i, a₀ i ≠ 0 → i = p 0 ∨ i = p 1 ∨ i = p 2 := by
    intro p hp
    obtain ⟨hinj, hanti, hrest⟩ := hp
    set σ := carrier a₀
    have hmem : ∀ i, i ∈ σ ↔ a₀ i ≠ 0 := fun i => by
      rcases hval i with h | h <;> simp [σ, carrier, h]
    have h3' : a₀ (p 3) = 0 := by
      by_contra h
      have hsub : Finset.univ.image p ⊆ σ := by
        intro u hu
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
        rw [hmem]
        rcases hval (p m) with e | e
        · simp [e]
        · have := hanti m 3 (Fin.le_last m)
          rcases hval (p 3) with e' | e'
          · linarith
          · exact absurd e' h
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, h3] at hle
      omega
    have hsub : σ ⊆ {p 0, p 1, p 2} := by
      intro u hu
      rw [hmem] at hu
      by_cases hr : u ∈ range p
      · obtain ⟨m, rfl⟩ := hr
        fin_cases m <;> simp_all
      · have h := hrest u hr
        rw [h3'] at h
        exact absurd (le_antisymm h ((coord_mem_stdSimplex T y₀).1 u)) hu
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact Finset.card_le_three)
    have hm : ∀ m, m = p 0 ∨ m = p 1 ∨ m = p 2 → a₀ m = 1 / 3 := fun m hm =>
      (hval m).resolve_right ((hmem m).1 (heq ▸ by simpa using hm))
    exact ⟨hm _ (.inl rfl), hm _ (.inr (.inl rfl)), hm _ (.inr (.inr rfl)), h3', fun i hi => by
      simpa using hsub ((hmem i).2 hi)⟩
  set J := {j : Finset (Fin T.numVertices) // IsTop T j ∧ a₀ ∈ closedFace j}
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ (j : J) z, ‖W j.1 y₀ z‖ ≤ L * ‖z‖ :=
    ⟨_, Finset.sum_nonneg fun (j : J) _ => norm_nonneg (W j.1 y₀),
      fun j z => ((W j.1 y₀).le_opNorm z).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun j : J => ‖W j.1 y₀‖) (fun j _ => norm_nonneg _)
          (Finset.mem_univ j)) (norm_nonneg z))⟩
  refine ⟨8 * L + 1, by positivity, fun η hη => ?_⟩
  filter_upwards [hW.eventually_near y₀ π (show 0 < η / 8 by positivity),
    ((continuous_coord T).tendsto y₀).eventually (eventually_isRanking a₀)]
    with y hy hrank j hj hyj V hV p hp
  obtain ⟨hj₀, hy'⟩ := hy j hj hyj
  obtain ⟨h1, h2⟩ := hy' V hV
  obtain ⟨e0, e1, e2, e3, hothers⟩ := htop p (hrank p hp)
  obtain ⟨-, eh, em⟩ := hp.eval
  set x := chartAt E4 y₀ y - chartAt E4 y₀ y₀
  set A := W j y₀
  have hp' : ∀ i, |coord T y i - a₀ i - A x i| ≤ η / 8 * ‖x‖ := fun i => by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans h1
  have hq : ∀ i, |W j y V i - A ((2 : ℝ) • π x - x) i| ≤ η / 8 * ‖x‖ := fun i => by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans h2
  have hn : ∀ i, |A (x - π x) i| ≤ L * ‖x - π x‖ := fun i =>
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans (hL ⟨j, hj, hj₀⟩ _)
  have hEi : ∀ i, A ((2 : ℝ) • π x - x) i = A x i - 2 * A (x - π x) i := fun i => by simp; ring
  have hsum3 : A (π x) (p 0) + A (π x) (p 1) + A (π x) (p 2) = 0 := by
    have hs : ∑ i ∈ ({p 0, p 1, p 2} : Finset _), A (π x) i = ∑ i, A (π x) i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hπ.supported x j hj hj₀ i
        (by_contra fun h => hi (by simpa using hothers i h))
    rw [((hW.bijective y₀ j hj hj₀).2.1 (π x)).2] at hs
    rw [Finset.sum_insert (by simp [hp.1.eq_iff]), Finset.sum_insert (by simp [hp.1.eq_iff]),
      Finset.sum_singleton] at hs
    linarith
  have hA3 : A (π x) (p 3) = 0 := hπ.supported x j hj hj₀ _ e3
  constructor
  · rw [eh]
    simp only [rankHeight]
    linarith [abs_le.1 (hp' (p 0)), abs_le.1 (hp' (p 1)), abs_le.1 (hp' (p 2)),
      abs_le.1 (hq (p 0)), abs_le.1 (hq (p 1)), abs_le.1 (hq (p 2)), hEi (p 0), hEi (p 1),
      hEi (p 2), abs_le.1 (hn (p 0)), abs_le.1 (hn (p 1)), abs_le.1 (hn (p 2)),
      mul_nonneg (le_of_lt hη) (norm_nonneg x), norm_nonneg (x - π x)]
  · rw [em]
    simp only [rankMean]
    have hE : ∀ i, A ((2 : ℝ) • π x - x) i = 2 * A (π x) i - A x i := fun i => by simp
    linarith [abs_le.1 (hp' (p 0)), abs_le.1 (hp' (p 1)), abs_le.1 (hp' (p 2)),
      abs_le.1 (hp' (p 3)), abs_le.1 (hq (p 0)), abs_le.1 (hq (p 1)), abs_le.1 (hq (p 2)),
      abs_le.1 (hq (p 3)), hE (p 0), hE (p 1), hE (p 2), hE (p 3),
      mul_nonneg (le_of_lt hη) (norm_nonneg x)]

end HandleCalculus.ChainMail

end
