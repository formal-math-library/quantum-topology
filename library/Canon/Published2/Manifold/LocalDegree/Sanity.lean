/-
Tests for maps of oriented manifolds that preserve orientation at a point.
-/
import Canon.Lemmas.SharedLemmasB.LocalOrientation
import Canon.Lemmas.FurtherTheory.LocalSign
import Canon.Lemmas.Links2.Manifold.LocalDegreeDeformation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Manifold.Orientation.LocalSign
import Canon.Published2.Manifold.LocalDegree
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests for `Published2.LocalDegree.PreservesOrientationAt`

* A homeomorphism preserves orientation in the sense of the library exactly when it does so at
  every interior point; a map that is differentiable with injective differential preserves
  orientation exactly when its differential does, and exactly when it preserves the generators of
  local homology; a map of a vector space with a constant orientation preserves it exactly when its
  local degree is one; for maps from Euclidean space it is the local sign `1` of the library.
* Composites; both orientations reversed; no map both preserves and reverses orientation.
* The cube of the line preserves orientation at the origin, where its derivative vanishes; the sign
  change reverses it; the square does neither; at a boundary point nothing preserves orientation.
-/

namespace Published2.LocalDegreeSanity

open scoped Manifold Topology
open Module Set Metric Filter Published2.LocalDegree

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A homeomorphism preserves orientation in the sense of the library exactly when it preserves
orientation at every interior point. -/
theorem homeomorphPreserves_iff {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {h : M ≃ₜ M'} :
    o.HomeomorphPreserves o' h ↔
      ∀ x : M, I.IsInteriorPoint x → PreservesOrientationAt o o' h x := by
  rw [Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart]
  refine forall₂_congr fun x hx => ⟨?_, ?_⟩
  · rintro ⟨A, U, G, hA, hU, hG, hv⟩
    refine ⟨hx, h.continuous.continuousAt, A, hA, ?_⟩
    let A' : E ≃ₗ[ℝ] E' := A
    have : FiniteDimensional ℝ E' := A'.finiteDimensional
    let B : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (A'.symm : E' →ₗ[ℝ] E)
    have hB : ∀ w : E, B (A' w) = w := fun w => A'.symm_apply_apply w
    have hB0 : ∀ w : E', B w = 0 ↔ w = 0 := fun w => A'.symm.map_eq_zero_iff
    set p : E := extChartAt I x x
    set q : E' := extChartAt I' (h x) (h x)
    set F : E → E' := writtenInExtChartAt I I' x h
    have hF : ∀ v ∈ U, G (v, 0) = F v := fun v hv' => (hv v hv').1
    have hFp : F p = q := by simp [F, p, q, writtenInExtChartAt]
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hcont : ContinuousAt F p :=
      ((hG.comp (continuousOn_id.prodMk continuousOn_const)
        (fun v hv' => ⟨hv', left_mem_Icc.2 zero_le_one⟩)).continuousAt hU).congr
          (Filter.eventually_of_mem hU hF)
    refine isOrientationPreservingAt_of_homotopy (g := B ∘ F)
      (B.continuous.continuousAt.comp hcont) hε (fun t y => B (G (y, t) - q)) ?_ ?_ ?_ ?_
    · have h1 : ContinuousOn (fun z : ℝ × E => G (z.2, z.1))
          (Icc (0 : ℝ) 1 ×ˢ (ball p ε \ {p})) :=
        hG.comp (by fun_prop : Continuous fun z : ℝ × E => (z.2, z.1)).continuousOn
          (fun z hz => ⟨hball hz.2.1, hz.1⟩)
      exact B.continuous.comp_continuousOn (h1.sub continuousOn_const)
    · intro y hy
      show B (G (y, 0) - q) = B (F y) - B (F p)
      rw [hF y (hball hy.1), hFp, map_sub]
    · intro y hy
      show B (G (y, 1) - q) = y - p
      rw [(hv y (hball hy.1)).2.1]
      exact hB _
    · intro t ht y hy h0
      exact hy.2 (((hv y (hball hy.1)).2.2 t ht).1 (sub_eq_zero.1 ((hB0 _).1 h0)))
  · rintro ⟨-, -, A, hA, hop⟩
    let A' : E ≃ₗ[ℝ] E' := A
    have : FiniteDimensional ℝ E' := A'.finiteDimensional
    let C : E →L[ℝ] E' := LinearMap.toContinuousLinearMap (A' : E →ₗ[ℝ] E')
    have hC : ∀ w : E', C (A'.symm w) = w := fun w => A'.apply_symm_apply w
    set p : E := extChartAt I x x
    set q : E' := extChartAt I' (h x) (h x)
    have hFp : writtenInExtChartAt I I' x h p = q := by simp [p, q, writtenInExtChartAt]
    obtain ⟨U, G, hU, hG, hv⟩ := exists_deformation hop
    have hq : C (A'.symm (writtenInExtChartAt I I' x h p)) = q := (hC _).trans hFp
    refine ⟨A, U, C ∘ G, hA, hU, C.continuous.comp_continuousOn hG, fun v hvU => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hv v hvU
    refine ⟨(congrArg C h0).trans (hC _), ?_, fun t ht => ?_⟩
    · rw [← hq]
      exact (map_sub C _ _).symm.trans (congrArg C h1)
    · rw [← h2 t ht, ← hq]
      exact A'.injective.eq_iff

/-- If a map and its composite with a linear automorphism both have local degree one at a point,
then the automorphism has positive determinant, for any norm. -/
theorem det_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : V → V} {x : V} (L : V ≃L[ℝ] V) (hg : IsOrientationPreservingAt g x)
    (hLg : IsOrientationPreservingAt (L ∘ g) x) :
    0 < LinearMap.det (L.toLinearEquiv : V →ₗ[ℝ] V) := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have h := FurtherTheory.det_pos_of_preserves_comp ((e.symm.trans L).trans e) (hg.conj e)
    ((hLg.conj e).congr (Eventually.of_forall fun y => by simp))
  exact h.trans_eq (LinearMap.det_conj (L.toLinearEquiv : V →ₗ[ℝ] V) e.toLinearEquiv)

/-- No map both preserves and reverses orientation at a point. -/
theorem not_neg {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {f : M → M'}
    {x : M} (h : PreservesOrientationAt o o' f x) : ¬ PreservesOrientationAt o (-o') f x := by
  rintro ⟨-, -, B, hB, hop'⟩
  obtain ⟨-, -, A, hA, hop⟩ := h
  let A' : E ≃ₗ[ℝ] E' := A
  let B' : E ≃ₗ[ℝ] E' := B
  let L : E ≃L[ℝ] E := (A'.trans B'.symm).toContinuousLinearEquiv
  have hL : 0 < LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) :=
    det_pos L hop (hop'.congr (Eventually.of_forall fun v =>
      (congrArg B'.symm (A'.apply_symm_apply _)).symm))
  let ox : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun x
  have h1 := (_root_.Orientation.map_eq_iff_det_pos ox L.toLinearEquiv (Fintype.card_fin _)).2 hL
  have h2 : (A'.trans B'.symm).trans B' = A' := LinearEquiv.ext fun v => B'.apply_symm_apply _
  have h3 := Manifold.Orientation.PreservesAt.reindex_map_trans (A'.trans B'.symm) B' rfl
    B'.finrank_eq A'.finrank_eq ox
  rw [h2, Manifold.Orientation.reindex_finCongr_self] at h3
  have h4 : o'.toFun (f x) = -o'.toFun (f x) :=
    (hA.symm.trans (h3.trans (congrArg (fun t => _root_.Orientation.reindex ℝ E'
      (finCongr B'.finrank_eq) (_root_.Orientation.map _ B' t)) h1))).trans hB
  exact Module.Ray.ne_neg_self _ h4

/-- Reversing both orientations changes nothing. -/
theorem neg_neg_iff {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {f : M → M'}
    {x : M} : PreservesOrientationAt (-o) (-o') f x ↔ PreservesOrientationAt o o' f x := by
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun A =>
    and_congr_left fun _ => ?_
  have key := Manifold.Orientation.reindex_map_neg A.finrank_eq A (o.toFun x)
  exact ⟨fun h => neg_injective (key.symm.trans h), fun h => key.trans (congrArg Neg.neg h)⟩

/-- Where a map is differentiable with injective differential, and continuous near the point, the
notion is that of the library through the differential. -/
theorem preservesAt_iff {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {f : M → M'} {x : M} (hx : I.IsInteriorPoint x) (hd : MDifferentiableAt I I' f x)
    (hinj : Function.Injective (mfderiv I I' f x)) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    PreservesOrientationAt o o' f x ↔ o.PreservesAt o' f x := by
  let D : E →L[ℝ] E' := mfderiv I I' f x
  set p : E := extChartAt I x x
  set F : E → E' := writtenInExtChartAt I I' x f
  have hF : HasFDerivAt F D p := hd.hasMFDerivAt.2.hasFDerivAt (range_mem_nhds_isInteriorPoint hx)
  constructor
  · rintro ⟨-, -, A, hA, hop⟩
    let A' : E ≃ₗ[ℝ] E' := A
    have : FiniteDimensional ℝ E' := A'.finiteDimensional
    let B : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (A'.symm : E' →ₗ[ℝ] E)
    have hAB : ∀ w : E', A' (B w) = w := fun w => A'.apply_symm_apply w
    have hk : HasFDerivAt (B ∘ F) (B.comp D) p := B.hasFDerivAt.comp p hF
    have hBD : Function.Injective (B.comp D) := fun a b hab => hinj (by
      have h3 : A' (B (D a)) = A' (B (D b)) := congrArg A' hab
      rwa [hAB, hAB] at h3)
    have hne : (B.comp D).det ≠ 0 := fun h0 =>
      (LinearMap.bot_lt_ker_of_det_eq_zero (f := ((B.comp D : E →L[ℝ] E) : E →ₗ[ℝ] E)) h0).ne'
        (LinearMap.ker_eq_bot.2 hBD)
    have hdet : 0 < (B.comp D).det := by
      by_contra hneg
      exact not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hk
        (lt_of_le_of_ne (not_lt.1 hneg) hne) hop
    let C : E ≃ₗ[ℝ] E := ((B.comp D).toContinuousLinearEquivOfDetNeZero hne).toLinearEquiv
    let ox : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun x
    have hCo : _root_.Orientation.map (Fin (finrank ℝ E)) C ox = ox :=
      (_root_.Orientation.map_eq_iff_det_pos ox C (Fintype.card_fin _)).2 hdet
    refine ⟨C.trans A', fun w => hAB (D w), ?_⟩
    refine (Manifold.Orientation.PreservesAt.reindex_map_trans C A' rfl A'.finrank_eq
      (C.trans A').finrank_eq ox).trans ?_
    rw [Manifold.Orientation.reindex_finCongr_self, hCo]
    exact hA
  · rintro ⟨A, hAD, hA⟩
    refine ⟨hx, hd.continuousAt, A, hA, ?_⟩
    let A' : E ≃ₗ[ℝ] E' := A
    have : FiniteDimensional ℝ E' := A'.finiteDimensional
    let B : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (A'.symm : E' →ₗ[ℝ] E)
    refine isOrientationPreservingAt_of_hasFDerivAt_id (g := B ∘ F) ?_ ?_
    · have hk : HasFDerivAt (B ∘ F) (B.comp D) p := B.hasFDerivAt.comp p hF
      rwa [show B.comp D = ContinuousLinearMap.id ℝ E from ContinuousLinearMap.ext fun v =>
        (congrArg A'.symm (hAD v)).symm.trans (A'.symm_apply_apply v)] at hk
    · have h1 : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ f y ∈ (extChartAt I' (f x)).source :=
        hc.and (hd.continuousAt.eventually (extChartAt_source_mem_nhds (f x)))
      have h2 : (extChartAt I x).target ∈ 𝓝 p :=
        mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
      have h3 : Tendsto (extChartAt I x).symm (𝓝 p) (𝓝 x) := by
        simpa only [p, ContinuousAt, extChartAt_to_inv] using continuousAt_extChartAt_symm (I := I) x
      filter_upwards [h3.eventually h1, eventually_mem_nhds_iff.2 h2] with v hv hv'
      refine B.continuous.continuousAt.comp ?_
      refine ContinuousAt.comp (g := extChartAt I' (f x)) ?_
        (ContinuousAt.comp (g := f) hv.1 ?_)
      · exact continuousAt_extChartAt' hv.2
      · exact (continuousOn_extChartAt_symm x).continuousAt hv'

/-- Where a map between manifolds without boundary of dimension `n ≠ 0` is continuously
differentiable with bijective differential, it preserves orientation exactly when it preserves the
generators of local homology that belong to the orientations. -/
theorem iff_preserves_localHomology {M N : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace N] [T2Space N] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E H'} [ChartedSpace H M]
    [IsManifold I 1 M] [BoundarylessManifold I M] [ChartedSpace H' N] [IsManifold I' 1 N]
    [BoundarylessManifold I' N] (hn : finrank ℝ E ≠ 0) {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' N} {μ : TopManifold.ROrientation ℤ (finrank ℝ E) M}
    {μ' : TopManifold.ROrientation ℤ (finrank ℝ E) N} (hμ : SharedLemmasB.IsHomologicalForm o μ)
    (hμ' : SharedLemmasB.IsHomologicalForm o' μ') {f : M → N} {x : M}
    (hf : ContMDiffAt I I' 1 f x) (hd : Function.Bijective (mfderiv I I' f x)) :
    PreservesOrientationAt o o' f x ↔ Export.Manifold.PreservesOrientationAt μ μ' f x := by
  rw [preservesAt_iff BoundarylessManifold.isInteriorPoint (hf.mdifferentiableAt one_ne_zero)
    hd.1 (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf).mono fun _ h => h.continuousAt),
    SharedLemmasB.preservesAt_iff_preservesOrientationAt hn hμ hμ' hf, and_iff_right hd]

/-- Composites: the middle point may be read in its own chart, as both maps are. -/
theorem comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
    [FiniteDimensional ℝ E'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {o'' : Manifold.Orientation I'' M''} {f : M → M'} {g : M' → M''} {x : M}
    (hg : PreservesOrientationAt o' o'' g (f x)) (hf : PreservesOrientationAt o o' f x) :
    PreservesOrientationAt o o'' (g ∘ f) x := by
  obtain ⟨-, hgc, B, hB, hgo⟩ := hg
  obtain ⟨hx, hfc, A, hA, hfo⟩ := hf
  refine ⟨hx, hgc.comp hfc, A.trans B, ?_, ?_⟩
  · refine (Manifold.Orientation.PreservesAt.reindex_map_trans A B A.finrank_eq B.finrank_eq
      (A.trans B).finrank_eq (o.toFun x)).trans ?_
    exact (congrArg (fun t => _root_.Orientation.reindex ℝ _ (finCongr B.finrank_eq)
      (_root_.Orientation.map _ B t)) hA).trans hB
  · let A' : E ≃ₗ[ℝ] E' := A
    let B' : E' ≃ₗ[ℝ] E'' := B
    set p : E := extChartAt I x x
    have hp : writtenInExtChartAt I I' x f p = extChartAt I' (f x) (f x) := by
      simp [p, writtenInExtChartAt]
    have h1 := hgo.conj A'.toContinuousLinearEquiv.symm
    rw [← hp] at h1
    refine (IsOrientationPreservingAt.comp (x := p) h1 hfo).congr ?_
    have h3 : Tendsto (extChartAt I x).symm (𝓝 p) (𝓝 x) := by
      simpa only [p, ContinuousAt, extChartAt_to_inv] using continuousAt_extChartAt_symm (I := I) x
    filter_upwards [h3.eventually (hfc.eventually (extChartAt_source_mem_nhds (I := I') (f x)))]
      with v hv
    have h5 : (extChartAt I' (f x)).symm (writtenInExtChartAt I I' x f v) =
        f ((extChartAt I x).symm v) := (extChartAt I' (f x)).left_inv hv
    show A'.symm (B'.symm (extChartAt I'' (g (f x)) (g ((extChartAt I' (f x)).symm
      (A' (A'.symm (writtenInExtChartAt I I' x f v))))))) = _
    rw [A'.apply_symm_apply, h5]
    rfl

end General

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a vector space with a constant orientation the notion is local degree one. -/
theorem model_iff (s : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (f : E → E) (x : E) :
    PreservesOrientationAt (Manifold.Orientation.ofModel 𝓘(ℝ, E) s)
        (Manifold.Orientation.ofModel 𝓘(ℝ, E) s) f x ↔ IsOrientationPreservingAt f x := by
  have hx : extChartAt 𝓘(ℝ, E) x x = x := by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id]
  constructor
  · rintro ⟨-, -, A, hA, hop⟩
    let A' : E ≃ₗ[ℝ] E := A
    have hdet : 0 < LinearMap.det (A' : E →ₗ[ℝ] E) :=
      (_root_.Orientation.map_eq_iff_det_pos s A' (Fintype.card_fin _)).1
        ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hA)
    let Ac : E →L[ℝ] E := LinearMap.toContinuousLinearMap (A' : E →ₗ[ℝ] E)
    have h1 := (Ac.isOrientationPreservingAt_of_det_pos hdet _).comp hop
    have h2 : Ac ∘ (fun v : E => A.symm (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x f v : E)) = f :=
      funext fun v => by
        rw [writtenInExtChartAt_model_space]
        exact A'.apply_symm_apply (f v)
    exact hx ▸ h2 ▸ h1
  · intro h
    refine ⟨BoundarylessManifold.isInteriorPoint, h.1, LinearEquiv.refl ℝ E, ?_, ?_⟩
    · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
      exact DFunLike.congr_fun
        (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _
    · rw [hx, writtenInExtChartAt_model_space]
      exact h

/-- The cube of the line preserves orientation at the origin, where its derivative vanishes, so
that it does not preserve orientation there through the differential. -/
theorem cube (s : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    PreservesOrientationAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s)
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s) (fun y : ℝ => y ^ 3) 0 ∧
      ¬ (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s) (fun y : ℝ => y ^ 3) 0 := by
  refine ⟨(model_iff s _ _).2 ?_, ?_⟩
  · refine isOrientationPreservingAt_real_iff.2 ⟨1, one_pos, by fun_prop, fun y hy => ?_⟩
    have hy0 : y ≠ 0 := hy.2
    rw [show (y ^ 3 - 0 ^ 3) * (y - 0) = y ^ 4 by ring]
    positivity
  · rintro ⟨A, hA, -⟩
    have h3 : HasFDerivAt (fun x : ℝ => x ^ 3)
        (ContinuousLinearMap.toSpanSingleton ℝ (3 * (0 : ℝ) ^ 2)) 0 := by
      simpa using (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt
    have h4 : (show ℝ ≃ₗ[ℝ] ℝ from A) 1 = 0 := by
      have h5 := hA (1 : ℝ)
      rw [mfderiv_eq_fderiv, h3.fderiv] at h5
      refine h5.trans ?_
      change (1 : ℝ) • (3 * (0 : ℝ) ^ 2) = 0
      norm_num
    exact one_ne_zero ((show ℝ ≃ₗ[ℝ] ℝ from A).injective
      (h4.trans (map_zero (show ℝ ≃ₗ[ℝ] ℝ from A)).symm))

/-- The sign change of the line carries one of its orientations to the other at every point, and
preserves neither. -/
theorem sign_change (s : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) (x : ℝ) :
    PreservesOrientationAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s)
        (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s) (fun y : ℝ => -y) x ∧
      ¬ PreservesOrientationAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s)
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s) (fun y : ℝ => -y) x := by
  have h : PreservesOrientationAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s)
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s) (fun y : ℝ => -y) x := by
    refine ⟨BoundarylessManifold.isInteriorPoint, continuous_neg.continuousAt,
      LinearEquiv.neg ℝ, ?_, ?_⟩
    · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
      refine (_root_.Orientation.map_eq_neg_iff_det_neg s (LinearEquiv.neg ℝ) (by simp)).2 ?_
      rw [LinearMap.det_ring]
      exact neg_one_lt_zero
    · refine (isOrientationPreservingAt_id _).congr (Eventually.of_forall fun y => ?_)
      rw [writtenInExtChartAt_model_space]
      exact (neg_neg y).symm
  exact ⟨h, fun h' => not_neg h' h⟩

/-- The square of the line, which folds at the origin, preserves orientation there for no choice
of the two orientations. -/
theorem not_square (s t : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ¬ PreservesOrientationAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) t) (fun y : ℝ => y ^ 2) 0 := by
  rintro ⟨-, -, A, -, hop⟩
  let A' : ℝ ≃ₗ[ℝ] ℝ := A
  have hx : extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) 0 = 0 := by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id]
  have e : ∀ w : ℝ, A'.symm w = w * A'.symm 1 := fun w => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  obtain ⟨ε, hε, -, hpos⟩ := isOrientationPreservingAt_real_iff.1
    ((hx ▸ hop).congr (g' := fun y : ℝ => y ^ 2 * A'.symm 1) (Eventually.of_forall fun y => by
      rw [writtenInExtChartAt_model_space]
      exact e (y ^ 2)))
  have h1 := hpos (ε / 2) ⟨by simp [abs_of_pos hε, hε], (half_pos hε).ne'⟩
  have h2 := hpos (-(ε / 2)) ⟨by simp [abs_of_pos hε, hε], (neg_neg_of_pos (half_pos hε)).ne⟩
  simp only [sub_zero] at h1 h2
  nlinarith [h1, h2]

end Flat

/-- Nothing preserves orientation at a boundary point, not even the identity of the closed
half-line at its end. -/
theorem not_boundary (o o' : Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1)) :
    ¬ PreservesOrientationAt o o' id (0 : EuclideanHalfSpace 1) := by
  rintro ⟨h, -⟩
  have h1 : (𝓡∂ 1) (0 : EuclideanHalfSpace 1) ∈ interior (range (𝓡∂ 1)) := h
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
  exact lt_irrefl (0 : ℝ) h1

/-- For maps of Euclidean space into an oriented manifold, continuous at the point, the notion is
the sign `1` of the library. -/
theorem hasLocalSign_one_iff {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {f : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)} (hf : ContinuousAt f y) :
    PreservesOrientationAt (Manifold.Orientation.euclidean n) o f y ↔ o.HasLocalSign f y 1 := by
  have hy : extChartAt (𝓡 n) y y = y := by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id]
  constructor
  · rintro ⟨-, -, A, hA, hop⟩
    exact ⟨A, Or.inl ⟨rfl, (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hA⟩,
      (hy ▸ hop).congr (Eventually.of_forall fun z => rfl)⟩
  · rintro ⟨A, hA | hA, hop⟩
    · refine ⟨BoundarylessManifold.isInteriorPoint, hf, A,
        (Manifold.Orientation.reindex_finCongr_self _ _).trans hA.2, ?_⟩
      rw [hy]
      exact hop.congr (Eventually.of_forall fun z => rfl)
    · exact absurd hA.1 (by norm_num)

end Published2.LocalDegreeSanity
