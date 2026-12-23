/-
Two triangulations of a tame pair have a common subdivision after an isotopy keeping the link.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Common
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Main
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Straighten

/-!
# The pair Hauptvermutung with isotopy

Two finite triangulations of a closed 3-manifold with a tame link, in each of which the link is a
union of edges, have subdivisions that an isotopy keeping the link carries onto one another.

Route: both are smoothed with the link straight, brought into one smooth structure in which the
link has smooth tubes, and made piecewise affine to each other by Whitehead's method for pairs.

## Main result

* `SpineCalculus.exists_isotopic_common_subdivision`
-/

noncomputable section

open Set Function Geometry
open scoped Manifold ContDiff

namespace SpineCalculus

open Canon

/-- Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E3 M]

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E3 M] in
/-- Two edges of the link at each vertex that goes to it, counted along each edge of the link. -/
theorem ncard_edges_at {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [DecidableEq G]
    {J : SimplicialComplex ℝ G} {j : G → M} {L : Set M} {Q : Finset (Finset G)}
    (hQ : ∀ e ∈ Q, e ∈ J.faces ∧ e.card = 2)
    (hQ2 : ∀ v, {v} ∈ J.faces → j v ∈ L → (Q.filter (v ∈ ·)).card = 2)
    (hQL : j '' (⋃ e ∈ Q, convexHull ℝ (e : Set G)) = L) :
    ∀ e ∈ (Q : Set (Finset G)), ∀ v ∈ e, {e' ∈ (Q : Set (Finset G)) | v ∈ e'}.ncard = 2 := by
  intro e he v hv
  rw [show {e' ∈ (Q : Set (Finset G)) | v ∈ e'} = ↑(Q.filter (v ∈ ·)) by ext; simp,
    ncard_coe_finset]
  exact hQ2 v (J.down_closed (hQ e he).1 (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v))
    (hQL ▸ mem_image_of_mem j (mem_iUnion₂.2 ⟨e, he, subset_convexHull ℝ _ hv⟩))

open scoped Classical in
/-- **The pair Hauptvermutung, with isotopy.**  Two finite triangulations of a closed 3-manifold in
which the same tame link is a union of edges, two at each vertex, have subdivisions with the same
simplices after an isotopy which keeps the link. -/
theorem exists_isotopic_common_subdivision {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {L : Set M} (hL : QuantumHyperbolic.IsTameLink L)
    {K : SimplicialComplex ℝ E} {f : E → M} (hK : K.faces.Finite) (hf : BijOn f K.space univ)
    (hfc : ContinuousOn f K.space) {P : Finset (Finset E)}
    (hP : ∀ e ∈ P, e ∈ K.faces ∧ e.card = 2)
    (hP2 : ∀ v, {v} ∈ K.faces → f v ∈ L → (P.filter (v ∈ ·)).card = 2)
    (hPL : f '' (⋃ e ∈ P, convexHull ℝ (e : Set E)) = L)
    {K' : SimplicialComplex ℝ E'} {g : E' → M} (hK' : K'.faces.Finite)
    (hg : BijOn g K'.space univ) (hgc : ContinuousOn g K'.space) {P' : Finset (Finset E')}
    (hP' : ∀ e ∈ P', e ∈ K'.faces ∧ e.card = 2)
    (hP2' : ∀ v, {v} ∈ K'.faces → g v ∈ L → (P'.filter (v ∈ ·)).card = 2)
    (hPL' : g '' (⋃ e ∈ P', convexHull ℝ (e : Set E')) = L) :
    ∃ (h : M ≃ₜ M) (T : SimplicialComplex ℝ E) (T' : SimplicialComplex ℝ E') (τ : E → E'),
      IsIsotopicToIdRel ∅ h ∧ h '' L = L ∧ T.faces.Finite ∧ T'.faces.Finite ∧
      IsSubdivision T K ∧ IsSubdivision T' K' ∧ T'.faces = Finset.image τ '' T.faces ∧
      (∀ s ∈ T.faces, ∃ a : E →ᴬ[ℝ] E', EqOn τ a (convexHull ℝ (s : Set E))) ∧
      BijOn τ K.space K'.space ∧ EqOn (g ∘ τ) (h ∘ f) K.space := by
  obtain ⟨cs₁, h₁, hm₁, hi₁, hs₁, hf₁⟩ := exists_straight_isC1Triangulation (M := M) hK hf hfc
    (H := (P : Set (Finset E))) (fun e he => (hP e he).1) (fun e he => (hP e he).2)
    (ncard_edges_at hP hP2 hPL)
  obtain ⟨cs₂, h₂, hm₂, hi₂, hs₂, hg₂⟩ := exists_straight_isC1Triangulation (M := M) hK' hg hgc
    (H := (P' : Set (Finset E'))) (fun e he => (hP' e he).1) (fun e he => (hP' e he).2)
    (ncard_edges_at hP' hP2' hPL')
  simp only [Finset.mem_coe, hPL] at hs₁
  simp only [Finset.mem_coe, hPL'] at hs₂
  obtain ⟨cs₀, k, σ, hm₀, hσ, hσl, hd, rfl⟩ := hL.exists_smoothTubes fun y =>
    ⟨chartAt E3 y, mem_chart_source E3 y⟩
  obtain ⟨u, hu, huL, hf₀⟩ :=
    exists_isC1Triangulation_keeping hm₁ hσ hσl hd hi₁ hs₁ hf₁
  obtain ⟨u', hu', huL', hg₀⟩ :=
    exists_isC1Triangulation_keeping hm₂ hσ hσl hd hi₂ hs₂ hg₂
  obtain ⟨w, τ, hw, hwL, hτ, hbij, hgτ⟩ := exists_isotopic_piecewiseAffine hσ hσl hd hf₀ hK hg₀
    hK' (H := (P : Set (Finset E))) (fun e he => (hP e he).1)
    (by simp only [Finset.mem_coe]; rw [image_comp, hPL, huL])
    (H' := (P' : Set (Finset E'))) (fun e he => (hP' e he).1)
    (by simp only [Finset.mem_coe]; rw [image_comp, hPL', huL'])
  obtain ⟨T, T', hT, hT', hsub, hsub', himg, haff⟩ :=
    exists_common_subdivision_of_bijOn hK hK' hτ hbij
  refine ⟨(u.trans w).trans u'.symm, T, T', τ, (hu.trans hw).trans hu'.symm, ?_, hT, hT', hsub,
    hsub', himg, haff, hbij, fun z hz => ?_⟩
  · show (u'.symm ∘ w ∘ u) '' _ = _
    rw [image_comp, image_comp, huL, hwL]
    conv_lhs => rw [← huL', ← image_comp, u'.symm_comp_self, image_id]
  · show g (τ z) = u'.symm (w (u (f z)))
    exact (u'.symm_apply_eq.2 (hgτ hz).symm).symm

end SpineCalculus

end
