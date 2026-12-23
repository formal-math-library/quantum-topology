import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Disc
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.DiscUnique
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.Homotopy.Lifting

/-!
# Coordinates in which a loop that bounds a disc is the unit circle

A smooth loop that is the edge of a topological disc in a marked surface is the unit circle in
coordinates defined on the whole plane, and the disc is the closed unit disc. The disc is a region
in a small piece of the surface without compact parts, embedded in a Euclidean space.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

lemma isPlaneEmbedding_conj : IsPlaneEmbedding fun z : ℂ => conj z :=
  .of_leftInverse Complex.conjCLE.contDiff (g := fun z => conj z)
    (fun _ => Complex.conjCLE.differentiableAt) Complex.conj_conj

section Embedded

variable {n : ℕ} {e : S.carrier → EuclideanSpace ℝ (Fin n)} {U : Set S.carrier}
  (he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e) (hei : IsEmbedding e)
  (hd : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e x))

/-- Plane coordinates in a surface give a patch of an embedded copy of it. -/
def IsPlaneParam.patch {P : ℂ → S.carrier} (h : IsPlaneParam P) (hPU : range P ⊆ U) :
    SurfacePatch (e '' U) where
  toFun := e ∘ P
  contDiff := contMDiff_iff_contDiff.1 (he.comp h.contMDiff)
  injective := hei.injective.comp h.injective
  injective_fderiv z := by
    have hc := mfderiv_comp z ((he (P z)).mdifferentiableAt (by simp))
      ((h.contMDiff z).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    intro a b hab
    rw [hc] at hab
    exact h.injective_mfderiv z (hd _ hab)
  mem z := mem_image_of_mem e (hPU (mem_range_self z))
  exists_open_image W hW := by
    obtain ⟨O, hO, hOe⟩ := hei.isInducing.isOpen_iff.1 (h.isOpen_image hW)
    refine ⟨O, hO, ?_⟩
    rw [image_comp]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem e (hPU (image_subset_range _ _ hx)), hOe.symm.subset hx⟩
    · rintro _ ⟨⟨x, -, rfl⟩, hx⟩
      exact mem_image_of_mem e (hOe.subset hx)

@[simp] lemma IsPlaneParam.patch_apply {P : ℂ → S.carrier} (h : IsPlaneParam P)
    (hPU : range P ⊆ U) (z : ℂ) : h.patch he hei hd hPU z = e (P z) :=
  rfl

include he hei hd in
/-- A patch of an embedded piece of a surface is given by plane coordinates in the surface. -/
lemma exists_param_of_patch (hcov : ∀ x ∈ U, ∃ P, IsPlaneParam P ∧ range P ⊆ U ∧ x ∈ range P)
    (φ : SurfacePatch (e '' U)) :
    ∃ g, IsPlaneParam g ∧ range g ⊆ U ∧ ∀ z, e (g z) = φ z := by
  choose g hgU hg using fun z => φ.mem z
  have key : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ g z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) g z) := fun z => by
    obtain ⟨P, hP, hPU, hz⟩ := hcov (g z) (hgU z)
    set ψ := hP.patch he hei hd hPU
    have hzψ : φ z ∈ range ψ := by
      obtain ⟨w, hw⟩ := hz
      exact ⟨w, by rw [← hg z, ← hw]; rfl⟩
    have hev : ∀ᶠ y in 𝓝 z, φ y ∈ range ψ :=
      (tendsto_nhdsWithin_iff.2 ⟨φ.continuous.continuousAt, .of_forall φ.mem⟩).eventually
        (ψ.range_mem_nhdsWithin hzψ)
    have heq : g =ᶠ[𝓝 z] P ∘ (ψ.inv ∘ φ) := hev.mono fun y hy =>
      hei.injective ((hg y).trans (ψ.apply_inv hy).symm)
    have hc := ψ.contDiffAt_inv_comp φ.contDiff.contDiffAt hev
    have hinj := ψ.injective_fderiv_inv_comp φ.contDiff.contDiffAt hev (φ.injective_fderiv z)
    refine ⟨(ContMDiffAt.comp z (hP.contMDiff _) hc.contMDiffAt).congr_of_eventuallyEq heq, ?_⟩
    rw [heq.mfderiv_eq, mfderiv_comp z ((hP.contMDiff _).mdifferentiableAt (by simp))
      (hc.contMDiffAt.mdifferentiableAt (by simp))]
    intro a b hab
    have hab' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ.inv ∘ φ) z) a =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ.inv ∘ φ) z) b := hP.injective_mfderiv _ hab
    rw [mfderiv_eq_fderiv] at hab'
    exact hinj hab'
  refine ⟨g, ⟨fun z => (key z).1, fun a b h => φ.injective ?_, fun z => (key z).2⟩,
    range_subset_iff.2 hgU, hg⟩
  rw [← hg a, ← hg b, h]

end Embedded

/-- Plane coordinates at an interior point inside a given neighbourhood. -/
lemma exists_planeParam {x : S.carrier} (hx : (𝓡∂ 2).IsInteriorPoint x) {W : Set S.carrier}
    (hW : W ∈ 𝓝 x) : ∃ g, IsPlaneParam g ∧ g 0 = x ∧ range g ⊆ W := by
  set e := extChartAt (𝓡∂ 2) x
  set L := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hWe : _root_.interior e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e x) := by
    refine inter_mem (isOpen_interior.mem_nhds ((𝓡∂ 2).isInteriorPoint_iff.1 hx))
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds ?_)
    rwa [extChartAt_to_inv]
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    (L.continuous.continuousAt.preimage_mem_nhds
      (show _root_.interior e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (L (L.symm (e x))) by
        rwa [L.apply_symm_apply]))
  set χ := OpenPartialHomeomorph.univBall (L.symm (e x)) ε with hχ
  have hχe := IsPlaneEmbedding.univBall (L.symm (e x)) ε
  have hmem : ∀ z, L (χ z) ∈ _root_.interior e.target ∩ e.symm ⁻¹' W := fun z => by
    refine hsub ?_
    rw [← OpenPartialHomeomorph.univBall_target (L.symm (e x)) hε]
    exact χ.map_source (by simp [hχ])
  have hsm : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun z => e.symm (L (χ z))) z := fun z =>
    (((contMDiffOn_extChartAt_symm x).mono interior_subset).contMDiffAt
      (isOpen_interior.mem_nhds (hmem z).1)).comp z
      (L.contDiff.comp hχe.contDiff).contMDiff.contMDiffAt
  have hright : ∀ z, e (e.symm (L (χ z))) = L (χ z) := fun z =>
    e.right_inv (interior_subset (hmem z).1)
  refine ⟨fun z => e.symm (L (χ z)), ⟨hsm, fun a b h => ?_, fun z a b hab => ?_⟩, ?_,
    range_subset_iff.2 fun z => (hmem z).2⟩
  · exact hχe.injective (L.injective ((hright a).symm.trans ((congrArg e h).trans (hright b))))
  · have hed : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (e.symm (L (χ z))) :=
      (contMDiffAt_extChartAt' (by
        simpa [e, extChartAt_source] using e.map_target (interior_subset (hmem z).1)) :
        ContMDiffAt _ _ ∞ e _).mdifferentiableAt (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (e ∘ fun z => e.symm (L (χ z))) z = fderiv ℝ (L ∘ χ) z := by
      rw [mfderiv_eq_fderiv]; congr 1; exact funext hright
    rw [mfderiv_comp z hed ((hsm z).mdifferentiableAt (by simp))] at h1
    have h2 : fderiv ℝ (L ∘ χ) z a = fderiv ℝ (L ∘ χ) z b := by
      rw [← h1]
      exact congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e _) hab
    rw [fderiv_comp z L.differentiableAt (hχe.contDiff.differentiable (by simp) z),
      L.fderiv] at h2
    exact hχe.injective_fderiv z (L.injective h2)
  · show e.symm (L (χ 0)) = x
    rw [hχ, OpenPartialHomeomorph.univBall_apply_zero, L.apply_symm_apply, extChartAt_to_inv]

namespace CurveDiagram

variable {D : CurveDiagram S} {i : Fin D.numCurves} {f : closedBall (0 : ℂ) 1 → S.carrier}

/-- A disc bounded by a loop consists of interior points. -/
lemma range_subset_interior (hi : D.isArc i = false) (hf : IsEmbedding f)
    (hfe : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i) :
    range f ⊆ {x | (𝓡∂ 2).IsInteriorPoint x} := by
  rw [range_disc_eq, hfe]
  refine union_subset (openDisc_subset_interior hf) ?_
  rintro _ ⟨t, -, rfl⟩
  exact D.isTransverse.isInteriorPoint (i := i) (by rw [hi]; trivial)

/-- A smooth loop bounding a disc is the unit circle in plane coordinates defined on the whole
plane, in which the disc is the closed unit disc and whose range lies in a given neighbourhood of
the disc. -/
theorem exists_disc_param (hi : D.isArc i = false) (hf : IsEmbedding f)
    (hfe : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i) {U : Set S.carrier} (hU : IsOpen U)
    (hfU : range f ⊆ U) :
    ∃ g, IsPlaneParam g ∧ g '' closedBall 0 1 = range f ∧ g '' sphere 0 1 = D.component i ∧
      range g ⊆ U := by
  have hinner : ∀ t, t ∈ innerDomain (D.isArc i) := fun t => by rw [hi]; trivial
  have hline : ∀ x ∈ D.component i, ∃ P, IsPlaneParam P ∧ P 0 = x ∧ range P ⊆ U ∧
      ∀ z, P z ∈ D.component i ↔ z.im = 0 := by
    rintro _ ⟨s, -, rfl⟩
    refine exists_line_param i (hinner s)
      (fun t _ h => exists_int_of_curve_eq hf hfe (hinner s) (hinner t) h.symm)
      (hU.mem_nhds (hfU (image_subset_range _ _ (hfe.symm.subset ⟨s, ?_, rfl⟩))))
    exact innerDomain_subset _ (hinner s)
  choose! P hP hP0 hPU hPline using hline
  set x₀ := D.curve i 0
  have hx₀ : x₀ ∈ D.component i := ⟨0, innerDomain_subset _ (hinner 0), rfl⟩
  obtain ⟨q, hq, hqf⟩ : ∃ q ∈ range (P x₀), q ∉ range f := by
    rcases (hP x₀ hx₀).side_subset hf (fun z => hfe ▸ hPline x₀ hx₀ z) with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨P x₀ (-Complex.I), mem_range_self _,
        Set.disjoint_left.1 h ⟨-Complex.I, by simp, rfl⟩⟩
    · exact ⟨P x₀ Complex.I, mem_range_self _, Set.disjoint_left.1 h ⟨Complex.I, by simp, rfl⟩⟩
  set W := range f ∪ ⋃ x ∈ D.component i, range (P x)
  have hWU : W ⊆ U := union_subset hfU (iUnion₂_subset hPU)
  have hWconn : IsPreconnected W := by
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    have hmemf : ∀ x ∈ D.component i, x ∈ range f := fun x hx =>
      image_subset_range _ _ (hfe.symm.subset hx)
    have hunion : W = ⋃ x : D.component i, (range f ∪ range (P x)) := by
      rw [iUnion_coe_set]
      refine subset_antisymm (union_subset (fun y hy => mem_iUnion₂.2 ⟨x₀, hx₀, .inl hy⟩)
        (iUnion₂_mono fun x _ => subset_union_right)) (iUnion₂_subset fun x hx =>
          union_subset_union_right _ fun y hy => mem_iUnion₂.2 ⟨x, hx, hy⟩)
    rw [hunion]
    refine isPreconnected_iUnion ⟨f ⟨0, mem_closedBall_self zero_le_one⟩,
      mem_iInter.2 fun _ => .inl (mem_range_self _)⟩ fun x => ?_
    exact (isPreconnected_range hf.continuous).union (x : S.carrier) (hmemf x x.2)
      ⟨0, hP0 x x.2⟩ (isPreconnected_range (hP x x.2).contMDiff.continuous)
  have hWint : W ⊆ {x | (𝓡∂ 2).IsInteriorPoint x} :=
    union_subset (range_subset_interior hi hf hfe) (iUnion₂_subset fun x hx =>
      range_subset_iff.2 (hP x hx).isInteriorPoint)
  have hWopen : IsOpen W := by
    have h : W = f '' {z | ‖(z : ℂ)‖ < 1} ∪ ⋃ x ∈ D.component i, range (P x) := by
      refine subset_antisymm (union_subset ?_ subset_union_right)
        (union_subset_union_left _ (image_subset_range _ _))
      rw [range_disc_eq, hfe]
      exact union_subset_union_right _ fun x hx => mem_iUnion₂.2 ⟨x, hx, 0, hP0 x hx⟩
    rw [h]
    exact (isOpen_openDisc hf).union (isOpen_biUnion fun x hx =>
      image_univ ▸ (hP x hx).isOpen_image isOpen_univ)
  set U₀ := W \ {q}
  have hU₀ : IsOpen U₀ := hWopen.sdiff isClosed_singleton
  have hfU₀ : range f ⊆ U₀ := fun y hy => ⟨.inl hy, fun h => hqf (h ▸ hy)⟩
  have hcov : ∀ x ∈ U₀, ∃ P, IsPlaneParam P ∧ range P ⊆ U₀ ∧ x ∈ range P := fun x hx => by
    obtain ⟨g, hg, hg0, hgU⟩ := exists_planeParam (hWint hx.1) (hU₀.mem_nhds hx)
    exact ⟨g, hg, hgU, 0, hg0⟩
  obtain ⟨n, e, he, hec, hd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 2) (M := S.carrier)
  have hei : IsEmbedding e := hec.isEmbedding
  set X := e '' U₀
  set C := e '' D.component i
  set Ω := range (e ∘ f)
  have hΩ : Ω = e '' range f := range_comp e f
  have hsurf : IsSmoothSurface X := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg, hgU, z, rfl⟩ := hcov x hx
    exact ⟨hg.patch he hei hd hgU, z, rfl⟩
  have hreg : IsRegion X Ω C :=
    { isCompact := isCompact_range (hei.continuous.comp hf.continuous)
      subset := hΩ.trans_subset (image_mono hfU₀)
      isConnected := ⟨⟨_, ⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩,
        haveI : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
          Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
        isPreconnected_range (hei.continuous.comp hf.continuous)⟩
      isConnected_boundary := by
        refine IsConnected.image ?_ e hei.continuous.continuousOn
        simp only [component, hi, paramDomain, Bool.cond_false, image_univ]
        exact isConnected_range (by
          simpa [hi, paramDomain, continuousOn_univ] using D.isTransverse.continuousOn i)
      boundary_subset := hΩ ▸ image_mono (hfe ▸ image_subset_range _ _)
      exists_lift := fun F => by
        have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
          (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
        have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
          (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
        set E := (hei.comp hf).toHomeomorph
        obtain ⟨t₀, ht₀⟩ : ∃ t, Circle.exp t = F (E ⟨0, mem_closedBall_self zero_le_one⟩) :=
          ⟨_, Circle.exp_arg _⟩
        obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
          (F.comp ⟨E, E.continuous⟩) ⟨0, mem_closedBall_self zero_le_one⟩ t₀ ht₀
        refine ⟨L.comp ⟨E.symm, E.symm.continuous⟩, fun x => ?_⟩
        simpa using congrFun hL (E.symm x)
      mem_nhdsWithin := fun y hy hyC => by
        obtain ⟨z, rfl⟩ := hy
        have hz : f z ∈ f '' {z | ‖(z : ℂ)‖ < 1} := by
          refine ((range_disc_eq (f := f)).subset (mem_range_self z)).resolve_right fun h => ?_
          exact hyC (mem_image_of_mem e (hfe ▸ h))
        obtain ⟨O, hO, hOe⟩ := hei.isInducing.isOpen_iff.1 (isOpen_openDisc hf)
        refine mem_of_superset (inter_mem_nhdsWithin X (hO.mem_nhds (hOe.symm.subset hz))) ?_
        rintro _ ⟨⟨x, -, rfl⟩, hxO⟩
        exact hΩ.symm.subset (mem_image_of_mem e (image_subset_range _ _ (hOe.subset hxO)))
      exists_patch := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨Q, hQ, hQ0, hQU, hQl⟩ : ∃ Q, IsPlaneParam Q ∧ Q 0 = x ∧ range Q ⊆ U₀ ∧
            ∀ z, Q z ∈ D.component i ↔ z.im = 0 := by
          obtain ⟨s, -, rfl⟩ := hx
          exact exists_line_param i (hinner s)
            (fun t _ h => exists_int_of_curve_eq hf hfe (hinner s) (hinner t) h.symm)
            (hU₀.mem_nhds (hfU₀ (image_subset_range _ _
              (hfe.symm.subset ⟨s, innerDomain_subset _ (hinner s), rfl⟩))))
        have hmem : ∀ z, (e (Q z) ∈ Ω ↔ Q z ∈ range f) ∧ (e (Q z) ∈ C ↔ z.im = 0) := fun z =>
          ⟨hΩ ▸ hei.injective.mem_set_image, hei.injective.mem_set_image.trans (hQl z)⟩
        have hedge : ∀ z : ℂ, z.im = 0 → Q z ∈ range f := fun z hz =>
          image_subset_range _ _ (hfe.symm.subset ((hQl z).2 hz))
        set φ := hQ.patch he hei hd hQU
        rcases hQ.side_subset hf (fun z => hfe ▸ hQl z) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · refine ⟨φ, congrArg e hQ0, fun z => ⟨(hmem z).1.trans ⟨fun hz => ?_, fun hz => ?_⟩,
            (hmem z).2⟩⟩
          · by_contra! hlt
            exact Set.disjoint_left.1 h₂ ⟨z, hlt, rfl⟩ hz
          · rcases hz.eq_or_lt with hz | hz
            exacts [hedge z hz.symm, image_subset_range _ _ (h₁ ⟨z, hz, rfl⟩)]
        · refine ⟨φ.comp isPlaneEmbedding_conj, by simp [φ, hQ0], fun z => ?_⟩
          simp only [SurfacePatch.comp_apply, φ, IsPlaneParam.patch_apply]
          refine ⟨(hmem _).1.trans ⟨fun hz => ?_, fun hz => ?_⟩, (hmem _).2.trans (by simp)⟩
          · by_contra! hlt
            exact Set.disjoint_left.1 h₂ ⟨conj z, by simpa using hlt, rfl⟩ hz
          · rcases hz.eq_or_lt with hz | hz
            exacts [hedge _ (by simpa using hz.symm),
              image_subset_range _ _ (h₁ ⟨conj z, by simpa using hz, rfl⟩)] }
  have hopen : ∀ K ⊆ X, IsCompact K → K.Nonempty → ∃ x ∈ K, K ∉ 𝓝[X] x := by
    intro K hKX hK hne
    by_contra! hall
    set K₀ := e ⁻¹' K
    have hK₀U : K₀ ⊆ U₀ := fun x hx => hei.injective.mem_set_image.1 (hKX hx)
    have hK₀ : IsOpen K₀ := isOpen_iff_mem_nhds.2 fun x hx => by
      have h : Tendsto e (𝓝 x) (𝓝[X] (e x)) := tendsto_nhdsWithin_iff.2
        ⟨hei.continuous.continuousAt, mem_of_superset (hU₀.mem_nhds (hK₀U hx))
          fun y hy => mem_image_of_mem e hy⟩
      exact h (hall _ hx)
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, hx, rfl⟩ := hKX hy
    have : W ⊆ K₀ := hWconn.subset_isClopen ⟨hK.isClosed.preimage hei.continuous, hK₀⟩
      ⟨x, hx.1, hy⟩
    exact (hK₀U (this (.inr (mem_iUnion₂.2 ⟨x₀, hx₀, hq⟩)))).2 rfl
  obtain ⟨φ, hφΩ, hφC⟩ := hreg.isClosedDisc hsurf hopen
  obtain ⟨g, hg, hgU, hgφ⟩ := exists_param_of_patch he hei hd hcov φ
  refine ⟨g, hg, hei.injective.image_injective ?_, hei.injective.image_injective ?_,
    hgU.trans (Set.sdiff_subset.trans hWU)⟩
  · rw [← hΩ, hφΩ, ← image_comp]
    exact image_congr fun z _ => hgφ z
  · show _ = C
    rw [hφC, ← image_comp]
    exact image_congr fun z _ => hgφ z

end CurveDiagram

end Canon.MarkedSurface

end
