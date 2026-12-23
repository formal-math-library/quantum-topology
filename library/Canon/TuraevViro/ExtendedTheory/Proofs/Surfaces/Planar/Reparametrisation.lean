/-
Triangulations of planar spaces made regular on open triangles.
-/
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Triangulation.Realization
import Canon.Triangulation.PositiveOrdering
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.JordanFilling

/-!
# Regular reparametrisation of planar triangulations

A triangulation of a subspace of the plane is reparametrised by any prescribed map of its edges,
and inside every triangle by a map with invertible derivative.

## Main results

* `TuraevViro.Surfaces.exists_regular_reparametrisation`: the reparametrisation.
-/

open Function Set Filter Metric AbstractSimplicialComplex TriangulationB
open scoped Topology

noncomputable section

namespace TuraevViro.Surfaces

/-- The standard triangle of the plane. -/
def planeTriangle : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

/-- The barycentric coordinates of a point of the plane for the standard triangle. -/
def triBary (z : ℂ) : Fin 3 → ℝ := ![1 - z.re - z.im, z.re, z.im]

theorem convex_planeTriangle : Convex ℝ planeTriangle :=
  (convex_halfSpace_re_ge 0).inter ((convex_halfSpace_im_ge 0).inter
    (convex_halfSpace_le (f := fun w : ℂ => w.re + w.im)
      ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩ 1))

theorem isCompact_planeTriangle : IsCompact planeTriangle := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_nonneg hz.1, abs_of_nonneg hz.2.1]
    linarith [hz.2.2]

/-- The inner points of the standard triangle have positive coordinates. -/
theorem interior_planeTriangle : interior planeTriangle = {z | ∀ k, 0 < triBary z k} := by
  have h3 : ∀ z, (∀ k, 0 < triBary z k) ↔ 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1 := fun z => by
    simp [triBary, Fin.forall_fin_succ]
    constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  simp only [h3]
  refine Subset.antisymm ?_ (interior_maximal (fun z h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))))
  intro z hz
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have hmem : ∀ w : ℂ, ‖w‖ < ε → z + w ∈ planeTriangle := fun w hw =>
    interior_subset (hb (by simpa [dist_eq_norm] using hw))
  have hlt : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
  have e1 := hmem (-((ε / 2 : ℝ) : ℂ)) (by rwa [norm_neg, Complex.norm_real])
  have e2 := hmem (-(((ε / 2 : ℝ) : ℂ) * Complex.I))
    (by rwa [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real])
  have e3 := hmem ((ε / 2 : ℝ) : ℂ) (by rwa [Complex.norm_real])
  simp only [planeTriangle, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] at e1 e2 e3
  exact ⟨by linarith [e1.1], by linarith [e2.2.1], by linarith [e3.2.2]⟩

theorem triBary_mem_stdSimplex {z : ℂ} (hz : z ∈ planeTriangle) :
    triBary z ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨a, b, c⟩ := hz
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp [triBary] <;> linarith
  · simp [triBary, Fin.sum_univ_three]
    ring

variable {X : Type*} [TopologicalSpace X]

/-- **Regular reparametrisation.**  With the edges prescribed by `g`, a triangulation of a space
embedded in the plane becomes regular on every open triangle. -/
theorem exists_regular_reparametrisation {ι : X → ℂ} (hι : Continuous ι) (hιi : Injective ι)
    (T : TriangulationB X) (hcard : ∀ s ∈ T.faces, s.card ≤ 3)
    {g : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ)}
    (hgc : ∀ s ∈ T.faces, s.card ≤ 2 → ContinuousOn g (closedFace s))
    (hgb : ∀ s ∈ T.faces, s.card ≤ 2 → BijOn g (closedFace s) (closedFace s)) :
    ∃ e : T.complex.stdRealization ≃ₜ T.complex.stdRealization,
      (∀ s ∈ T.faces, ∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s → (e y : Fin T.numVertices → ℝ) ∈ closedFace s) ∧
      (∀ s ∈ T.faces, s.card ≤ 2 → ∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s →
          (e y : Fin T.numVertices → ℝ) = g y) ∧
      ∀ (v : Fin 3 → Fin T.numVertices), Injective v → Finset.univ.image v ∈ T.faces →
        ∃ G : EuclideanSpace ℝ (Fin 2) → ℂ,
          (∀ (t : openSimplex 2) (y : T.complex.stdRealization),
            (y : Fin T.numVertices → ℝ) = stdSimplex.map v (barycentric t) →
              G t = ι (T.toHomeomorph (e y))) ∧
          ∀ t ∈ openSimplex 2, ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ,
            HasFDerivAt G L t ∧ Bijective L := by
  classical
  set K : Set (Fin T.numVertices → ℝ) := T.complex.stdRealization with hKdef
  have : CompactSpace T.complex.stdRealization :=
    isCompact_iff_compactSpace.1 (isCompact_realization T.complex)
  let ψ : (Fin T.numVertices → ℝ) → ℂ := fun y => if h : y ∈ K then ι (T.toHomeomorph ⟨y, h⟩) else 0
  have hψ : ∀ {y} (h : y ∈ K), ψ y = ι (T.toHomeomorph ⟨y, h⟩) := fun {y} h => dif_pos h
  have hψc : ContinuousOn ψ K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hι.comp T.toHomeomorph.continuous).congr fun y => (hψ y.2).symm
  have hψi : InjOn ψ K := fun y hy y' hy' h => by
    rw [hψ hy, hψ hy'] at h
    exact congrArg Subtype.val (T.toHomeomorph.injective (hιi h))
  have hKc : IsCompact K := isCompact_realization T.complex
  let inv := invFunOn ψ K
  have hinvc : ContinuousOn inv (ψ '' K) := Jordan.continuousOn_invFunOn hKc hψc hψi
  have hFK : ∀ {s}, s ∈ T.faces → closedFace s ⊆ K := fun hs =>
    closedFace_subset_realization T.complex hs
  -- two small faces agree where `g` takes one value
  have hginj : ∀ {s s'}, s ∈ T.faces → s' ∈ T.faces → s.card ≤ 2 → s'.card ≤ 2 →
      ∀ {y y'}, y ∈ closedFace s → y' ∈ closedFace s' → g y = g y' → y = y' := by
    intro s s' hs hs' hc hc' y y' hy hy' h
    have h1 := (hgb s hs hc).mapsTo hy
    have h2 : g y ∈ closedFace s' := h.symm ▸ (hgb s' hs' hc').mapsTo hy'
    have hcap : g y ∈ closedFace (s ∩ s') := ⟨h1.1, fun v hv => by
      rcases not_and_or.1 (mt Finset.mem_inter.2 hv) with hv | hv
      exacts [h1.2 v hv, h2.2 v hv]⟩
    have hne : (s ∩ s').Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have := hcap.1.2
      rw [Finset.sum_eq_zero fun v _ => hcap.2 v (by simp [he])] at this
      exact zero_ne_one this
    have hcf : s ∩ s' ∈ T.faces := T.down_closed s hs _ Finset.inter_subset_left hne
    obtain ⟨w, hw, hwe⟩ := (hgb _ hcf ((Finset.card_le_card Finset.inter_subset_left).trans hc)
      ).surjOn hcap
    rw [← (hgb s hs hc).injOn (closedFace_mono Finset.inter_subset_left hw) hy hwe,
      ← (hgb s' hs' hc').injOn (closedFace_mono Finset.inter_subset_right hw) hy' (hwe.trans h)]
  -- one triangle
  have tri : ∀ (v : Fin 3 → Fin T.numVertices), Injective v → Finset.univ.image v ∈ T.faces →
      ∃ f : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ), ContinuousOn f (closedFace (Finset.univ.image v)) ∧
        BijOn f (closedFace (Finset.univ.image v)) (closedFace (Finset.univ.image v)) ∧
        (∀ y ∈ closedFace (Finset.univ.image v), (∃ k, y (v k) = 0) → f y = g y) ∧
        (∀ y ∈ closedFace (Finset.univ.image v), (∀ k, y (v k) ≠ 0) → ∀ k, f y (v k) ≠ 0) ∧
        ∃ G : ℂ → ℂ, (∀ z ∈ planeTriangle, ∀ y, (∀ k, y (v k) = triBary z k) →
            y ∈ closedFace (Finset.univ.image v) → G z = ψ (f y)) ∧
          ∀ z ∈ interior planeTriangle, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt G L z ∧ L.det ≠ 0 := by
    intro v hv hs
    set s := Finset.univ.image v with hsdef
    let P : ℂ → (Fin T.numVertices → ℝ) := fun z => FunOnFinite.linearMap ℝ ℝ v (triBary z)
    have hPv : ∀ z k, P z (v k) = triBary z k := fun z k => by
      simp only [P]
      rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single k
        (fun l hl hne => absurd (hv (Finset.mem_filter.1 hl).2) hne) (by simp)]
    have hPo : ∀ z u, u ∉ s → P z u = 0 := fun z u hu => by
      simp only [P]
      rw [FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_zero fun k hk => absurd ((Finset.mem_filter.1 hk).2 ▸
        Finset.mem_image_of_mem v (Finset.mem_univ k)) hu
    have hext : ∀ {y y' : Fin T.numVertices → ℝ}, (∀ u, u ∉ s → y u = 0) → (∀ u, u ∉ s → y' u = 0) →
        (∀ k, y (v k) = y' (v k)) → y = y' := fun hy hy' h => funext fun u => by
      by_cases hu : u ∈ s
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
        exact h k
      · rw [hy u hu, hy' u hu]
    have hPc : Continuous P := by
      refine (LinearMap.continuous_of_finiteDimensional _).comp (continuous_pi fun k => ?_)
      fin_cases k <;> simp [triBary] <;> fun_prop
    have hPmem : ∀ {z}, z ∈ planeTriangle → P z ∈ closedFace s := fun {z} hz => by
      refine ⟨⟨fun u => ?_, ?_⟩, fun u hu => hPo z u hu⟩
      · by_cases hu : u ∈ s
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
          rw [hPv]; exact (triBary_mem_stdSimplex hz).1 k
        · exact (hPo z u hu).ge
      · rw [← Finset.sum_subset (Finset.subset_univ s) fun u _ hu => hPo z u hu, hsdef,
          Finset.sum_image fun a _ b _ h => hv h]
        simp only [hPv]
        exact (triBary_mem_stdSimplex hz).2
    let Q : (Fin T.numVertices → ℝ) → ℂ := fun y => ⟨y (v 1), y (v 2)⟩
    have hQc : Continuous Q := by
      have : Q = fun y => (y (v 1) : ℂ) + (y (v 2) : ℂ) * Complex.I :=
        funext fun y => Complex.ext (by simp [Q]) (by simp [Q])
      rw [this]; fun_prop
    have hsum : ∀ {y}, y ∈ closedFace s → y (v 0) + y (v 1) + y (v 2) = 1 := fun {y} hy => by
      have h1 := hy.1.2
      rwa [← Finset.sum_subset (Finset.subset_univ s) fun u _ hu => hy.2 u hu, hsdef,
        Finset.sum_image fun a _ b _ h => hv h, Fin.sum_univ_three] at h1
    have hQB : ∀ {y}, y ∈ closedFace s → ∀ k, triBary (Q y) k = y (v k) := fun {y} hy k => by
      have := hsum hy
      fin_cases k <;> simp [triBary, Q]
      linarith
    have hQmem : ∀ {y}, y ∈ closedFace s → Q y ∈ planeTriangle := fun {y} hy =>
      ⟨hy.1.1 _, hy.1.1 _, by show y (v 1) + y (v 2) ≤ 1; linarith [hsum hy, hy.1.1 (v 0)]⟩
    have hPQ : ∀ {y}, y ∈ closedFace s → P (Q y) = y := fun {y} hy =>
      hext (fun u hu => hPo _ u hu) hy.2 fun k => by rw [hPv, hQB hy]
    have hQP : ∀ z, Q (P z) = z := fun z => Complex.ext (hPv z 1) (hPv z 2)
    set Φ := ψ ∘ P
    have hΦc : ContinuousOn Φ planeTriangle := hψc.comp hPc.continuousOn fun z hz => hFK hs (hPmem hz)
    have hΦi : InjOn Φ planeTriangle := fun z hz z' hz' h => by
      rw [← hQP z, hψi (hFK hs (hPmem hz)) (hFK hs (hPmem hz')) h, hQP]
    have hint : (interior planeTriangle).Nonempty :=
      ⟨⟨1 / 3, 1 / 3⟩, interior_planeTriangle.symm ▸ fun k => by
        fin_cases k <;> norm_num [triBary]⟩
    have hJ := Jordan.isJordanCurve_frontier_of_convex convex_planeTriangle
      isCompact_planeTriangle hint
    have hcell := Jordan.cell_frontier_of_convex convex_planeTriangle isCompact_planeTriangle hint
    have hins := Jordan.inside_frontier_of_convex convex_planeTriangle isCompact_planeTriangle hint
    set J := frontier planeTriangle
    have hJsub : J ⊆ planeTriangle := isCompact_planeTriangle.isClosed.frontier_subset
    have hJiff : ∀ {z}, z ∈ planeTriangle → (z ∈ J ↔ ∃ k, triBary z k = 0) := fun {z} hz => by
      have : z ∈ J ↔ z ∉ interior planeTriangle :=
        ⟨fun h h' => disjoint_left.1 disjoint_interior_frontier h' h, fun h =>
          ⟨subset_closure hz, h⟩⟩
      rw [this, interior_planeTriangle, mem_ofPred_eq, not_forall]
      exact exists_congr fun k => ⟨fun h => le_antisymm (not_lt.1 h)
        ((triBary_mem_stdSimplex hz).1 k), fun h => by rw [h]; exact lt_irrefl 0⟩
    have hJ' : Jordan.IsJordanCurve (Φ '' J) := by
      obtain ⟨γ, hγ, hγi, hr⟩ := hJ
      have hm : ∀ u, γ u ∈ planeTriangle := fun u => hJsub (hr ▸ mem_range_self u)
      exact ⟨Φ ∘ γ, hΦc.comp_continuous hγ hm, fun a b h => hγi (hΦi (hm a) (hm b) h),
        by rw [range_comp, hr]⟩
    have hins' : Jordan.inside (Φ '' J) = Φ '' interior planeTriangle := by
      refine hJ'.inside_eq_of_frontier_subset
        (Complex.isOpen_image_of_continuousOn_of_injOn isOpen_interior
          (hΦc.mono interior_subset) (hΦi.mono interior_subset))
        (IsConnected.image ⟨hint, convex_planeTriangle.interior.isPreconnected⟩ _
          (hΦc.mono interior_subset)) ?_ ?_ ?_
      · exact ((isCompact_planeTriangle.image_of_continuousOn hΦc).isBounded).subset
          (image_mono interior_subset)
      · intro w hw
        obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono interior_subset)
          (isCompact_planeTriangle.image_of_continuousOn hΦc).isClosed hw.1
        refine mem_image_of_mem Φ ⟨subset_closure hz, fun h => hw.2 ?_⟩
        exact interior_maximal Subset.rfl (Complex.isOpen_image_of_continuousOn_of_injOn
          isOpen_interior (hΦc.mono interior_subset) (hΦi.mono interior_subset))
          (mem_image_of_mem Φ h)
      · refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
        rw [hΦi (hJsub hw) (interior_subset hz) he] at hw
        exact disjoint_left.1 disjoint_interior_frontier hz hw
    -- the boundary values
    have hside : ∀ {y}, y ∈ closedFace s → (∃ k, y (v k) = 0) →
        ∃ a ∈ T.faces, a.card ≤ 2 ∧ a ⊆ s ∧ y ∈ closedFace a := fun {y} hy ⟨k, hk⟩ => by
      refine ⟨s.erase (v k), ?_, ?_, Finset.erase_subset _ _, hy.1, fun u hu => ?_⟩
      · refine T.down_closed s hs _ (Finset.erase_subset _ _) ?_
        obtain ⟨l, hl⟩ := exists_ne k
        exact ⟨v l, Finset.mem_erase.2 ⟨hv.ne hl, Finset.mem_image_of_mem v (Finset.mem_univ l)⟩⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ k)),
          Finset.card_image_of_injective _ hv, Finset.card_fin]
      · by_cases hus : u ∈ s
        · rw [not_imp_comm.1 (fun h => Finset.mem_erase.2 ⟨h, hus⟩) hu, hk]
        · exact hy.2 u hus
    have hgmem : ∀ {y}, y ∈ closedFace s → (∃ k, y (v k) = 0) →
        g y ∈ closedFace s ∧ ∃ k, g y (v k) = 0 := fun {y} hy hk => by
      obtain ⟨a, ha, hac, has, hya⟩ := hside hy hk
      have h := (hgb a ha hac).mapsTo hya
      obtain ⟨u, hus, hua⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := a) (t := s) (by
        rw [hsdef, Finset.card_image_of_injective _ hv, Finset.card_fin]; omega)
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hus
      exact ⟨closedFace_mono has h, k, h.2 _ hua⟩
    have hJP : ∀ {z}, z ∈ J → P z ∈ closedFace s ∧ ∃ k, P z (v k) = 0 := fun {z} hz => by
      obtain ⟨k, hk⟩ := (hJiff (hJsub hz)).1 hz
      exact ⟨hPmem (hJsub hz), k, by rw [hPv, hk]⟩
    let h₀ : ℂ → ℂ := fun z => ψ (g (P z))
    have hh₀c : ContinuousOn h₀ J := by
      have hK' : MapsTo (g ∘ P) J K := fun z hz => hFK hs (hgmem (hJP hz).1 (hJP hz).2).1
      refine hψc.comp ?_ hK'
      -- the boundary is covered by the three sides
      have hcov : J ⊆ ⋃ k : Fin 3, {z ∈ planeTriangle | triBary z k = 0} := fun z hz => by
        obtain ⟨k, hk⟩ := (hJiff (hJsub hz)).1 hz
        exact mem_iUnion.2 ⟨k, hJsub hz, hk⟩
      refine ContinuousOn.mono ?_ hcov
      refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun k => ?_) fun k => ?_
      · refine isCompact_planeTriangle.isClosed.inter (isClosed_eq ?_ continuous_const)
        fin_cases k <;> simp [triBary] <;> fun_prop
      · have he : s.erase (v k) ∈ T.faces := by
          refine T.down_closed s hs _ (Finset.erase_subset _ _) ?_
          obtain ⟨l, hl⟩ := exists_ne k
          exact ⟨v l, Finset.mem_erase.2 ⟨hv.ne hl, Finset.mem_image_of_mem v (Finset.mem_univ l)⟩⟩
        have hec : (s.erase (v k)).card ≤ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ k)),
            Finset.card_image_of_injective _ hv, Finset.card_fin]
        refine (hgc _ he hec).comp hPc.continuousOn fun z hz => ⟨(hPmem hz.1).1, fun u hu => ?_⟩
        by_cases hus : u ∈ s
        · rw [not_imp_comm.1 (fun h => Finset.mem_erase.2 ⟨h, hus⟩) hu, hPv]
          exact hz.2
        · exact hPo z u hus
    have hh₀i : InjOn h₀ J := fun z hz z' hz' h => by
      obtain ⟨hy, hk⟩ := hJP hz
      obtain ⟨hy', hk'⟩ := hJP hz'
      have hgg := hψi (hFK hs (hgmem hy hk).1) (hFK hs (hgmem hy' hk').1) h
      obtain ⟨a, ha, hac, -, hya⟩ := hside hy hk
      obtain ⟨b, hb, hbc, -, hyb⟩ := hside hy' hk'
      rw [← hQP z, hginj ha hb hac hbc hya hyb hgg, hQP]
    have hh₀s : h₀ '' J = Φ '' J := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨hg1, k, hg2⟩ := hgmem (hJP hz).1 (hJP hz).2
        exact ⟨Q (g (P z)), (hJiff (hQmem hg1)).2 ⟨k, by rw [hQB hg1, hg2]⟩,
          by show ψ (P (Q _)) = _; rw [hPQ hg1]⟩
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨a, ha, hac, has, hza⟩ := hside (hJP hz).1 (hJP hz).2
        obtain ⟨w, hw, hwe⟩ := (hgb a ha hac).surjOn hza
        have hws := closedFace_mono has hw
        obtain ⟨u, hus, hua⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := a) (t := s) (by
          rw [hsdef, Finset.card_image_of_injective _ hv, Finset.card_fin]; omega)
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hus
        exact ⟨Q w, (hJiff (hQmem hws)).2 ⟨k, by rw [hQB hws, hw.2 _ hua]⟩,
          by show ψ (g (P (Q w))) = _; rw [hPQ hws, hwe]; rfl⟩
    obtain ⟨G, hGc, hGi, hGcell, hG0, hGin, hGd⟩ := exists_regular_filling hJ hJ' hh₀c hh₀i hh₀s
    rw [hcell] at hGc hGi hGcell
    rw [hins] at hGin hGd
    have hcell' : Jordan.cell (Φ '' J) = ψ '' closedFace s := by
      have hfs : closedFace s = P '' planeTriangle :=
        Subset.antisymm (fun y hy => ⟨Q y, hQmem hy, hPQ hy⟩) (by
          rintro _ ⟨z, hz, rfl⟩; exact hPmem hz)
      rw [Jordan.cell, hins', ← image_union, hfs, ← image_comp,
        ← closure_eq_interior_union_frontier, isCompact_planeTriangle.isClosed.closure_eq]
    rw [hcell'] at hGcell
    have hGm : ∀ {y}, y ∈ closedFace s → G (Q y) ∈ ψ '' closedFace s := fun hy =>
      hGcell ▸ mem_image_of_mem G (hQmem hy)
    have hinv : ∀ {y}, y ∈ closedFace s →
        inv (G (Q y)) ∈ closedFace s ∧ ψ (inv (G (Q y))) = G (Q y) := fun {y} hy => by
      obtain ⟨w, hw, he⟩ := hGm hy
      rw [← he, show inv (ψ w) = w from hψi.leftInvOn_invFunOn (hFK hs hw)]
      exact ⟨hw, rfl⟩
    refine ⟨fun y => inv (G (Q y)), ?_, ⟨fun y hy => (hinv hy).1, ?_, ?_⟩,
      fun y hy hk => ?_, fun y hy hne k => ?_, G, fun z hz y hy hys => ?_, hGd⟩
    · exact hinvc.comp (hGc.comp hQc.continuousOn fun y hy => hQmem hy)
        fun y hy => image_mono (hFK hs) (hGm hy)
    · intro y hy y' hy' h
      rw [← hPQ hy, ← hPQ hy', hGi (hQmem hy) (hQmem hy')
        (by rw [← (hinv hy).2, ← (hinv hy').2]; exact congrArg ψ h)]
    · intro w hw
      obtain ⟨z, hz, hze⟩ := hGcell.symm ▸ mem_image_of_mem ψ hw
      refine ⟨P z, hPmem hz, ?_⟩
      show inv (G (Q (P z))) = w
      rw [hQP, hze]
      exact hψi.leftInvOn_invFunOn (hFK hs hw)
    · obtain ⟨k, hk⟩ := hk
      show inv (G (Q y)) = g y
      rw [hG0 ((hJiff (hQmem hy)).2 ⟨k, by rw [hQB hy, hk]⟩)]
      show inv (ψ (g (P (Q y)))) = g y
      rw [hPQ hy]
      exact hψi.leftInvOn_invFunOn (hFK hs (hgmem hy ⟨k, hk⟩).1)
    · intro hk
      have hin : Q y ∈ interior planeTriangle := interior_planeTriangle.symm ▸ fun l => by
        rw [hQB hy]; exact lt_of_le_of_ne (hy.1.1 _) (hne l).symm
      obtain ⟨z, hz, hze⟩ := hins' ▸ hGin hin
      obtain ⟨hw, hwe⟩ := hinv hy
      have : inv (G (Q y)) = P z := hψi (hFK hs hw) (hFK hs (hPmem (interior_subset hz)))
        (hwe.trans hze.symm)
      beta_reduce at hk
      rw [this, hPv] at hk
      exact ((interior_planeTriangle ▸ hz) k).ne' hk
    · have hyz : y = P z := hext hys.2 (fun u hu => hPo z u hu) fun k => by rw [hy, hPv]
      show G z = ψ (inv (G (Q y)))
      rw [(hinv hys).2, hyz, hQP]
  choose f hfc hfb hfg hfi G hG hGd using tri
  -- the whole complex
  have hlist : ∀ s ∈ T.faces, s.card = 3 → ∃ v : Fin 3 → Fin T.numVertices, Injective v ∧
      Finset.univ.image v = s := fun s _ h3 => by
    refine ⟨fun k => (s.equivFinOfCardEq h3).symm k, fun a b h => ?_, ?_⟩
    · exact (s.equivFinOfCardEq h3).symm.injective (Subtype.ext h)
    · ext u
      refine ⟨fun hu => ?_, fun hu => ?_⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
        exact ((s.equivFinOfCardEq h3).symm k).2
      · exact Finset.mem_image.2 ⟨s.equivFinOfCardEq h3 ⟨u, hu⟩, Finset.mem_univ _, by simp⟩
  choose lst hlst hlsts using hlist
  let supp : (Fin T.numVertices → ℝ) → Finset (Fin T.numVertices) := fun y => Finset.univ.filter fun u => y u ≠ 0
  let e₀ : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) := fun y =>
    if h : supp y ∈ T.faces ∧ (supp y).card = 3 then
      f (lst _ h.1 h.2) (hlst _ h.1 h.2) ((hlsts _ h.1 h.2).symm ▸ h.1) y
    else g y
  have hsupp : ∀ {s} {y : Fin T.numVertices → ℝ}, y ∈ closedFace s → supp y ⊆ s := fun {s y} hy u hu =>
    mem_of_mem_closedFace_of_ne_zero hy (Finset.mem_filter.1 hu).2
  have hsmall : ∀ {s}, s ∈ T.faces → s.card ≤ 2 → EqOn e₀ g (closedFace s) := fun {s} hs hc y hy =>
    dif_neg fun h => by
      have := Finset.card_le_card (hsupp hy)
      omega
  have hbig : ∀ {s} (hs : s ∈ T.faces) (h3 : s.card = 3),
      EqOn e₀ (f (lst s hs h3) (hlst s hs h3) ((hlsts s hs h3).symm ▸ hs)) (closedFace s) := by
    intro s hs h3 y hy
    by_cases h : supp y ∈ T.faces ∧ (supp y).card = 3
    · have he : supp y = s := Finset.eq_of_subset_of_card_le (hsupp hy) (by omega)
      simp only [e₀, dif_pos h]
      generalize supp y = a at h he ⊢
      subst he
      rfl
    · refine (dif_neg h).trans (hfg _ _ _ y ((hlsts s hs h3).symm ▸ hy) ?_).symm
      by_contra! hne
      refine h ⟨?_, ?_⟩ <;>
      rw [show supp y = s from Finset.Subset.antisymm (hsupp hy) fun u hu => by
        rw [← hlsts s hs h3] at hu
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne k⟩]
      exacts [hs, h3]
  have hcases : ∀ {s}, s ∈ T.faces → s.card ≤ 2 ∨ s.card = 3 := fun hs => by
    have := hcard _ hs; omega
  have hmaps : ∀ {s}, s ∈ T.faces → BijOn e₀ (closedFace s) (closedFace s) ∧
      ContinuousOn e₀ (closedFace s) := fun {s} hs => by
    rcases hcases hs with hc | hc
    · exact ⟨(hgb s hs hc).congr (hsmall hs hc).symm, (hgc s hs hc).congr (hsmall hs hc)⟩
    · have hb := hfb (lst s hs hc) (hlst s hs hc) ((hlsts s hs hc).symm ▸ hs)
      have hcn := hfc (lst s hs hc) (hlst s hs hc) ((hlsts s hs hc).symm ▸ hs)
      simp only [hlsts s hs hc] at hb hcn
      exact ⟨hb.congr (hbig hs hc).symm, hcn.congr (hbig hs hc)⟩
  have hinjK : InjOn e₀ K := by
    intro y hy y' hy' he
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    obtain ⟨s', hs', hys'⟩ := mem_iUnion₂.1 hy'
    -- a point of an open triangle stays there
    have key : ∀ {z s}, s ∈ T.faces → z ∈ closedFace s →
        (supp z ∈ T.faces ∧ (supp z).card = 3) → supp (e₀ z) = supp z := fun {z s} hs hz h => by
      have hzs : z ∈ closedFace (supp z) := ⟨hz.1, fun u hu => by simpa [supp] using hu⟩
      refine Finset.Subset.antisymm (hsupp ((hmaps h.1).1.mapsTo hzs)) fun u hu => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ((hlsts _ h.1 h.2).symm ▸ hu)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hbig h.1 h.2 hzs]
      refine hfi _ _ _ z (by rw [hlsts]; exact hzs) (fun l => ?_) k
      have hl : lst _ h.1 h.2 l ∈ Finset.univ.image (lst _ h.1 h.2) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ l)
      rw [hlsts] at hl
      exact (Finset.mem_filter.1 hl).2
    have hne : ∀ {z : Fin T.numVertices → ℝ} {s}, z ∈ closedFace s → (supp z).Nonempty := fun {z s} hz => by
      by_contra h
      have := hz.1.2
      rw [Finset.sum_eq_zero fun u _ => by
        by_contra hu; exact h ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩⟩] at this
      exact zero_ne_one this
    have hfy := T.down_closed s hs _ (hsupp hys) (hne hys)
    have hfy' := T.down_closed s' hs' _ (hsupp hys') (hne hys')
    have hy0 : y ∈ closedFace (supp y) := ⟨hys.1, fun u hu => by simpa [supp] using hu⟩
    have hy0' : y' ∈ closedFace (supp y') := ⟨hys'.1, fun u hu => by simpa [supp] using hu⟩
    rcases hcases hfy with hc | hc <;> rcases hcases hfy' with hc' | hc'
    · rw [hsmall hfy hc hy0, hsmall hfy' hc' hy0'] at he
      exact hginj hfy hfy' hc hc' hy0 hy0' he
    · have := (key hfy' hy0' ⟨hfy', hc'⟩) ▸ he ▸ hsupp ((hmaps hfy).1.mapsTo hy0)
      have := Finset.card_le_card this
      omega
    · have := (key hfy hy0 ⟨hfy, hc⟩) ▸ he.symm ▸ hsupp ((hmaps hfy').1.mapsTo hy0')
      have := Finset.card_le_card this
      omega
    · have hss : supp y = supp y' := by
        rw [← key hfy hy0 ⟨hfy, hc⟩, he, key hfy' hy0' ⟨hfy', hc'⟩]
      exact (hmaps hfy).1.injOn hy0 (hss ▸ hy0') he
  have hmK : MapsTo e₀ K K := fun y hy => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    exact hFK hs ((hmaps hs).1.mapsTo hys)
  let eK : T.complex.stdRealization → T.complex.stdRealization := fun y => ⟨e₀ y, hmK y.2⟩
  have hec : Continuous eK := by
    have hKu : K = ⋃ s : {s // s ∈ T.faces}, closedFace s.1 := by
      rw [hKdef]; simp [iUnion_subtype]
    have hcont : ContinuousOn e₀ K := by
      rw [hKu]
      exact LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
        (fun s => isClosed_closedFace s.1) fun s => (hmaps s.2).2
    exact Continuous.subtype_mk (hcont.comp_continuous continuous_subtype_val fun y => y.2) _
  have heb : Bijective eK := by
    refine ⟨fun y y' h => Subtype.ext (hinjK y.2 y'.2 (congrArg Subtype.val h)), fun w => ?_⟩
    obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 w.2
    obtain ⟨y, hy, hye⟩ := (hmaps hs).1.surjOn hws
    exact ⟨⟨y, hFK hs hy⟩, Subtype.ext hye⟩
  let e : T.complex.stdRealization ≃ₜ T.complex.stdRealization :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eK heb) hec
  refine ⟨e, fun s hs y hy => (hmaps hs).1.mapsTo hy, fun s hs hc y hy => hsmall hs hc hy,
    fun v hv hs => ?_⟩
  set s := Finset.univ.image v with hsdef
  have h3 : s.card = 3 := by rw [hsdef, Finset.card_image_of_injective _ hv, Finset.card_fin]
  set w := lst s hs h3 with hwdef
  have hwi := hlst s hs h3
  have hws := hlsts s hs h3
  -- the listed order differs from the given one by a permutation
  have hσex : ∀ k, ∃ l, v l = w k := fun k => by
    have : w k ∈ s := hws ▸ Finset.mem_image_of_mem w (Finset.mem_univ k)
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 this
    exact ⟨l, hl⟩
  choose σ hσ using hσex
  have hσi : Injective σ := fun a b h => hwi ((hσ a).symm.trans ((congrArg v h).trans (hσ b)))
  -- the affine map from the given order to the listed one
  have hσb : Bijective σ := Finite.injective_iff_bijective.1 hσi
  have hsumσ : ∀ b : Fin 3 → ℝ, ∑ k, b (σ k) = ∑ k, b k := fun b => hσb.sum_comp b
  let M : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (σ 1)) +
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (σ 2))).smulRight Complex.I
  let N : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun t => ![-(t 0 + t 1), t 0, t 1]
      map_add' := fun a b => by ext k; fin_cases k <;> simp; ring
      map_smul' := fun r a => by ext k; fin_cases k <;> simp; ring }
  let R : EuclideanSpace ℝ (Fin 2) → ℂ := fun t => M (![1, 0, 0] + N t)
  have hR : ∀ (t : EuclideanSpace ℝ (Fin 2)) k,
      triBary (R t) k = (Fin.cons (1 - ∑ i, t i) fun i => t i : Fin 3 → ℝ) (σ k) := fun t => by
    set b : Fin 3 → ℝ := ![1, 0, 0] + N t with hb
    have hbc : ∀ k, b k = (Fin.cons (1 - ∑ i, t i) fun i => t i : Fin 3 → ℝ) k := fun k => by
      refine Fin.cases ?_ (fun m => ?_) k
      · simp [hb, N, Fin.sum_univ_two]; ring
      · rw [Fin.cons_succ]
        fin_cases m <;> simp [hb, N]
    have h1 : ∑ k, b (σ k) = 1 := by
      rw [hsumσ, Fin.sum_univ_three]
      simp [hb, N]
      ring
    rw [Fin.sum_univ_three] at h1
    have hre : (R t).re = b (σ 1) := by simp only [R, ← hb]; simp [M]
    have him : (R t).im = b (σ 2) := by simp only [R, ← hb]; simp [M]
    intro k
    rw [← hbc]
    fin_cases k <;> simp [triBary, hre, him]
    linarith
  have hpos : ∀ t ∈ openSimplex 2, R t ∈ interior planeTriangle := fun t ht => by
    rw [interior_planeTriangle]
    intro k
    rw [hR]
    generalize σ k = l
    refine Fin.cases ?_ (fun m => ?_) l
    · simpa using ht.2
    · simpa using ht.1 m
  refine ⟨fun t => G w hwi (hws.symm ▸ hs) (R t), fun t y hy => ?_, fun t ht => ?_⟩
  · have hyv : ∀ l, (y : Fin T.numVertices → ℝ) (v l) = (barycentric t : Fin 3 → ℝ) l := fun l => by
      rw [hy, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single l
        (fun m hm hne => absurd (hv (Finset.mem_filter.1 hm).2) hne) (by simp)]
    have hys : (y : Fin T.numVertices → ℝ) ∈ closedFace s :=
      ⟨hy ▸ (stdSimplex.map v (barycentric t)).2, fun u hu => by
        rw [hy, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
        exact Finset.sum_eq_zero fun m hm => absurd ((Finset.mem_filter.1 hm).2 ▸
          Finset.mem_image_of_mem v (Finset.mem_univ m)) hu⟩
    show G w hwi _ (R t) = _
    rw [hG w hwi (hws.symm ▸ hs) (R t) (interior_subset (hpos t t.2)) y
      (fun k => by rw [← hσ k, hyv, hR]; rfl) (hws.symm ▸ hys), ← hbig hs h3 hys]
    exact hψ _
  · obtain ⟨L, hL, hdet⟩ := hGd w hwi (hws.symm ▸ hs) _ (hpos t ht)
    refine ⟨_, hL.comp t (f := R) (M.hasFDerivAt.comp t (N.hasFDerivAt.const_add _)), ?_⟩
    have hLb : Bijective L :=
      (LinearMap.equivOfDetNeZero (L : ℂ →ₗ[ℝ] ℂ) hdet).bijective
    have hi : Injective (M.comp N) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have h1 : N a (σ 1) = 0 := by simpa [M] using congrArg Complex.re ha
      have h2 : N a (σ 2) = 0 := by simpa [M] using congrArg Complex.im ha
      have h0 : N a (σ 0) = 0 := by
        have := hsumσ (N a)
        rw [Fin.sum_univ_three, Fin.sum_univ_three, h1, h2] at this
        have hN : N a 0 + N a 1 + N a 2 = 0 := by simp [N]
        linarith
      have hz : ∀ k, N a k = 0 := fun k => by
        obtain ⟨l, rfl⟩ := hσb.2 k
        fin_cases l <;> assumption
      refine PiLp.ext fun i => ?_
      fin_cases i
      exacts [by simpa [N] using hz 1, by simpa [N] using hz 2]
    have hb : Bijective (M.comp N) := ⟨hi,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (M.comp N).toLinearMap) (by simp)).1 hi⟩
    exact hLb.comp hb

end TuraevViro.Surfaces
