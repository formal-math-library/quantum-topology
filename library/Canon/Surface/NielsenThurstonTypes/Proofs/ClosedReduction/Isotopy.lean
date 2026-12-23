/-
Freely homotopic families of curves of a closed surface less finitely many points are isotopic.
-/
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.CurveSystem
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.LoopHomotopicCircle
import Canon.Lemmas.Surface.NormalCurve.SubSystem
import Canon.Lemmas.Topology.PunctureIsotopy
import Canon.Surface.CutSystem.Action.Proofs.CurveHomotopy
import Canon.Surface.CutSystem.Action.Proofs.Homotopic
import Canon.Surface.CutSystem.Action.Proofs.Smoothing
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.CurveHomotopic

/-!
# Homotopic families of curves are isotopic

Let `M` be a closed oriented smooth surface and `Q` a finite subset.  Two families of disjoint
simple closed curves off `Q`, topological ones, none contractible off `Q`, which are freely
homotopic off `Q` curve by curve are carried onto one another by an isotopy of `M` that fixes `Q`.
The curves are smoothed by isotopies, and the smooth statement is the one of curve systems.  A
curve contractible off `Q` bounds a disc off `Q` in coordinates.

## Main results

* `Surface.exists_isotopy_image_iUnion_of_curveHomotopic`: the isotopy.
* `Surface.IsContractibleCurve.exists_disc_chart`: the disc.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

omit [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- The small punctured neighbourhoods of a point of a finite subset of a surface are
connected. -/
theorem exists_nhds_isPreconnected_diff_finite {Q : Set M} (hQ : Q.Finite) :
    ∀ q ∈ Q, ∀ W ∈ 𝓝 q, ∃ U ∈ 𝓝 q, U ⊆ W ∧ IsPreconnected (U \ Q) := by
  intro q hq W hW
  obtain ⟨U, hU, hUW, hc, -⟩ := PunctureExtension.exists_nhds_isPreconnected_diff
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hQ
    (chartAt (EuclideanSpace ℝ (Fin 2)) q) hq (mem_chart_source _ q) hW
  exact ⟨U, hU, hUW, hc⟩

omit [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- A smooth simple closed curve is parametrised by an embedded circle. -/
theorem exists_circleParam (x : Canon.SimpleClosedCurve (𝓡 2) M) :
    ∃ c : C(Circle, M), IsEmbedding c ∧ range c = x.range ∧
      ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = x.toFun t := by
  obtain ⟨c, hc⟩ := exists_circleMap_of_periodic x.contMDiff_toFun.continuous x.periodic
  have hsurj : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z := fun z => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    exact ⟨a / (2 * Real.pi), congrArg Circle.exp (mul_div_cancel₀ a (by positivity))⟩
  refine ⟨c, (c.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding,
    Subset.antisymm ?_ ?_, hc⟩
  · obtain ⟨s, rfl⟩ := hsurj z
    obtain ⟨t, rfl⟩ := hsurj w
    rw [hc, hc] at h
    obtain ⟨k, rfl⟩ := x.injective_mod _ _ h
    rw [mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (k : ℝ), Circle.exp_int_mul_two_pi,
      mul_one]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := hsurj z
    exact ⟨t, (hc t).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, hc t⟩

/-- Finitely many disjoint simple closed curves off a closed set are carried onto smooth curves by
one isotopy fixing the set. -/
theorem exists_isotopy_forall_image_eq_smooth {P : Set M} (hP : IsClosed P) {n : ℕ}
    {C : Fin n → Set M} (hC : ∀ i, IsSimpleClosedCurve (C i)) (hd : Pairwise (Disjoint on C))
    (hCP : ∀ i, Disjoint (C i) P) :
    ∃ (x : Fin n → Canon.SimpleClosedCurve (𝓡 2) M) (F : I → M ≃ₜ M),
      Continuous (fun p : I × M => F p.1 p.2) ∧ F 0 = Homeomorph.refl M ∧
        (∀ t, ∀ p ∈ P, F t p = p) ∧ ∀ i, F 1 '' C i = (x i).range := by
  classical
  suffices h : ∀ A : Finset (Fin n), ∃ F : I → M ≃ₜ M, Continuous (fun p : I × M => F p.1 p.2) ∧
      F 0 = Homeomorph.refl M ∧ (∀ t, ∀ p ∈ P, F t p = p) ∧
      ∀ i ∈ A, ∃ x : Canon.SimpleClosedCurve (𝓡 2) M, F 1 '' C i = x.range by
    obtain ⟨F, hF, h0, hfix, hA⟩ := h Finset.univ
    choose x hx using fun i => hA i (Finset.mem_univ i)
    exact ⟨x, F, hF, h0, hfix, hx⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => Homeomorph.refl M, continuous_snd, rfl, fun _ _ _ => rfl, by simp⟩
  | @insert a A _ ih =>
    obtain ⟨F, hF, h0, hfix, hA⟩ := ih
    have himg : ∀ i, IsSimpleClosedCurve (F 1 '' C i) := fun i => (hC i).image (F 1).isEmbedding
    have hcl : IsClosed (⋃ i ∈ {i | i ≠ a}, F 1 '' C i) :=
      (Set.toFinite _).isClosed_biUnion fun i _ => (himg i).isCompact.isClosed
    have hoff : Disjoint (F 1 '' C a) (P ∪ ⋃ i ∈ {i | i ≠ a}, F 1 '' C i) := by
      refine disjoint_union_right.2 ⟨Set.disjoint_left.2 ?_, disjoint_iUnion₂_right.2 fun i hi =>
        (disjoint_image_iff (F 1).injective).2 (hd (Ne.symm hi))⟩
      rintro _ ⟨z, hz, rfl⟩ hP'
      have : z = F 1 z := (F 1).injective ((hfix 1 _ hP').symm)
      exact Set.disjoint_left.1 (hCP a) hz (this.symm ▸ hP')
    obtain ⟨x, G, hG, g0, gfix, hx⟩ :=
      exists_isotopy_image_eq_smooth (hP.union hcl) (himg a) hoff
    refine ⟨fun t => (F t).trans (G t), hG.comp (continuous_fst.prodMk hF), ?_,
      fun t p hp => ?_, fun i hi => ?_⟩
    · exact Homeomorph.ext fun z => by simp [h0, g0]
    · simp [hfix t p hp, gfix t p (Or.inl hp)]
    · have himage : ((F 1).trans (G 1)) '' C i = G 1 '' (F 1 '' C i) :=
        image_comp (G 1) (F 1) (C i)
      rcases eq_or_ne i a with rfl | hne
      · exact ⟨x, himage.trans hx⟩
      · obtain ⟨y, hy⟩ := hA i ((Finset.mem_insert.1 hi).resolve_left hne)
        refine ⟨y, himage.trans (Eq.trans ?_ hy)⟩
        exact (EqOn.image_eq fun z hz => gfix 1 z
          (Or.inr (mem_biUnion (s := {i | i ≠ a}) hne hz))).trans (image_id _)

omit [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [T2Space M] in
/-- An isotopy which fixes a set restricts to the complement, where it moves each curve within
its class. -/
theorem exists_restrict_isotopy {Q : Set M} {F : I → M ≃ₜ M}
    (hF : Continuous fun p : I × M => F p.1 p.2) (f0 : F 0 = Homeomorph.refl M)
    (fQ : ∀ t, ∀ q ∈ Q, F t q = q) :
    ∃ R : I → ↥Qᶜ ≃ₜ ↥Qᶜ, Continuous (fun p : I × ↥Qᶜ => R p.1 p.2) ∧
      R 0 = Homeomorph.refl ↥Qᶜ ∧ ∀ C ⊆ Qᶜ, F 1 '' C ⊆ Qᶜ ∧
        R 1 '' ((↑) ⁻¹' C) = ((↑) ⁻¹' (F 1 '' C) : Set ↥Qᶜ) := by
  have hmem : ∀ t, ∀ z, z ∈ Qᶜ ↔ F t z ∈ Qᶜ := fun t z => by
    refine not_congr ⟨fun hz => (fQ t z hz).symm ▸ hz, fun hz => ?_⟩
    rwa [(F t).injective ((fQ t _ hz).trans rfl)] at hz
  refine ⟨fun t => (F t).subtype (hmem t),
    (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _,
    Homeomorph.ext fun z => Subtype.ext (by simp [f0]), fun C hCQ => ⟨?_, ?_⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hmem 1 w).1 (hCQ hw)
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, hwz⟩
      exact ⟨⟨w, hCQ hw⟩, hw, Subtype.ext hwz⟩

/-- Freely homotopic smooth curves of a subspace have homotopic periodic parametrisations, up to
direction. -/
theorem exists_loopHomotopic_of_curveHomotopic {X : Type*} [TopologicalSpace X] {C D : Set X}
    (h : CurveHomotopic C D) {c d : C(Circle, X)} (hc : IsEmbedding c) (hcr : range c = C)
    (hd : IsEmbedding d) (hdr : range d = D) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      LoopHomotopic (fun t => c (Circle.exp (2 * Real.pi * t)))
        fun t => d (Circle.exp (2 * Real.pi * (ε * t))) := by
  obtain ⟨δ, hδ, hδr, hcδ⟩ := h.exists_param hc hcr
  obtain ⟨r, rfl⟩ := exists_reparam_of_range_eq hd hδ (hdr.trans hδr.symm)
  rcases Circle.homotopic_id_or_inv_of_injective (r : C(Circle, Circle)) r.injective with hr | hr
  · refine ⟨1, Or.inl rfl, LoopHomotopic.of_homotopic
      (hcδ.trans ((ContinuousMap.Homotopic.refl d).comp hr)) (fun t => rfl) fun t => ?_⟩
    simp
  · refine ⟨-1, Or.inr rfl, LoopHomotopic.of_homotopic
      (hcδ.trans ((ContinuousMap.Homotopic.refl d).comp hr)) (fun t => rfl) fun t => ?_⟩
    simp [Circle.exp_neg]

omit [CompactSpace M] in
/-- A smooth surface is, off a finite set, an open subset of a surface over the half-plane. -/
theorem exists_model_compl (o : Manifold.Orientation (𝓡 2) M) {Q : Set M} (hQ : Q.Finite) :
    ∃ (M' : Type u) (_ : TopologicalSpace M') (_ : T2Space M')
      (_ : ChartedSpace (EuclideanHalfSpace 2) M') (_ : IsManifold (𝓡∂ 2) ∞ M')
      (_ : BoundarylessManifold (𝓡∂ 2) M') (_ : Manifold.Orientation (𝓡∂ 2) M')
      (Φ : M ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ M') (U : TopologicalSpace.Opens M') (e : ↥Qᶜ ≃ₜ U),
      ∀ x : ↥Qᶜ, (e x : M') = Φ x := by
  obtain ⟨M', _, _, _, o', Φ, -⟩ :=
    Manifold.exists_overHalfSpace (m := 2) finrank_euclideanSpace_fin o
  have : T2Space M' := Φ.toHomeomorph.t2Space
  have : BoundarylessManifold (𝓡∂ 2) M' := ⟨fun p =>
    ((Φ.symm.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  exact ⟨M', _, inferInstance, _, inferInstance, inferInstance, o', Φ,
    ⟨Φ.toHomeomorph '' Qᶜ, Φ.toHomeomorph.isOpenMap _ hQ.isClosed.isOpen_compl⟩,
    Φ.toHomeomorph.image Qᶜ, fun x => rfl⟩

omit [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- The parametrisation of a smooth curve off `Q` read in the subspace. -/
theorem exists_circleParam_preimage {Q : Set M} (x : Canon.SimpleClosedCurve (𝓡 2) M)
    (hx : x.range ⊆ Qᶜ) :
    ∃ c : C(Circle, ↥Qᶜ), IsEmbedding c ∧ range c = ((↑) ⁻¹' x.range : Set ↥Qᶜ) ∧
      ∀ t : ℝ, (c (Circle.exp (2 * Real.pi * t)) : M) = x.toFun t := by
  obtain ⟨c, hc, hcr, hct⟩ := exists_circleParam x
  have hmem : ∀ z, c z ∈ Qᶜ := fun z => hx (hcr ▸ mem_range_self z)
  refine ⟨⟨fun z => ⟨c z, hmem z⟩, c.continuous.subtype_mk _⟩, hc.codRestrict _ hmem, ?_, hct⟩
  ext p
  rw [mem_preimage, ← hcr]
  simp [Subtype.ext_iff]

/-- Two families of disjoint smooth curves off a finite set, none contractible off it, which are
freely homotopic off it curve by curve are carried onto one another by an isotopy fixing it. -/
theorem exists_isotopy_image_iUnion_of_smooth (o : Manifold.Orientation (𝓡 2) M) {Q : Set M}
    (hQ : Q.Finite) {n : ℕ} {x y : Fin n → Canon.SimpleClosedCurve (𝓡 2) M}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hy : Pairwise fun i j => Disjoint (y i).range (y j).range)
    (hxQ : ∀ i, (x i).range ⊆ Qᶜ) (hyQ : ∀ i, (y i).range ⊆ Qᶜ)
    (hnull : ∀ i, ¬ IsContractibleCurve ((↑) ⁻¹' (x i).range : Set ↥Qᶜ))
    (h : ∀ i, CurveHomotopic ((↑) ⁻¹' (x i).range : Set ↥Qᶜ) ((↑) ⁻¹' (y i).range)) :
    ∃ G : I → M ≃ₜ M, Continuous (fun p : I × M => G p.1 p.2) ∧ G 0 = Homeomorph.refl M ∧
      (∀ t, ∀ q ∈ Q, G t q = q) ∧ G 1 '' (⋃ i, (x i).range) = ⋃ i, (y i).range := by
  obtain ⟨M', _, _, _, _, _, o', Φ, U, e, he⟩ := exists_model_compl o hQ
  choose cx hcx hcxr hcxt using fun i => exists_circleParam_preimage (x i) (hxQ i)
  choose cy hcy hcyr hcyt using fun i => exists_circleParam_preimage (y i) (hyQ i)
  choose ε hε hH using fun i =>
    exists_loopHomotopic_of_curveHomotopic (h i) (hcx i) (hcxr i) (hcy i) (hcyr i)
  set γ : Fin n → ℝ → U := fun i t => e (cx i (Circle.exp (2 * Real.pi * t))) with hγdef
  set γ' : Fin n → ℝ → U := fun i t => e (cy i (Circle.exp (2 * Real.pi * (ε i * t)))) with hγ'def
  have hγ : IsCurveSystem γ := by
    refine IsCurveSystem.of_coe_opens ?_
    have := isCurveSystem_diffeomorph_comp Φ (δ := fun _ => 1) (fun _ => .inl rfl) hx
    simpa [hγdef, he, hcxt] using this
  have hγ' : IsCurveSystem γ' := by
    refine IsCurveSystem.of_coe_opens ?_
    have := isCurveSystem_diffeomorph_comp Φ hε hy
    simpa [hγ'def, he, hcyt] using this
  have hnull' : ∀ i p, ¬ LoopHomotopic (γ i) fun _ => p := by
    intro i p hp
    refine hnull i ⟨cx i, hcx i, hcxr i, e.symm p, ?_⟩
    have := hp.comp e.symm.continuous
    refine LoopHomotopic.homotopic ?_ (fun s => rfl) fun s => rfl
    simpa [hγdef, Function.comp_def] using this
  obtain ⟨-, Ψ, h1, h0, him⟩ :=
    FurtherProofs.CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic
      (o'.restrictOpens U) hγ hγ' hnull' fun i => by
      simpa [hγdef, hγ'def, Function.comp_def] using (hH i).comp e.continuous
  -- the isotopy of the complement, as a homeomorphism of the cylinder
  have h1s : ∀ p, (Ψ.symm p).1 = p.1 := fun p => by
    rw [← h1 (Ψ.symm p), Ψ.apply_symm_apply]
  let F : (I × ↥Qᶜ) ≃ₜ (I × ↥Qᶜ) :=
    { toFun := fun p => (p.1, e.symm (Ψ ((p.1 : ℝ), e p.2)).2)
      invFun := fun p => (p.1, e.symm (Ψ.symm ((p.1 : ℝ), e p.2)).2)
      left_inv := fun p => by
        refine Prod.ext rfl ?_
        have hp : (((p.1 : ℝ), (Ψ ((p.1 : ℝ), e p.2)).2) : ℝ × U) = Ψ ((p.1 : ℝ), e p.2) :=
          Prod.ext (h1 ((p.1 : ℝ), e p.2)).symm rfl
        simp [hp]
      right_inv := fun p => by
        refine Prod.ext rfl ?_
        have hp : (((p.1 : ℝ), (Ψ.symm ((p.1 : ℝ), e p.2)).2) : ℝ × U) =
            Ψ.symm ((p.1 : ℝ), e p.2) := Prod.ext (h1s ((p.1 : ℝ), e p.2)).symm rfl
        simp [hp]
      continuous_toFun := continuous_fst.prodMk (e.symm.continuous.comp (continuous_snd.comp
        (Ψ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (e.continuous.comp continuous_snd)))))
      continuous_invFun := continuous_fst.prodMk (e.symm.continuous.comp (continuous_snd.comp
        (Ψ.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (e.continuous.comp continuous_snd))))) }
  obtain ⟨G, hG, g0, gQ, gF⟩ := PunctureExtension.exists_isotopy_extending hQ
    (exists_nhds_isPreconnected_diff_finite hQ) F (fun p => rfl) fun z => by
      show e.symm (Ψ (((0 : I) : ℝ), e z)).2 = z
      rw [Set.Icc.coe_zero, h0, e.symm_apply_apply]
  refine ⟨G, hG, g0, gQ, ?_⟩
  have hkey : ∀ z : ↥Qᶜ, G 1 (z : M) = (e.symm (Ψ (1, e z)).2 : M) := fun z => gF 1 z
  have hUx : (⋃ i, range (γ i)) = e '' ((↑) ⁻¹' ⋃ i, (x i).range) := by
    rw [preimage_iUnion, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← hcxr i, ← range_comp]
    exact Surjective.range_comp (g := e ∘ cx i) (f := fun t : ℝ => Circle.exp (2 * Real.pi * t))
      fun z => by
        obtain ⟨a, rfl⟩ := Circle.exp_surjective z
        exact ⟨a / (2 * Real.pi), congrArg Circle.exp (mul_div_cancel₀ a (by positivity))⟩
  have hUy : (⋃ i, range (γ' i)) = e '' ((↑) ⁻¹' ⋃ i, (y i).range) := by
    rw [preimage_iUnion, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← hcyr i, ← range_comp]
    refine Surjective.range_comp (g := e ∘ cy i)
      (f := fun t : ℝ => Circle.exp (2 * Real.pi * (ε i * t))) fun z => ?_
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    rcases hε i with hi | hi
    · exact ⟨a / (2 * Real.pi), by
        simp only [hi, one_mul]; exact congrArg Circle.exp (mul_div_cancel₀ a (by positivity))⟩
    · exact ⟨-(a / (2 * Real.pi)), by
        simp only [hi, neg_one_mul, neg_neg]
        exact congrArg Circle.exp (mul_div_cancel₀ a (by positivity))⟩
  rw [hUx, hUy, image_image] at him
  have hxs : (⋃ i, (x i).range) ⊆ range (Subtype.val : ↥Qᶜ → M) := by
    rw [Subtype.range_coe]; exact iUnion_subset hxQ
  have hys : (⋃ i, (y i).range) ⊆ range (Subtype.val : ↥Qᶜ → M) := by
    rw [Subtype.range_coe]; exact iUnion_subset hyQ
  rw [← image_preimage_eq_of_subset hxs, ← image_preimage_eq_of_subset hys, image_image]
  have := congrArg (fun A => (fun u : U => ((e.symm u : ↥Qᶜ) : M)) '' A) him
  simp only [image_image, Homeomorph.symm_apply_apply] at this
  rw [← this]
  exact image_congr fun z _ => hkey z

/-- **Freely homotopic families of curves are isotopic.**  Two families of disjoint simple closed
curves of a closed oriented smooth surface off a finite set `Q`, none contractible off `Q`, which
are freely homotopic off `Q` curve by curve are carried onto one another by an isotopy of the
surface that fixes `Q`. -/
theorem exists_isotopy_image_iUnion_of_curveHomotopic (o : Manifold.Orientation (𝓡 2) M)
    {Q : Set M} (hQ : Q.Finite) {n : ℕ} {C D : Fin n → Set M}
    (hC : Pairwise (Disjoint on C)) (hD : Pairwise (Disjoint on D))
    (hCQ : ∀ i, C i ⊆ Qᶜ) (hDQ : ∀ i, D i ⊆ Qᶜ)
    (hnull : ∀ i, ¬ IsContractibleCurve ((↑) ⁻¹' C i : Set ↥Qᶜ))
    (h : ∀ i, CurveHomotopic ((↑) ⁻¹' C i : Set ↥Qᶜ) ((↑) ⁻¹' D i)) :
    ∃ G : I → M ≃ₜ M, Continuous (fun p : I × M => G p.1 p.2) ∧ G 0 = Homeomorph.refl M ∧
      (∀ t, ∀ q ∈ Q, G t q = q) ∧ G 1 '' (⋃ i, C i) = ⋃ i, D i := by
  have hscC : ∀ i, IsSimpleClosedCurve (C i) := fun i => by
    have := (h i).isSimpleClosedCurve_left.image (e := ((↑) : ↥Qᶜ → M)) IsEmbedding.subtypeVal
    rwa [image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ hCQ i)] at this
  have hscD : ∀ i, IsSimpleClosedCurve (D i) := fun i => by
    have := (h i).isSimpleClosedCurve_right.image (e := ((↑) : ↥Qᶜ → M)) IsEmbedding.subtypeVal
    rwa [image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ hDQ i)] at this
  obtain ⟨x, F, hF, f0, fQ, hx⟩ := exists_isotopy_forall_image_eq_smooth hQ.isClosed hscC hC
    fun i => subset_compl_iff_disjoint_right.1 (hCQ i)
  obtain ⟨y, F', hF', f0', fQ', hy⟩ := exists_isotopy_forall_image_eq_smooth hQ.isClosed hscD hD
    fun i => subset_compl_iff_disjoint_right.1 (hDQ i)
  -- a smoothing moves a curve within its class off the set
  have hmove : ∀ {F : I → M ≃ₜ M}, Continuous (fun p : I × M => F p.1 p.2) →
      F 0 = Homeomorph.refl M → (∀ t, ∀ q ∈ Q, F t q = q) → ∀ {C : Set M}, C ⊆ Qᶜ →
      IsSimpleClosedCurve C →
      F 1 '' C ⊆ Qᶜ ∧ CurveHomotopic ((↑) ⁻¹' C : Set ↥Qᶜ) ((↑) ⁻¹' (F 1 '' C)) := by
    intro F hF f0 fQ C hCQ hC
    obtain ⟨R, hR, r0, hRC⟩ := exists_restrict_isotopy hF f0 fQ
    exact ⟨(hRC C hCQ).1,
      (hRC C hCQ).2 ▸ CurveHomotopic.of_isotopy hR r0 (hC.preimage_val hCQ)⟩
  have hmx := fun i => hx i ▸ hmove hF f0 fQ (hCQ i) (hscC i)
  have hmy := fun i => hy i ▸ hmove hF' f0' fQ' (hDQ i) (hscD i)
  have hdis : ∀ {F : M ≃ₜ M} {C : Fin n → Set M} {x : Fin n → Canon.SimpleClosedCurve (𝓡 2) M},
      Pairwise (Disjoint on C) → (∀ i, F '' C i = (x i).range) →
      Pairwise fun i j => Disjoint (x i).range (x j).range := by
    intro F C x hC hx i j hij
    rw [← hx i, ← hx j]
    exact (disjoint_image_iff F.injective).2 (hC hij)
  obtain ⟨G, hG, g0, gQ, g1⟩ := exists_isotopy_image_iUnion_of_smooth o hQ (hdis hC hx)
    (hdis hD hy) (fun i => (hmx i).1) (fun i => (hmy i).1)
    (fun i hi => hnull i ((hmx i).2.symm.isContractibleCurve hi))
    (fun i => ((hmx i).2.symm.trans (h i)).trans (hmy i).2)
  refine ⟨fun t => (F t).trans ((G t).trans ((F' (unitInterval.symm t)).trans (F' 1).symm)),
    ?_, ?_, fun t q hq => ?_, ?_⟩
  · exact (F' 1).symm.continuous.comp (hF'.comp ((unitInterval.continuous_symm.comp
      continuous_fst).prodMk (hG.comp (continuous_fst.prodMk hF))))
  · ext z
    simp [f0, g0]
  · simp [fQ t q hq, gQ t q hq, fQ' _ q hq, (F' 1).symm_apply_eq]
  · have e1 : F 1 '' (⋃ i, C i) = ⋃ i, (x i).range := by rw [image_iUnion]; exact iUnion_congr hx
    have e2 : F' 1 '' (⋃ i, D i) = ⋃ i, (y i).range := by rw [image_iUnion]; exact iUnion_congr hy
    have : ((F 1).trans ((G 1).trans ((F' (unitInterval.symm 1)).trans (F' 1).symm)) : M → M) =
        (F' 1).symm ∘ G 1 ∘ F 1 := by
      ext z
      simp [f0']
    rw [this, image_comp, image_comp, e1, g1, ← e2, ← image_comp, Homeomorph.symm_comp_self,
      image_id]

omit [CompactSpace M] in
/-- A smooth curve contractible off a finite set is the round circle of coordinates off it. -/
theorem exists_disc_chart_of_smooth (o : Manifold.Orientation (𝓡 2) M) {Q : Set M}
    (hQ : Q.Finite) (x : Canon.SimpleClosedCurve (𝓡 2) M) (hxQ : x.range ⊆ Qᶜ)
    (h : IsContractibleCurve ((↑) ⁻¹' x.range : Set ↥Qᶜ)) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)), e.source ⊆ Qᶜ ∧
      closedBall 0 1 ⊆ e.target ∧ e.symm '' sphere 0 1 = x.range := by
  obtain ⟨M', _, _, _, _, _, o', Φ, U, f, hf⟩ := exists_model_compl o hQ
  obtain ⟨c, hc, hcr, hct⟩ := exists_circleParam_preimage x hxQ
  set γ : Fin 1 → ℝ → U := fun _ t => f (c (Circle.exp (2 * Real.pi * t))) with hγdef
  have hγ : IsCurveSystem γ := by
    refine IsCurveSystem.of_coe_opens ?_
    have := isCurveSystem_diffeomorph_comp Φ (z := fun _ : Fin 1 => x) (δ := fun _ => 1)
      (fun _ => .inl rfl) (Subsingleton.pairwise)
    simpa [hγdef, hf, hct] using this
  have hrange : range (γ 0) = f '' ((↑) ⁻¹' x.range) := by
    rw [← hcr, ← range_comp]
    exact Surjective.range_comp (g := f ∘ c) (f := fun t : ℝ => Circle.exp (2 * Real.pi * t))
      fun z => by
        obtain ⟨a, rfl⟩ := Circle.exp_surjective z
        exact ⟨a / (2 * Real.pi), congrArg Circle.exp (mul_div_cancel₀ a (by positivity))⟩
  have hdisc : BoundsSmoothDisk (range (γ 0)) := by
    by_contra hd
    obtain ⟨γ₀, hγ₀, hγ₀r, p, hp⟩ := h
    have hcr' : CurveHomotopic ((↑) ⁻¹' x.range : Set ↥Qᶜ) ((↑) ⁻¹' x.range) :=
      .refl ⟨γ₀, hγ₀, hγ₀r⟩
    obtain ⟨δ, hδ, hδr, hcδ⟩ := hcr'.exists_param hc hcr
    obtain ⟨r, rfl⟩ := exists_reparam_of_range_eq hγ₀ hδ (hγ₀r.trans hδr.symm)
    have hnull : c.Homotopic (ContinuousMap.const Circle p) :=
      hcδ.trans (((hp).comp (.refl (r : C(Circle, Circle)))).trans (by rfl))
    refine FurtherProofs.CurveIsotopy.not_nullHomotopic (o'.restrictOpens U) hγ
      ⟨1, fun i => range (γ i), fun i =>
        ⟨FurtherProofs.CurveIsotopy.isSmoothSimpleClosedCurve hγ i, ?_⟩,
        FurtherProofs.CurveIsotopy.pairwise_disjoint_range hγ, rfl⟩ 0 (f p) ?_
    · rwa [Fin.fin_one_eq_zero i]
    · exact ((LoopHomotopic.of_homotopic hnull (fun t => rfl) fun t => rfl).comp f.continuous :)
  obtain ⟨e, -, -, hball, hsph⟩ := hdisc
  have hne : Nonempty U := ⟨f (c 1)⟩
  let j : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)) :=
    Φ.toHomeomorph.toOpenPartialHomeomorph.trans
      ((U.openPartialHomeomorphSubtypeCoe hne).symm.trans e)
  have hj : ∀ z ∈ e.target, j.symm z = (f.symm (e.symm z) : M) := fun z _ => by
    refine Φ.toHomeomorph.injective ?_
    show Φ (Φ.symm ((e.symm z : U) : M')) = Φ _
    rw [Φ.apply_symm_apply, ← hf, f.apply_symm_apply]
  refine ⟨j, ?_, fun z hz => ?_, ?_⟩
  · rintro z ⟨-, hz, -⟩ hzQ
    obtain ⟨w, hw⟩ := f.surjective ⟨Φ z, by simpa using hz⟩
    exact w.2 ((Φ.toHomeomorph.injective ((hf w).symm.trans (congrArg Subtype.val hw))) ▸ hzQ)
  · simp [j, hball hz]
  · have hx' : x.range ⊆ range ((↑) : ↥Qᶜ → M) := Subtype.range_coe.symm ▸ hxQ
    rw [image_congr fun z hz => hj z (hball (sphere_subset_closedBall hz)), ← image_image
      (fun u => ((f.symm u : ↥Qᶜ) : M)) e.symm, ← hsph, hrange, image_image]
    simp [image_preimage_eq_of_subset hx']

/-- **A curve contractible off a finite set bounds a disc off it**, in coordinates. -/
theorem IsContractibleCurve.exists_disc_chart (o : Manifold.Orientation (𝓡 2) M) {Q : Set M}
    (hQ : Q.Finite) {C : Set M} (hC : IsSimpleClosedCurve C) (hCQ : C ⊆ Qᶜ)
    (h : IsContractibleCurve ((↑) ⁻¹' C : Set ↥Qᶜ)) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)), e.source ⊆ Qᶜ ∧
      closedBall 0 1 ⊆ e.target ∧ e.symm '' sphere 0 1 = C := by
  obtain ⟨x, F, hF, f0, fQ, hx⟩ :=
    exists_isotopy_image_eq_smooth hQ.isClosed hC (subset_compl_iff_disjoint_right.1 hCQ)
  obtain ⟨R, hR, r0, hRC⟩ := exists_restrict_isotopy hF f0 fQ
  have hxQ : x.range ⊆ Qᶜ := hx ▸ (hRC C hCQ).1
  obtain ⟨e, heS, heB, heC⟩ := exists_disc_chart_of_smooth o hQ x hxQ <| by
    rw [← hx, ← (hRC C hCQ).2]
    exact (CurveHomotopic.of_isotopy hR r0 (hC.preimage_val hCQ)).isContractibleCurve h
  refine ⟨(F 1).toOpenPartialHomeomorph.trans e,
    fun z hz hzQ => heS hz.2 (show F 1 z ∈ Q from (fQ 1 z hzQ).symm ▸ hzQ),
    fun z hz => by simp [heB hz], ?_⟩
  rw [show ⇑((F 1).toOpenPartialHomeomorph.trans e).symm = (F 1).symm ∘ e.symm from rfl,
    image_comp, heC, ← hx, ← image_comp, Homeomorph.symm_comp_self, image_id]

end Surface
