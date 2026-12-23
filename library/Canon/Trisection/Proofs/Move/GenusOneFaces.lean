/-
The two faces of a piece of a trisection on the boundary of the model of the piece.
-/
import Canon.Bridge.Proofs.Waldhausen.GenusOne.SideKernels
import Canon.Bridge.Proofs.Waldhausen.SmoothSplitting
import Canon.Lemmas.HandleCalculus.Corner.SectorTube
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Faces
import Canon.Lemmas.Trisection.TorusDiagram
import Canon.Trisection.Proofs.Move.TorusCover

/-!
# The faces of a piece with zero or one one-handle

The faces of a piece without one-handles split the three-sphere, so for genus one the surface has
a lattice cover whose two axes bound singular discs in them, and a map of such a face to the
circle lifts to the reals when it does on the surface.  The two faces of a piece with one
one-handle carry a map to the circle without lift.

## Main results

* `HandleCalculus.IsTrisection.exists_cover_discs`.
* `HandleCalculus.IsTrisection.exists_faceLift`.
* `HandleCalculus.IsTrisection.exists_circleMap_no_lift`.
-/

open Set Function Metric Topology Canon WaldhausenSphere HandleCalculus.PieceSplitting
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace HandleCalculus

/-- The boundary of the ball is simply connected. -/
theorem simplyConnectedSpace_boundary {n : ℕ} (hn : n = 0) :
    SimplyConnectedSpace (boundary n).carrier := by
  subst hn
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact ((isClosedEmbedding_incl.toIsEmbedding.toHomeomorph).trans (Homeomorph.setCongr
    (range_incl.trans Trisection.TorusDiagram.frontier_model_zero))).toHomotopyEquiv
    |>.simplyConnectedSpace

/-- Let a space be embedded onto the union of two closed sets and be simply connected.  A map of
the first set to the circle with a real lift on the common part has one on the whole set. -/
theorem exists_lift_on_part {Z S M : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] [TopologicalSpace S] [TopologicalSpace M] [NormalSpace M]
    {E : Z → M} (hE : IsClosedEmbedding E) {j : S → M} (hj : IsClosedEmbedding j) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hcov : range E = A ∪ B) (hS : A ∩ B ⊆ range j)
    {G : M → Circle} (hG : ContinuousOn G A) {l : S → ℝ} (hl : Continuous l)
    (hlG : ∀ p, Circle.exp (l p) = G (j p)) :
    ∃ θ : C(M, ℝ), ∀ x ∈ A, Circle.exp (θ x) = G x := by
  classical
  obtain ⟨L, hL⟩ := ContinuousMap.exists_extension hj ⟨l, hl⟩
  let g : M → Circle := fun x => if x ∈ A then G x else Circle.exp (L x)
  have hgB : ∀ x ∈ B, g x = Circle.exp (L x) := fun x hx => by
    by_cases h : x ∈ A
    · obtain ⟨p, rfl⟩ := hS ⟨h, hx⟩
      simp only [g, if_pos h, ← hlG]
      exact congrArg Circle.exp (DFunLike.congr_fun hL p).symm
    · simp only [g, if_neg h]
  have hg : ContinuousOn g (A ∪ B) :=
    (hG.congr fun x hx => if_pos hx).union_of_isClosed
      ((Circle.exp.continuous.comp L.continuous).continuousOn.congr hgB) hA hB
  let gE : C(Z, Circle) :=
    ⟨g ∘ E, hg.comp_continuous hE.continuous fun z => hcov.le (mem_range_self z)⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => absurd hx (notMem_empty x)⟩
  obtain ⟨z₀, -⟩ := hcov.ge (Or.inl hx₀)
  obtain ⟨e, he⟩ := Circle.exp_surjective (gE z₀)
  obtain ⟨lz, ⟨-, hlz⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts gE z₀ e he
  obtain ⟨θ, hθ⟩ := ContinuousMap.exists_extension hE lz
  refine ⟨θ, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := hcov.ge (Or.inl hx)
  rw [show θ (E z) = lz z from DFunLike.congr_fun hθ z]
  exact (congrFun hlz z).trans (if_pos hx)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {Φ : S × EuclideanSpace ℝ (Fin 2) → M}

/-- The surface lies in every piece. -/
theorem IsSectorTube.core_mem (h : IsSectorTube T Φ) (p : S) (c : Fin 3) :
    Φ (p, 0) ∈ T c :=
  mem_iInter.1 (h.iInter_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩) c

/-- The surface is embedded. -/
theorem IsSectorTube.isClosedEmbedding_core [T2Space M] [CompactSpace S] (h : IsSectorTube T Φ) :
    IsClosedEmbedding fun p : S => Φ (p, 0) :=
  (h.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
    fun _ _ e => congrArg Prod.fst (h.isOpenEmbedding.injective e)

/-- The two faces of a piece meet only in the surface. -/
theorem IsSectorTube.faces_inter_subset (h : IsSectorTube T Φ) (c : Fin 3) :
    T (c + 2) ∩ T c ∩ (T c ∩ T (c + 1)) ⊆ range fun p : S => Φ (p, 0) := fun x hx => by
  have hfin : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by decide
  obtain ⟨⟨p, w⟩, ⟨-, hw⟩, e⟩ := h.iInter_eq.le (mem_iInter.2 fun d => by
    rcases hfin c d with rfl | rfl | rfl
    exacts [hx.1.2, hx.2.2, hx.1.1] : x ∈ ⋂ d, T d)
  obtain rfl : w = 0 := hw
  exact ⟨p, e⟩

variable [T2Space M] [IsManifold (𝓡 4) ∞ M] [CompactSpace S]

omit [CompactSpace S] in
/-- The map of the model onto a piece carries the boundary of the model onto the two faces of
the piece, which split it smoothly. -/
theorem IsTrisection.exists_pieceBoundary (hT : IsTrisection g k T) (c : Fin 3) :
    ∃ f : EuclideanSpace ℝ (Fin 4) → M, ContinuousOn f (Trisection.model (k c)) ∧
      InjOn f (Trisection.model (k c)) ∧ f '' Trisection.model (k c) = T c ∧
      IsClosedEmbedding (f ∘ incl (k := k c)) ∧
      range (f ∘ incl (k := k c)) = T (c + 2) ∩ T c ∪ T c ∩ T (c + 1) ∧
      Manifold3.IsSmoothHeegaardSplitting g ((f ∘ incl (k := k c)) ⁻¹' T (c + 2))
        ((f ∘ incl (k := k c)) ⁻¹' T (c + 1)) := by
  obtain ⟨f, hfs, hfi, hfe, hfl, hcor⟩ := hT.piece c
  have hmem : ∀ x, incl (k := k c) x ∈ Trisection.model (k c) := fun x =>
    (Model.isClosed_model _).frontier_subset (range_incl ▸ mem_range_self x)
  refine ⟨f, hfs, hfi, hfe, (hfs.comp_continuous continuous_incl hmem).isClosedEmbedding
    fun x y e => incl_injective (hfi (hmem x) (hmem y) e), ?_,
    hT.isSmoothHeegaardSplitting_faces hfs hfi hfe hfl hcor⟩
  rw [range_comp, range_incl]
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hqm := (Model.isClosed_model _).frontier_subset hq
    have hc : f q ∈ T c := hfe ▸ mem_image_of_mem f hqm
    rcases (hT.mem_frontier_model_iff hfs hfi hfe hfl hcor hqm).1 hq with h1 | h2
    exacts [.inr ⟨hc, h1⟩, .inl ⟨h2, hc⟩]
  · intro hx
    obtain ⟨q, hq, rfl⟩ := hfe.ge (hx.elim And.right And.left)
    exact ⟨q, (hT.mem_frontier_model_iff hfs hfi hfe hfl hcor hq).2
      (hx.elim (fun h => .inr h.1) fun h => .inl h.2), rfl⟩

/-- In genus one the surface has a lattice cover whose axes bound singular discs in the two faces
of a piece without one-handles. -/
theorem IsTrisection.exists_cover_discs (hT : IsTrisection 1 k T) (h : IsSectorTube T Φ)
    {c : Fin 3} (hk : k c = 0) :
    ∃ Q : ℝ × ℝ → S, IsLatticeCover Q ∧
      LoopBoundsIn (T (c + 2) ∩ T c) (fun t => Φ (Q (t • latticePoint (1, 0)), 0)) ∧
      LoopBoundsIn (T c ∩ T (c + 1)) (fun t => Φ (Q (t • latticePoint (0, 1)), 0)) := by
  obtain ⟨f, -, -, hfe, hE, hrange, hsplit⟩ := hT.exists_pieceBoundary c
  set E := f ∘ incl (k := k c)
  have hEc : ∀ z, E z ∈ T c := fun z => by
    rcases hrange.le (mem_range_self z) with h1 | h1
    exacts [h1.2, h1.1]
  have := simplyConnectedSpace_boundary hk
  obtain ⟨u, hu, hug, hu₁, hu₂⟩ := exists_isFreeSplitting hsplit
  obtain ⟨F, ⟨D, hD, hDm, hDe⟩, D', hD', hDm', hDe'⟩ :=
    exists_planeCover_discs (boundary (k c)).orientation hu hug
  -- the level is the surface
  have hlevel : ∀ z, u z = 0 → E z ∈ range fun p : S => Φ (p, 0) := fun z hz =>
    h.faces_inter_subset c ⟨⟨hu₁.le hz.ge, hEc z⟩, hEc z, hu₂.le hz.le⟩
  have hj := h.isClosedEmbedding_core
  let e₀ : {z // u z = 0} → S := fun z => (hlevel z z.2).choose
  have he₀ : ∀ z, Φ (e₀ z, 0) = E z := fun z => (hlevel z z.2).choose_spec
  have hc₀ : Continuous e₀ := hj.isInducing.continuous_iff.2
    ((hE.continuous.comp continuous_subtype_val).congr fun z => (he₀ z).symm)
  have hb : Bijective e₀ := by
    refine ⟨fun z z' e => Subtype.ext (hE.injective ((he₀ z).symm.trans (e ▸ he₀ z'))), fun p => ?_⟩
    obtain ⟨z, hz⟩ := hrange.ge (.inl ⟨h.core_mem p _, h.core_mem p c⟩)
    have h1 : 0 ≤ u z := hu₁.ge (show E z ∈ T (c + 2) from hz ▸ h.core_mem p _)
    have h2 : u z ≤ 0 := hu₂.ge (show E z ∈ T (c + 1) from hz ▸ h.core_mem p _)
    exact ⟨⟨z, le_antisymm h2 h1⟩, hj.injective ((he₀ _).trans hz)⟩
  have : CompactSpace {z // u z = 0} :=
    isCompact_iff_compactSpace.1 (isClosed_eq hu.contMDiff.continuous continuous_const).isCompact
  have : T2Space S := hj.isEmbedding.t2Space
  let e : {z // u z = 0} ≃ₜ S := hc₀.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ hb)
  have hF : IsLatticeCover F.proj :=
    { isCoveringMap := F.isCoveringMap
      surjective := F.isOpenQuotientMap.surjective
      apply_eq_iff := fun p q => Subtype.ext_iff.trans (F.apply_eq_iff p q) }
  refine ⟨e ∘ F.proj, hF.homeomorph_comp e, ?_, ?_⟩
  · exact loopBoundsIn_of_unitInterval (hE.continuous.comp_continuousOn hD)
      (s := T (c + 2) ∩ T c) (fun z hz => ⟨hu₁.le (hDm hz), hEc (D z)⟩)
      (ℓ := fun t => Φ (e (F.proj (t • latticePoint (1, 0))), 0))
      (fun t => (congrArg E (hDe t)).trans <| by
        rw [show (e (F.proj ((t : ℝ) • latticePoint (1, 0)))) = e₀ _ from rfl, he₀]
        simp [latticePoint, PlaneCover.proj])
      (fun t => by
        show Φ _ = Φ _
        rw [add_smul, one_smul, hF.apply_add])
  · exact loopBoundsIn_of_unitInterval (hE.continuous.comp_continuousOn hD')
      (s := T c ∩ T (c + 1)) (fun z hz => ⟨hEc (D' z), hu₂.le (hDm' hz)⟩)
      (ℓ := fun t => Φ (e (F.proj (t • latticePoint (0, 1))), 0))
      (fun t => (congrArg E (hDe' t)).trans <| by
        rw [show (e (F.proj ((t : ℝ) • latticePoint (0, 1)))) = e₀ _ from rfl, he₀]
        simp [latticePoint, PlaneCover.proj])
      (fun t => by
        show Φ _ = Φ _
        rw [add_smul, one_smul, hF.apply_add])

/-- In a piece without one-handles a map of a face to the circle with a real lift on the surface
has one on the face. -/
theorem IsTrisection.exists_faceLift (hT : IsTrisection g k T) (h : IsSectorTube T Φ) {c : Fin 3}
    (hk : k c = 0) {A : Set M} (hA : A = T (c + 2) ∩ T c ∨ A = T c ∩ T (c + 1))
    {G : M → Circle} (hG : ContinuousOn G A) {l : S → ℝ} (hl : Continuous l)
    (hlG : ∀ p, Circle.exp (l p) = G (Φ (p, 0))) :
    ∃ θ : C(M, ℝ), ∀ x ∈ A, Circle.exp (θ x) = G x := by
  obtain ⟨f, -, -, -, hE, hrange, -⟩ := hT.exists_pieceBoundary c
  have := simplyConnectedSpace_boundary hk
  have : LocallyPathConnectedSpace (boundary (k c)).carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have := hT.compactSpace
  have h1 : IsClosed (T (c + 2) ∩ T c) := (hT.isClosed_piece _).inter (hT.isClosed_piece _)
  have h2 : IsClosed (T c ∩ T (c + 1)) := (hT.isClosed_piece _).inter (hT.isClosed_piece _)
  have hS := h.faces_inter_subset c
  rcases hA with rfl | rfl
  · exact exists_lift_on_part hE h.isClosedEmbedding_core h1 h2 hrange hS hG hl hlG
  · exact exists_lift_on_part hE h.isClosedEmbedding_core h2 h1 (hrange.trans (union_comm _ _))
      (inter_comm _ _ ▸ hS) hG hl hlG

/-- A piece with one one-handle has a map to the circle without a real lift on its two faces. -/
theorem IsTrisection.exists_circleMap_no_lift (hT : IsTrisection g k T) {c : Fin 3}
    (hk : k c = 1) :
    ∃ G : M → Circle, ContinuousOn G (T c) ∧
      ¬ ∃ θ : M → ℝ, ContinuousOn θ (T (c + 2) ∩ T c ∪ T c ∩ T (c + 1)) ∧
        ∀ x ∈ T (c + 2) ∩ T c ∪ T c ∩ T (c + 1), Circle.exp (θ x) = G x := by
  obtain ⟨f, hfs, hfi, hfe, -, hrange, -⟩ := hT.exists_pieceBoundary c
  set X := Trisection.model (k c)
  let z : EuclideanSpace ℝ (Fin 4) → ℂ := fun q => ⟨q 0, q 1⟩
  have hz : ∀ q ∈ X, z q ≠ 0 := fun q hq h0 => by
    have h1 : q 2 ^ 2 + q 3 ^ 2 ≤ _ := hq
    have hq0 : q 0 = 0 := congrArg Complex.re h0
    have hq1 : q 1 = 0 := congrArg Complex.im h0
    rw [hk] at h1
    simp only [Fin.prod_univ_one, hq0, hq1] at h1
    norm_num at h1
    nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
  let a : EuclideanSpace ℝ (Fin 4) → Circle := fun q => Circle.exp (Complex.arg (z q))
  have ha : ContinuousOn a X := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine IsInducing.subtypeVal.continuous_iff.2 ?_
    have hzc : Continuous z :=
      (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
        Continuous fun q : EuclideanSpace ℝ (Fin 4) => (q 0, q 1))).congr fun q => rfl
    refine Continuous.congr (f := fun q : X => z q / (‖z q‖ : ℂ)) ?_ fun q => ?_
    · exact (hzc.comp continuous_subtype_val).div
        (Complex.continuous_ofReal.comp (hzc.comp continuous_subtype_val).norm) fun q => by
          simpa using hz q q.2
    · show z q / (‖z q‖ : ℂ) = ((Circle.exp (Complex.arg (z q)) : Circle) : ℂ)
      rw [Circle.coe_exp, div_eq_iff (by simpa using hz q q.2), mul_comm,
        Complex.norm_mul_exp_arg_mul_I]
  classical
  let G : M → Circle := fun x => a (invFunOn f X x)
  have hGf : ∀ q ∈ X, G (f q) = a q := fun q hq => congrArg a (hfi.leftInvOn_invFunOn hq)
  refine ⟨G, ?_, fun ⟨θ, hθ, hθG⟩ => ?_⟩
  · rw [← hfe, continuousOn_iff_isClosed]
    intro s hs
    obtain ⟨u, hu, he⟩ := continuousOn_iff_isClosed.1 ha s hs
    refine ⟨f '' (u ∩ X), (((Model.isCompact_model _).inter_left hu).image_of_continuousOn
      (hfs.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, q, hq, rfl⟩
      rw [mem_preimage, hGf q hq] at hy
      exact ⟨⟨q, he.le ⟨hy, hq⟩, rfl⟩, q, hq, rfl⟩
    · rintro ⟨⟨q, hq, rfl⟩, -⟩
      exact ⟨show G (f q) ∈ s by rw [hGf q hq.2]; exact (he.ge hq).1, q, hq.2, rfl⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => !₂[Real.cos t, Real.sin t, 0, 0]
  have hγ : ∀ t, γ t ∈ frontier X := fun t => by
    show γ t ∈ frontier (Trisection.model (k c))
    rw [hk, Model.frontier_model]
    show Model.height 1 (γ t) = 0
    simp [γ, Model.height, Surface.StandardModel.profile]
    left
    linarith [Real.cos_sq_add_sin_sq t]
  have hγX : ∀ t, γ t ∈ X := fun t => (Model.isClosed_model _).frontier_subset (hγ t)
  have hmem : ∀ t, f (γ t) ∈ T (c + 2) ∩ T c ∪ T c ∩ T (c + 1) := fun t => by
    rw [← hrange, range_comp, range_incl]
    exact mem_image_of_mem f (hγ t)
  have hγc : Continuous γ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  have hlift : (fun t => θ (f (γ t)) - t) = fun _ : ℝ => θ (f (γ 0)) - 0 :=
    Circle.isCoveringMap_exp.eq_of_comp_eq ((hθ.comp_continuous
      (hfs.comp_continuous hγc hγX) hmem).sub continuous_id) continuous_const (funext fun t => by
      have key : ∀ s, Circle.exp (θ (f (γ s))) = Circle.exp s := fun s => by
        rw [hθG _ (hmem s), hGf _ (hγX s)]
        show Circle.exp (Complex.arg (z (γ s))) = _
        rw [← Circle.exp_arg (Circle.exp s)]
        congr 2
        apply Complex.ext <;> simp [z, γ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]
      simp only [comp_apply, Circle.exp_sub, key]
      simp) 0 rfl
  have h1 := congrFun hlift (2 * π)
  rw [show γ (2 * π) = γ 0 by simp [γ]] at h1
  linarith [Real.pi_pos]

end HandleCalculus

end
