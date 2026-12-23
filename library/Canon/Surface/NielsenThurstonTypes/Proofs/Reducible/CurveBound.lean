/-
Curves of a punctured surface: a bound on the number of disjoint classes.
-/
import Canon.Bordism.Empty
import Canon.Bordism.Glue
import Canon.Bordism.Reverse
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.CurveBound
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy

/-!
# Disjoint curves in different classes are boundedly many

A punctured surface is the interior of a compact surface `W`, so it embeds in the double of `W`.
The fold of the double, pushed into the interior of `W`, is a left inverse of the embedding up to
homotopy, so curves which are homotopic in the double are homotopic in the punctured surface.  On
the double, a closed surface, the number of disjoint curves, no one null-homotopic and no two
homotopic, is at most one or three halves of minus the Euler characteristic.

* `Surface.IsOfType.exists_card_le`: the bound.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Surface

/-- Loops of a manifold without boundary which are homotopic in a compact manifold of which it is
the interior are homotopic. -/
theorem LoopHomotopic.of_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F W : Type*} [TopologicalSpace F] [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
    [CompactSpace W] [IsManifold I 1 W] {K : F → W} (hK : Topology.IsOpenEmbedding K)
    (hr : range K = I.interior W) {α β : ℝ → F} (hα : Continuous α) (hαp : Periodic α 1)
    (hβ : Continuous β) (hβp : Periodic β 1) (h : LoopHomotopic (K ∘ α) (K ∘ β)) :
    LoopHomotopic α β := by
  obtain ⟨P, hP, P0, -, -, hint, hP1⟩ := Manifold.exists_interiorPush_fixing (I := I) (S := W)
    isClosed_empty (empty_subset _) isCompact_univ
  let e : F ≃ₜ range K := hK.toHomeomorph
  have hKe : ∀ x (hx : x ∈ range K), K (e.symm ⟨x, hx⟩) = x := fun x hx =>
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have hmem : ∀ t x, P (t, K x) ∈ range K := fun t x =>
    hr.symm.subset (hint t (K x) (hr.subset (mem_range_self x)))
  -- the push of the loops of the interior
  have hpush : ∀ {γ : ℝ → F}, Continuous γ → Periodic γ 1 →
      LoopHomotopic γ fun t => e.symm ⟨P (1, K (γ t)), hmem 1 (γ t)⟩ := fun {γ} hγ hγp =>
    ⟨fun q => e.symm ⟨P (projIcc (0 : ℝ) 1 zero_le_one q.1, K (γ q.2)), hmem _ _⟩,
      e.symm.continuous.comp ((hP.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp
        continuous_fst).prodMk (hK.continuous.comp (hγ.comp continuous_snd)))).subtype_mk _),
      fun t => hK.injective ((hKe _ _).trans (by simp [projIcc_left, P0])),
      fun t => by simp only [projIcc_right]; rfl, fun u t => by simp only [hγp t]⟩
  have hmid := h.comp (f := fun w => e.symm ⟨P (1, w), hr.symm.subset (hP1 w (mem_univ w))⟩)
    (e.symm.continuous.comp ((hP.comp (continuous_const.prodMk continuous_id)).subtype_mk _))
  exact (hpush hα hαp).trans (hmid.trans (hpush hβ hβp).symm)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {g p : ℕ}

/-- **A punctured surface in its double.**  A surface of type `(g, 0, p)` embeds in a closed
connected surface so that loops which are homotopic in the closed surface are homotopic in it. -/
theorem IsOfType.exists_isLocalDiffeomorph_standard (o : Manifold.Orientation (𝓡 2) F)
    (hF : IsOfType F g 0 p) :
    ∃ (k : ℕ) (s : F → standard k), IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ s ∧ Injective s ∧
      ∀ α β : ℝ → F, Continuous α → Periodic α 1 → Continuous β → Periodic β 1 →
        LoopHomotopic (s ∘ α) (s ∘ β) → LoopHomotopic α β := by
  obtain ⟨M, _, _, _, oM, Φ, hM, -⟩ := Skein.exists_halfSpace_model o hF
  obtain ⟨L, W, K, hKi, hK, -, hr⟩ := hM.exists_bordism_injective_range_eq_interior oM
  have hseam : ∀ y : L.carrier, id (W.outCollar (Manifold.halfLineMk 0, y)) =
      id (W.reverse.inCollar (Manifold.halfLineMk 0, y)) := fun _ => rfl
  let D := BordismB.glue W W.reverse
  have hKΦ : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ (K ∘ Φ) := fun x =>
    (Φ.isLocalDiffeomorph x).comp _ _ (hK (Φ x))
  -- the embedding into the double
  let j : F → D.carrier := BordismB.glueInl W W.reverse ∘ K ∘ Φ
  have hj : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ j := fun x => by
    refine (hKΦ x).comp _ _ (BordismB.isLocalDiffeomorphAt_glueInl W W.reverse _ fun h => ?_)
    have hx : K (Φ x) ∈ (𝓡∂ 2).interior W.carrier := hr.subset (mem_range_self _)
    exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hx, W.boundary_eq.symm.subset (.inr h)⟩
  have hji : Injective j := (BordismB.injective_glueInl W W.reverse).comp (hKi.comp Φ.injective)
  -- the component of the double which holds the surface
  have := hF.connectedSpace
  obtain ⟨x₀⟩ : Nonempty F := inferInstance
  have hbd : (𝓡∂ 2).boundary D.carrier = ∅ := by
    rw [D.boundary_eq, image_eq_empty.2 (eq_empty_of_isEmpty _),
      image_eq_empty.2 (eq_empty_of_isEmpty _), union_empty]
  obtain ⟨k, hk⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty D.orientation hbd (j x₀)
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) D.carrier
  let U : Opens D.carrier := ⟨connectedComponent (j x₀), isOpen_connectedComponent⟩
  have hU : ∀ x, j x ∈ U := fun x => (isPreconnected_range hj.contMDiff.continuous
    ).subset_connectedComponent (mem_range_self x₀) (mem_range_self x)
  obtain ⟨Ψ, -⟩ := exists_diffeomorph_of_isOfType_punctured (D.orientation.restrictOpens U)
    (standardOrientation k) hk (isOfType_of_homeomorph_standard (Homeomorph.refl _))
  refine ⟨k, fun x => Ψ ⟨j x, hU x⟩, fun x =>
    (Manifold.isLocalDiffeomorph_codRestrict_opens hj U hU x).comp _ _ (Ψ.isLocalDiffeomorph _),
    fun x y h => hji (congrArg Subtype.val (Ψ.injective h)), fun α β hα hαp hβ hβp h => ?_⟩
  have h1 : LoopHomotopic (j ∘ α) (j ∘ β) := by
    simpa [comp_def] using (h.comp Ψ.symm.continuous).comp continuous_subtype_val
  exact LoopHomotopic.of_interior (I := 𝓡∂ 2)
    (.of_continuous_injective_isOpenMap hKΦ.contMDiff.continuous (hKi.comp Φ.injective)
      hKΦ.isOpenMap) ((Φ.surjective.range_comp K).trans hr) hα hαp hβ hβp
    (h1.comp (GluedSpace.continuous_desc hseam continuous_id continuous_id))

/-- Curves which cobound an annulus are freely homotopic up to direction. -/
theorem isHomotopicTo_of_coboundAnnulus {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {a b : Canon.SimpleClosedCurve (𝓡 2) F}
    (h : a.CoboundAnnulus b) : a.IsHomotopicTo b := by
  obtain ⟨f, hf, ha, hb⟩ := h
  let c : unitInterval → ℝ → F := fun s t => f (Circle.exp (2 * Real.pi * t), s)
  have hc : Continuous fun q : unitInterval × ℝ => c q.1 q.2 := hf.continuous.comp (by fun_prop)
  have hcs : ∀ s, Continuous (c s) := fun s => hc.comp (continuous_const.prodMk continuous_id)
  have hcp : ∀ s, Periodic (c s) 1 := fun s t => by
    simp only [c, mul_add, mul_one, Circle.exp_add_two_pi]
  have hci : ∀ s t t', c s t = c s t' → ∃ k : ℤ, t' = t + k := fun s t t' e => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (hf.injective e)).symm
    exact ⟨m, by
      have := Real.pi_pos
      field_simp at hm
      linarith⟩
  have hrange : a.range ⊆ range (c 0) := fun x hx => by
    obtain ⟨⟨u, r⟩, hr, rfl⟩ := ha.symm.subset hx
    obtain rfl : r = 0 := hr
    exact ⟨Complex.arg (u : ℂ) / (2 * Real.pi), by
      simp only [c]
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  obtain ⟨ε, hε, h₁⟩ := LoopHomotopic.of_range_subset_range a.contMDiff_toFun.continuous
    a.periodic a.injective_mod (hcs 0) (hcp 0) (hci 0) hrange
  have h₂ : LoopHomotopic (c 0) (c 1) :=
    ⟨fun q => c (projIcc (0 : ℝ) 1 zero_le_one q.1) q.2,
      hc.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
        continuous_snd),
      fun t => by simp only [projIcc_left]; rfl, fun t => by simp only [projIcc_right]; rfl,
      fun u t => hcp _ t⟩
  obtain ⟨δ, hδ, h₃⟩ := LoopHomotopic.of_range_subset_range (hcs 1) (hcp 1) (hci 1)
    b.contMDiff_toFun.continuous b.periodic b.injective_mod
    (range_subset_iff.2 fun t => hb.subset ⟨_, rfl, rfl⟩)
  refine ⟨δ * ε, ?_, ?_⟩
  · rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  · simpa only [mul_assoc] using (h₁.trans (h₂.comp_mul hε)).trans (h₃.comp_mul hε)

/-- **Disjoint curves of a punctured surface in different classes are boundedly many.** -/
theorem IsOfType.exists_card_le {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (hF : IsOfType F g 0 p) :
    ∃ B : ℕ, ∀ (n : ℕ) (x : Fin n → Canon.SimpleClosedCurve (𝓡 2) F),
      (Pairwise fun i j => Disjoint (x i).range (x j).range) →
      (∀ i z, ¬ LoopHomotopic (x i).toFun fun _ => z) →
      (∀ i j, i ≠ j → ¬ (x i).IsHomotopicTo (x j)) → n ≤ B := by
  obtain ⟨k, s, hs, hsi, hlift⟩ := hF.exists_isLocalDiffeomorph_standard o
  have hk : IsOfType (standard k) k 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hk.compactSpace
  have := hk.connectedSpace
  refine ⟨3 * k + 1, fun n x hdis hne hdiff => ?_⟩
  by_contra! hn
  have hx : ∀ i, Continuous (x i).toFun := fun i => (x i).contMDiff_toFun.continuous
  let P : Canon.SimpleDiagram (𝓡 2) (standard k) :=
    { numComponents := n
      component := fun i =>
        (x i).map hs.contMDiff hsi fun z => ((hs z).bijective_mfderiv (by simp)).1
      disjoint := fun i j hij => by
        simp only [Canon.SimpleClosedCurve.range_map]
        exact (disjoint_image_iff hsi).2 (hdis hij)
      not_boundsDisc := fun i hb => by
        obtain ⟨z, hz⟩ := BoundsDisk.exists_loopHomotopic_const (γ := s ∘ (x i).toFun) hb
          (hs.contMDiff.continuous.comp (hx i)) ((x i).periodic.comp s) fun t => mem_range_self t
        exact hne i (x i 0) (hlift _ _ (hx i) (x i).periodic continuous_const (fun _ => rfl)
          (hz.const_apply 0)) }
  have hP : P.IsPrimitive := fun i j hij h => by
    obtain ⟨ε, hε, hh⟩ := isHomotopicTo_of_coboundAnnulus h
    refine hdiff i j hij ⟨ε, hε, hlift _ _ (hx i) (x i).periodic ?_ ?_ hh⟩
    · exact (hx j).comp (by fun_prop)
    · rcases hε with rfl | rfl <;> intro t
      · simpa using (x j).periodic t
      · have := (x j).periodic (-1 * (t + 1))
        simpa [mul_add] using this.symm
  have := hP.two_mul_numComponents_le (standardOrientation k).toOther (by simp only [P]; omega)
    hk.hasEulerChar
  simp only [P] at this
  push_cast at this
  omega

end Surface
