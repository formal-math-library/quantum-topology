/-
The sheared middle of the picture of the S-move.
-/
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.MiddleSlab
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabData

/-!
# The middle after the shear

A small line shear which makes the five ribbons of the middle upright at both cuts keeps their
layering: it fixes the cuts and moves only heights at which they are in the plane.  So the sheared
ribbons are those of a slab with the value of the two crossings.

## Main results

* `BordismPresentation.ModularFunctor.IsMiddleData.sheared`: the sheared ribbons.
* `BordismPresentation.ModularFunctor.IsMiddleData.exists_shearedSlab`: their slab.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] {η δ : ℝ} {p : Fin 5 → ℝ → ℝ × ℝ} {w : Fin 5 → ℝ → ℝ}
  {Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞}

/-- **The sheared ribbons of the middle** are at rest near the cuts, layered and in the order of
the given ones, and their figures are those of the given ones moved by the shear. -/
theorem IsMiddleData.sheared (h : IsMiddleData η p w) (hΦ : IsLineShear Φ δ) (hδ : δ ≤ η)
    (hst : ∀ i, ∀ c ∈ ({1 / 4, 1 / 2} : Set ℝ),
      IsStraightenedAt Φ (fun t => ((p i t).1, (p i t).2, t)) c) :
    ∃ (η' : ℝ) (p' ν' : Fin 5 → ℝ → ℝ × ℝ), (0 < η' ∧ η' < 1 / 8) ∧
      (∀ i, ContDiffOn ℝ ∞ (p' i) (Ioo (1 / 4 - η') (1 / 2 + η')) ∧
        ContDiffOn ℝ ∞ (ν' i) (Ioo (1 / 4 - η') (1 / 2 + η'))) ∧
      (∀ i, ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), p' i t ∈ openSquare ∧ 0 < (ν' i t).1) ∧
      (∀ i, ∀ c ∈ ({1 / 4, 1 / 2} : Set ℝ), p' i c = p i c ∧ ν' i c = (1, 0) ∧
        ∀ t ∈ Ioo (c - η') (c + η'), p' i t = p' i c ∧ ν' i t = ν' i c) ∧
      (∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ i j, i < j → (p' i t).2 = (p' j t).2 →
        (p' j t).1 < (p' i t).1) ∧
      ∀ i (σ : ℝ) (X : C), curveFigureOn (Icc (1 / 4) (1 / 2))
          (fun t => ((p' i t).1, (p' i t).2, t)) (fun t => ((ν' i t).1, (ν' i t).2, 0)) σ X =
        (curveFigureOn (Icc (1 / 4) (1 / 2)) (fun t => ((p i t).1, (p i t).2, t))
          (fun t => (1, w i t, 0)) σ X).map Φ := by
  obtain ⟨hη, hη'⟩ := h.margin
  have hΦd : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  set g : Fin 5 → ℝ → ℝ × ℝ × ℝ := fun i t => ((p i t).1, (p i t).2, t)
  set p' : Fin 5 → ℝ → ℝ × ℝ := fun i t => ((p i t).1, (Φ (g i t)).2.1)
  set ν' : Fin 5 → ℝ → ℝ × ℝ := fun i t => (1, (fderiv ℝ Φ (g i t) (1, w i t, 0)).2.1)
  have hgs : ∀ i, ContDiffOn ℝ ∞ (g i) (Ioo (1 / 4 - η) (1 / 2 + η)) := fun i =>
    (h.smooth i).1.fst.prodMk ((h.smooth i).1.snd.prodMk contDiffOn_id)
  have hI : Icc (1 / 4 : ℝ) (1 / 2) ⊆ Ioo (1 / 4 - η) (1 / 2 + η) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hflat : ∀ i, ∀ c ∈ ({1 / 4, 1 / 2} : Set ℝ), ∀ t ∈ Ioo (c - η) (c + η),
      (p i t).1 = 1 / 2 ∧ w i t = 0 := fun i c hc t ht => by
    rcases hc with rfl | rfl
    exacts [h.flat i t (Or.inl ht), h.flat i t (Or.inr ht)]
  have hfix : ∀ i, ∀ c ∈ ({1 / 4, 1 / 2} : Set ℝ), p' i c = p i c := fun i c hc => by
    have hl : Φ (g i c) = g i c := hΦ.level _ (by
      rcases hc with rfl | rfl <;> simp [g, cutLevels])
    simp only [p', hl]
    rfl
  -- where the ribbons are upright
  have hup : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i, ∀ c ∈ ({1 / 4, 1 / 2} : Set ℝ),
      ∀ t ∈ Ioo (c - e) (c + e), ∀ x, Φ (x, (p i t).2, t) = (x, (p i c).2, t) := by
    refine eventually_all.2 fun i => (eventually_all_finite (toFinite _)).2 fun c hc => ?_
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 (hst i c hc)
    filter_upwards [Ioo_mem_nhdsGT he] with e' he' t ht x
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, he'.2]) x
  obtain ⟨e, ⟨heη, hup⟩, he : 0 < e⟩ := (((eventually_le_nhds hη).filter_mono
    nhdsWithin_le_nhds |>.and hup).and self_mem_nhdsWithin).exists
  have hrest : ∀ i, ∀ c ∈ ({1 / 4, 1 / 2} : Set ℝ), ∀ t ∈ Ioo (c - e) (c + e),
      p' i t = (1 / 2, (p i c).2) ∧ ν' i t = (1, 0) := fun i c hc t ht => by
    obtain ⟨hx, hw⟩ := hflat i c hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨by simp only [p', g, hup i c hc t ht, hx], ?_⟩
    have hl : HasDerivAt (fun x : ℝ => ((x, (p i t).2, t) : ℝ × ℝ × ℝ)) (1, 0, 0) (p i t).1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h1 := hasFDerivAt_fst.comp_hasDerivAt (p i t).1 (hasFDerivAt_snd.comp_hasDerivAt
      (p i t).1 ((hΦd.differentiable (by simp) (g i t)).hasFDerivAt.comp_hasDerivAt
        (p i t).1 hl))
    have h0 : (fderiv ℝ Φ (g i t) (1, 0, 0)).2.1 = 0 :=
      (h1.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [hup i c hc t ht x])).unique
        (hasDerivAt_const _ (p i c).2) |>.trans rfl
    simp only [ν', hw, h0]
  refine ⟨e, p', ν', ⟨he, by linarith⟩, fun i => ?_, fun i t ht => ?_, fun i c hc => ?_,
    fun t ht i j hij hy => ?_, fun i σ X => ?_⟩
  · have hsub : Ioo (1 / 4 - e) (1 / 2 + e) ⊆ Ioo (1 / 4 - η) (1 / 2 + η) :=
      Ioo_subset_Ioo (by linarith) (by linarith)
    refine ⟨((h.smooth i).1.fst.prodMk ((hΦd.comp_contDiffOn (hgs i)).snd.fst)).mono hsub,
      (contDiffOn_const.prodMk (ContDiffOn.snd ?_).fst).mono hsub⟩
    exact ((hΦd.fderiv_right (m := ∞) (by simp)).comp_contDiffOn (hgs i)).clm_apply
      (contDiffOn_const.prodMk ((h.smooth i).2.prodMk contDiffOn_const))
  · obtain ⟨hx, hy⟩ := mem_prod.1 (h.mem i t ht)
    exact ⟨⟨hx, hΦ.mem_Ioo (by simp [dividingLines]) (by simp [dividingLines]) hy⟩, one_pos⟩
  · have hc' : c ∈ Ioo (c - e) (c + e) := ⟨by linarith, by linarith⟩
    refine ⟨hfix i c hc, (hrest i c hc c hc').2, fun t ht => ?_⟩
    rw [(hrest i c hc t ht).1, (hrest i c hc t ht).2, (hrest i c hc c hc').1,
      (hrest i c hc c hc').2]
    exact ⟨rfl, rfl⟩
  · by_cases hfar : ∀ l ∈ cutLevels, δ ≤ |t - l|
    · simp only [p', hΦ.away (g i t) hfar, hΦ.away (g j t) hfar] at hy ⊢
      exact h.layered t ht i j hij hy
    -- near a cut the ribbons are in the plane, in their order
    obtain ⟨l, hl, hlt⟩ : ∃ l ∈ cutLevels, |t - l| < δ := by simpa using hfar
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    have hl' : t ∈ Ioo (1 / 4 - η) (1 / 4 + η) ∨ t ∈ Ioo (1 / 2 - η) (1 / 2 + η) := by
      simp only [cutLevels, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · linarith [ht.1]
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · linarith [ht.2]
    have hfl := fun k => h.flat k t hl'
    have hx : (g i t).1 = (g j t).1 := (hfl i).1.trans (hfl j).1.symm
    have heq : (p i t).2 = (p j t).2 := by
      rcases lt_trichotomy (p i t).2 (p j t).2 with h' | h' | h'
      · exact absurd hy ((hΦ.lt_iff hx rfl).2 h').ne
      · exact h'
      · exact absurd hy ((hΦ.lt_iff hx.symm rfl).2 h').ne'
    rcases hl' with hl' | hl'
    · exact absurd ((h.order_low t hl').injective heq) hij.ne
    · have key : ∀ k, (![0, 2, 1, 4, 3] : Fin 5 → Fin 5) (![0, 2, 1, 4, 3] k) = k := by decide
      have := (h.order_high t hl').injective (a₁ := ![0, 2, 1, 4, 3] i) (a₂ := ![0, 2, 1, 4, 3] j)
        (by simpa only [key] using heq)
      have := congrArg (![0, 2, 1, 4, 3] : Fin 5 → Fin 5) this
      rw [key, key] at this
      exact absurd this hij.ne
  · rw [curveFigureOn_map_of_differentiableAt (fun s _ => hΦd.differentiable (by simp) _)
      (fun s hs => ((hgs i).contDiffAt (isOpen_Ioo.mem_nhds (hI hs))).differentiableAt (by simp))]
    congr 1
    · funext t
      exact (hΦ.apply_eq (g i t)).symm
    · funext t
      obtain ⟨e1, e3⟩ := hΦ.fderiv_coords (g i t) (1, w i t, 0)
      exact Prod.ext e1.symm (Prod.ext rfl e3.symm)

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The slab of the sheared middle.** -/
theorem IsMiddleData.exists_shearedSlab (h : IsMiddleData η p w) (hθ : TensorCat.IsRibbon θ)
    (V X X' Y Y' : C) (hΦ : IsLineShear Φ δ) (hδ : δ ≤ η)
    (hst : ∀ i, ∀ c ∈ ({1 / 4, 1 / 2} : Set ℝ),
      IsStraightenedAt Φ (fun t => ((p i t).1, (p i t).2, t)) c)
    {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    (hAp : A.pts = range fun i => (p i (1 / 4), ((1 : ℝ), (0 : ℝ)), ![V, X, Y, Y', X'] i, true))
    (hBp : B.pts = range fun i => (p i (1 / 2), ((1 : ℝ), (0 : ℝ)), ![V, X, Y, Y', X'] i, true))
    (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') lowMiddle))
    (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') highMiddle)) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = (LabelledLanes.rowComparison A _ eA).hom ≫
        crossingLevel V X X' Y Y' ≫ (LabelledLanes.rowComparison B _ eB).inv ∧
      D.figure.map (heightMap (cutHeight 2)) = (⨆ i, curveFigureOn (Icc (1 / 4) (1 / 2))
        (fun t => ((p i t).1, (p i t).2, t)) (fun t => (1, w i t, 0)) 1
        (![V, X, Y, Y', X'] i)).map Φ := by
  obtain ⟨η', p', ν', ⟨hη, hη'⟩, hs, hmem, hc, hlay, hfig⟩ := h.sheared (C := C) hΦ hδ hst
  have hm := h.margin
  have h4 : (1 / 4 : ℝ) ∈ ({1 / 4, 1 / 2} : Set ℝ) := Or.inl rfl
  have h2 : (1 / 2 : ℝ) ∈ ({1 / 4, 1 / 2} : Set ℝ) := Or.inr rfl
  have hz := fun i => (hc i _ h4).1
  have ho := fun i => (hc i _ h2).1
  obtain ⟨D, hD, hDfig⟩ := exists_middleSlab hθ V X X' Y Y' hη hη' p' ν' (fun i => (hs i).1)
    (fun i => (hs i).2) (fun i t ht => (hmem i t ht).1) (fun i t ht => (hmem i t ht).2)
    (fun i => (hc i _ h4).2.2) (fun i => (hc i _ h2).2.2)
    (fun i t ht => ⟨(hc i t ht).2.1, by
      rw [(hc i t ht).1]
      rcases ht with rfl | rfl
      · exact (h.flat i _ (Or.inl ⟨by linarith [hm.1], by linarith [hm.1]⟩)).1
      · exact (h.flat i _ (Or.inr ⟨by linarith [hm.1], by linarith [hm.1]⟩)).1⟩)
    hlay (by simpa only [hz] using h.order_low _ ⟨by linarith [hm.1], by linarith [hm.1]⟩)
    (by simpa only [ho] using h.order_high _ ⟨by linarith [hm.1], by linarith [hm.1]⟩)
    hA hB (by simpa only [hz] using hAp) (by simpa only [ho] using hBp) eA eB
  exact ⟨D, hD, hDfig.trans (by simp only [Figure.map_iSup, hfig])⟩

end BordismPresentation.ModularFunctor

end
