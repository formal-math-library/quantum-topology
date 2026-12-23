import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.CrossingChart
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.CoreLinks
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.Embedding
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# A self-crossing realised by an embedded disc

Where the two strands of a crossing lie on one component, the twice-punctured disc times an
interval embeds in the manifold so that, beside the other components, the figure eight and its two
resolutions become the link and its two smoothings, with the smoothings of the figure eight or
with those of the figure eight with the other branch raised.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.DiscPlumbing

open Closure TwicePuncturedDisc Plumbing Skein.Torus

/-- The points of the figure eight with `|u|, |w| ≤ 3/4` lie over the window. -/
lemma kinkCurve_mem_window {t : ℝ} (hu : |ucoord t| ≤ 3 / 4) (hw : |wcoord t| ≤ 3 / 4) :
    kinkCurve 0 t ∈ window := by
  have hwin : squeezeX (3 / 4) = holeScale / 4 := by
    rw [squeezeX, squash_eq_self (by norm_num)]; ring
  rw [mem_window]
  refine ⟨?_, ?_⟩
  · simp only [kinkCurve, sub_zero, one_mul, zero_mul, add_zero]
    rw [abs_squeezeX, ← hwin]
    exact squeezeX_strictMono.monotone hu
  · have h : (kinkCurve 0 t).2 = wcoord t / 10 := by simp [kinkCurve, wcoord]; ring
    rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith

/-- The core of the disc lies where the map of a self-crossing is given. -/
lemma core_subset {ζ : ℝ → ℝ} (hζ : ζ = zcoord ∨ ζ = fun t => zcoord (t + 1 / 2)) :
    core ⊆ boxCoord ⁻¹' modelBox ∪ range fun t => (kinkPoint ζ t).proj := by
  have hbox : ∀ x : twicePuncturedDisc × openUnitInterval, (x.1 : ℝ × ℝ) ∈ window →
      |(x.2 : ℝ) - 1 / 2| ≤ 3 / 32 → boxCoord x ∈ modelBox := by
    intro x h hz
    obtain ⟨hu, hw⟩ := mem_window.1 h
    have hs := holeScale_pos
    have hu' : |3 / holeScale * (x.1 : ℝ × ℝ).1| ≤ 3 / 4 := by
      rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hs]
      linarith
    rw [boxCoord_apply, pt_mem_modelBox]
    have := abs_le.1 hu'
    have := abs_le.1 hw
    have := abs_le.1 hz
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  rintro x (⟨hx, hmid : x.2 = middleHeight⟩ | ⟨hx, hz⟩)
  · by_cases hwin : (x.1 : ℝ × ℝ) ∈ window
    · exact .inl (hbox x hwin (by rw [hmid]; norm_num [middleHeight]))
    · obtain ⟨t, ht⟩ := hx.resolve_right hwin
      have h0 : ζ t = 0 := height_eq_zero_outside hζ <| by
        by_contra h
        push Not at h
        exact hwin (ht ▸ kinkCurve_mem_window h.1 h.2)
      refine .inr ⟨t, ?_⟩
      show (discPoint (1 / 8) (kinkCurve 0 t) (Window.height (ζ t))).proj = x
      rw [discPoint_proj, h0, height_zero, ht, toDisc_coe,
        show toHeight (1 / 2) = middleHeight from
          Subtype.ext (coe_toHeight (by norm_num : (1 : ℝ) / 2 ∈ Ioo (0 : ℝ) 1)), ← hmid]
  · exact .inl (hbox x hx hz)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M}

/-- **A self-crossing realised by an embedded disc.** Where the two strands of a crossing of `L`
lie on the component `i`, there are an orientation preserving embedding `Φ` of the thickened
twice-punctured disc and a link `C` outside the closure of its range such that, up to isotopy,
`L, LA, LB` are the images of the figure eight, of the two inner loops stacked and of the outer
loop, beside `C`, or those of the figure eight with the other branch raised, of the outer loop and
of the two inner loops stacked. -/
theorem exists_embedding_of_selfCrossing {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) {K : Set (TangentBundle I M)} {L LA LB : FramedLink I M}
    (hL : AgreesWith φ K crossingModel L) (hA : AgreesWith φ K smoothingModelA LA)
    (hB : AgreesWith φ K smoothingModelB LB) {i : Fin L.numComponents}
    (htop : φ (overLine 0) ∈ range (L.curve i)) (hbot : φ 0 ∈ range (L.curve i)) :
    ∃ (Φ : twicePuncturedDisc × openUnitInterval → M) (hΦ : ContMDiff discModel I ∞ Φ)
      (hinj : Injective Φ)
      (ho : IsOrientationPreserving (thickeningOrientation TwicePuncturedDisc.orientation) o Φ)
      (C : FramedLink I M) (hC : Disjoint C.image (closure (range Φ))),
      let image := fun X : FramedLink discModel (twicePuncturedDisc × openUnitInterval) =>
        (X.map hΦ hinj ho.injective_mfderiv).union C
          (X.disjoint_image_map hΦ hinj _ (hC.mono_right subset_closure))
      ((image figureEight).IsIsotopic L ∧
          (image (loopLeft.flatLift.stack loopRight.flatLift)).IsIsotopic LA ∧
          (image loopOuter.flatLift).IsIsotopic LB) ∨
        ((image figureEightBar).IsIsotopic L ∧ (image loopOuter.flatLift).IsIsotopic LA ∧
          (image (loopLeft.flatLift.stack loopRight.flatLift)).IsIsotopic LB) := by
  obtain ⟨χ, K', ζ, b, hχ, hb, hbr, hwin, hfar, hcase⟩ :=
    exists_crossingChart hφ hL hA hB htop hbot
  have hζ : ζ = zcoord ∨ ζ = fun t => zcoord (t + 1 / 2) :=
    hcase.imp (fun h => h.1) fun h => h.1
  have hd : IsDiscLink (fun _ : Fin 1 => kinkCurve 0) fun _ t => Window.height (ζ t) := by
    have h0 : kinkHeight 0 = fun t => Window.height (zcoord t) :=
      funext fun t => by simp [kinkHeight]
    rcases hζ with rfl | rfl
    · simpa only [h0] using isDiscLink_kinkCurve unitInterval.zero_mem
    · simpa only [h0] using isDiscLink_switchedKink unitInterval.zero_mem
  have hlt : ∀ t, |ζ t| < 1 := by
    rcases hζ with rfl | rfl
    · exact abs_zcoord_lt
    · exact fun t => abs_zcoord_lt _
  obtain ⟨S, hS, hS'⟩ : ∃ S, AgreesWith χ K' S L ∧ S ∩ modelBox = kinkSet ζ ∩ modelBox := by
    rcases hcase with ⟨rfl, h, -, -⟩ | ⟨rfl, h, -, -⟩
    · exact ⟨_, h, crossingModel_inter_modelBox⟩
    · exact ⟨_, h, turned_inter_modelBox⟩
  obtain ⟨Φ₀, O, C, N, hO, hKO, hsm, hinj₀, hpos₀, hN, hCN, hΦN, hsupp⟩ :=
    exists_selfCrossingMap hχ hd hlt hb hbr hwin hS hS' hfar
  have hcore := core_subset hζ
  obtain ⟨Φ, hΦ, hinj, ho, hrange, hiso⟩ := exists_embedding_of_core hO (hcore.trans hKO) hsm
    (hinj₀.mono hcore) (fun x hx => hpos₀ x (hcore hx)) hN (hΦN.mono_left hcore)
  have hC : Disjoint C.image (closure (range Φ)) := hCN.mono_right (closure_mono hrange)
  refine ⟨Φ, hΦ, hinj, ho, C, hC, ?_⟩
  intro image
  have key : ∀ {X Y : FramedLink discModel (twicePuncturedDisc × openUnitInterval)}
      {T S' : Set (EuclideanSpace ℝ (Fin 3))} {L' : FramedLink I M}, Y.IsIsotopic X →
      Y.image ⊆ core → Y.support = squeezePoint '' T → T \ modelBox = outer →
      T ∩ modelBox = S' ∩ modelBox → AgreesWith χ K' S' L' → (image X).IsIsotopic L' :=
    fun hYX hY hYT hout hin hL' =>
      .trans _ _ _ (.symm _ _ (hYX.map_union hΦ hinj ho.injective_mfderiv C
          (hC.mono_right subset_closure)))
        (hiso _ hY C _ _ (hCN.mono_right subset_closure)
          (hsupp _ _ _ _ hYT (hout.trans (kinkSet_diff_modelBox hζ).symm) hin hL'))
  have hA₀ : ∀ L', AgreesWith χ K' smoothingModelA L' →
      (image (loopLeft.flatLift.stack loopRight.flatLift)).IsIsotopic L' := fun L' =>
    key isIsotopic_twoLink image_twoLink_subset_core support_twoLink
      twoCircles_image_diff_modelBox twoCircles_image_inter_modelBox
  have hB₀ : ∀ L', AgreesWith χ K' smoothingModelB L' →
      (image loopOuter.flatLift).IsIsotopic L' := fun L' =>
    key isIsotopic_oneLink image_oneLink_subset_core support_oneLink
      oneCircle_image_diff_modelBox oneCircle_image_inter_modelBox
  rcases hcase with ⟨rfl, h, hA', hB'⟩ | ⟨rfl, h, hA', hB'⟩
  · exact .inl ⟨key isIsotopic_kinkLink image_kinkLink_subset_core support_kinkLink
      kink_image_diff_modelBox (kinkSet_zcoord ▸ crossingModel_inter_modelBox).symm h,
      hA₀ _ hA', hB₀ _ hB'⟩
  · exact .inr ⟨key isIsotopic_switchedLink image_switchedLink_subset_core support_switchedLink
      (kinkSet_switched ▸ kinkSet_diff_modelBox (.inr rfl))
      (kinkSet_switched ▸ turned_inter_modelBox).symm h, hB₀ _ hA', hA₀ _ hB'⟩

end Canon.Skein.DiscPlumbing

end
