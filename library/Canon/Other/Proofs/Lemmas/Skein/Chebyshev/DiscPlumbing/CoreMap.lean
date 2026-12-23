import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.BoxCoord
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.FigureEightResolution
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Extension

/-!
# The map near the core from a chart and a closed band

A positive chart of space and a framed closed curve that runs in the chart as the two branches of
the figure eight give a map of a neighbourhood of the cube of the crossing and of the squeezed
figure eight that is injective there, preserves orientations and carries the one framed curve to
the other.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Module Filter Function

namespace Canon.Skein.DiscPlumbing

open Closure TwicePuncturedDisc Skein.Torus

/-- Close to the cube the parameter of the figure eight is small. -/
lemma sn_sq_lt_of_abs_ucoord_le {t : ℝ} (h : |ucoord t| ≤ 2) : sn t ^ 2 < 3 / 40 := by
  have h4 : gsq (sn t ^ 2) ≤ 4 := by
    rw [← ucoord_sq]; nlinarith [sq_abs (ucoord t), abs_nonneg (ucoord t)]
  have h8 := le_quarter_of_gsq_lt (sq_nonneg _) (sn_sq_le_one t) (by linarith)
  rw [gsq_of_le (by linarith)] at h4
  nlinarith

/-- The framed points of the squeezed figure eight at the heights `ζ`. -/
def kinkPoint (ζ : ℝ → ℝ) (t : ℝ) :
    TangentBundle discModel (twicePuncturedDisc × openUnitInterval) :=
  discPoint (1 / 8) (kinkCurve 0 t) (Window.height (ζ t))

/-- Where the coordinates are in the closed cube the figure eight is straight. -/
lemma sn_sq_lt_of_mem_closure {ζ : ℝ → ℝ} {t : ℝ}
    (h : (kinkPoint ζ t).proj ∈ closure (boxCoord ⁻¹' modelBox)) : sn t ^ 2 < 3 / 40 := by
  have hb := Continuous.closure_preimage_subset contMDiff_boxCoord.continuous _ h
  have hle : closure modelBox ⊆ {p : EuclideanSpace ℝ (Fin 3) | |p 0 - p 1| ≤ 2} :=
    closure_minimal (fun p hp => show |p 0 - p 1| ≤ 2 from (abs_sub _ _).trans
      (by linarith [hp 0, hp 1])) (isClosed_le (by fun_prop) continuous_const)
  have h2 : |3 / holeScale * squeezeX (ucoord t)| ≤ 2 := by
    have := hle hb
    rw [mem_ofPred_eq, boxCoord_apply, pt_zero, pt_one, kinkPoint, discPoint_proj,
      coe_toDisc ((isDiscLink_kinkCurve unitInterval.zero_mem).mem 0 t)] at this
    simp only [kinkCurve] at this
    convert this using 2
    ring
  refine sn_sq_lt_of_abs_ucoord_le ?_
  have he : 3 / holeScale * squeezeX (ucoord t) = 3 * squash (ucoord t / 3) := by
    rw [squeezeX]; field_simp [holeScale_pos.ne']
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
  have h23 : squash (2 / 3) = 2 / 3 := squash_eq_self (by norm_num)
  rw [abs_le]
  constructor
  · by_contra hlt
    have := squash_strictMono (show ucoord t / 3 < -(2 / 3) by linarith)
    rw [squash_neg, h23] at this
    linarith [neg_abs_le (squash (ucoord t / 3))]
  · by_contra hlt
    have := squash_strictMono (show 2 / 3 < ucoord t / 3 by linarith)
    rw [h23] at this
    linarith [le_abs_self (squash (ucoord t / 3))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The map near the core.** A positive chart `χ` and a band that runs in it as the straight
part of the figure eight at the heights `ζ`, and meets the cube only there, extend to a map near
the cube and the squeezed figure eight that is injective and orientation preserving on them. -/
theorem exists_coreMap (hχ : IsPositiveEmbedding o χ) {ζ : ℝ → ℝ}
    (hd : IsDiscLink (fun _ : Fin 1 => kinkCurve 0) fun _ t => Window.height (ζ t))
    (hζ : ∀ t, |ζ t| < 1) {b : ℝ → TangentBundle I M} (hb : IsFramedLinkBand fun _ : Fin 1 => b)
    (hwin : ∀ t, sn t ^ 2 < 1 / 8 →
      b t = tangentMap (𝓡 3) I χ ⟨pt (ucoord t) (wcoord t) (ζ t), vertical⟩)
    (hmeet : ∀ t, ∀ p ∈ modelBox, (b t).proj = χ p →
      ∃ s, pt (ucoord s) (wcoord s) (ζ s) = p) :
    ∃ (Φ : twicePuncturedDisc × openUnitInterval → M)
      (O : Set (twicePuncturedDisc × openUnitInterval)),
      IsOpen O ∧ boxCoord ⁻¹' modelBox ∪ range (fun t => (kinkPoint ζ t).proj) ⊆ O ∧
      ContMDiffOn discModel I ∞ Φ O ∧
      InjOn Φ (boxCoord ⁻¹' modelBox ∪ range fun t => (kinkPoint ζ t).proj) ∧
      (∀ x ∈ boxCoord ⁻¹' modelBox ∪ range (fun t => (kinkPoint ζ t).proj),
        PreservesOrientationAt (thickeningOrientation TwicePuncturedDisc.orientation) o Φ x) ∧
      (∀ t, tangentMap discModel I Φ (kinkPoint ζ t) = b t) ∧
      ∀ p ∈ modelBox, tangentMap discModel I Φ (squeezePoint p) =
        tangentMap (𝓡 3) I χ ⟨p, vertical⟩ := by
  set F : twicePuncturedDisc × openUnitInterval → M := χ ∘ boxCoord with hFdef
  have hF : ContMDiff discModel I ∞ F := hχ.2.1.comp contMDiff_boxCoord
  have hFo : IsOrientationPreserving (thickeningOrientation TwicePuncturedDisc.orientation) o F :=
    fun x => PreservesOrientationAt.comp (hχ.isOrientationPreserving (boxCoord x))
      (isOrientationPreserving_boxCoord x) (hχ.2.1.mdifferentiableAt (by simp))
      (contMDiff_boxCoord.mdifferentiableAt (by simp))
  have hab : ∀ t ∈ {t | sn t ^ 2 < 1 / 8}, tangentMap discModel I F (kinkPoint ζ t) = b t := by
    intro t ht
    rw [hFdef, tangentMap_comp_at _ (hχ.2.1.mdifferentiableAt (by simp))
      (contMDiff_boxCoord.mdifferentiableAt (by simp)), kinkPoint,
      tangentMap_boxCoord_kinkPoint ht (by linarith [hζ t]), ← hwin t ht]
  have hopen : IsOpen modelBox := by
    simp only [modelBox, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  set β : ℝ → ℝ := fun t => smoothTransition ((1 / 10 - sn t ^ 2) * 40) with hβdef
  have hβsupp : tsupport β ⊆ {t | sn t ^ 2 < 1 / 8} := by
    refine (closure_minimal (fun t ht => ?_)
      (isClosed_le (contDiff_sn.pow 2).continuous continuous_const) :
      tsupport β ⊆ {t | sn t ^ 2 ≤ 1 / 10}).trans fun t ht => ?_
    · by_contra hn
      simp only [mem_ofPred_eq, not_le] at hn
      exact ht (smoothTransition.zero_of_nonpos (by nlinarith))
    · simp only [mem_ofPred_eq] at ht ⊢
      linarith
  obtain ⟨Φ, O, hO, hWO, haO, hΦ, hΦW, hΦb, hΦo⟩ := exists_extension_along_band
    (by simp : finrank ℝ ((ℝ × ℝ) × ℝ) = 3) hχ.2.2.1 (hd.isFramedLinkBand (by norm_num)) hb
    hF hFo (β := β) (smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_sn.pow 2)).mul contDiff_const))
    (fun t => by simp [hβdef, sn_add_one])
    (fun t => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩)
    (isOpen_lt (contDiff_sn.pow 2).continuous continuous_const) hβsupp hab
    (hopen.preimage contMDiff_boxCoord.continuous) fun t ht => by
      filter_upwards [(contDiff_sn.pow 2).continuous.continuousAt.eventually
        (eventually_lt_nhds (sn_sq_lt_of_mem_closure ht))] with u hu
      exact smoothTransition.one_of_one_le (by linarith)
  have hcurve : ∀ t, Φ (kinkPoint ζ t).proj = (b t).proj := fun t =>
    congrArg Bundle.TotalSpace.proj (hΦb t)
  -- a point of the cube with the image of a point of the curve is on the curve
  have hmixed : ∀ x ∈ boxCoord ⁻¹' modelBox, ∀ t, Φ x = (b t).proj →
      x ∈ range fun t => (kinkPoint ζ t).proj := by
    intro x hx t h
    obtain ⟨s, hs⟩ := hmeet t _ hx (h.symm.trans (hΦW hx))
    have hs' : sn s ^ 2 < 1 / 8 := by
      refine (sn_sq_lt_of_abs_ucoord_le ?_).trans (by norm_num)
      exact (abs_lt_two_of_mem_modelBox (show pt (ucoord s) (wcoord s) (ζ s) ∈ modelBox from
        by rw [hs]; exact hx)).1.le
    refine ⟨s, boxCoord_injective (?_ : boxCoord _ = _)⟩
    show boxCoord (toDisc (kinkCurve 0 s), toHeight (Window.height (ζ s))) = boxCoord x
    rw [boxCoord_kinkPoint hs' (by linarith [hζ s]), hs]
  have hline : ∀ s t, (b s).proj = (b t).proj → (kinkPoint ζ s).proj = (kinkPoint ζ t).proj := by
    intro s t h
    obtain ⟨-, k, rfl⟩ := hb.injective 0 0 s t h
    have hP : Periodic (kinkPoint ζ) 1 :=
      (hd.isFramedLinkBand (c := 1 / 8) (by norm_num)).periodic 0
    have h1 := hP.int_mul k s
    rw [mul_one] at h1
    exact congrArg Bundle.TotalSpace.proj h1.symm
  refine ⟨Φ, O, hO, union_subset hWO (range_subset_iff.2 haO), hΦ, ?_, hΦo, hΦb, fun p hp => ?_⟩
  · intro x hx y hy h
    have key : ∀ x ∈ range (fun t => (kinkPoint ζ t).proj), ∀ y ∈ boxCoord ⁻¹' modelBox ∪
        range (fun t => (kinkPoint ζ t).proj), Φ x = Φ y → x = y := by
      rintro _ ⟨s, rfl⟩ y hy h
      rw [hcurve s] at h
      have hy' : y ∈ range fun t => (kinkPoint ζ t).proj := hy.elim
          (fun hy => hmixed y hy s h.symm) id
      obtain ⟨t, rfl⟩ := hy'
      exact hline s t (h.trans (hcurve t))
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · refine boxCoord_injective (hχ.1.injective ?_)
        rw [hΦW hx, hΦW hy] at h
        exact h
      · exact (key y hy x (.inl hx) h.symm).symm
    · exact key x hx y hy h
  · have hpW : crossChart p ∈ boxCoord ⁻¹' modelBox := by
      rwa [mem_preimage, boxCoord_crossChart hp]
    have he : Φ ∘ crossChart =ᶠ[𝓝 p] χ := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      rw [comp_apply, hΦW (by rwa [mem_preimage, boxCoord_crossChart hq]), hFdef, comp_apply,
        boxCoord_crossChart hq]
    have h2 := tangentMap_comp_at (⟨p, vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (g := Φ) (f := crossChart) (I := 𝓡 3) (I' := discModel) (I'' := I)
      ((hΦ.contMDiffAt (hO.mem_nhds (hWO hpW))).mdifferentiableAt (by simp))
      (contMDiff_crossChart.mdifferentiableAt (by simp))
    rw [← tangentMap_crossChart hp]
    refine h2.symm.trans ?_
    simp only [tangentMap]
    rw [he.mfderiv_eq, he.self_of_nhds]

end Canon.Skein.DiscPlumbing

end
