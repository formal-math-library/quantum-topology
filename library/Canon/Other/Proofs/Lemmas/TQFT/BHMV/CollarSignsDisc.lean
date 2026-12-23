import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChangeBasic
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TransversalDiagram

/-!
# The signs of a flat diagram changed inside a disc

The winding of a flat diagram round the holes is seen outside any disc of a window: in a box over
the disc that reaches the middle height, an angle is pushed to be constant.

## Main results

* `Canon.collarSigns_eq_of_shadow_sdiff_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein (modelBox thickeningOrientation)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {genera : List ℕ} {o : ManifoldOrientation I F}

/-- Over a disc of radius less than one some vertical stretch of a window has its box round the
whole disc at the middle height. -/
theorem FibreWindow.exists_box_middle
    (W : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F)) {r : ℝ}
    (hr : r ^ 2 < 1) :
    ∃ W' : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F),
      W'.base = W.base ∧ ∀ x ∈ W.closedDisc r, (x, middleHeight) ∈ W'.space '' modelBox := by
  choose s hs hsb using fun z =>
    W.exists_space_eq (y := (W.base z, middleHeight)) (mem_range_self z)
  have hcont : Continuous s := W.isPositiveEmbedding.1.isInducing.continuous_iff.2 <| by
    rw [show W.space ∘ s = fun z => (W.base z, middleHeight) from funext hs]
    exact W.isSurfaceWindow.1.continuous.prodMk continuous_const
  have hcpt : IsCompact {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2} := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      |>.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) fun z hz => ?_
    exact ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2
        (by nlinarith [sq_nonneg z.2, show z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 from hz])),
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2
        (by nlinarith [sq_nonneg z.1, show z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 from hz]))⟩
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hcont).continuousOn)
  set κ := |B| + 1
  have hκ : 0 < κ := by positivity
  obtain ⟨W', hb, hsp⟩ := W.exists_reparam (P := id) (h := fun _ => 0) (κ := κ) contDiff_id
    injective_id (fun z => by simp [injective_id]) (by simp) contDiff_const hκ
  refine ⟨W', hb, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 := hz
  refine ⟨!₂[z.1, z.2, s z 2 / κ], fun i => ?_, ?_⟩
  · fin_cases i
    · show |z.1| < 1
      exact (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_nonneg z.2])
    · show |z.2| < 1
      exact (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_nonneg z.1])
    · show |s z 2 / κ| < 1
      rw [abs_div, abs_of_pos hκ, div_lt_one hκ]
      have : ‖s z 2‖ ≤ B := hB z hz
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self B]
  · have hpl : planeProj (s z) = z := W.planeProj_eq ((W.proj_space _).trans (hsb z))
    rw [hsp, ← hs z, comp_apply]
    congr 1
    simp only [planeProj, Prod.ext_iff] at hpl
    ext i
    fin_cases i <;> simp [verticalShear, planeProj, hpl, mul_div_cancel₀ _ hκ.ne']

variable {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- **Signs outside a disc.** Flat diagrams with the same shadow outside a disc of a window have
the same signs round the holes. -/
theorem collarSigns_eq_of_shadow_sdiff_eq [T2Space F]
    (hc : IsBoundaryCollar (thickeningOrientation o) (standardHandlebodyOrientation genera) c)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsFlat) (hL' : L'.IsFlat)
    (W : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F)) {r : ℝ}
    (hr : r ^ 2 < 1) (h : L.shadow \ W.closedDisc r = L'.shadow \ W.closedDisc r) :
    collarSigns c L = collarSigns c L' := by
  obtain ⟨K, hiso, -, hK⟩ := hL.exists_isIsotopic_const middleHeight
  obtain ⟨K', hiso', -, hK'⟩ := hL'.exists_isIsotopic_const middleHeight
  rw [collarSigns_eq_of_isIsotopic hc hiso, collarSigns_eq_of_isIsotopic hc hiso']
  obtain ⟨W', -, hbox⟩ := W.exists_box_middle hr
  funext q
  refine FramedLink.windingSign_eq_of_sdiff_eq W'.isPositiveEmbedding
    (mdifferentiable_collarAngle hc.contMDiff q) ?_
  rw [hK, hK']
  ext ⟨x, z⟩
  by_cases hx : x ∈ W.closedDisc r
  · have hb := hbox x hx
    refine iff_of_false (fun h' => ?_) fun h' => ?_ <;>
      exact h'.2 (by rw [show z = middleHeight from h'.1.2]; exact hb)
  · have hiff := Set.ext_iff.1 h x
    simp only [mem_sdiff, hx, not_false_eq_true, and_true] at hiff
    simp only [mem_sdiff, mem_prod, mem_singleton_iff, hiff]

end Canon

end
