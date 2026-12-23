import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ColourCut
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutEigen

/-!
# Many crossings of a cut are reduced

At a parameter with `A ^ 4` of order `r` the vector of a link that crosses a cut transversally in
at least `r - 1` points is a combination of vectors of links with two crossings fewer and the same
parity: a window across the box round the crossings holds exactly `r - 1` of the straight lines.

## Main results

* `Canon.BHMVPlanar.vector_mem_cutSpan_of_le`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

namespace Skein.Encircling

open LineKink (Space framed)

/-- The window of a quarter of the width of a box holds the inner lines. -/
lemma chartPush_quarter {Y Z : Finset ℝ} (hZ : ∀ z ∈ Z, 1 / 4 ≤ |z|) :
    {v ∈ lineSet (Y.image (fun y => 1 / 4 * y) ∪ Z) |
        v.1 ∈ windowChart (1 / 4) id '' modelBox} =
      chartPush (windowChart (1 / 4) id) (lineSet Y) := by
  ext v
  constructor
  · rintro ⟨⟨h0, h2, hv⟩, p, hp, e⟩
    have e0 : v.1 0 = 1 / 4 * p 0 := by rw [← e]; simp [windowChart]
    have e2 : p 2 = v.1 2 := by rw [← e]; simp [windowChart]
    have hy : p 0 ∈ Y := by
      rcases Finset.mem_union.1 h0 with h | h
      · obtain ⟨y, hy, ey⟩ := Finset.mem_image.1 h
        rwa [show p 0 = y by linarith]
      · exfalso
        have := hZ _ h
        rw [e0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
        nlinarith [hp 0]
    refine ⟨(p, vertical), ⟨⟨hy, e2.trans h2, rfl⟩, hp⟩, Prod.ext e ?_⟩
    show fderiv ℝ _ p vertical = v.2
    rw [fderiv_windowChart_apply contDiff_id, hv]
    ext i; fin_cases i <;> simp [vertical]
  · rintro ⟨⟨p, w⟩, ⟨⟨h0, h2, hw⟩, hp⟩, rfl⟩
    obtain rfl : w = vertical := hw
    refine ⟨⟨?_, by simpa [windowChart] using h2, ?_⟩, mem_image_of_mem _ hp⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p 0, h0, by simp [windowChart]⟩)
    · show fderiv ℝ _ p vertical = vertical
      rw [fderiv_windowChart_apply contDiff_id]
      ext i; fin_cases i <;> simp [vertical]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M} {R : Type*} [CommRing R]
  {φ : Space → M} {C : Set (TangentBundle I M)}

/-- Fewer points in a window beside straight lines are fewer points in the box. -/
lemma fewerSpan_quarter_le (hφ : Injective φ)
    (hC : Disjoint (TotalSpace.proj '' C) (φ '' modelBox))
    (A : Rˣ) {Y Z : Finset ℝ} (hY : ∀ y ∈ Y, |y| < 1) (n : ℕ) :
    fewerSpan o R A (φ ∘ windowChart (1 / 4) id)
      (C ∪ framed I φ '' inBox {v ∈ lineSet (Y.image (fun y => 1 / 4 * y) ∪ Z) |
        v.1 ∉ windowChart (1 / 4) id '' modelBox}) n ≤ fewerSpan o R A φ C (n + Z.card) := by
  classical
  set ψ := windowChart (1 / 4) id
  have hsub : ψ '' modelBox ⊆ modelBox := by
    rintro _ ⟨p, hp, rfl⟩ i
    fin_cases i
    · simp [ψ, windowChart, abs_mul]; linarith [hp 0]
    · simpa [ψ, windowChart] using hp 1
    · simpa [ψ, windowChart] using hp 2
  refine Submodule.span_mono (image_mono ?_)
  rintro L ⟨hL, c, hc, hcard⟩
  refine ⟨Subset.antisymm (fun z hz => ?_) (fun z hz => ?_), c, hc, ?_⟩
  · have hz' : z.proj ∉ φ ∘ ψ '' modelBox := fun h => hz.2 (by
      rw [image_comp] at h; exact image_mono hsub h)
    rcases hL.subset ⟨hz.1, hz'⟩ with h | ⟨v, hv, rfl⟩
    exacts [h, absurd (mem_image_of_mem φ hv.2) hz.2]
  · exact ⟨(hL.superset (.inl hz)).1, hC.notMem_of_mem_left (mem_image_of_mem _ hz)⟩
  · set W := {p ∈ modelBox | p 1 = c ∧ (φ ∘ ψ) p ∈ L.image}
    have hW : {p ∈ modelBox | p 1 = c ∧ φ p ∈ L.image} ⊆
        ψ '' W ∪ ((Z.image fun z => graphPt (z, 0) c : Finset Space) : Set Space) := by
      rintro p ⟨hp, h1, z, hz, e⟩
      by_cases hin : p ∈ ψ '' modelBox
      · obtain ⟨p', hp', rfl⟩ := hin
        exact .inl ⟨p', ⟨hp', by simpa [ψ, windowChart] using h1, z, hz, e⟩, rfl⟩
      · have hz' : z.proj ∉ φ ∘ ψ '' modelBox := by
          rintro ⟨p', hp', e'⟩
          exact hin ⟨p', hp', hφ (e'.trans e)⟩
        rcases hL.subset ⟨hz, hz'⟩ with h | ⟨v, ⟨⟨⟨h0, h2, -⟩, hout⟩, -⟩, rfl⟩
        · exact absurd (e ▸ mem_image_of_mem φ hp)
            (hC.notMem_of_mem_left (mem_image_of_mem _ h))
        · obtain rfl : v.1 = p := hφ e
          rcases Finset.mem_union.1 h0 with h | h
          · obtain ⟨y, hy, ey⟩ := Finset.mem_image.1 h
            refine absurd ⟨graphPt (y, 0) c,
              graphPt_mem_modelBox.2 ⟨hY y hy, hc, by simp⟩, ?_⟩ hout
            ext i; fin_cases i <;> simp [ψ, windowChart, graphPt, ← ey, h1, h2]
          · refine .inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, h, ?_⟩))
            ext i; fin_cases i <;> simp [graphPt, h1, h2]
    calc _ ≤ W.encard + (Z.card : ℕ∞) + 2 := by
          gcongr
          refine (encard_le_encard hW).trans ((encard_union_le _ _).trans ?_)
          refine add_le_add (encard_image_le _ _) ?_
          rw [encard_coe_eq_coe_finsetCard]
          exact_mod_cast Finset.card_image_le
      _ = W.encard + 2 + (Z.card : ℕ∞) := add_right_comm _ _ _
      _ ≤ _ := by push_cast; gcongr

end Skein.Encircling

namespace BHMVPlanar

open Skein.Encircling (lineSet windowChart chartPush_quarter fewerSpan_quarter_le
  isPositiveEmbedding_windowChart contDiff_windowChart)

variable {genera : List ℕ} {K : Type*} [Field K] {A : Kˣ} {q : Hole genera}
  {S : Finset (Hole genera)}

/-- At least `r - 1` transversal crossings of a cut are reduced by two. -/
theorem vector_mem_cutSpan_of_le {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r)
    (hrK : (r : K) ≠ 0) (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (hS : MissesCuts S (inSpace L)) (ht : IsTransversalAt q (inSpace L)) {n : ℕ}
    (hn : ((inSpace L).image ∩ cutPlane q.1 q.2).encard = n) (hrn : r - 1 ≤ n) :
    bhmvStateSpace.vector K A L ∈ cutSpan q K A S (n - 2) (L.windingSign (holeAngle q)) := by
  classical
  set X' : Finset ℝ := (Finset.range (r - 2)).image fun i : ℕ => -(((i : ℝ) + 1) / (2 * r))
  set Z : Finset ℝ :=
    (Finset.range (n - (r - 1))).image fun i : ℕ => -(1 / 4 + (i : ℝ) / (4 * ((n : ℝ) + 1)))
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hX' : ∀ x ∈ X', x ∈ Ioo (-(1 / 2) : ℝ) 0 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hi' : (i : ℝ) + 1 < r := by
      have : i + 1 < r := by have := Finset.mem_range.1 hi; omega
      exact_mod_cast this
    refine ⟨?_, neg_lt_zero.2 (by positivity)⟩
    rw [neg_lt_neg_iff, div_lt_iff₀ (by positivity)]
    linarith
  have hZ : ∀ z ∈ Z, -(1 / 2) < z ∧ z ≤ -(1 / 4) := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    have hi' : (i : ℝ) < n + 1 := by
      have : i < n + 1 := by have := Finset.mem_range.1 hi; omega
      exact_mod_cast this
    have hle : (i : ℝ) / (4 * ((n : ℝ) + 1)) < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have : (0 : ℝ) ≤ (i : ℝ) / (4 * ((n : ℝ) + 1)) := by positivity
    constructor <;> linarith
  have hX'c : X'.card = r - 2 := by
    rw [Finset.card_image_of_injective _ fun i j e => ?_, Finset.card_range]
    rw [neg_inj, div_left_inj' (by positivity), add_left_inj] at e
    exact_mod_cast e
  have hZc : Z.card = n - (r - 1) := by
    rw [Finset.card_image_of_injective _ fun i j e => ?_, Finset.card_range]
    rw [neg_inj, add_right_inj, div_left_inj' (by positivity)] at e
    exact_mod_cast e
  set X := X'.image (fun y => 1 / 4 * y) ∪ Z
  have hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0 := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨h1, h2⟩ := hX' y hy
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hZ x h
      constructor <;> linarith
  have hXc : X.card = n - 1 := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ fun a b h => by
      simpa using h, hX'c, hZc]
    · omega
    · refine Finset.disjoint_left.2 fun x hx hxZ => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      linarith [(hX' y hy).1, (hZ _ hxZ).2]
  obtain ⟨L', B, C, hiso, hS', hC, hnear, hmargin⟩ :=
    exists_cutBox L hS ht hX (by rw [hn, hXc]; norm_cast; omega)
  rw [show bhmvStateSpace.vector K A L = bhmvStateSpace.vector K A L' from
      congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic hiso),
    FramedLink.windingSign_eq_of_isIsotopic (continuous_holeAngle q) hiso]
  have hY : ∀ y ∈ insert 0 X', |y| < 1 := fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | h
    · simp
    · rw [abs_lt]; constructor <;> linarith [(hX' y h).1, (hX' y h).2]
  have hins : insert 0 X = (insert 0 X').image (fun y => 1 / 4 * y) ∪ Z := by
    rw [Finset.image_insert, mul_zero, Finset.insert_union]
  rw [hins] at hC
  have hφ := B.isPositiveEmbedding_chart
  set ψ := windowChart (1 / 4) id
  have hψ : Skein.IsPositiveEmbedding (standardOrientation 3) ψ :=
    isPositiveEmbedding_windowChart contDiff_id fun t => by norm_num
  have hsub : ψ '' Skein.modelBox ⊆ Skein.modelBox := by
    rintro _ ⟨p, hp, rfl⟩ i
    fin_cases i
    · simp [ψ, windowChart, abs_mul]; linarith [hp 0]
    · simpa [ψ, windowChart] using hp 1
    · simpa [ψ, windowChart] using hp 2
  have hC' := hC.to_chart hφ.2.1 hφ.1.injective (contDiff_windowChart contDiff_id) hsub
    (chartPush_quarter fun z hz => le_abs.2 (.inr (by linarith [(hZ z hz).2])))
  obtain ⟨y, hy, e⟩ := vector_mem_map_fewerSpan hr hA hrK
    (hψ.comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving) hX' (by omega) hC'
  refine map_fewerSpan_le_cutSpan B hC hnear hmargin n ⟨y, ?_, e⟩
  have h := fewerSpan_quarter_le (R := K) hφ.1.injective hC.1 A (Z := Z) hY (r - 1) hy
  rwa [hZc, show r - 1 + (n - (r - 1)) = n by omega] at h

end BHMVPlanar

end Canon
