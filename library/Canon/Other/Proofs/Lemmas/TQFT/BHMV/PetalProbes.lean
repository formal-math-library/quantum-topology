import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPairing
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Expansion
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks

/-!
# Nets of petals probe the state space through the band of the row

Petals over any planar bottom in the standard handlebody pair with a net turned upside down above
them, with a polynomial in meridians on the box over every hole, to the closure trace of the two
ends round the band of the row, times the value of the polynomial for each hole and a loop value
for each circle of the bottom. So the morphisms from no
points into rows of petals map to vectors of the state space that are tested through the band.

## Main results

* `Canon.BHMVPlanar.exists_outerProbe`
-/

noncomputable section

open Set Function Polynomial CategoryTheory Bundle Module
open Canon.PlanarMatching (petalSize petalMatching rightBend leftBend loopCount)
open Canon.Skein (IsPositiveEmbedding modelBox)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift meridianAt inBox loopedRow lineSet SplitTangle HoldsInBoxes)
open Canon.Skein.GraphModel (bandLevels bandLevels_spec)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

/-- Flat points strictly within the first coordinate of the box are in it by their levels. -/
lemma inBox_planarLift {V : Set (ℝ × ℝ)} (hV : ∀ p ∈ V, |p.1| < 1) :
    inBox (planarLift V) = planarLift {p ∈ V | |p.2| < 1} := by
  ext q
  constructor
  · rintro ⟨⟨hq, h⟩, hbox⟩
    exact ⟨⟨hq, hbox 1⟩, h⟩
  · rintro ⟨⟨hq, h1⟩, h⟩
    refine ⟨⟨hq, h⟩, fun i => ?_⟩
    fin_cases i
    exacts [hV _ hq, h1, by simp [h.1]]

/-- A row with meridians inside the box is the flat row and the meridians. -/
lemma inBox_loopedRow {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, |x i| < 1) {τ : Finset ℝ}
    (hτ : ∀ t ∈ τ, |t| < 1) :
    inBox (loopedRow x τ) =
      planarLift {p | (∃ i, p.1 = x i) ∧ |p.2| < 1} ∪ ⋃ t ∈ τ, meridianAt t := by
  rw [← Skein.Encircling.inBox_lineSet hx]
  ext q
  constructor
  · rintro ⟨h | h, hb⟩
    exacts [.inl ⟨h, hb⟩, .inr h]
  · rintro (⟨h, hb⟩ | h)
    · exact ⟨.inl h, hb⟩
    · obtain ⟨t, ht, hq⟩ := mem_iUnion₂.1 h
      exact ⟨.inr h, Skein.Encircling.mem_modelBox_of_mem_meridianAt (hτ t ht) hq⟩

/-- The closure trace of three diagrams between no points counts the loops of stacking them. -/
lemma closureTrace_diagram_comp_comp {R : Type*} [CommRing R] {δ : R} {n m : ℕ}
    (D : PlanarMatching 0 n) (M : PlanarMatching n m) (E : PlanarMatching m 0) :
    TL.closureTrace (TL.diagram δ D ≫ TL.diagram δ M ≫ TL.diagram δ E) =
      δ ^ (loopCount D M + loopCount (D.comp M) E) := by
  have h0 : ((D.comp M).comp E).closureCount = 0 :=
    @Nat.card_of_isEmpty _ ⟨fun c => by
      induction c using Quotient.inductionOn with
      | h z => exact z.elim Fin.elim0 Fin.elim0⟩
  rw [← Category.assoc, TL.diagram_comp, Linear.smul_comp, TL.diagram_comp, map_smul, map_smul,
    TL.closureTrace_diagram, h0, pow_zero, smul_eq_mul, smul_eq_mul, mul_one, pow_add]

variable {g : ℕ} {a b : Fin g → ℕ} {Y : ℝ}

section Support

variable (B : ∀ j, PetalBox Y (petalCentre j) (a j) (b j))

/-- The framed points of petals over a bottom and of a net outside the boxes. -/
def outerSupport (U : Set (ℝ × ℝ)) (E : PlanarMatching 0 (petalSize b)) :
    Set (TangentBundle (𝓡 3) Space) :=
  framed (𝓡 3) (slabMap id) '' planarLift (U ∪ mirror Y '' petalBottom b E ∪
    ⋃ k, ⋃ s, ⋃ w, sidePiece B k s w)

/-- The pair of nets with given sets in the boxes is the outer part and the sets in the charts. -/
lemma framed_image_petalMiddle (U : Set (ℝ × ℝ))
    (E : PlanarMatching 0 (petalSize b)) (S : Fin g → Set (ℝ × ℝ)) :
    framed (𝓡 3) (slabMap id) '' planarLift
        (U ∪ mirror Y '' petalBottom b E ∪ petalMiddle B S) =
      outerSupport B U E ∪ ⋃ j, framed (𝓡 3) (slabMap (B j).chart) '' planarLift (S j) := by
  simp only [outerSupport, petalMiddle, iUnion_union_distrib, planarLift_union, planarLift_iUnion,
    image_union, image_iUnion, framed_image_planarLift (B _).contDiff]
  ac_rfl

/-- The outer part avoids the boxes. -/
lemma disjoint_outerSupport (hY : 4 ≤ Y) {U : Set (ℝ × ℝ)} (hU : ∀ q ∈ U, q.2 ≤ -(4 / 5))
    (E : PlanarMatching 0 (petalSize b)) (j : Fin g) :
    Disjoint (TotalSpace.proj '' outerSupport B U E) (slabMap (B j).chart '' modelBox) := by
  rw [outerSupport, proj_image_framed_planarLift, Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  have e0 : ((B j).chart (q 0, q 1)).1 = p.1 := by simpa using congrArg (fun v : Space => v 0) e
  have e1 : ((B j).chart (q 0, q 1)).2 = p.2 := by simpa using congrArg (fun v : Space => v 1) e
  rw [← Prod.ext e0 e1] at hp
  obtain ⟨h1, h2⟩ := abs_lt.1 (hq 1)
  obtain ⟨s, w, e'⟩ := eq_end_of_chart_mem B hY hU E (p := (q 0, q 1)) (hq 0).le
    ⟨h1.le, h2.le⟩ hp
  have : q 1 = (boxEnd B j s w).2 := congrArg Prod.snd e'
  cases s <;> simp only [boxEnd] at this <;> linarith

/-- The boxes of different holes are disjoint. -/
lemma pairwise_disjoint_boxes :
    Pairwise fun j k => Disjoint (slabMap (B j).chart '' modelBox)
      (slabMap (B k).chart '' modelBox) := fun j k h => by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  have e0 : ((B k).chart (q 0, q 1)).1 = ((B j).chart (p 0, p 1)).1 := by
    simpa using congrArg (fun v : Space => v 0) e
  exact h (eq_of_abs_sub_petalCentre_lt (chart_bounds (p := (p 0, p 1)) (hp 0).le).1
    (e0 ▸ (chart_bounds (B := B) (p := (q 0, q 1)) (hq 0).le).1))

/-- The ends of split tangles on the sides of the boxes lie in the outer part, so the nets with
split tangles are held in the boxes as the outer part and the tangles. -/
lemma framed_image_splitTangles (U : Set (ℝ × ℝ))
    (E : PlanarMatching 0 (petalSize b)) (T : ∀ j, SplitTangle (B j).row) :
    framed (𝓡 3) (slabMap id) '' planarLift (U ∪ mirror Y '' petalBottom b E ∪
        petalMiddle B fun j => (T j).lower ∪ (T j).upper) =
      outerSupport B U E ∪
        ⋃ j, framed (𝓡 3) (slabMap (B j).chart) '' inBox (T j).framedPoints := by
  have hV : ∀ j, ∀ p ∈ (T j).lower ∪ (T j).upper, |p.1| < 1 := fun j p hp =>
    ((T j).abs_fst_le p hp).trans_lt (by norm_num)
  simp only [SplitTangle.framedPoints, inBox_planarLift (hV _)]
  rw [← framed_image_petalMiddle B U E]
  refine congrArg _ (congrArg planarLift (congrArg _ ?_))
  refine subset_antisymm (fun q hq => ?_) (fun q hq => ?_)
  · obtain ⟨j, hq | ⟨p, hp, rfl⟩⟩ := mem_iUnion.1 hq
    · exact mem_iUnion.2 ⟨j, .inl hq⟩
    · by_cases h : |p.2| < 1
      · exact mem_iUnion.2 ⟨j, .inr ⟨p, ⟨hp, h⟩, rfl⟩⟩
      obtain ⟨r, hr⟩ := (T j).eq_end_of_le_abs hp (not_lt.1 h)
      obtain ⟨w, rfl⟩ := (PlanarMatching.leftPlace (a j) (b j)).surjective r
      rw [(B j).row_leftPlace] at hr
      refine mem_iUnion.2 ⟨j, .inl ?_⟩
      rcases hr with rfl | rfl
      · refine mem_iUnion₂.2 ⟨true, w.map Fin.rev Fin.rev, ?_⟩
        have := (sidePiece_spec (B := B) true (w.map Fin.rev Fin.rev)).2.2.1
        rwa [boxEnd, show (w.map Fin.rev Fin.rev).map Fin.rev Fin.rev = w from by
          rcases w with i | i <;> simp] at this
      · exact mem_iUnion₂.2 ⟨false, w, (sidePiece_spec (B := B) false w).2.2.1⟩
  · obtain ⟨j, hq | ⟨p, hp, rfl⟩⟩ := mem_iUnion.1 hq
    exacts [mem_iUnion.2 ⟨j, .inl hq⟩, mem_iUnion.2 ⟨j, .inr ⟨p, hp.1, rfl⟩⟩]

end Support

variable {A : ℂˣ}

variable {δ : ℂ}

open Classical in
/-- The split tangles of reductions in the boxes sum to the band of the row. -/
lemma sum_prod_closureTrace (B : ∀ j, PetalBox Y (petalCentre j) (a j) (b j)) {q : ℂ[X]}
    (D : PlanarMatching 0 (petalSize a)) (E : PlanarMatching 0 (petalSize b))
    {ι : Fin g → Type} [∀ j, Fintype (ι j)] (coef : ∀ j, ι j → ℂ)
    (T : ∀ j, ι j → SplitTangle (B j).row)
    (hw : ∀ j (m m' : PlanarMatching 0 (a j + b j)),
      ∑ i ∈ Finset.univ.filter (fun i => (T j i).lowerMatching = m ∧ (T j i).upperMatching = m'),
        coef j i * δ ^ (T j i).circles =
      q.eval δ * (TL.gramMatrix δ (a j + b j))⁻¹ m m') :
    ∑ i : ∀ j, ι j, (∏ j, coef j (i j) * δ ^ (T j (i j)).circles) *
        TL.closureTrace (TL.diagram δ D ≫
          TL.diagram δ (petalMatching fun j => boxDiagram (T j (i j))) ≫
          TL.diagram δ E.reflect) =
      q.eval δ ^ g * TL.closureTrace (TL.diagram δ D ≫
        TL.petalBand δ a b ≫ TL.diagram δ E.reflect) := by
  rw [TL.petalBand, Preadditive.sum_comp, Preadditive.comp_sum, map_sum, Finset.mul_sum]
  calc _ = ∑ X : ∀ j, PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j),
        ∑ i : ∀ j, ι j, (if ∀ j, boxDiagram (T j (i j)) = X j then
          ∏ j, coef j (i j) * δ ^ (T j (i j)).circles else 0) *
            TL.closureTrace (TL.diagram δ D ≫ TL.diagram δ (petalMatching X) ≫
              TL.diagram δ E.reflect) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ite_mul, zero_mul, ← funext_iff]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    _ = _ := Finset.sum_congr rfl fun X _ => by
        have hfac : ∀ f : ∀ j, ι j → ℂ, (∏ j, ∑ i, if boxDiagram (T j i) = X j then f j i else 0) =
            ∑ i : ∀ j, ι j, if ∀ j, boxDiagram (T j (i j)) = X j then ∏ j, f j (i j) else 0 :=
          fun f => by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with h
            · exact Finset.prod_congr rfl fun j _ => if_pos (h j)
            · obtain ⟨j, hj⟩ := not_forall.1 h
              exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
        rw [← Finset.sum_mul, ← hfac fun j i => coef j i * δ ^ (T j i).circles]
        simp only [Linear.smul_comp, Linear.comp_smul, map_smul, smul_eq_mul, ← mul_assoc]
        congr 1
        rw [show q.eval δ ^ g = ∏ _j : Fin g, q.eval δ by simp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← hw, ← Finset.sum_filter]
        refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
        simp only [boxDiagram, Prod.ext_iff, Equiv.symm_apply_eq]
        exact and_comm

/-- Outside the handlebody there is a probe on the state space whose value on a net is the closure
trace of the ends round the band, times the value of the polynomial for every hole and a loop
value for every circle of the bottom. -/
theorem exists_outerProbe (G : Fin g → ℝ × ℝ → ℝ × ℝ)
    (hG : ∀ j m n, ∃ B : PetalBox (netHeight g) (petalCentre j) m n, B.chart = G j)
    (q : ℂ[X]) {N : ℕ} (hq : ∀ n ≤ N, Skein.Encircling.rootPoly A n ∣ q)
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hdet : ∀ n ≤ N, IsUnit (TL.gramMatrix δ n).det)
    (b : Fin g → ℕ)
    (E : PlanarMatching 0 (petalSize b)) :
    ∃ F : bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ, ∀ (a : Fin g → ℕ), (∀ j, a j + b j ≤ N) →
      ∀ (D : PlanarMatching 0 (petalSize a)) (c : ℕ) (lo : ℝ) (U : Set (ℝ × ℝ)),
        lo < -(4 / 5) → Skein.IsPlanarTangle Fin.elim0 (petalRow a) lo (-(4 / 5)) U D c →
        ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
        (inSpace L).support =
          framed (𝓡 3) (slabMap id) '' planarLift (U ∪ ⋃ j, ⋃ i, petalStrand a j i) →
        F (bhmvStateSpace.vector ℂ A L) = δ ^ c * q.eval δ ^ g * TL.closureTrace
          (TL.diagram δ D ≫ TL.petalBand δ a b ≫
            TL.diagram δ E.reflect) := by
  classical
  choose B₀ hB₀ using fun j => hG j (b j) (b j)
  choose K hKd hKs using fun jv : Fin g → Fin (q.natDegree + 1) =>
    exists_link_outerNet B₀ E (fun j => bandLevels (jv j : ℕ))
      fun j => (bandLevels_spec (jv j : ℕ)).2
  refine ⟨(Skein.SpaceBracket.spaceBracket A).comp
    (∑ jv, (∏ j, q.coeff (jv j)) • outerPairing ℂ A (K jv) (hKd jv)),
    fun a ha D c lo U hlo hU L hL => ?_⟩
  choose B hB using fun j => hG j (a j) (b j)
  have hY := four_le_netHeight g
  have hφ : ∀ j, IsPositiveEmbedding (standardOrientation 3) (slabMap (B j).chart) := fun j =>
    isPositiveEmbedding_slabMap (B j).contDiff (B j).injective (B j).det_pos
  have hd : ∀ jv, Disjoint (inSpace L).image (K jv).image := fun jv =>
    ((hKd jv).mono_right (image_inSpace_subset L)).symm
  -- the union with the meridians is held in the boxes
  have hbox : ∀ jv, HoldsInBoxes (fun j => slabMap (B j).chart) (outerSupport B U E)
      (fun j => loopedRow (B j).row (bandLevels (jv j : ℕ))) ((inSpace L).union (K jv) (hd jv)) :=
    fun jv => ⟨disjoint_outerSupport B hY (fun p hp => (hU.level_mem hp).2) E, by
      rw [FramedLink.support_union, hL, hKs, ← union_assoc, ← image_union, ← planarLift_union,
        petalNet_union_eq B, framed_image_petalMiddle, union_assoc, ← iUnion_union_distrib]
      simp only [inBox_loopedRow (fun i => ((B _).abs_row_lt i).trans (by norm_num))
        (fun t ht => ((bandLevels_spec _).2 t ht).trans (by norm_num)), image_union, image_iUnion,
        hB₀, hB]⟩
  -- the reductions of the boxes and their weights
  have hred := fun j => Skein.Encircling.exists_reduces_of_dvd (o := standardOrientation 3)
    (A := A) _ (B j).row (B j).strictMono_row (B j).abs_row_lt q (hq _ (ha j))
  choose ι _ coef T hT using hred
  obtain ⟨L', hL', hsum⟩ := Skein.Encircling.exists_sum_reduce q hφ (pairwise_disjoint_boxes B) hT
    (fun _ j _ => bandLevels_spec j) hbox
  have hval : ∀ i, SkeinModule.mk (standardOrientation 3) ℂ A (L' i) =
      (δ ^ c * (∏ j, δ ^ (T j (i j)).circles) * TL.closureTrace (TL.diagram δ D ≫
        TL.diagram δ (petalMatching fun j => boxDiagram (T j (i j))) ≫
        TL.diagram δ E.reflect)) •
        SkeinModule.mk _ ℂ A (FramedLink.emptyLink (𝓡 3) Space) := fun i => by
    rw [Skein.Encircling.mk_eq_pow_smul_of_isPlanarTangle isPositiveEmbedding_slabMap_id
      ((hL' i).2.trans (framed_image_splitTangles B U E fun j => T j (i j)).symm)
      (isPlanarTangle_petalNet B hY (fun j => T j (i j)) hlo hU E), ← hδ,
      closureTrace_diagram_comp_comp, add_assoc, pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum]
  have hvec : ∀ jv, outerPairing ℂ A (K jv) (hKd jv) (bhmvStateSpace.vector ℂ A L) =
      SkeinModule.mk _ ℂ A ((inSpace L).union (K jv) (hd jv)) := fun jv => by
    rw [outerPairing_vector, Skein.joinClass_eq]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, hvec]
  rw [hsum]
  simp only [hval, smul_smul, ← Finset.sum_smul, map_smul, Skein.SpaceBracket.spaceBracket_empty,
    smul_eq_mul, mul_one]
  rw [mul_assoc (δ ^ c)]
  simp only [mul_assoc, mul_left_comm _ (δ ^ c), ← Finset.mul_sum]
  simp only [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [mul_assoc]
  refine congrArg (δ ^ c * ·) (sum_prod_closureTrace B D E coef T fun j m m' => ?_)
  subst hδ
  exact Skein.Encircling.Reduces.sum_coef_eq isPositiveEmbedding_slabMap_id
    (Skein.SpaceBracket.mk_empty_ne_zero A) (hdet _ (ha j)) (B j).strictMono_row (B j).abs_row_lt
    (hT j) m m'

end Canon.BHMVPlanar

end
