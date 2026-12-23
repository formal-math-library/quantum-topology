import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalTangle

/-!
# Flat petals with their ends closed

A row of petals whose ends on the first axis are joined by a matching below is a flat net in the
changed levels. With such a net turned upside down above it, it consists of the two bottoms and
of what lies between the cuts, straight rows in the boxes; with split tangles in the boxes it is a
tangle without ends.

## Main results

* `Canon.BHMVPlanar.petalNet_union_eq`
* `Canon.BHMVPlanar.isPlanarTangle_petalNet`
-/

noncomputable section

open Set Function Real Sum
open Canon.PlanarMatching (petalSize petalPlace petalMatching petalNest leftPlace rowMap loopCount)
open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.Skein.Encircling (SplitTangle capCurve capSet capSet_zero capCurve_cut)
open scoped ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- The caps of a matching of the legs below the lower cut, in the changed levels. -/
def petalBottom (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a)) : Set (ℝ × ℝ) :=
  profileMap (petalSize a) '' capSet (petalRow a) (-1) (1 / 6) (rowMap D)

/-- A row of petals with their legs joined below by a matching. -/
def petalNet (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a)) : Set (ℝ × ℝ) :=
  profileMap (petalSize a) '' (capSet (petalRow a) (-1) 0 (rowMap D) ∪
    capSet (petalRow a) 1 0 (rowMap (petalNest a)))

/-- A strand of a petal above the lower cut. -/
def petalStrand (a : Fin g → ℕ) (j : Fin g) (i : Fin (a j)) : Set (ℝ × ℝ) :=
  {p | p.1 = legX a j false i ∧ p.2 ∈ Icc (-(4 / 5)) (4 / 5)} ∪ petalCap a j i ∪
    {p | p.1 = legX a j true i.rev ∧ p.2 ∈ Icc (-(4 / 5)) (4 / 5)}

/-- The part of a strand inside its box. -/
def petalGap (a : Fin g → ℕ) (j : Fin g) (ε : ℝ) (i : Fin (a j)) : Set (ℝ × ℝ) :=
  {p | p.1 = legX a j false i ∧ p.2 ∈ Ioo (exitLevel a j ε 1 i) (exitLevel a j ε (-1) i)}

/-- The plane turned upside down about a horizontal line, after the change of levels. -/
def outerMap (Y : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := mirror Y (profileMap n (p.1, -p.2))

lemma contDiff_outerMap (Y : ℝ) (n : ℕ) : ContDiff ℝ ∞ (outerMap Y n) :=
  contDiff_fst.prodMk (contDiff_const.sub ((petalProfile_spec n).1.comp contDiff_snd.neg))

lemma injective_outerMap (Y : ℝ) (n : ℕ) : Injective (outerMap Y n) := fun p q h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injective_profileMap n (injective_mirror Y h))
  exact Prod.ext h₁ (neg_injective h₂)

/-- Turning upside down carries the caps on one side to those on the other. -/
lemma image_outerMap_capSet (Y : ℝ) {n : ℕ} (x : Fin n → ℝ) (ν u : ℝ) (f : Fin n → Fin n) :
    outerMap Y n '' capSet x ν u f = mirror Y '' (profileMap n '' capSet x (-ν) u f) := by
  simp only [capSet, image_iUnion, image_image]
  refine iUnion_congr fun i => image_congr fun t _ => ?_
  simp [outerMap, capCurve]

variable {a : Fin g → ℕ} {j : Fin g} {ε : ℝ}

lemma image_profileMap_segments (n : ℕ) {k : ℕ} (x : Fin k → ℝ) :
    profileMap n '' ({p | (∃ i, p.1 = x i) ∧ -1 * p.2 ∈ Icc (0 : ℝ) 1} ∪
      {p | (∃ i, p.1 = x i) ∧ 1 * p.2 ∈ Icc (0 : ℝ) 1}) =
      {p | (∃ i, p.1 = x i) ∧ p.2 ∈ Icc (-(4 / 5) : ℝ) (4 / 5)} := by
  obtain ⟨hψ, -, -, h1, h1', -⟩ := petalProfile_spec n
  have hm := strictMono_petalProfile n
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h : (∃ i, p.1 = x i) ∧ p.2 ∈ Icc (-1 : ℝ) 1 := by
      rcases hp with ⟨hi, h, h'⟩ | ⟨hi, h, h'⟩ <;> exact ⟨hi, by linarith, by linarith⟩
    exact ⟨h.1, h1' ▸ hm.monotone h.2.1, h1 ▸ hm.monotone h.2.2⟩
  · rintro ⟨hi, hq⟩
    rw [← h1', ← h1] at hq
    obtain ⟨y, ⟨hy, hy'⟩, e⟩ := intermediate_value_Icc (by norm_num) hψ.continuous.continuousOn hq
    refine ⟨(q.1, y), ?_, Prod.ext rfl e⟩
    rcases le_total y 0 with h | h
    exacts [.inl ⟨hi, by linarith, by linarith⟩, .inr ⟨hi, by linarith, by linarith⟩]

/-- The strands are the caps over the holes and straight legs. -/
theorem iUnion_petalStrand (a : Fin g → ℕ) :
    profileMap (petalSize a) '' capSet (petalRow a) 1 (1 / 6) (rowMap (petalNest a)) ∪
      {p | (∃ r, p.1 = petalRow a r) ∧ p.2 ∈ Icc (-(4 / 5) : ℝ) (4 / 5)} =
      ⋃ j, ⋃ i, petalStrand a j i := by
  have hsame := fun r => (Skein.Encircling.image_capCurve_rowMap (strictMono_petalRow a)
    one_ne_zero (petalNest a) (1 / 6) r).1
  refine subset_antisymm (union_subset ?_ ?_) (iUnion₂_subset fun j i => ?_)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := mem_iUnion.1 hp
    obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
    cases s
    · rw [PlanarMatching.rowMap_petalNest] at hr
      exact mem_iUnion₂.2 ⟨j, i, .inl (.inr ⟨p, by norm_num at hr ⊢; exact hr, rfl⟩)⟩
    · rw [← hsame, PlanarMatching.rowMap_petalNest, PlanarMatching.rowMap_petalNest] at hr
      exact mem_iUnion₂.2 ⟨j, i.rev, .inl (.inr ⟨p, by norm_num at hr ⊢; exact hr, rfl⟩)⟩
  · rintro q ⟨⟨r, hr⟩, hq⟩
    obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
    rw [petalRow_place] at hr
    cases s
    exacts [mem_iUnion₂.2 ⟨j, i, .inl (.inl ⟨hr, hq⟩)⟩,
      mem_iUnion₂.2 ⟨j, i.rev, .inr ⟨by rwa [Fin.rev_rev], hq⟩⟩]
  · rintro q ((⟨hx, hy⟩ | ⟨p, hp, rfl⟩) | ⟨hx, hy⟩)
    · exact .inr ⟨⟨petalPlace a j false i, by rw [petalRow_place, hx]⟩, hy⟩
    · refine .inl (mem_image_of_mem _ (mem_iUnion.2 ⟨petalPlace a j false i, ?_⟩))
      rw [PlanarMatching.rowMap_petalNest]
      norm_num
      exact hp
    · exact .inr ⟨⟨petalPlace a j true i.rev, by rw [petalRow_place, hx]⟩, hy⟩

/-- A net is its bottom and the strands of its petals. -/
theorem petalNet_eq (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a)) :
    petalNet a D = petalBottom a D ∪ ⋃ j, ⋃ i, petalStrand a j i := by
  rw [petalNet, capSet_zero (by norm_num), capSet_zero (one_mul 1), union_union_union_comm,
    image_union, image_profileMap_segments, image_union, ← petalBottom, union_assoc,
    iUnion_petalStrand]

/-- A strand is its stub, its arc and the gap between them. -/
lemma petalStrand_eq (hε : 0 < ε) (hε' : ε ≤ 1 / 500) (i : Fin (a j)) :
    petalStrand a j i = petalStub a j ε i ∪ petalArc a j ε i ∪ petalGap a j ε i := by
  have h : |ε| ≤ 1 / 500 := by rwa [abs_of_pos hε]
  have h₁ := exitLevel_mem h 1 i
  have h₂ := exitLevel_mem h (-1) i
  have h₃ : exitLevel a j ε 1 i < exitLevel a j ε (-1) i := by
    have := mul_lt_mul_of_pos_left (arctan_strictMono (show (-1 : ℝ) < 1 by norm_num)) hε
    simp only [exitLevel]
    linarith
  simp only [mem_Ioo] at h₁ h₂
  ext q
  constructor
  · rintro ((⟨hx, hy, hy'⟩ | hq) | hq)
    · rcases le_or_gt q.2 (exitLevel a j ε 1 i) with e | e
      · exact .inl (.inl ⟨hx, hy, e⟩)
      rcases lt_or_ge q.2 (exitLevel a j ε (-1) i) with e' | e'
      exacts [.inr ⟨hx, e, e'⟩, .inl (.inr (.inl (.inl ⟨hx, e', hy'⟩)))]
    exacts [.inl (.inr (.inl (.inr hq))), .inl (.inr (.inr hq))]
  · rintro ((⟨hx, hy, hy'⟩ | ((⟨hx, hy, hy'⟩ | hq) | hq)) | ⟨hx, hy, hy'⟩)
    · exact .inl (.inl ⟨hx, hy, by linarith⟩)
    · exact .inl (.inl ⟨hx, by linarith, hy'⟩)
    · exact .inl (.inr hq)
    · exact .inr hq
    · exact .inl (.inl ⟨hx, by linarith, by linarith⟩)

variable {Y : ℝ} {b : Fin g → ℕ} (B : ∀ j, PetalBox Y (petalCentre j) (a j) (b j))

/-- The row of a box lies in the gaps of its strands. -/
lemma image_chart_row (j : Fin g) :
    (B j).chart '' {p | (∃ r, p.1 = (B j).row r) ∧ |p.2| < 1} =
      (⋃ i, petalGap a j (B j).scale i) ∪ ⋃ i, mirror Y '' petalGap b j (B j).scale i := by
  have hε := (B j).scale_pos
  have hm : ∀ (c : Fin g → ℕ) (i : Fin (c j)) (s : ℝ), |s| < 1 →
      (legX c j false i, exitLevel c j (B j).scale s i) ∈ petalGap c j (B j).scale i := by
    intro c i s hs
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hs
    have := mul_lt_mul_of_pos_left (arctan_strictMono h₁) hε
    have := mul_lt_mul_of_pos_left (arctan_strictMono h₂) hε
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [exitLevel] <;> linarith
  have hex : ∀ (c : Fin g → ℕ) (i : Fin (c j)), ∀ q ∈ petalGap c j (B j).scale i,
      ∃ s, |s| < 1 ∧ q = (legX c j false i, exitLevel c j (B j).scale s i) := by
    intro c i q hq
    obtain ⟨s, hs, e⟩ := intermediate_value_Ioo' (show (-1 : ℝ) ≤ 1 by norm_num)
      (f := fun s => exitLevel c j (B j).scale s i)
      (by unfold exitLevel; exact (continuous_const.sub
        (continuous_const.mul continuous_arctan)).continuousOn) hq.2
    exact ⟨s, abs_lt.2 hs, Prod.ext hq.1 e.symm⟩
  have hl : ∀ i s, (B j).chart ((B j).pos (inl i), s) =
      (legX a j false i, exitLevel a j (B j).scale s i) := fun i s => (B j).chart_inl i s
  have hr : ∀ i s, (B j).chart ((B j).pos (inr i), s) =
      mirror Y (legX b j false i, exitLevel b j (B j).scale s i) := fun i s => by
    rw [(B j).chart_inr]
    exact Prod.ext rfl (by simp only [mirror, exitLevel]; ring)
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨⟨x, s⟩, ⟨⟨r, hx⟩, hs⟩, rfl⟩
    obtain ⟨w, rfl⟩ := (leftPlace (a j) (b j)).surjective r
    obtain rfl : x = (B j).pos w := hx.trans ((B j).row_leftPlace w)
    rcases w with i | i
    · exact .inl (mem_iUnion.2 ⟨i, hl i s ▸ hm a i s hs⟩)
    · exact .inr (mem_iUnion.2 ⟨i, hr i s ▸ mem_image_of_mem _ (hm b i s hs)⟩)
  · refine iUnion_subset fun i q hq => ?_
    obtain ⟨s, hs, rfl⟩ := hex a i q hq
    exact ⟨_, ⟨⟨_, ((B j).row_leftPlace (inl i)).symm⟩, hs⟩, hl i s⟩
  · refine iUnion_subset fun i => image_subset_iff.2 fun q hq => ?_
    obtain ⟨s, hs, rfl⟩ := hex b i q hq
    exact ⟨_, ⟨⟨_, ((B j).row_leftPlace (inr i)).symm⟩, hs⟩, hr i s⟩

/-- Petals over any bottom and a net turned upside down above are the bottoms and, between the
cuts, the straight rows in the boxes with stubs and arcs. -/
theorem petalNet_union_eq (U : Set (ℝ × ℝ)) (E : PlanarMatching 0 (petalSize b)) :
    (U ∪ ⋃ j, ⋃ i, petalStrand a j i) ∪ mirror Y '' petalNet b E =
      U ∪ mirror Y '' petalBottom b E ∪
        petalMiddle B fun j => {p | (∃ r, p.1 = (B j).row r) ∧ |p.2| < 1} := by
  have harc : ∀ (c : Fin g → ℕ) (j : Fin g),
      (⋃ i : Fin (c j), petalArc c j (B j).scale i.rev) = ⋃ i, petalArc c j (B j).scale i :=
    fun c j => Fin.rev_surjective.iUnion_comp fun i => petalArc c j (B j).scale i
  have hj : ∀ j, (⋃ s, ⋃ w, sidePiece B j s w) ∪
      (B j).chart '' {p | (∃ r, p.1 = (B j).row r) ∧ |p.2| < 1} =
      (⋃ i, petalStrand a j i) ∪ mirror Y '' ⋃ i, petalStrand b j i := fun j => by
    have hbool : ∀ S : Bool → Set (ℝ × ℝ), (⋃ s, S s) = S true ∪ S false := fun S =>
      iSup_bool_eq
    simp only [image_chart_row, hbool, sidePiece, iUnion_sumElim, petalSide, ← image_iUnion,
      harc, petalStrand_eq (B j).scale_pos (B j).scale_le, iUnion_union_distrib, image_union]
    ac_rfl
  simp only [petalMiddle, hj, iUnion_union_distrib, ← image_iUnion, petalNet_eq, image_union]
  ac_rfl

/-- The lowest level of a bottom is below the lower cut. -/
theorem petalProfile_neg_lt (n : ℕ) : petalProfile n (-(5 * n + 4)) < -(4 / 5) := by
  rw [← (petalProfile_spec n).2.2.2.2.1]
  exact strictMono_petalProfile n (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- The bottom of a net is a tangle from no points to the legs. -/
theorem isPlanarTangle_petalBottom (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a)) :
    IsPlanarTangle Fin.elim0 (petalRow a)
      (petalProfile (petalSize a) (-(5 * petalSize a + 4))) (-(4 / 5)) (petalBottom a D) D 0 := by
  have h := Skein.Encircling.isPlanarTangle_capSet_below (strictMono_petalRow a) D (u := 1 / 6)
    le_rfl
  rw [show -((6 : ℝ) * (1 / 6)) = -1 by norm_num] at h
  have hm := strictMono_petalProfile (petalSize a)
  have h1 := (petalProfile_spec (petalSize a)).2.2.2.2.1
  refine h.image (contDiff_profileMap _).continuous (injective_profileMap _) (fun i => i.elim0)
    (fun r => Prod.ext rfl h1) fun p hp => ?_
  exact ⟨⟨hm.monotone hp.1, h1 ▸ hm.monotone hp.2⟩, fun e => hm.injective e,
    fun e => hm.injective (e.trans h1.symm)⟩

/-- The bottom of a net turned upside down is a tangle from the legs to no points. -/
theorem isPlanarTangle_petalTop (Y : ℝ) (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a)) :
    IsPlanarTangle (petalRow a) Fin.elim0 (Y + 4 / 5)
      (Y - petalProfile (petalSize a) (-(5 * petalSize a + 4)))
      (mirror Y '' petalBottom a D) D.reflect 0 := by
  have h := Skein.Encircling.isPlanarTangle_capSet_above (strictMono_petalRow a) D (u := 1 / 6)
    le_rfl
  rw [show (6 : ℝ) * (1 / 6) = 1 by norm_num] at h
  have hm := strictMono_petalProfile (petalSize a)
  have h1 := (petalProfile_spec (petalSize a)).2.2.2.2.1
  rw [petalBottom, ← image_outerMap_capSet]
  refine h.image (contDiff_outerMap Y _).continuous (injective_outerMap Y _) (fun r => ?_)
    (fun i => i.elim0) fun p hp => ?_
  · exact Prod.ext rfl (by simp only [outerMap, mirror, profileMap, h1]; ring)
  · simp only [outerMap, mirror, profileMap]
    refine ⟨⟨?_, sub_le_sub_left (hm.monotone (by linarith [hp.2])) _⟩, fun e => ?_, fun e => ?_⟩
    · have := hm.monotone (show -p.2 ≤ -1 by linarith [hp.1])
      rw [h1] at this
      linarith
    · linarith [hm.injective (show petalProfile _ (-p.2) = petalProfile _ (-1) by linarith)]
    · linarith [hm.injective (sub_right_injective e)]

/-- With split tangles in the boxes and any bottom the nets make a tangle without ends, whose
loops are those of the bottom and of closing the pairs of matchings of the boxes by the two
matchings. -/
theorem isPlanarTangle_petalNet (hY : 4 ≤ Y) (T : ∀ j, SplitTangle (B j).row)
    {lo : ℝ} (hlow : lo < -(4 / 5)) {U : Set (ℝ × ℝ)} {D : PlanarMatching 0 (petalSize a)}
    {c : ℕ} (hU : IsPlanarTangle Fin.elim0 (petalRow a) lo (-(4 / 5)) U D c)
    (E : PlanarMatching 0 (petalSize b)) :
    IsPlanarTangle Fin.elim0 Fin.elim0 lo
      (Y - petalProfile (petalSize b) (-(5 * petalSize b + 4)))
      (U ∪ mirror Y '' petalBottom b E ∪
        petalMiddle B fun j => (T j).lower ∪ (T j).upper)
      ((D.comp (petalMatching fun j => boxDiagram (T j))).comp E.reflect)
      (c + (∑ j, (T j).circles) + loopCount D (petalMatching fun j => boxDiagram (T j)) +
        loopCount (D.comp (petalMatching fun j => boxDiagram (T j))) E.reflect) := by
  have hlo := petalProfile_neg_lt
  have h := (hU.stack hlow (by linarith)
    (strictMono_petalRow a).injective (isPlanarTangle_petalMiddle hY T)).stack
      (by linarith) (by linarith [hlo (petalSize b)])
      (strictMono_petalRow b).injective (isPlanarTangle_petalTop Y b E)
  rw [union_right_comm] at h
  simpa using h

end Canon.BHMVPlanar

end
