import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CircleStraight
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSlideVector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceModel

/-!
# Adding a longitude inserts an innermost strand

An operator that adds the longitudes round a hole sends the vector of a row of petals closed below
to that of the row with one strand more at that petal, innermost, closed by a cup under the hole.

## Main results

* `Canon.BHMVPlanar.apply_petalVector_of_adds`
* `Canon.BHMVPlanar.apply_sliceVector_of_adds`: the same in the vectors of a coloured point.
-/

noncomputable section

open Set Function Sum CategoryTheory
open Canon.PlanarMatching (petalSize petalNest petalPlace cupAt loopCount)
open Canon.StrandShift (rowOffset val_petalPlace_eq)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift)
open scoped Manifold ContDiff

namespace Canon

namespace PlanarMatching

variable {g : ℕ} {a : Fin g → ℕ} {i : Fin g} {m : ℕ} {p : Fin (m + 1)}
  (hm : petalSize a = m) (hn : petalSize (update a i (a i + 1)) = m + 2)
  (hp : (p : ℕ) = rowOffset a i + a i)

/-- The number in the longer bundle of a strand beside a new innermost one. -/
def grownNumber (i j : Fin g) (t : Bool) (v : ℕ) : ℕ := if j = i ∧ t = true then v + 1 else v

theorem grownNumber_lt (j : Fin g) (t : Bool) (v : Fin (a j)) :
    grownNumber i j t v < update a i (a i + 1) j := by
  have := v.isLt
  rcases eq_or_ne j i with rfl | hj
  · rw [update_self, grownNumber]; split_ifs <;> omega
  · rw [update_of_ne hj, grownNumber, if_neg fun h => hj h.1]; omega

include hm hn hp in
/-- Beside a new innermost strand the old points keep their order. -/
theorem skip_petalPlace (j : Fin g) (t : Bool) (v : Fin (a j)) :
    skipEquiv p (inr (Fin.cast hm (petalPlace a j t v))) =
      Fin.cast hn (petalPlace (update a i (a i + 1)) j t ⟨_, grownNumber_lt j t v⟩) := by
  refine Fin.ext ?_
  obtain ⟨v, hv⟩ := v
  simp only [skipEquiv_inr, Fin.val_cast, val_petalPlace_eq, grownNumber, hp]
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [StrandShift.rowOffset_update_of_le a i _ hj.le, update_of_ne hj.ne,
      if_neg (c := j = i ∧ t = true) fun h => hj.ne h.1]
    have := rowOffset_add_le a hj
    cases t <;> simp <;> omega
  · rw [StrandShift.rowOffset_update_of_le a _ _ le_rfl, update_self]
    cases t <;> simp <;> omega
  · have := StrandShift.rowOffset_update_of_lt a i (a i + 1) (n := j) hj
    rw [update_of_ne hj.ne', if_neg (c := j = i ∧ t = true) fun h => hj.ne' h.1]
    have := rowOffset_add_le a hj
    cases t <;> simp <;> (try split_ifs) <;> omega

include hp hn in
/-- The ends of a new innermost strand. -/
theorem skip_petalPlace_ends (e : Fin 2) :
    skipEquiv p (inl e) = Fin.cast hn (petalPlace (update a i (a i + 1)) i (e = 1)
      ⟨if e = 1 then 0 else a i, by rw [update_self]; split_ifs <;> omega⟩) := by
  refine Fin.ext ?_
  simp only [skipEquiv_inl, Fin.val_cast, val_petalPlace_eq, hp, update_self,
    StrandShift.rowOffset_update_of_le a i _ le_rfl]
  fin_cases e <;> simp
  omega

include hm hn hp in
/-- **The nest with an innermost strand.** -/
theorem petalNest_comp_cupAt :
    ((petalNest a).cast rfl hm).comp (cupAt p) =
      (petalNest (update a i (a i + 1))).cast rfl hn := by
  refine PlanarMatching.ext (funext fun z => ?_)
  rcases z with z | z
  · exact z.elim0
  have hR : ∀ r, ((petalNest (update a i (a i + 1))).cast rfl hn).partner (inr (Fin.cast hn r)) =
      inr (Fin.cast hn (rowMap (petalNest (update a i (a i + 1))) r)) := fun r => by
    rw [show inr (Fin.cast hn r) = Sum.map (Fin.cast (rfl : 0 = 0)) (Fin.cast hn)
      (inr r : Fin 0 ⊕ _) from rfl, cast_partner, partner_inr_eq]
    rfl
  obtain ⟨z, rfl⟩ := (skipEquiv p).surjective z
  rcases z with e | r
  · rw [comp_cupAt_partner_pair, skip_petalPlace_ends hn hp, skip_petalPlace_ends hn hp, hR,
      rowMap_petalNest]
    refine congrArg inr (congrArg _ (Fin.ext ?_))
    simp only [val_petalPlace_eq, Fin.val_rev, update_self]
    fin_cases e <;> simp
  obtain ⟨r, rfl⟩ : ∃ r', Fin.cast hm r' = r := ⟨Fin.cast hm.symm r, by simp⟩
  obtain ⟨j, t, v, rfl⟩ := exists_petalPlace a r
  have h := comp_cupAt_partner_map ((petalNest a).cast rfl hm) p
    (inr (Fin.cast hm (petalPlace a j t v)))
  rw [Sum.map_inr] at h
  rw [h, show inr (Fin.cast hm (petalPlace a j t v)) = Sum.map (Fin.cast (rfl : 0 = 0))
    (Fin.cast hm) (inr (petalPlace a j t v) : Fin 0 ⊕ _) from rfl, cast_partner, partner_inr_eq,
    rowMap_petalNest, skip_petalPlace hm hn hp, hR, rowMap_petalNest]
  simp only [Sum.map_inr]
  rw [skip_petalPlace hm hn hp]
  refine congrArg inr (congrArg _ (Fin.ext ?_))
  obtain ⟨v, hv⟩ := v
  simp only [val_petalPlace_eq, grownNumber, Fin.val_rev]
  rcases eq_or_ne j i with rfl | hj
  · simp only [update_self]
    cases t <;> simp
    omega
  · simp [hj]

end PlanarMatching

namespace BHMVPlanar

lemma ovalSquare_neg (b : ℝ) : ovalSquare (-b) = ovalSquare b := by simp [ovalSquare]

/-- The arc of the oval below the band of the holes. -/
def lowerArc (c X : ℝ) : Set (ℝ × ℝ) := {q | q ∈ straightOval c X ∧ q.2 ≤ -(101 / 100)}

lemma lowerArc_spec {c X : ℝ} (hX : 0 < X) :
    IsCompact (lowerArc c X) ∧ _root_.IsConnected (lowerArc c X) ∧
      (∀ q ∈ lowerArc c X, q.1 ∈ Icc (c - X) (c + X) ∧ -(103 / 100) < q.2 ∧ q.2 ≤ -(101 / 100)) ∧
      (c - X, -(101 / 100)) ∈ lowerArc c X ∧ (c + X, -(101 / 100)) ∈ lowerArc c X ∧
      ∀ q ∈ lowerArc c X, q.2 = -(101 / 100) → q.1 = c - X ∨ q.1 = c + X := by
  set q₀ : ℝ := √(1 - (202 / 205) ^ 2) with hq₀
  have hq₀sq : q₀ ^ 2 = 1 - (202 / 205) ^ 2 := Real.sq_sqrt (by norm_num)
  have hq₀pos : 0 < q₀ := Real.sqrt_pos.2 (by norm_num)
  set F : ℝ → ℝ × ℝ := fun t =>
    (c + X * t / √(ovalSquare (-√(1 - t ^ 2))), -(41 / 40) * √(1 - t ^ 2))
  have hF : Continuous F := by
    refine Continuous.prodMk (continuous_const.add ((continuous_const.mul continuous_id).div
      (contDiff_ovalSquare.continuous.comp (by fun_prop)).sqrt fun t => ?_)) (by fun_prop)
    exact (Real.sqrt_pos.2 (ovalSquare_pos _)).ne'
  have hedge : ∀ t : ℝ, t ^ 2 ≤ q₀ ^ 2 → 202 / 205 ≤ √(1 - t ^ 2) := fun t ht =>
    Real.le_sqrt_of_sq_le (by linarith)
  have e : lowerArc c X = F '' Icc (-q₀) q₀ := by
    ext q
    constructor
    · rintro ⟨⟨a, b, h, e₁, e₂⟩, hb⟩
      have hb' : b ≤ -(202 / 205) := by linarith
      have ha : a ^ 2 ≤ q₀ ^ 2 := by nlinarith
      have hs : √(1 - a ^ 2) = -b := by
        rw [show 1 - a ^ 2 = (-b) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
      refine ⟨a, abs_le.1 (abs_le_of_sq_le_sq ha hq₀pos.le), Prod.ext ?_ ?_⟩
      · simp [F, hs, e₁]
      · simp [F, hs, e₂]
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ^ 2 ≤ q₀ ^ 2 := sq_le_sq' ht.1 ht.2
      refine ⟨⟨t, -√(1 - t ^ 2), ?_, rfl, by simp [F]⟩, by
        simp only [F]; linarith [hedge t ht']⟩
      rw [neg_sq, Real.sq_sqrt (by nlinarith)]
      ring
  have hend : ∀ t : ℝ, t ^ 2 = q₀ ^ 2 → F t = (c + X * t / |t|, -(101 / 100)) := fun t ht => by
    have hs : √(1 - t ^ 2) = 202 / 205 := by
      rw [ht, hq₀sq, sub_sub_cancel, Real.sqrt_sq (by norm_num)]
    refine Prod.ext ?_ (by simp only [F, hs]; norm_num)
    simp only [F, hs]
    rw [ovalSquare_eq_of_sq_le (a := t) (by rw [ht, hq₀sq]; ring) (by norm_num),
      Real.sqrt_sq_eq_abs]
  have hl : F (-q₀) = (c - X, -(101 / 100)) := by
    rw [hend _ (neg_sq q₀), abs_neg, abs_of_pos hq₀pos, mul_neg, neg_div,
      mul_div_cancel_right₀ _ hq₀pos.ne', sub_eq_add_neg]
  have hr : F q₀ = (c + X, -(101 / 100)) := by
    rw [hend _ rfl, abs_of_pos hq₀pos, mul_div_cancel_right₀ _ hq₀pos.ne']
  refine ⟨e ▸ isCompact_Icc.image hF, e ▸ (isConnected_Icc (by linarith)).image _ hF.continuousOn,
    fun q hq => ?_, e ▸ ⟨-q₀, ⟨le_rfl, by linarith⟩, hl⟩, e ▸ ⟨q₀, ⟨by linarith, le_rfl⟩, hr⟩,
    fun q hq h2 => ?_⟩
  · obtain ⟨h₁, h₂⟩ := abs_sub_le_of_mem_straightOval hX.le hq.1
    obtain ⟨h₁, h₁'⟩ := abs_le.1 h₁
    exact ⟨⟨by linarith, by linarith⟩, by linarith [(abs_le.1 h₂).1], hq.2⟩
  · rw [e] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    have ht' : t ^ 2 ≤ q₀ ^ 2 := sq_le_sq' ht.1 ht.2
    have hs : √(1 - t ^ 2) = 202 / 205 := by simp only [F] at h2; linarith
    have hsq : t ^ 2 = q₀ ^ 2 := by
      have := congrArg (· ^ 2) hs
      rw [Real.sq_sqrt (by nlinarith)] at this
      linarith
    rw [hend t hsq]
    have ht0 : t ≠ 0 := fun h => by rw [h] at hsq; nlinarith
    rcases abs_choice t with h | h <;> rw [h]
    · exact .inr (by simp [mul_div_assoc, div_self ht0])
    · exact .inl (by simp [mul_div_assoc, div_neg, div_self ht0, sub_eq_add_neg])

/-- The oval is its two arcs beyond the band and two upright segments. -/
lemma straightOval_eq {c X : ℝ} :
    straightOval c X = lowerArc c X ∪ axisMirror '' lowerArc c X ∪
      {q | (q.1 = c - X ∨ q.1 = c + X) ∧ |q.2| ≤ 101 / 100} := by
  have hsym : ∀ q ∈ straightOval c X, axisMirror q ∈ straightOval c X := by
    rintro q ⟨a, b, h, e₁, e₂⟩
    exact ⟨a, -b, by rw [neg_sq, h], by simp [axisMirror, ovalSquare_neg, e₁],
      by simp [axisMirror, e₂]⟩
  refine subset_antisymm (fun q hq => ?_) (union_subset (union_subset (fun q hq => hq.1) ?_) ?_)
  · rcases le_or_gt q.2 (-(101 / 100)) with h | h
    · exact .inl (.inl ⟨hq, h⟩)
    rcases le_or_gt (101 / 100) q.2 with h' | h'
    · exact .inl (.inr ⟨axisMirror q, ⟨hsym q hq, by simpa [axisMirror] using h'⟩,
        axisMirror_axisMirror q⟩)
    obtain ⟨a, b, hab, e₁, e₂⟩ := hq
    have hb : b ^ 2 < (202 / 205) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    refine .inr ⟨?_, abs_le.2 ⟨h.le, h'.le⟩⟩
    have ha : a ≠ 0 := fun e => by rw [e] at hab; nlinarith
    rw [e₁, ovalSquare_eq_of_sq_le hab hb.le, Real.sqrt_sq_eq_abs]
    rcases abs_choice a with e | e <;> rw [e]
    · exact .inr (by rw [mul_div_assoc, div_self ha, mul_one])
    · exact .inl (by rw [mul_div_assoc, div_neg, div_self ha]; ring)
  · rintro _ ⟨q, hq, rfl⟩
    exact hsym q hq.1
  · rintro q ⟨hx, hy⟩
    obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
    have hb2 : (40 / 41 * q.2) ^ 2 ≤ (202 / 205) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    set w := √(1 - (40 / 41 * q.2) ^ 2)
    have hw : 0 < w := Real.sqrt_pos.2 (by nlinarith)
    have hw2 : w ^ 2 = 1 - (40 / 41 * q.2) ^ 2 := Real.sq_sqrt (by nlinarith)
    rcases hx with hx | hx
    · refine ⟨-w, 40 / 41 * q.2, by rw [neg_sq]; linarith, ?_, by ring⟩
      rw [ovalSquare_eq_of_sq_le (a := -w) (by rw [neg_sq]; linarith) hb2, Real.sqrt_sq_eq_abs,
        abs_neg, abs_of_pos hw, mul_neg, neg_div, mul_div_cancel_right₀ _ hw.ne', hx]
      ring
    · refine ⟨w, 40 / 41 * q.2, by linarith, ?_, by ring⟩
      rw [ovalSquare_eq_of_sq_le (a := w) (by linarith) hb2, Real.sqrt_sq hw.le,
        mul_div_cancel_right₀ _ hw.ne', hx]

/-- The parts of the oval and the net sorted by their levels. -/
lemma union_rearrange {α : Type*} (U C V C' L L' M N : Set α) :
    C ∪ C' ∪ N ∪ (U ∪ V ∪ (L ∪ L' ∪ M)) = U ∪ (L ∪ C) ∪ (V ∪ (L' ∪ C')) ∪ (M ∪ N) := by
  ac_rfl

/-- A small cap laid into a tangle below the band. -/
lemma isPlanarTangle_insertCap {m : ℕ} {z : Fin (m + 2) → ℝ} (hz : StrictMono z) (p : Fin (m + 1))
    {lo : ℝ} (hlo : lo < -(103 / 100)) {U : Set (ℝ × ℝ)} {P : PlanarMatching 0 m}
    (hU : IsPlanarTangle Fin.elim0 (z ∘ PlanarMatching.skipEquiv p ∘ inr) lo (-(103 / 100)) U P 0)
    {c X : ℝ} (hX : 0 < X) (h₀ : z p.castSucc = c - X) (h₁ : z p.succ = c + X) :
    IsPlanarTangle Fin.elim0 z lo (-(101 / 100))
      (U ∪ (legSegments (z ∘ PlanarMatching.skipEquiv p ∘ inr) (-(103 / 100)) (-(101 / 100)) ∪
        lowerArc c X)) (P.comp (cupAt p)) 0 := by
  obtain ⟨hC, hCc, hCx, hC0, hC1, hCb⟩ := lowerArc_spec (c := c) hX
  rw [← h₀, ← h₁] at hCb
  rw [← h₀] at hC0
  rw [← h₁] at hC1
  have h := hU.stack hlo (by norm_num)
    (hz.injective.comp ((PlanarMatching.skipEquiv p).injective.comp inr_injective))
    (isPlanarTangle_cupBand hz p (by norm_num) hC hCc (fun q hq => by
      rw [h₀, h₁]; exact hCx q hq) hC0 hC1 hCb)
  rwa [(PlanarMatching.comp_cupAt P p).2, zero_add, zero_add] at h

variable {g : ℕ} {R : Type*} [CommRing R] {A : Rˣ} {δ : R} {a : Fin g → ℕ} {i : Fin g} {m : ℕ}
  {p : Fin (m + 1)} {T : Module.End R (bhmvStateSpace R A [g])}
  (hA : δ = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
  (hT : (longitudeKind (genera := [g]) 0
    (⟨i, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds T)
  (hm : petalSize a = m) (hn : petalSize (update a i (a i + 1)) = m + 2)
  (hp : (p : ℕ) = rowOffset a i + a i)

include hA hT hp in
/-- **The longitude as a strand**, on a matching. -/
theorem apply_petalVector_diagram_of_adds (D : PlanarMatching 0 m) :
    T (bhmvStateSpace.vector R A (exists_link_petalNet a (D.cast rfl hm.symm)).choose) =
      Submodule.Quotient.mk (petalVector A δ (update a i (a i + 1))
        (TL.castHom rfl hn.symm (TL.diagram δ (D.comp (cupAt p))))) := by
  set a' := update a i (a i + 1) with ha'
  set x : Fin m → ℝ := petalRow a ∘ Fin.cast hm.symm with hx
  set z : Fin (m + 2) → ℝ := petalRow a' ∘ Fin.cast hn.symm with hz
  set y : Fin m → ℝ := z ∘ PlanarMatching.skipEquiv p ∘ inr with hy
  set c : ℝ := 3 * ((i : ℝ) + 1) with hc
  have hai : a' i = a i + 1 := update_self ..
  set X : ℝ := legX a' i true ⟨0, by omega⟩ - c with hX
  have hzplace : ∀ (r : Fin (m + 2)) (j : Fin g) (t : Bool) (v : Fin (a' j)),
      r = Fin.cast hn (petalPlace a' j t v) → z r = legX a' j t v := fun r j t v e => by
    subst e
    simp [hz]
  have hz₁ : z p.succ = c + X := by
    rw [show p.succ = PlanarMatching.skipEquiv p (inl 1) from Fin.ext (by simp),
      hzplace _ _ _ _ (PlanarMatching.skip_petalPlace_ends hn hp 1)]
    simp [hX]
  have hz₀ : z p.castSucc = c - X := by
    rw [show p.castSucc = PlanarMatching.skipEquiv p (inl 0) from Fin.ext (by simp),
      hzplace _ _ _ _ (PlanarMatching.skip_petalPlace_ends hn hp 0)]
    show legX a' i false ⟨a i, by omega⟩ = c - X
    have h := legX_add_legX a' i ⟨a i, by omega⟩
    simp only [show (⟨a i, by omega⟩ : Fin (a' i)).rev = ⟨0, by omega⟩ from
      Fin.ext (by simp [Fin.val_rev, hai])] at h
    simp only [hX]
    rw [hc]
    simp only [petalCentre] at h
    linarith
  have hXb : 21 / 20 < X ∧ X < 6 / 5 := by
    have h := (legX_mem a' i ⟨0, by omega⟩).2
    simp only [petalCentre, mem_Ioo] at h
    constructor <;> simp only [hX, hc] <;> linarith
  have hyplace : ∀ j t (v : Fin (a j)), y (Fin.cast hm (petalPlace a j t v)) =
      legX a' j t ⟨_, PlanarMatching.grownNumber_lt j t v⟩ := fun j t v => by
    rw [hy]
    exact hzplace _ _ _ _ (PlanarMatching.skip_petalPlace hm hn hp j t v)
  have hxm : StrictMono x := (strictMono_petalRow a).comp fun _ _ h => h
  have hzm : StrictMono z := (strictMono_petalRow a').comp fun _ _ h => h
  have hym : StrictMono y := hzm.comp fun u u' h => by
    simp only [Function.comp_apply, Fin.lt_def, PlanarMatching.skipEquiv_inr] at h ⊢
    split_ifs <;> omega
  have hclear : ∀ (b : Fin g → ℕ) (r : Fin (petalSize b)), IsClearAt g (petalRow b r) := fun b r =>
    isClearAt_of_mem_bundleInterval (legX_mem_bundleInterval b _ _ _)
  -- the legs of the row beside the box round the new strand
  set X' : ℝ := X + 3 / 20 / (a' i + 1) with hX'
  have hyfar : ∀ r, X' ≤ |y r - c| := by
    intro r
    obtain ⟨r, rfl⟩ : ∃ r', Fin.cast hm r' = r := ⟨Fin.cast hm.symm r, by simp⟩
    obtain ⟨j, t, v, rfl⟩ := PlanarMatching.exists_petalPlace a r
    rw [hyplace]
    have hstep : 3 / 20 / ((a' i : ℝ) + 1) ≤ 3 / 20 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg (a' i) : (0 : ℝ) ≤ a' i)]
    rcases eq_or_ne j i with rfl | hj
    · have key : ∀ w : Fin (a' j), 1 ≤ (w : ℕ) → X' ≤ legX a' j true w - c := fun w hw => by
        simp only [hX', hX, legX, legPos]
        have : (1 : ℝ) ≤ (w : ℕ) := by exact_mod_cast hw
        field_simp
        ring_nf
        nlinarith
      have hv := v.isLt
      cases t
      · have h := legX_add_legX a' j ⟨_, PlanarMatching.grownNumber_lt j false v⟩
        have hk := key (Fin.rev ⟨_, PlanarMatching.grownNumber_lt j false v⟩) (by
          simp [Fin.val_rev, PlanarMatching.grownNumber, hai]; omega)
        simp only [petalCentre] at h
        rw [hc] at hk ⊢
        exact le_abs.2 (.inr (by linarith))
      · exact le_abs.2 (.inl (key _ (by simp [PlanarMatching.grownNumber])))
    · have h := legX_mem a' j ⟨_, PlanarMatching.grownNumber_lt j t v⟩
      have h3 : 3 ≤ |petalCentre j - c| := by
        rcases lt_or_gt_of_ne hj with h | h
        · exact le_abs.2 (.inr (by linarith
              [petalCentre_add_three_le h, hc, show petalCentre i = c from rfl]))
        · exact le_abs.2 (.inl (by linarith
              [petalCentre_add_three_le h, hc, show petalCentre i = c from rfl]))
      have h' : |legX a' j t ⟨_, PlanarMatching.grownNumber_lt j t v⟩ - petalCentre j| ≤ 6 / 5 := by
        cases t
        · exact abs_le.2 ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
        · exact abs_le.2 ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
      have := abs_sub_le (petalCentre j) (legX a' j t ⟨_, PlanarMatching.grownNumber_lt j t v⟩) c
      rw [abs_sub_comm (petalCentre j) (legX _ _ _ _)] at this
      linarith [hXb.2]
  -- the link of the row pressed onto these legs
  obtain ⟨ξ, hξ, hξ', hξx⟩ : ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧ (∀ t, 0 < deriv ξ t) ∧
      ∀ r, ξ (x r) = y r := by
    clear_value x y
    rcases m with _ | m
    · exact ⟨id, contDiff_id, fun _ => by simp, fun r => r.elim0⟩
    · exact exists_increasing_through m x y hxm hym
  have hseg : ∀ r, ∀ t ∈ uIcc (x r) (ξ (x r)), IsClearAt g t := fun r => by
    rw [hξx]
    obtain ⟨r, rfl⟩ : ∃ r', Fin.cast hm r' = r := ⟨Fin.cast hm.symm r, by simp⟩
    obtain ⟨j, t, v, rfl⟩ := PlanarMatching.exists_petalPlace a r
    rw [hyplace, hx, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq, petalRow_place]
    exact isClearAt_uIcc (legX_mem_bundleInterval a j t v) (legX_mem_bundleInterval a' j t _)
  set E := (petalNest a).cast rfl hm with hE
  have hL := (exists_link_petalNet a (D.cast rfl hm.symm)).choose_spec.trans
    (congrArg (fun S => framed (𝓡 3) (slabMap id) '' planarLift S) (petalNet_cast hm D))
  obtain ⟨K, hK, hKs⟩ := exists_squashed (fun r => hclear a _) hξ hξ' hseg hL
  set F : ℝ × ℝ → ℝ × ℝ := fun q => (ξ q.1, q.2)
  set U₀ := F '' capsBelow (lowLevel m) x D with hU₀
  set V₀ := F '' capsBelow (highLevel m) x E with hV₀
  have hFS : F '' (capsBelow (lowLevel m) x D ∪ axisMirror '' capsBelow (highLevel m) x E ∪
      legSegments x (-(103 / 100)) (103 / 100)) =
      U₀ ∪ axisMirror '' V₀ ∪ legSegments y (-(103 / 100)) (103 / 100) := by
    rw [image_union, image_union, hU₀, hV₀, image_image axisMirror, image_image F axisMirror]
    congr 1
    ext q
    constructor
    · rintro ⟨q, ⟨hq, r, hr⟩, rfl⟩
      exact ⟨hq, r, by simp [F, hr, hξx]⟩
    · rintro ⟨hq, r, hr⟩
      exact ⟨(x r, q.2), ⟨hq, r, rfl⟩, Prod.ext (by simp [F, hξx, hr]) rfl⟩
  replace hKs : (inSpace K).support = framed (𝓡 3) (slabMap id) '' planarLift
      (F '' (capsBelow (lowLevel m) x D ∪ axisMirror '' capsBelow (highLevel m) x E ∪
        legSegments x (-(103 / 100)) (103 / 100))) := hKs
  rw [hFS] at hKs
  set S := U₀ ∪ axisMirror '' V₀ ∪ legSegments y (-(103 / 100)) (103 / 100) with hS
  have hcaps : ∀ {h : ℝ → ℝ} {G : PlanarMatching 0 m}, IsCapLevel m h →
      ∀ q ∈ F '' capsBelow h x G, 0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧
        q.2 ∈ Ioc (-(3 / 2) : ℝ) (-(103 / 100)) := by
    rintro h G hh _ ⟨q, hq, rfl⟩
    obtain ⟨r, H, e, hH, ⟨hX₁, hX₂⟩, -, -⟩ := mem_capsBelow hq
    have hξm := (strictMono_of_deriv_pos hξ').monotone
    have hb : ∀ r, 0 < ξ (x r) ∧ ξ (x r) < 3 * g + 6 / 5 := fun r =>
      let h := hseg r _ right_mem_uIcc; ⟨h.1, h.2.1⟩
    refine ⟨lt_of_lt_of_le ?_ (hξm hX₁), lt_of_le_of_lt (hξm hX₂) ?_, ?_⟩
    · rcases min_choice (x r) (x (PlanarMatching.rowMap G r)) with h | h <;> rw [h] <;>
        exact (hb _).1
    · rcases max_choice (x r) (x (PlanarMatching.rowMap G r)) with h | h <;> rw [h] <;>
        exact (hb _).2
    · exact (show (F q).2 = q.2 from rfl) ▸ e ▸ hh.level_mem hH
  have hSfar : ∀ q ∈ S, X' ≤ |q.1 - c| ∨ 103 / 100 ≤ |q.2| := by
    rintro q ((hq | ⟨q, hq, rfl⟩) | ⟨-, r, hr⟩)
    · exact .inr (le_abs.2 (.inr (by linarith [(hcaps (isCapLevel_lowLevel m) q hq).2.2.2])))
    · exact .inr (le_abs.2 (.inl (by
        simp only [axisMirror]; linarith [(hcaps (isCapLevel_highLevel m) q hq).2.2.2])))
    · exact .inl (hr ▸ hyfar r)
  -- the operator puts the longitude above it
  obtain ⟨L, hLs, hTK⟩ := hT K
    (circleShape (0 : Fin [g].length) (⟨i, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)]) (3 / 4))
    ⟨3 / 4, by norm_num, rfl⟩ fun q hq _ => by
      rw [FramedLink.image, hKs, proj_image_framed_planarLift] at hq
      obtain ⟨q', -, rfl⟩ := hq
      simp [circleShape]
      norm_num
  obtain ⟨L', hiso, hL'⟩ := exists_straightened i hXb.1.le (X' := X')
    (by simp only [hX']; linarith [show (0 : ℝ) < 3 / 20 / ((a' i : ℝ) + 1) by positivity])
    hXb.2.le hSfar (L := L) (by
      rw [hLs, hKs, LoopKind.support]
      congr 1
      show tangentMap (𝓡 3) (𝓡 3) id '' _ = _
      rw [tangentMap_id, image_id]
      refine congrArg _ (Set.ext fun q => ?_)
      simp [Skein.LoopShape.curve, circleShape, holeX])
  -- both are banded
  have hl := isCapLevel_lowLevel m
  have hh := isCapLevel_highLevel m
  have hFc : Continuous F := (hξ.continuous.comp continuous_fst).prodMk continuous_snd
  have hFi : Function.Injective F := fun u v e =>
    Prod.ext ((strictMono_of_deriv_pos hξ').injective (congrArg Prod.fst e :))
        (congrArg Prod.snd e :)
  have hn0 : (1 : ℝ) < 5 * m + 4 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have himg : ∀ {h : ℝ → ℝ} (G : PlanarMatching 0 m), IsCapLevel m h →
      IsPlanarTangle Fin.elim0 y (h (-(5 * m + 4))) (-(103 / 100)) (F '' capsBelow h x G) G 0 :=
    fun G hh => by
      have h := (isPlanarTangle_capsBelow hh.continuous hh.strictMono hxm G).image hFc hFi
        (x' := Fin.elim0) (fun i => i.elim0) (fun i => rfl) (fun q hq => ⟨hq, id, id⟩)
      rw [hh.at_neg_one] at h
      rwa [funext hξx] at h
  have hlo : ∀ {h : ℝ → ℝ}, IsCapLevel m h → h (-(5 * m + 4)) < -(103 / 100) := fun hh =>
    hh.at_neg_one ▸ hh.strictMono (by linarith)
  have hU := isPlanarTangle_insertCap hzm p (hlo hl) (himg D hl) (by linarith [hXb.1]) hz₀ hz₁
  have hV := IsPlanarTangle.axisMirror
    (isPlanarTangle_insertCap hzm p (hlo hh) (himg E hh) (by linarith [hXb.1]) hz₀ hz₁)
  rw [neg_neg, hE, PlanarMatching.petalNest_comp_cupAt hm hn hp] at hV
  obtain ⟨N, hN⟩ := exists_link_petalNet a' ((D.comp (cupAt p)).cast rfl hn.symm)
  have hN' := hN
  rw [petalNet_cast hn] at hN'
  obtain ⟨N₁, j₁, c₁⟩ := exists_banded (g := g) hzm (fun r => hclear a' _) (ξ := id) contDiff_id
    (fun _ => by simp)
    (fun r t ht => by rw [id_eq, uIcc_self, mem_singleton_iff] at ht; exact ht ▸ hclear a' _) hN'
  have hbd : IsBandedNet z (D.comp (cupAt p)) ((petalNest a').cast rfl hn).reflect 0 0 L' := by
    refine ⟨_, _, _, _, hU, hV, fun q hq => ?_, hL'.trans (congrArg _ (congrArg _ ?_))⟩
    · have hleg : ∀ q : ℝ × ℝ, ((∃ r, q.1 = y r) ∨ q.1 ∈ Icc (c - X) (c + X)) → |q.2| ≤ 103 / 100 →
          0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧ |q.2| < 8 / 5 := by
        intro q hq h2
        have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        rcases hq with ⟨r, hr⟩ | ⟨h₁, h₂⟩
        · have := hclear a' (Fin.cast hn.symm (PlanarMatching.skipEquiv p (inr r)))
          exact ⟨hr ▸ this.1, hr ▸ this.2.1, by linarith⟩
        · refine ⟨?_, ?_, by linarith⟩ <;> simp only [hc] at h₁ h₂ <;> linarith [hXb.2]
      have harc := (lowerArc_spec (c := c) (by linarith [hXb.1] : 0 < X)).2.2.1
      rcases hq with (hq | ⟨ht, r, hr⟩ | hq) | ⟨q, (hq | ⟨ht, r, hr⟩ | hq), rfl⟩
      · obtain ⟨h₁, h₂, h₃⟩ := hcaps hl q hq
        exact ⟨h₁, h₂, abs_lt.2 ⟨by linarith [h₃.1], by linarith [h₃.2]⟩⟩
      · exact hleg q (.inl ⟨r, hr⟩) (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩)
      · exact hleg q (.inr (harc q hq).1)
          (abs_le.2 ⟨(harc q hq).2.1.le, by linarith [(harc q hq).2.2]⟩)
      · obtain ⟨h₁, h₂, h₃⟩ := hcaps hh q hq
        exact ⟨h₁, h₂, (abs_neg q.2).trans_lt (abs_lt.2
          ⟨by linarith [h₃.1], by linarith [h₃.2]⟩)⟩
      · exact hleg _ (.inl ⟨r, hr⟩) (by
          simp only [axisMirror, abs_neg]; exact abs_le.2 ⟨ht.1, by linarith [ht.2]⟩)
      · exact hleg _ (.inr (harc q hq).1) (by
          simp only [axisMirror, abs_neg]
          exact abs_le.2 ⟨(harc q hq).2.1.le, by linarith [(harc q hq).2.2]⟩)
    · have hlegs : legSegments y (-(103 / 100)) (103 / 100) = legSegments y (-(103 / 100))
          (-(101 / 100)) ∪ axisMirror '' legSegments y (-(103 / 100)) (-(101 / 100)) ∪
          middleLegs y := by
        ext q
        constructor
        · rintro ⟨⟨h₁, h₂⟩, hr⟩
          rcases le_or_gt q.2 (-(101 / 100)) with h | h
          · exact .inl (.inl ⟨⟨h₁, h⟩, hr⟩)
          rcases le_or_gt q.2 (101 / 100) with h' | h'
          · exact .inr ⟨hr, abs_le.2 ⟨h.le, h'⟩⟩
          · exact .inl (.inr ⟨axisMirror q, ⟨⟨neg_le_neg h₂, neg_le_neg h'.le⟩, hr⟩,
              axisMirror_axisMirror q⟩)
        · rintro ((⟨⟨h₁, h₂⟩, hr⟩ | ⟨q, ⟨⟨h₁, h₂⟩, hr⟩, rfl⟩) | ⟨hr, h⟩)
          · exact ⟨⟨h₁, by linarith⟩, hr⟩
          · exact ⟨⟨by simp only [axisMirror]; linarith, by simp only [axisMirror]; linarith⟩, hr⟩
          · exact ⟨⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩, hr⟩
      have hmid : middleLegs z = middleLegs y ∪
          {q | (q.1 = c - X ∨ q.1 = c + X) ∧ |q.2| ≤ 101 / 100} := by
        ext q
        constructor
        · rintro ⟨⟨r, hr⟩, h⟩
          obtain ⟨r, rfl⟩ := (PlanarMatching.skipEquiv p).surjective r
          rcases r with e | r
          · refine .inr ⟨?_, h⟩
            fin_cases e
            · exact .inl (hr.trans ((congrArg z (Fin.ext (by simp))).trans hz₀))
            · exact .inr (hr.trans ((congrArg z (Fin.ext (by simp))).trans hz₁))
          · exact .inl ⟨⟨r, hr⟩, h⟩
        · rintro (⟨⟨r, hr⟩, h⟩ | ⟨hr | hr, h⟩)
          exacts [⟨⟨_, hr⟩, h⟩, ⟨⟨_, hr.trans hz₀.symm⟩, h⟩, ⟨⟨_, hr.trans hz₁.symm⟩, h⟩]
      rw [hS, hlegs, hmid, straightOval_eq, image_union, image_union]
      exact union_rearrange _ _ _ _ _ _ _ _
  have e₁ := hbd.pow_smul_mk_eq (A := A) hA hzm.injective c₁
  simp only [add_zero, pow_zero, one_smul] at e₁
  rw [show bhmvStateSpace.vector R A (exists_link_petalNet a (D.cast rfl hm.symm)).choose =
      bhmvStateSpace.vector R A K from
      congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic hK), hTK,
    TL.castHom_diagram, petalVector_diagram hN]
  refine congrArg Submodule.Quotient.mk ?_
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, e₁, ← SkeinModule.mk_eq_mk_of_isIsotopic j₁]

include hA hT hp in
/-- **The longitude as a strand.** An operator adding the longitudes round a hole inserts an
innermost strand in its petal. -/
theorem apply_petalVector_of_adds (f : TLCat.of δ 0 ⟶ TLCat.of δ m) :
    T (Submodule.mkQ _ (petalVector A δ a (TL.castHom rfl hm.symm f))) =
      Submodule.mkQ _ (petalVector A δ (update a i (a i + 1))
        (TL.castHom rfl hn.symm (f ≫ TL.diagram δ (cupAt p)))) := by
  suffices h : T ∘ₗ (Submodule.mkQ _).comp ((petalVector A δ a).comp (TL.castHom rfl hm.symm)) =
      (Submodule.mkQ _).comp ((petalVector A δ (update a i (a i + 1))).comp
        ((TL.castHom rfl hn.symm).comp (Linear.rightComp R (TLCat.of δ 0)
          (TL.diagram δ (cupAt p))))) from LinearMap.congr_fun h f
  refine (TL.basis δ 0 m).ext fun D => ?_
  simp only [LinearMap.comp_apply, Linear.rightComp_apply, TL.basis_apply, TL.diagram_comp,
    (PlanarMatching.comp_cupAt D p).2, pow_zero, one_smul, Submodule.mkQ_apply]
  rw [TL.castHom_diagram rfl hm.symm, petalVector_diagram
    (exists_link_petalNet a (D.cast rfl hm.symm)).choose_spec]
  exact apply_petalVector_diagram_of_adds hA hT hm hn hp D

end BHMVPlanar

namespace BHMVPlanar

variable {K : Type*} [Field K] {A : Kˣ} {δ : K} {g : ℕ}

/-- An operator adding the longitudes round a hole inserts an innermost strand in the vectors of
rows. -/
theorem apply_rowVector_of_adds (hA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {i : Fin g} {T : Module.End K (bhmvStateSpace K A [g])}
    (hT : (longitudeKind (genera := [g]) 0
      (⟨i, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds T)
    (b : Fin g → ℕ) (x : TL.StableTangle δ) :
    T (rowVector A hδ b x) = rowVector A hδ (update b i (b i + 1))
      ((TL.stableStrands δ).sh (rowOffset b i + b i) (TL.stableStrands δ).cup * x) := by
  obtain ⟨m, hm⟩ : ∃ m, petalSize b = m := ⟨_, rfl⟩
  have h₁ := StrandShift.rowOffset_update_of_lt b i (b i + 1) (n := g) i.isLt
  have h₃ := StrandShift.petalSize_eq_rowOffset b
  have h₄ := StrandShift.petalSize_eq_rowOffset (update b i (b i + 1))
  have h₅ := StrandShift.rowOffset_add_two_mul_le b i
  have hn : petalSize (update b i (b i + 1)) = m + 2 := by omega
  have hP : rowOffset b i + b i < m + 1 := by omega
  have hL : ∀ {N M : ℕ} (e : N = M) (z : TL.StableTangle δ),
      TL.stableClose hδ M z = TL.castHom rfl e (TL.stableClose hδ N z) := by
    rintro N M rfl z
    rw [TL.castHom_rfl]
  simp only [rowVector, LinearMap.comp_apply, hL hn.symm, hL hm.symm,
    TL.stableClose_sh_cup_mul hδ hP]
  exact apply_petalVector_of_adds hA hT hm hn rfl _

/-- An operator adding the longitudes round hole `i + 1` inserts an innermost strand in petal `i`
of the vectors of a coloured point. -/
theorem apply_sliceVector_of_adds (hA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {j : ℕ} (hj : Even j) {i : Fin g} {T : Module.End K (bhmvStateSpace K A [g + 1])}
    (hT : (longitudeKind (genera := [g + 1]) 0
      (⟨i.succ, by simp⟩ : Fin [g + 1][((0 : Fin [g + 1].length) : ℕ)])).Adds T)
    (a : Fin g → ℕ) (x : TL.StableTangle δ) :
    T (sliceVector A hδ j a x) = sliceVector A hδ j (update a i (a i + 1))
      ((TL.stableStrands δ).sh (j + rowOffset a i + a i) (TL.stableStrands δ).cup * x) := by
  simp only [sliceVector, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
  rw [apply_rowVector_of_adds hA hδ hT,
    StrandShift.projection_comm _ _ _ (show j ≤ j + rowOffset a i + a i by omega), mul_assoc,
    rowOffset_cons_half_succ hj, ← update_cons_half, Fin.cons_succ]

end BHMVPlanar

end Canon

end
