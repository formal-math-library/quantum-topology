import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableTangle
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.NetLift
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalCapSlide

/-!
# Turns that slide over the holes of petals

The vector of a row of petals turned back by a cup in one bundle is that of the row with two
strands fewer at that petal, closed by a cap at the mirrored neighbours in the other bundle. The
cup is lifted through the band of the holes, and the cup that it leaves above is lowered.

## Main results

* `Canon.BHMVPlanar.petalVector_slide`
-/

noncomputable section

open Set Function Sum CategoryTheory
open Canon.PlanarMatching (petalSize petalNest petalPlace cupAt capAt)
open Canon.StrandShift (rowOffset)
open Canon.Skein.LineKink (framed)
open Canon.Skein.Encircling (planarLift)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- The positions of one bundle of a petal. -/
def bundleInterval (j : Fin g) (t : Bool) : Set ℝ :=
  if t then Ioo (petalCentre j + 21 / 20) (petalCentre j + 6 / 5)
  else Ioo (petalCentre j - 6 / 5) (petalCentre j - 21 / 20)

lemma legX_mem_bundleInterval (a : Fin g → ℕ) (j : Fin g) (t : Bool) (v : Fin (a j)) :
    legX a j t v ∈ bundleInterval j t := by
  cases t
  · simpa [bundleInterval] using (legX_mem a j v).1
  · simpa [bundleInterval] using (legX_mem a j v).2

lemma isClearAt_of_mem_bundleInterval {j : Fin g} {t : Bool} {x : ℝ}
    (h : x ∈ bundleInterval j t) : IsClearAt g x := by
  have hx : 21 / 20 < |x - petalCentre j| ∧ |x - petalCentre j| < 6 / 5 := by
    cases t <;> simp only [bundleInterval, Bool.false_eq_true, if_false, if_true, mem_Ioo] at h
    · rw [abs_of_neg (by linarith)]; constructor <;> linarith
    · rw [abs_of_pos (by linarith)]; constructor <;> linarith
  have hb := abs_lt.1 hx.2
  have hj : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hc : petalCentre j = 3 * ((j : ℝ) + 1) := rfl
  refine ⟨by linarith [hb.1], by linarith [hb.2], fun k => ?_⟩
  rcases eq_or_ne k j with rfl | hk
  · exact hx.1
  · by_contra! h'
    exact hk (eq_of_abs_sub_petalCentre_lt (by linarith) (by linarith [hx.2] :
      |x - petalCentre j| < 3 / 2))

lemma isClearAt_uIcc {j : Fin g} {t : Bool} {x y : ℝ} (hx : x ∈ bundleInterval j t)
    (hy : y ∈ bundleInterval j t) : ∀ z ∈ uIcc x y, IsClearAt g z := fun z hz => by
  refine isClearAt_of_mem_bundleInterval (j := j) (t := t) ?_
  cases t <;> simp only [bundleInterval, Bool.false_eq_true, if_false, if_true] at hx hy ⊢ <;>
    exact ordConnected_Ioo.uIcc_subset hx hy hz

/-- The net of petals as a net over a row. -/
lemma petalNet_cast {a : Fin g → ℕ} {n : ℕ} (h : petalSize a = n) (G : PlanarMatching 0 n) :
    petalNet a (G.cast rfl h.symm) =
      rowNet (petalRow a ∘ Fin.cast h.symm) G ((petalNest a).cast rfl h) := by
  subst h
  rfl

variable {R : Type*} [CommRing R] {A : Rˣ} {δ : R}
  {a : Fin g → ℕ} {i : Fin g} {s : Bool} {c k m : ℕ} {p : Fin (m + 2 + 1)} {q : Fin (m + 1)}
  (hA : δ = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
  (ha : a i = c + 2) (hk : k ≤ c) (hn : petalSize a = m + 2 + 2)
  (hm : petalSize (update a i c) = m)
  (hp : (p : ℕ) = rowOffset a i + (if s then c + 2 else 0) + k)
  (hq : (q : ℕ) = rowOffset a i + (if s then 0 else c) + (c - k))

include hA ha hk hp hq in
/-- The slide, on a matching. -/
theorem petalVector_slide_diagram (D : PlanarMatching 0 (m + 2)) :
    petalVector A δ a (TL.castHom rfl hn.symm (TL.diagram δ (D.comp (cupAt p)))) =
      δ ^ PlanarMatching.loopCount D (capAt q) • petalVector A δ (update a i c)
        (TL.castHom rfl hm.symm (TL.diagram δ (D.comp (capAt q)))) := by
  set a' := update a i c with ha'
  set x : Fin (m + 2 + 2) → ℝ := petalRow a ∘ Fin.cast hn.symm with hx
  set y : Fin (m + 2) → ℝ := x ∘ PlanarMatching.skipEquiv p ∘ inr with hy
  set z : Fin m → ℝ := y ∘ PlanarMatching.skipEquiv q ∘ inr with hz
  set x' : Fin m → ℝ := petalRow a' ∘ Fin.cast hm.symm with hx'
  have hxm : StrictMono x := (strictMono_petalRow a).comp fun _ _ h => h
  have hskip : ∀ {n : ℕ} (r : Fin (n + 1)), StrictMono fun u : Fin n => PlanarMatching.skipEquiv
      r (inr u) :=
    fun r u u' h => by
      simp only [Fin.lt_def, PlanarMatching.skipEquiv_inr] at h ⊢
      split_ifs <;> omega
  have hym : StrictMono y := hxm.comp (hskip p)
  have hclear : ∀ (b : Fin g → ℕ) (r : Fin (petalSize b)), IsClearAt g (petalRow b r) := fun b r =>
    isClearAt_of_mem_bundleInterval (legX_mem_bundleInterval b _ _ _)
  have hxc : ∀ r, IsClearAt g (x r) := fun r => hclear a _
  have hyc : ∀ r, IsClearAt g (y r) := fun r => hxc _
  have hgap : ∀ (t : Bool) {n : ℕ} (w : Fin (n + 1) → ℝ) (r : Fin n) (v : ℕ) (hv : v + 1 < a i),
      w r.castSucc = legX a i t ⟨v, by omega⟩ → w r.succ = legX a i t ⟨v + 1, hv⟩ →
      ∀ u ∈ Icc (w r.castSucc) (w r.succ), IsClearAt g u := fun t n w r v hv e₁ e₂ u hu => by
    rw [e₁, e₂] at hu
    exact isClearAt_uIcc (legX_mem_bundleInterval a i t _) (legX_mem_bundleInterval a i t _) u
      (Icc_subset_uIcc hu)
  have hxplace : ∀ (r : Fin (m + 2 + 2)) (t : Bool) (v : Fin (a i)),
      (r : ℕ) = petalPlace a i t v → x r = legX a i t v := fun r t v e => by
    rw [hx, Function.comp_apply, show Fin.cast hn.symm r = petalPlace a i t v from Fin.ext e,
        petalRow_place]
  have hgap₁ : ∀ u ∈ Icc (x p.castSucc) (x p.succ), IsClearAt g u :=
    hgap s x p k (by omega)
      (hxplace _ _ _ (by cases s <;> simp [StrandShift.val_petalPlace_eq, hp, ha]))
      (hxplace _ _ _ (by cases s <;> simp [StrandShift.val_petalPlace_eq, hp, ha] <;> omega))
  have hgap₂ : ∀ u ∈ Icc (y q.castSucc) (y q.succ), IsClearAt g u :=
    hgap (!s) y q (c - k) (by omega)
      (hxplace _ _ _ (by
        cases s <;> simp [StrandShift.val_petalPlace_eq, hp, hq, ha] <;> (try split_ifs) <;> omega))
      (hxplace _ _ _ (by
        cases s <;> simp [StrandShift.val_petalPlace_eq, hp, hq, ha] <;> (try split_ifs) <;> omega))
  obtain ⟨hB, hB₀⟩ := PlanarMatching.cupAt_comp_petalNest_reflect ha hk hn hm hp hq
  -- the lifted net and the net of the row between
  obtain ⟨L, hL⟩ := exists_link_petalNet a ((D.comp (cupAt p)).cast rfl hn.symm)
  have hL' := hL
  rw [petalNet_cast hn] at hL'
  obtain ⟨L₁, i₁, b₁⟩ := exists_banded_lift hxm hxc p hgap₁ hL'
  rw [hB, hB₀] at b₁
  set B := ((petalNest a').cast rfl hm).comp (cupAt q)
  obtain ⟨M, hM⟩ := exists_link_rowNet hym hyc D B
  obtain ⟨M₁, j₁, c₁⟩ := exists_banded hym hyc (ξ := id) contDiff_id (fun _ => by simp)
    (fun r t ht => by rw [id_eq, uIcc_self, mem_singleton_iff] at ht; exact ht ▸ hyc r) hM
  obtain ⟨M₂, j₂, c₂⟩ := exists_banded_lower hym hyc q hgap₂ hM
  -- the smaller petals moved onto the remaining legs
  obtain ⟨N, hN⟩ := exists_link_petalNet a' ((D.comp (capAt q)).cast rfl hm.symm)
  have hN' := hN
  rw [petalNet_cast hm] at hN'
  have hx'm : StrictMono x' := (strictMono_petalRow a').comp fun _ _ h => h
  have hzm : StrictMono z := hym.comp (hskip q)
  obtain ⟨ξ, hξ, hξ', hξx⟩ : ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧ (∀ t, 0 < deriv ξ t) ∧
      ∀ r, ξ (x' r) = z r := by
    clear_value x' z
    rcases m with _ | m
    · exact ⟨id, contDiff_id, fun _ => by simp, fun r => r.elim0⟩
    · exact exists_increasing_through m x' z hx'm hzm
  obtain ⟨N₁, l₁, d₁⟩ := exists_banded hx'm (fun r => hclear a' _) hξ hξ' (fun r => by
    rw [hξx]
    obtain ⟨r, rfl⟩ : ∃ r', Fin.cast hm r' = r := ⟨Fin.cast hm.symm r, by simp⟩
    obtain ⟨j, t, v, rfl⟩ := PlanarMatching.exists_petalPlace a' r
    have hzr : z (Fin.cast hm (petalPlace a' j t v)) =
        legX a j t ⟨_, PlanarMatching.slidNumber_lt (s := s) (k := k) ha j t v⟩ := by
      simp only [hz, hy, Function.comp_apply]
      rw [PlanarMatching.skip_skip_petalPlace ha hk hn hm hp hq]
      simp [hx, PlanarMatching.slidPlace]
    rw [hzr, hx', Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq, petalRow_place]
    exact isClearAt_uIcc (legX_mem_bundleInterval a' j t v) (legX_mem_bundleInterval a j t _)) hN'
  rw [show ξ ∘ (petalRow a' ∘ Fin.cast hm.symm) = z from funext hξx] at d₁
  have e₁ := b₁.pow_smul_mk_eq (A := A) hA hym.injective c₁
  have e₂ := c₂.pow_smul_mk_eq (A := A) hA hzm.injective d₁
  simp only [add_zero, pow_zero, one_smul] at e₁ e₂
  rw [TL.castHom_diagram, TL.castHom_diagram, petalVector_diagram hL, petalVector_diagram hN,
    SkeinModule.mk_eq_mk_of_isIsotopic i₁, e₁, ← SkeinModule.mk_eq_mk_of_isIsotopic j₁,
    SkeinModule.mk_eq_mk_of_isIsotopic j₂, e₂, ← SkeinModule.mk_eq_mk_of_isIsotopic l₁]

include hA ha hk hp hq in
/-- **A cup slides over a hole to a cap.** In a row of petals a cup at a pair of neighbours of one
bundle gives the vector of the cap at the mirrored neighbours of the other, with two strands fewer
at that petal. -/
theorem petalVector_slide (f : TLCat.of δ 0 ⟶ TLCat.of δ (m + 2)) :
    petalVector A δ a (TL.castHom rfl hn.symm (f ≫ TL.diagram δ (cupAt p))) =
      petalVector A δ (update a i c) (TL.castHom rfl hm.symm (f ≫ TL.diagram δ (capAt q))) := by
  suffices h : (petalVector A δ a).comp ((TL.castHom rfl hn.symm).comp
        (Linear.rightComp R (TLCat.of δ 0) (TL.diagram δ (cupAt p)))) =
      (petalVector A δ (update a i c)).comp ((TL.castHom rfl hm.symm).comp
        (Linear.rightComp R (TLCat.of δ 0) (TL.diagram δ (capAt q)))) from LinearMap.congr_fun h f
  refine (TL.basis δ 0 (m + 2)).ext fun D => ?_
  simp only [LinearMap.comp_apply, Linear.rightComp_apply, TL.basis_apply, TL.diagram_comp,
    (PlanarMatching.comp_cupAt D p).2, pow_zero, one_smul, map_smul]
  exact petalVector_slide_diagram hA ha hk hn hm hp hq D

end Canon.BHMVPlanar

end
