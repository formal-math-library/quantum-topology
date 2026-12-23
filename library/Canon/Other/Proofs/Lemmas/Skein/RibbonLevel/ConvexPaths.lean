import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClusterWord
import Mathlib.Analysis.Convex.Between

/-!
# Paths of levels inside convex sets of levels

Where all levels of a convex set are levels, straight paths compose, and a path that stays in
convex sets moving with the time has the word of any other such path between straight ones at its
ends.

## Main statements

* `Canon.Skein.RibbonLevel.wordIsotopic_lineMap_trans`: two straight paths make the straight one.
* `Canon.Skein.RibbonLevel.wordIsotopic_levelWord_convex`: a path follows a reference path.
-/

noncomputable section

open Set AffineMap

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  [Fintype ι] {e : ι → TangleEnd κ}

section Straight

variable {U : Set (Level ι)} (hU : Convex ℝ U) (hl : ∀ c ∈ U, IsLevel c) {x y z : Level ι}
include hU hl

/-- The word of a straight path. -/
theorem isLevelWord_lineMap (hx : x ∈ U) (hy : y ∈ U) :
    IsLevelWord e (fun u : ℝ => lineMap x y u) 0 1
      (levelWord (Coupon := Coupon) e (fun u : ℝ => lineMap x y u) 0 1) :=
  isLevelWord_levelWord zero_le_one lineMap_continuous.continuousOn fun _ hu =>
    hl _ (hU.lineMap_mem hx hy hu)

/-- A straight path leads from the ends of one level to those of the other. -/
theorem isPath_lineMap (hx : x ∈ U) (hy : y ∈ U) :
    IsPath (Coupon := Coupon) (levelEnds e x) (levelWord e (fun u : ℝ => lineMap x y u) 0 1)
      (levelEnds e y) := by
  simpa using (isLevelWord_lineMap (Coupon := Coupon) (e := e) hU hl hx hy).isPath

/-- Two straight paths in a row make the straight one. -/
theorem wordIsotopic_lineMap_trans (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    WordIsotopic (Coupon := Coupon) (levelEnds e x) (levelEnds e z)
      (levelWord e (fun u : ℝ => lineMap x y u) 0 1 ++
        levelWord e (fun u : ℝ => lineMap y z u) 0 1)
      (levelWord e (fun u : ℝ => lineMap x z u) 0 1) := by
  set H : ℝ × ℝ → Level ι := fun p => lineMap (lineMap x y p.1) z p.2
  have hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := by
    simp only [H, lineMap_apply_module]
    fun_prop
  have hlev : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (H p) := fun p hp =>
    hl _ (hU.lineMap_mem (hU.lineMap_mem hx hy hp.1) hz hp.2)
  have ht : IsLevelWord e (fun s : ℝ => H (s, 1)) 0 1
      (levelWord (Coupon := Coupon) e (fun _ : ℝ => z) 0 1) := by
    simpa [H] using isLevelWord_levelWord (Coupon := Coupon) (e := e) (zero_le_one (α := ℝ))
      (γ := fun _ => z) continuousOn_const fun _ _ => hl z hz
  have sq := wordIsotopic_square (Coupon := Coupon) (e := e) zero_le_one zero_le_one hH hlev
    (by simpa [H] using isLevelWord_lineMap (e := e) hU hl hx hy)
    (by simpa [H] using isLevelWord_lineMap (e := e) hU hl hy hz)
    (by simpa [H] using isLevelWord_lineMap (e := e) hU hl hx hz) ht
  have hn := (wordIsotopic_nil_of_const (isLevelWord_levelWord (Coupon := Coupon) (e := e)
    (zero_le_one (α := ℝ)) (γ := fun _ => z) continuousOn_const fun _ _ => hl z hz) (hl z hz)
    fun _ _ => rfl).appendLeft (isPath_lineMap (Coupon := Coupon) (e := e) hU hl hx hz)
  simpa [H] using sq.trans (by simpa [H] using hn)

/-- A straight path from a level to itself has the empty word. -/
theorem wordIsotopic_lineMap_self (hx : x ∈ U) :
    WordIsotopic (Coupon := Coupon) (levelEnds e x) (levelEnds e x)
      (levelWord e (fun u : ℝ => lineMap x x u) 0 1) [] := by
  simpa using wordIsotopic_nil_of_const
      (isLevelWord_lineMap (Coupon := Coupon) (e := e) hU hl hx hx)
    (by simpa using hl x hx) (fun u _ => by simp)

/-- Straight paths there and back cancel. -/
theorem wordIsotopic_lineMap_back (hx : x ∈ U) (hy : y ∈ U) :
    WordIsotopic (Coupon := Coupon) (levelEnds e x) (levelEnds e x)
      (levelWord e (fun u : ℝ => lineMap x y u) 0 1 ++
        levelWord e (fun u : ℝ => lineMap y x u) 0 1) [] :=
  (wordIsotopic_lineMap_trans hU hl hx hy hx).trans (wordIsotopic_lineMap_self hU hl hx)

end Straight

/-- A path that at each time is in one convex set of levels with a reference path follows it,
up to straight paths at the two ends. -/
theorem wordIsotopic_levelWord_convex {p q : ℝ} (hpq : p ≤ q) {U : ℝ → Set (Level ι)}
    (hU : ∀ s ∈ Icc p q, Convex ℝ (U s)) (hl : ∀ s ∈ Icc p q, ∀ c ∈ U s, IsLevel c)
    {γ δ : ℝ → Level ι} (hγ : ContinuousOn γ (Icc p q)) (hδ : ContinuousOn δ (Icc p q))
    (hγU : ∀ s ∈ Icc p q, γ s ∈ U s) (hδU : ∀ s ∈ Icc p q, δ s ∈ U s) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ p)) (levelEnds e (γ q))
      (levelWord e γ p q)
      (levelWord e (fun u : ℝ => lineMap (γ p) (δ p) u) 0 1 ++
        (levelWord e δ p q ++ levelWord e (fun u : ℝ => lineMap (δ q) (γ q) u) 0 1)) := by
  set H : ℝ × ℝ → Level ι := fun x => lineMap (γ x.1) (δ x.1) x.2
  have hH : ContinuousOn H (Icc p q ×ˢ Icc 0 1) := by
    simp only [H, lineMap_apply_module]
    exact ((continuousOn_const.sub continuousOn_snd).smul
      (hγ.comp continuousOn_fst fun _ hx => hx.1)).add
      (continuousOn_snd.smul (hδ.comp continuousOn_fst fun _ hx => hx.1))
  have hlev : ∀ x ∈ Icc p q ×ˢ Icc (0 : ℝ) 1, IsLevel (H x) := fun x hx =>
    hl _ hx.1 _ ((hU _ hx.1).lineMap_mem (hγU _ hx.1) (hδU _ hx.1) hx.2)
  have hp := left_mem_Icc.2 hpq
  have hq := right_mem_Icc.2 hpq
  have wγ := isLevelWord_levelWord (Coupon := Coupon) (e := e) hpq hγ
    fun s hs => hl s hs _ (hγU s hs)
  have wδ := isLevelWord_levelWord (Coupon := Coupon) (e := e) hpq hδ
    fun s hs => hl s hs _ (hδU s hs)
  have sq := wordIsotopic_square (Coupon := Coupon) (e := e) hpq zero_le_one hH hlev
    (by simpa [H] using wγ)
    (by simpa [H] using
      isLevelWord_lineMap (e := e) (hU q hq) (hl q hq) (hγU q hq) (hδU q hq))
    (by simpa [H] using
      isLevelWord_lineMap (e := e) (hU p hp) (hl p hp) (hγU p hp) (hδU p hp))
    (by simpa [H] using wδ)
  simp only [H, lineMap_apply_zero, lineMap_apply_one] at sq
  have hb := ((wordIsotopic_lineMap_back (Coupon := Coupon) (e := e) (hU q hq) (hl q hq) (hγU q hq)
    (hδU q hq)).appendLeft wγ.isPath).symm
  have ha := sq.appendRight
    (isPath_lineMap (Coupon := Coupon) (e := e) (hU q hq) (hl q hq) (hδU q hq) (hγU q hq))
  simp only [List.append_nil, List.append_assoc, lineMap_apply_zero, lineMap_apply_one] at hb ha
  exact hb.trans ha

end Canon.Skein.RibbonLevel

end
