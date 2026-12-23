import Canon.Other.Proofs.Lemmas.Manifold.InjectiveImmersion
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Turning the space above a slit annulus

Above the height `h` the plane is turned in the annulus about a hole, below it nothing moves. Off
the closed annulus at that height this is a diffeomorphism, the turn by whole turns of the space
cut along a slit.

## Main definitions

* `Canon.BHMVPlanar.slitTurn`, `Canon.BHMVPlanar.slitCompl`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open StandardSurface (turn sqDist innerRadius outerRadius radius_lt sqDist_turn turn_neg_turn
  turn_eq_self contDiff_turn)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The turn of the plane about the hole `k` above the height `h`. -/
def slitTurn (k : ℕ) (h : ℝ) (n : ℤ) (q : E3) : E3 :=
  if h < q 2 then !₂[(turn k (k + 1) n (q 0, q 1)).1, (turn k (k + 1) n (q 0, q 1)).2, q 2] else q

/-- Space without the closed annulus about the hole `k` at the height `h`. -/
def slitCompl (k : ℕ) (h : ℝ) : TopologicalSpace.Opens E3 where
  carrier := {q | q 2 ≠ h ∨ sqDist k (k + 1) (q 0, q 1) < innerRadius k (k + 1) ^ 2 ∨
    outerRadius k (k + 1) ^ 2 < sqDist k (k + 1) (q 0, q 1)}
  is_open' := by
    have hd : Continuous fun q : E3 => sqDist k (k + 1) (q 0, q 1) := by
      unfold StandardSurface.sqDist; fun_prop
    exact (isOpen_ne_fun (by fun_prop) continuous_const).union
      ((isOpen_lt hd continuous_const).union (isOpen_lt continuous_const hd))

variable {k : ℕ} {h : ℝ} {n : ℤ}

/-- The turn keeps the height. -/
@[simp] lemma slitTurn_apply_two (q : E3) : slitTurn k h n q 2 = q 2 := by
  simp only [slitTurn]; split_ifs <;> simp

/-- The turn keeps the distance from the axis of the hole. -/
lemma sqDist_slitTurn (q : E3) : sqDist k (k + 1) (slitTurn k h n q 0, slitTurn k h n q 1) =
    sqDist k (k + 1) (q 0, q 1) := by
  simp only [slitTurn]
  split_ifs
  · simpa using sqDist_turn (i := k) (j := k + 1) n (q 0, q 1)
  · rfl

/-- Below the height nothing moves. -/
lemma slitTurn_of_le {q : E3} (hq : q 2 ≤ h) : slitTurn k h n q = q := if_neg hq.not_gt

/-- Off the open annulus nothing moves. -/
lemma slitTurn_eq_self {q : E3}
    (hq : sqDist k (k + 1) (q 0, q 1) ≤ innerRadius k (k + 1) ^ 2 ∨
      outerRadius k (k + 1) ^ 2 ≤ sqDist k (k + 1) (q 0, q 1)) : slitTurn k h n q = q := by
  simp only [slitTurn]
  split_ifs
  · rw [turn_eq_self k.lt_succ_self n hq]
    ext i
    fin_cases i <;> simp
  · rfl

/-- The turn by `-n` undoes that by `n`. -/
lemma slitTurn_neg_slitTurn (q : E3) : slitTurn k h (-n) (slitTurn k h n q) = q := by
  by_cases hq : h < q 2
  · simp only [slitTurn, hq, if_true, if_pos (show h < (!₂[(turn k (k + 1) n (q 0, q 1)).1,
      (turn k (k + 1) n (q 0, q 1)).2, q 2] : E3) 2 by simpa using hq)]
    ext i
    fin_cases i <;> simp [turn_neg_turn]
  · rw [slitTurn_of_le (not_lt.1 hq), slitTurn_of_le (not_lt.1 hq)]

/-- The turn is injective. -/
lemma slitTurn_injective : Function.Injective (slitTurn k h n) :=
  fun p q e => by rw [← slitTurn_neg_slitTurn (k := k) (h := h) (n := n) p, e,
    slitTurn_neg_slitTurn]

/-- The turn keeps the complement of the slit. -/
lemma slitTurn_mem {q : E3} (hq : q ∈ slitCompl k h) : slitTurn k h n q ∈ slitCompl k h := by
  show _ ∨ _
  rw [slitTurn_apply_two, sqDist_slitTurn]
  exact hq

/-- Off the slit the turn is smooth. -/
lemma contMDiffAt_slitTurn {q : E3} (hq : q ∈ slitCompl k h) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (slitTurn k h n) q := by
  refine contMDiffAt_iff_contDiffAt.2 ?_
  have hd : Continuous fun q : E3 => sqDist k (k + 1) (q 0, q 1) := by
    unfold StandardSurface.sqDist; fun_prop
  have hup : ContDiff ℝ ∞ fun q : E3 => (!₂[(turn k (k + 1) n (q 0, q 1)).1,
      (turn k (k + 1) n (q 0, q 1)).2, q 2] : E3) := by
    have ht : ContDiff ℝ ∞ fun q : E3 => turn k (k + 1) n (q 0, q 1) :=
      (contDiff_turn k (k + 1) n).comp (by fun_prop)
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · simpa using ht.fst
    · simpa using ht.snd
    · simpa using (by fun_prop : ContDiff ℝ ∞ fun q : E3 => q 2)
  have hc : Continuous fun q : E3 => q 2 := by fun_prop
  rcases hq with hz | hr | hr
  · rcases hz.lt_or_gt with hz | hz
    · exact contDiffAt_id.congr_of_eventuallyEq <|
        ((isOpen_lt hc continuous_const).eventually_mem (hz : q 2 < h)).mono
          fun p (hp : p 2 < h) => slitTurn_of_le hp.le
    · exact hup.contDiffAt.congr_of_eventuallyEq <|
        ((isOpen_lt continuous_const hc).eventually_mem (hz : h < q 2)).mono
          fun p (hp : h < p 2) => if_pos hp
  · exact contDiffAt_id.congr_of_eventuallyEq <|
      ((isOpen_lt hd continuous_const).eventually_mem hr).mono
        fun p (hp : _ < _) => slitTurn_eq_self (.inl hp.le)
  · exact contDiffAt_id.congr_of_eventuallyEq <|
      ((isOpen_lt continuous_const hd).eventually_mem hr).mono
        fun p (hp : _ < _) => slitTurn_eq_self (.inr hp.le)

/-- Off the slit the turn has injective differential. -/
lemma injective_mfderiv_slitTurn {q : E3} (hq : q ∈ slitCompl k h) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (slitTurn k h n) q) := by
  refine Function.LeftInverse.injective
    (g := mfderiv (𝓡 3) (𝓡 3) (slitTurn k h (-n)) (slitTurn k h n q)) fun v => ?_
  have e : slitTurn k h (-n) ∘ slitTurn k h n = id := funext slitTurn_neg_slitTurn
  have h1 := mfderiv_comp q
    ((contMDiffAt_slitTurn (n := -n) (slitTurn_mem (n := n) hq)).mdifferentiableAt (by simp))
    ((contMDiffAt_slitTurn (n := n) hq).mdifferentiableAt (by simp))
  rw [e, mfderiv_id] at h1
  exact (DFunLike.congr_fun h1 v).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → E3}

/-- A map into the complement of the slit stays smooth under the turn. -/
lemma contMDiff_slitTurn_comp (hf : ContMDiff I (𝓡 3) ∞ f) (hm : ∀ x, f x ∈ slitCompl k h) :
    ContMDiff I (𝓡 3) ∞ (slitTurn k h n ∘ f) :=
  fun x => (contMDiffAt_slitTurn (hm x)).comp x (hf x)

/-- An immersion into the complement of the slit stays one under the turn. -/
lemma injective_mfderiv_slitTurn_comp (hf : ContMDiff I (𝓡 3) ∞ f)
    (hm : ∀ x, f x ∈ slitCompl k h) (himm : ∀ x, Function.Injective (mfderiv I (𝓡 3) f x)) (x : M) :
    Function.Injective (mfderiv I (𝓡 3) (slitTurn k h n ∘ f) x) := by
  rw [mfderiv_comp x ((contMDiffAt_slitTurn (hm x)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))]
  exact (injective_mfderiv_slitTurn (hm x)).comp (himm x)

end Canon.BHMVPlanar

end
