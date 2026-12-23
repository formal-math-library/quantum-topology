import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Height

/-!
# Heights from a function on the plane of the last two horizontal times

A function `q` of the last two horizontal coordinates, plus signed squares of the earlier ones, is
a height.  Its graph is a tangle inside the plane of the last direction of space and the times
when `q` satisfies the three conditions of the plane and the intervals of the earlier directions
avoid the window.  The latter holds for nested intervals: each far enough to beat the function,
the window and the squares of the later coordinates.

## Main definitions

* `TangleGeneral.Values.planarHeight`: the height.
* `TangleGeneral.Values.IsPlanar`: the conditions.
* `TangleGeneral.Values.IsPlanar.hypersurface`: the tangle's data.

## Main results

* `TangleGeneral.Values.IsPlanar.exists_slope`: the height moves along an earlier axis.
* `TangleGeneral.Values.square_of_nested`: nested intervals avoid the window.
-/

open Set Function HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {j p l : ℕ}

/-- A function on the plane with signed squares of the other horizontal coordinates. -/
def planarHeight (ε : Fin p → ℝ) (q : (Fin 2 → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (z : (Fin (p + 2) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  q (fun r => z.1 (Fin.natAdd p r), z.2) + ∑ a, ε a * z.1 (Fin.castAdd 2 a) ^ 2

/-- It is smooth with the function. -/
theorem contDiff_planarHeight (ε : Fin p → ℝ) {q : (Fin 2 → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (planarHeight ε q) :=
  (hq.comp (((contDiff_pi.2 fun r => contDiff_apply ℝ ℝ (Fin.natAdd p r)).comp
    contDiff_fst).prodMk contDiff_snd)).add
      (ContDiff.sum fun a _ => contDiff_const.mul
        (((contDiff_apply ℝ ℝ (Fin.castAdd 2 a)).comp contDiff_fst).pow 2))

variable {ε : Fin p → ℝ} {q : (Fin 2 → ℝ) × (Fin (l + 1) → ℝ) → ℝ}

/-- Its derivative along horizontal directions. -/
theorem fderiv_planarHeight (hq : ContDiff ℝ ∞ q) (x v : Fin (p + 2) → ℝ)
    (s : Fin (l + 1) → ℝ) :
    fderiv ℝ (planarHeight ε q) (x, s) (v, 0) =
      fderiv ℝ q (fun r => x (Fin.natAdd p r), s) (fun r => v (Fin.natAdd p r), 0) +
        ∑ a, ε a * (2 * x (Fin.castAdd 2 a) * v (Fin.castAdd 2 a)) := by
  let π : (Fin (p + 2) → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] (Fin 2 → ℝ) × (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.pi fun r => (ContinuousLinearMap.proj (Fin.natAdd p r)).comp
      (ContinuousLinearMap.fst ℝ (Fin (p + 2) → ℝ) _)).prod (ContinuousLinearMap.snd ℝ _ _)
  let c : Fin p → (Fin (p + 2) → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] ℝ := fun a =>
    (ContinuousLinearMap.proj (Fin.castAdd 2 a)).comp (ContinuousLinearMap.fst ℝ _ _)
  have h : HasFDerivAt (planarHeight ε q) _ (x, s) :=
    ((hq.differentiable (by simp) (π (x, s))).hasFDerivAt.comp (x, s) π.hasFDerivAt).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => ((c a).hasFDerivAt.pow 2).const_mul (ε a))
  rw [h.fderiv]
  simp [π, c]

/-- Its slope along a square. -/
theorem heightSlope_planarHeight_castAdd (hq : ContDiff ℝ ∞ q) (x : Fin (p + 2) → ℝ)
    (s : Fin (l + 1) → ℝ) (a : Fin p) :
    heightSlope (planarHeight ε q) x s (Fin.castAdd 2 a) = 2 * ε a * x (Fin.castAdd 2 a) := by
  have h : (fun r => (Pi.single (Fin.castAdd 2 a) 1 : Fin (p + 2) → ℝ) (Fin.natAdd p r)) = 0 :=
    funext fun r => Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega)) _
  rw [heightSlope, fderiv_planarHeight hq, h,
    show ((0 : Fin 2 → ℝ), (0 : Fin (l + 1) → ℝ)) = 0 from rfl, map_zero, zero_add,
    Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
  · simp
    ring
  · simp [hb]

/-- Its slope along the plane. -/
theorem heightSlope_planarHeight_natAdd (hq : ContDiff ℝ ∞ q) (x : Fin (p + 2) → ℝ)
    (s : Fin (l + 1) → ℝ) (r : Fin 2) :
    heightSlope (planarHeight ε q) x s (Fin.natAdd p r) =
      fderiv ℝ q (fun r => x (Fin.natAdd p r), s) (Pi.single r 1, 0) := by
  have h : (fun i => (Pi.single (Fin.natAdd p r) 1 : Fin (p + 2) → ℝ) (Fin.natAdd p i)) =
      Pi.single r 1 :=
    funext fun i => by simp [Pi.single_apply]
  rw [heightSlope, fderiv_planarHeight hq, h, Finset.sum_eq_zero fun a _ => ?_, add_zero]
  rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]
  ring

variable {K K' : Fin (j + 1 + (p + 2)) → ℕ}

/-- The span of the intervals of a direction. -/
abbrev axisSpan (I : ∀ i, IntSimplex (K i) l) (i : Fin (j + 1 + (p + 2))) (s : ExtSimplex l) :
    Set ℝ :=
  Ioo ((I i).a 0 s) ((I i).b (Fin.last (K i)) s)

/-- An interval of a direction. -/
abbrev axisInterval (I : ∀ i, IntSimplex (K i) l) (i : Fin (j + 1 + (p + 2))) (t : Fin (K i + 1))
    (s : ExtSimplex l) : Set ℝ :=
  Icc ((I i).a t s) ((I i).b t s)

/-- The points of the span of the plane. -/
def planeBox (I : ∀ i, IntSimplex (K i) l) (s : ExtSimplex l) : Set (Fin 2 → ℝ) :=
  {z | ∀ r, z r ∈ axisSpan I (horizontalAxis j (Fin.natAdd p r)) s}

/-- The conditions under which a planar height gives a tangle. -/
structure IsPlanar (I : ∀ i, IntSimplex (K i) l) (ε : Fin p → ℝ)
    (q : (Fin 2 → ℝ) × (Fin (l + 1) → ℝ) → ℝ) : Prop where
  /-- The function is smooth. -/
  smooth : ContDiff ℝ ∞ q
  /-- The signs are not zero. -/
  sign_ne_zero : ∀ a, ε a ≠ 0
  /-- The intervals before the plane avoid zero. -/
  fixed : ∀ i : Fin (j + 1 + (p + 2)), (i : ℕ) < j → ∀ t s, (0 : ℝ) ∉ axisInterval I i t s
  /-- Over those of a square, with the earlier ones zero, the height avoids the window. -/
  square : ∀ a t s, ∀ z ∈ planeBox I s, ∀ x : Fin p → ℝ,
    (∀ b, x b ∈ axisSpan I (horizontalAxis j (Fin.castAdd 2 b)) s) →
    (∀ b < a, x b = 0) → x a ∈ axisInterval I (horizontalAxis j (Fin.castAdd 2 a)) t s →
      q (z, s.1) + ∑ b, ε b * x b ^ 2 ∉ axisSpan I (topAxis j (p + 2)) s
  /-- Over those of the first direction of the plane the values avoid the window. -/
  first_plane : ∀ t s, ∀ z ∈ planeBox I s,
    z 0 ∈ axisInterval I (horizontalAxis j (Fin.natAdd p 0)) t s →
      q (z, s.1) ∉ axisSpan I (topAxis j (p + 2)) s
  /-- Over those of the second the values critical along the first avoid it. -/
  second_plane : ∀ t s, ∀ z ∈ planeBox I s,
    z 1 ∈ axisInterval I (horizontalAxis j (Fin.natAdd p 1)) t s →
      fderiv ℝ q (z, s.1) (Pi.single 0 1, 0) = 0 → q (z, s.1) ∉ axisSpan I (topAxis j (p + 2)) s
  /-- Critical values avoid the intervals of the last direction. -/
  critical : ∀ t s, ∀ z ∈ planeBox I s, (∀ r, fderiv ℝ q (z, s.1) (Pi.single r 1, 0) = 0) →
    q (z, s.1) ∉ axisInterval I (topAxis j (p + 2)) t s

namespace IsPlanar

variable {I : ∀ i, IntSimplex (K i) l}

/-- Over the interval of a direction the height moves along an earlier axis. -/
theorem exists_slope (h : IsPlanar I ε q) (x : Fin (p + 2) → ℝ) (s : ExtSimplex l)
    (hx : (graphPoint j x (planarHeight ε q (x, s.1)), s) ∈ boxFamily I)
    (i : Fin (j + 1 + (p + 2))) (t : Fin (K i + 1))
    (ha : (I i).a t s ≤ graphPoint j x (planarHeight ε q (x, s.1)) i)
    (hb : graphPoint j x (planarHeight ε q (x, s.1)) i ≤ (I i).b t s) :
    ∃ a : Fin (p + 2), horizontalAxis j a < i ∧ heightSlope (planarHeight ε q) x s.1 a ≠ 0 := by
  by_contra hne
  push Not at hne
  let z : Fin 2 → ℝ := fun r => x (Fin.natAdd p r)
  let y : Fin p → ℝ := fun b => x (Fin.castAdd 2 b)
  have hspan : ∀ a : Fin (p + 2), x a ∈ axisSpan I (horizontalAxis j a) s := fun a => by
    simpa using hx (horizontalAxis j a)
  have htop : q (z, s.1) + ∑ b, ε b * y b ^ 2 ∈ axisSpan I (topAxis j (p + 2)) s := by
    simpa [planarHeight, z, y] using hx (topAxis j (p + 2))
  have hy : ∀ b, horizontalAxis j (Fin.castAdd 2 b) < i → y b = 0 := fun b hbi => by
    have e := hne _ hbi
    rw [heightSlope_planarHeight_castAdd h.smooth] at e
    exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero (h.sign_ne_zero b))
  have hz : ∀ r, horizontalAxis j (Fin.natAdd p r) < i →
      fderiv ℝ q (z, s.1) (Pi.single r 1, 0) = 0 := fun r hri => by
    rw [← heightSlope_planarHeight_natAdd (ε := ε) h.smooth x s.1 r]
    exact hne _ hri
  have hzero : (∀ b, horizontalAxis j (Fin.castAdd 2 b) < i) →
      q (z, s.1) ∈ axisSpan I (topAxis j (p + 2)) s := fun hall => by
    simpa [hy _ (hall _)] using htop
  rcases lt_or_exists_horizontalAxis i with hi | ⟨a, rfl⟩ | rfl
  · rw [graphPoint_of_lt _ _ hi] at ha hb
    exact h.fixed i hi t s ⟨ha, hb⟩
  · rw [graphPoint_horizontalAxis] at ha hb
    induction a using Fin.addCases with
    | left a =>
      exact h.square a t s z (fun r => hspan _) y (fun b => hspan _)
        (fun b hba => hy b (Fin.lt_def.2 (by simp [horizontalAxis]; omega))) ⟨ha, hb⟩ htop
    | right r =>
      have hall : ∀ b : Fin p,
          horizontalAxis j (Fin.castAdd 2 b) < horizontalAxis j (Fin.natAdd p r) := fun b =>
        Fin.lt_def.2 (by simp [horizontalAxis]; omega)
      revert r
      refine Fin.forall_fin_two.2 ⟨fun t ha hb hne hy hz hzero hall => ?_,
        fun t ha hb hne hy hz hzero hall => ?_⟩
      · exact h.first_plane t s z (fun r => hspan _) ⟨ha, hb⟩ (hzero hall)
      · exact h.second_plane t s z (fun r => hspan _) ⟨ha, hb⟩
          (hz 0 (Fin.lt_def.2 (by simp [horizontalAxis]))) (hzero hall)
  · have hall : ∀ b : Fin p, horizontalAxis j (Fin.castAdd 2 b) < topAxis j (p + 2) := fun b =>
      Fin.lt_def.2 (by simp [horizontalAxis, topAxis]; omega)
    rw [graphPoint_topAxis] at ha hb
    refine h.critical t s z (fun r => hspan _)
      (fun r => hz r (Fin.lt_def.2 (by simp [horizontalAxis, topAxis]; omega))) ?_
    simpa [planarHeight, z, y, hy _ (hall _)] using And.intro ha hb

/-- **The tangle data of a planar height.** -/
def hypersurface (h : IsPlanar I ε q) : Hypersurface j (p + 2) l K :=
  Hypersurface.ofHeight I (planarHeight ε q) (contDiff_planarHeight ε h.smooth) h.exists_slope

/-- Planar heights stay planar over selected intervals. -/
theorem reindex (h : IsPlanar I ε q) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    IsPlanar (fun i => (I i).reindex (g i)) ε q := by
  have hs : ∀ i s, axisSpan (fun i => (I i).reindex (g i)) i s ⊆ axisSpan I i s :=
    fun i s _ hx => ⟨((I i).a_mono _ _ (Fin.zero_le _) s).trans_lt hx.1,
      hx.2.trans_le ((I i).b_mono _ _ (Fin.le_last _) s)⟩
  have hz : ∀ s, planeBox (fun i => (I i).reindex (g i)) s ⊆ planeBox I s :=
    fun s _ hzs r => hs _ s (hzs r)
  exact
    { smooth := h.smooth
      sign_ne_zero := h.sign_ne_zero
      fixed := fun i hi t s => h.fixed i hi (g i t) s
      square := fun a t s z hzs x hx hx' hxa hq =>
        h.square a (g _ t) s z (hz s hzs) x (fun b => hs _ s (hx b)) hx' hxa (hs _ s hq)
      first_plane := fun t s z hzs hy hq => h.first_plane (g _ t) s z (hz s hzs) hy (hs _ s hq)
      second_plane := fun t s z hzs hy hd hq =>
        h.second_plane (g _ t) s z (hz s hzs) hy hd (hs _ s hq)
      critical := fun t s z hzs hd => h.critical (g _ t) s z (hz s hzs) hd }

end IsPlanar

/-- Over an interval far enough out, with the earlier squares zero and the later ones bounded, a
height with unit signs is outside a bounded window. -/
theorem square_of_nested {ε : Fin p → ℝ} (hε : ∀ a, |ε a| = 1) {x : Fin p → ℝ} {a : Fin p}
    {v W Q : ℝ} {R : Fin p → ℝ} (hQ : |v| ≤ Q) (hR : ∀ b, |x b| ≤ R b) (h0 : ∀ b < a, x b = 0)
    (hfar : Q + W + ∑ b ∈ Finset.univ.filter (a < ·), R b ^ 2 ≤ x a ^ 2) :
    W ≤ |v + ∑ b, ε b * x b ^ 2| := by
  have hterm : ∀ b, |ε b * x b ^ 2| = x b ^ 2 := fun b => by
    rw [abs_mul, hε, one_mul, abs_of_nonneg (sq_nonneg _)]
  have hrest : |∑ b ∈ Finset.univ.erase a, ε b * x b ^ 2| ≤
      ∑ b ∈ Finset.univ.filter (a < ·), R b ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_filter,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_neg (lt_irrefl a), zero_add]
    refine Finset.sum_le_sum fun b hb => ?_
    split_ifs with hab
    · exact sq_le_sq.2 ((hR b).trans (le_abs_self _))
    · simp [h0 b (lt_of_le_of_ne (not_lt.1 hab) (Finset.ne_of_mem_erase hb))]
  have hmain := hterm a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  set S := ∑ b ∈ Finset.univ.erase a, ε b * x b ^ 2
  set m := ε a * x a ^ 2
  have h₁ : |m| ≤ |v + (m + S)| + |v + S| := by
    have := abs_sub (v + (m + S)) (v + S)
    rwa [show v + (m + S) - (v + S) = m by ring] at this
  linarith [abs_add_le v S]

end TangleGeneral.Values
