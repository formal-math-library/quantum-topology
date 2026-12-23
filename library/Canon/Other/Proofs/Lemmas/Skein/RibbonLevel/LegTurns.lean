import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Beside
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PairLegs
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Winding

/-!
# Words of paths of opposed pairs

Two legs near a point that move among other points, opposed all along and flat at both ends, have
the word of the flat legs carried along, followed by whole turns of the pair and by opposite
curls on the two legs.

## Main definitions

* `Canon.Skein.RibbonLevel.turningLegs`: two legs by their radius, lengths and angles.

## Main results

* `Canon.Skein.RibbonLevel.exists_wordIsotopic_turningLegs`: the decomposition of the word.
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

/-- Two legs at opposite places at a radius in a direction, with framings of given lengths and
angles. -/
def turningLegs (r ρ ρ' φ α β : ℝ) : Level (Fin 2) :=
  ![(-polar r φ, polar ρ α), (polar r φ, polar ρ' β)]

/-- The ends of two legs that turn. -/
abbrev pairEnds (a : TangleEnd κ) : Fin 2 → TangleEnd κ := ![a, a.flip]

private theorem continuousOn_polar {X : Type*} [TopologicalSpace X] {r φ : X → ℝ} {t : Set X}
    (hr : ContinuousOn r t) (hφ : ContinuousOn φ t) :
    ContinuousOn (fun x => polar (r x) (φ x)) t :=
  (hr.mul (continuous_cos.comp_continuousOn hφ)).prodMk
    (hr.mul (continuous_sin.comp_continuousOn hφ))

variable {n : ℕ} {o : Level ι} {c : ℝ × ℝ} {L L' : Level (Fin n)}

/-- Legs near their point, among other points that avoid it, form a level. -/
theorem isLevel_placed (ho : IsLevel o) (hL : IsLevel L)
    (hn : ∀ i j, 4 * ‖(L j).1‖ < ‖(o i).1 - c‖) : IsLevel (Sum.elim o (placed c L)) :=
  ho.sumElim_of_ne ⟨fun _ _ e => hL.1 (add_left_cancel e), hL.2⟩ fun i j e => by
    have := hn i j
    rw [e, placed, add_sub_cancel_left] at this
    linarith [norm_nonneg (L j).1]

/-- Legs in their order on both sides and nearer in `x` than the other points: the listing. -/
theorem listing_placed [Fintype ι] (h : IsLevel (Sum.elim o (placed c L)))
    (hmono : StrictMono fun j => (L j).1.1) (hx : ∀ i j, |(L j).1.1| < |(o i).1.1 - c.1|)
    (hc : ∀ i, (o i).1.1 ≠ c.1) :
    listing (Sum.elim o (placed c L)) = (leftPart o c.1).map Sum.inl ++
      ((List.finRange n).map Sum.inr ++ (rightPart o c.1).map Sum.inl) := by
  rw [listing_sumElim h (isBeside_of_lt hc fun i j => by simpa [placed] using hx i j),
    listing_eq_finRange h.inr (hmono.const_add c.1)]

theorem norm_turningLegs_le (r ρ ρ' φ α β : ℝ) (j : Fin 2) :
    ‖(turningLegs r ρ ρ' φ α β j).1‖ ≤ |r| := by
  fin_cases j <;> simp [turningLegs, norm_polar_le]

theorem isLevel_turningLegs {r ρ ρ' : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρ' : 0 < ρ') (φ α β : ℝ) :
    IsLevel (turningLegs r ρ ρ' φ α β) := by
  have hne : ∀ {r : ℝ} (φ : ℝ), 0 < r → polar r φ ≠ 0 := fun {r} φ hr h => by
    have := congrArg (fun v => ‖planeComplex v‖) h
    simp [planeComplex_polar, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr, hr.ne',
      planeComplex_eq_zero.2 rfl] at this
  have hd : -polar r φ ≠ polar r φ := fun h => hne φ hr
    (Prod.ext (by simpa using (by linarith [congrArg Prod.fst h, (Prod.fst_neg (polar r φ))] :
        (polar r φ).1 = 0))
      (by simpa using (by linarith [congrArg Prod.snd h, (Prod.snd_neg (polar r φ))] :
        (polar r φ).2 = 0)))
  refine ⟨fun i j e => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd e hd | exact absurd e.symm hd
  · fin_cases i
    exacts [hne α hρ, hne β hρ']

/-- The angle of a framing against that of a drawing differs from its angle by whole turns. -/
theorem exists_frameArg_polar (a : TangleEnd κ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    ∃ m : ℤ, θ - drawnAngle a = frameArg a (polar ρ θ) + 2 * π * m := by
  have key : ∀ x : ℝ, ∃ m : ℤ, x =
      Complex.arg (ρ * Complex.exp (x * Complex.I)) + 2 * π * m := by
    intro x
    refine ⟨toIocDiv two_pi_pos (-π) x, ?_⟩
    rw [Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I]
    have := toIocMod_add_toIocDiv_zsmul two_pi_pos (-π) x
    rw [zsmul_eq_mul] at this
    linarith
  cases ha : a.2 with
  | false =>
    obtain ⟨m, hm⟩ := key θ
    refine ⟨m, ?_⟩
    rw [show frameArg a (polar ρ θ) = Complex.arg (ρ * Complex.exp (θ * Complex.I)) by
      rw [← planeComplex_polar]; simp [frameArg, ha, planeComplex]]
    simpa [drawnAngle, ha] using hm
  | true =>
    obtain ⟨m, hm⟩ := key (θ - π)
    refine ⟨m, ?_⟩
    rw [show frameArg a (polar ρ θ) =
        Complex.arg (ρ * Complex.exp ((θ - π : ℝ) * Complex.I)) by
      rw [← planeComplex_polar]
      simp [frameArg, ha, planeComplex, polar, cos_sub_pi, sin_sub_pi]]
    simpa [drawnAngle, ha] using hm

section Path

variable [Fintype ι] {e : ι → TangleEnd κ} {a : TangleEnd κ}

/-- Legs on the axis among standing points: any path that keeps them so gives no word. -/
theorem wordIsotopic_nil_of_axis {γ : ℝ → Level (Fin 2)} (hγ : ContinuousOn γ (Icc 0 1))
    (hlev : IsLevel o) (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, 4 * ‖(γ s j).1‖ < ‖(o i).1 - c‖)
    (hflat : ∀ s ∈ Icc (0 : ℝ) 1, IsFlatPair a (γ s 0) (γ s 1))
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, |(γ s j).1.1| < |(o i).1.1 - c.1|)
    (hc : ∀ i, (o i).1.1 ≠ c.1)
    {w : List (Slice κ Coupon)}
    (hw : IsLevelWord (Sum.elim e (pairEnds a)) (fun s => (Sum.elim o (placed c (γ s)))) 0 1 w)
    (hside : ∀ i, frameArg (e i) (o i).2 ≠ π) :
    WordIsotopic (levelEnds (Sum.elim e (pairEnds a)) ((Sum.elim o (placed c (γ 0)))))
      (levelEnds (Sum.elim e (pairEnds a)) ((Sum.elim o (placed c (γ 1))))) w [] := by
  have hlegs : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel (γ s) ∧ StrictMono fun j => (γ s j).1.1 := by
    intro s hs
    obtain ⟨h0, h1, hlt, f0, f1⟩ := hflat s hs
    refine ⟨⟨fun i j e => ?_, fun j => ?_⟩, Fin.strictMono_iff_lt_succ.2 fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd (congrArg Prod.fst e) hlt.ne |
          exact absurd (congrArg Prod.fst e) hlt.ne'
    · fin_cases j
      · show (γ s 0).2 ≠ 0
        rw [f0]; cases ha : a.2 <;> simp [drawnFrame, ha]
      · show (γ s 1).2 ≠ 0
        rw [f1]; cases ha : a.2 <;> simp [drawnFrame, TangleEnd.flip, ha]
    · fin_cases i
      exact hlt
  have hcont : ContinuousOn (fun s => (Sum.elim o (placed c (γ s)))) (Icc 0 1) := by
    refine continuousOn_pi.2 fun i => ?_
    rcases i with i | j
    · exact continuousOn_const
    · have hj : ContinuousOn (fun s => γ s j) (Icc 0 1) :=
        (continuous_apply j).comp_continuousOn hγ
      simp only [Sum.elim_inr, placed]
      fun_prop
  refine hw.wordIsotopic_nil hcont (fun s hs => ?_) ?_
  · rw [listing_placed (isLevel_placed hlev (hlegs s hs).1 (hn s hs)) (hlegs s hs).2
      (hx s hs) hc, listing_placed (isLevel_placed hlev (hlegs 0 ⟨le_rfl, zero_le_one⟩).1
      (hn 0 ⟨le_rfl, zero_le_one⟩)) (hlegs 0 ⟨le_rfl, zero_le_one⟩).2
      (hx 0 ⟨le_rfl, zero_le_one⟩) hc]
  · rintro (i | j) s hs
    · exact hside i
    · obtain ⟨-, -, -, f0, f1⟩ := hflat s hs
      fin_cases j
      · refine frameArg_ne_pi ?_
        show bif a.2 then (γ s 0).2.1 < 0 else 0 < (γ s 0).2.1
        rw [f0]; cases ha : a.2 <;> simp [drawnFrame, ha]
      · refine frameArg_ne_pi ?_
        show bif a.flip.2 then (γ s 1).2.1 < 0 else 0 < (γ s 1).2.1
        rw [f1]; cases ha : a.2 <;> simp [drawnFrame, TangleEnd.flip, ha]

/-- Framings of the two legs that wind by opposite amounts give opposite curls. -/
theorem wordIsotopic_windingLegs {r : ℝ} (hr : 0 < r) (hlev : IsLevel o)
    (hn : ∀ i, 4 * r < ‖(o i).1 - c‖) (hx : ∀ i, r < |(o i).1.1 - c.1|) (m : ℤ)
    {w : List (Slice κ Coupon)}
    (hw : IsLevelWord (Sum.elim e (pairEnds a)) (fun v => (Sum.elim o (placed c (turningLegs r 1 1 0
      (drawnAngle a + 2 * π * m * v) (drawnAngle a.flip - 2 * π * m * v))))) 0 1 w) :
    let γ₀ := (Sum.elim o (placed c (turningLegs r 1 1 0 (drawnAngle a) (drawnAngle a.flip))))
    WordIsotopic (levelEnds (Sum.elim e (pairEnds a)) γ₀) (levelEnds (Sum.elim e (pairEnds a)) γ₀)
      w (((curlPower a (-m)).map (Slice.whisker · [] [a.flip]) ++
        (curlPower a.flip m).map (Slice.whisker · [a] [])).map
          (Slice.whisker · ((leftPart o c.1).map e)
            ((rightPart o c.1).map e))) := by
  intro γ₀
  set γ : ℝ → Level (ι ⊕ Fin 2) := fun v => (Sum.elim o (placed c (turningLegs r 1 1 0
    (drawnAngle a + 2 * π * m * v) (drawnAngle a.flip - 2 * π * m * v)))) with hγ
  have hmono : ∀ v, StrictMono fun j => (turningLegs r 1 1 0
      (drawnAngle a + 2 * π * m * v) (drawnAngle a.flip - 2 * π * m * v) j).1.1 := fun v =>
    Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      simp [turningLegs, polar]
      exact hr
  have hlist : ∀ v, listing (γ v) =
      (leftPart o c.1).map Sum.inl ++
        ([Sum.inr 0, Sum.inr 1] ++
          (rightPart o c.1).map Sum.inl) := fun v => by
    rw [hγ, listing_placed (isLevel_placed hlev (isLevel_turningLegs hr one_pos one_pos _ _ _)
      fun i j => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          ((norm_turningLegs_le _ _ _ _ _ _ j).trans
        (abs_of_pos hr).le) (by norm_num)) (hn i)) (hmono v)
      (fun i j => lt_of_le_of_lt ?_ (hx i)) (fun i h => by
        have := hx i
        rw [h, sub_self, abs_zero] at this
        linarith)]
    · simp [List.finRange_succ]
    · fin_cases j <;> simp [turningLegs, polar, abs_of_pos hr]
  have hper : ∀ (b : ℝ) (k : ℤ), polar 1 (b + 2 * π * k) = polar 1 b := fun b k => by
    rw [show 2 * π * (k : ℝ) = (k : ℝ) * (2 * π) by ring]
    simp [polar, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have hper' : polar 1 (drawnAngle a.flip - 2 * π * m) = polar 1 (drawnAngle a.flip) := by
    have := hper (drawnAngle a.flip) (-m)
    push_cast [mul_neg, ← sub_eq_add_neg] at this
    exact this
  let A : ι ⊕ Fin 2 → ℝ → ℝ := Sum.elim (fun i _ => frameArg (e i) (o i).2)
    ![fun v => 2 * π * m * v, fun v => -(2 * π * m * v)]
  let n : ι ⊕ Fin 2 → ℤ := Sum.elim (fun _ => 0) ![-m, m]
  have h := hw.wordIsotopic_curlsWord (fun v _ => (hlist v).trans (hlist 0).symm) (A := A) (m := n)
    ?_ ?_ ?_
  · have e0 : γ 0 = γ₀ := by simp [hγ, γ₀]
    have e1 : γ 1 = γ₀ := by
      funext i
      rcases i with i | j
      · rfl
      · fin_cases j <;> simp [hγ, γ₀, placed, turningLegs, hper, hper']
    rw [hlist, e0, e1] at h
    have hnil : ∀ l : List ι, curlsWord (Coupon := Coupon) (Sum.elim e (pairEnds a)) n
        (l.map Sum.inl) = [] := fun l =>
      curlsWord_eq_nil _ fun i hi => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
        rfl
    simpa [curlsWord_append, curlsWord, hnil, n, pairEnds, List.map_append, Function.comp_def,
      Slice.whisker_whisker]
      using h
  · rintro (i | j)
    · exact continuousOn_const
    · fin_cases j <;> simp [A] <;> fun_prop
  · rintro (i | j) v -
    · exact ⟨0, by simp [A, hγ]⟩
    · fin_cases j
      · obtain ⟨k, hk⟩ := exists_frameArg_polar a one_pos (drawnAngle a + 2 * π * m * v)
        exact ⟨k, by simpa [A, hγ, placed, turningLegs] using hk⟩
      · obtain ⟨k, hk⟩ := exists_frameArg_polar a.flip one_pos (drawnAngle a.flip - 2 * π * m * v)
        exact ⟨k, by simpa [A, hγ, placed, turningLegs] using hk⟩
  · rintro (i | j)
    · simp [A, n, hγ]
    · fin_cases j <;> simp [A, n, hγ, placed, turningLegs, hper, hper']

/-- The word of a continuous square of levels whose left side has none: the bottom and the right
side give the top. -/
theorem wordIsotopic_of_square {ι' : Type w} [Fintype ι'] {e' : ι' → TangleEnd κ}
    {H : ℝ × ℝ → Level ι'} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hlev : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (H x))
    (hleft : ∀ w : List (Slice κ Coupon), IsLevelWord e' (fun u => H (0, u)) 0 1 w →
      WordIsotopic (levelEnds e' (H (0, 0))) (levelEnds e' (H (0, 1))) w []) :
    WordIsotopic (Coupon := Coupon) (levelEnds e' (H (0, 1))) (levelEnds e' (H (1, 1)))
      (levelWord e' (fun s => H (s, 1)) 0 1)
      (levelWord e' (fun s => H (s, 0)) 0 1 ++ levelWord e' (fun u => H (1, u)) 0 1) := by
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hor : ∀ u ∈ Icc (0 : ℝ) 1, IsLevelWord e' (fun s => H (s, u)) 0 1
      (levelWord (Coupon := Coupon) e' (fun s => H (s, u)) 0 1) := fun u hu =>
    isLevelWord_levelWord zero_le_one
      (hH.comp (Continuous.prodMk_left u).continuousOn fun _ hs => ⟨hs, hu⟩)
      fun _ hs => hlev _ ⟨hs, hu⟩
  have ver : ∀ s ∈ Icc (0 : ℝ) 1, IsLevelWord e' (fun u => H (s, u)) 0 1
      (levelWord (Coupon := Coupon) e' (fun u => H (s, u)) 0 1) := fun s hs =>
    isLevelWord_levelWord zero_le_one
      (hH.comp (Continuous.prodMk_right s).continuousOn fun _ hu => ⟨hs, hu⟩)
      fun _ hu => hlev _ ⟨hs, hu⟩
  have hn := hleft _ (ver 0 h0)
  have he : levelEnds e' (H (0, 0)) = levelEnds e' (H (0, 1)) := hn.isPath_right
  have sq := wordIsotopic_square zero_le_one zero_le_one hH hlev (hor 0 h0) (ver 1 h1) (ver 0 h0)
    (hor 1 h1)
  have h := sq.trans (hn.appendRight (hor 1 h1).isPath)
  rw [List.nil_append, he] at h
  exact h.symm

section Decomposition

variable {γo : ℝ → Level ι} {ctr : ℝ → ℝ × ℝ} {P : ℝ → Level (Fin 2)}

variable (γo ctr) in
/-- The legs of a path, moved towards the symmetric ones in their direction `φ`. -/
private def straightened (P : ℝ → Level (Fin 2)) (r φ : ℝ → ℝ) (x : ℝ × ℝ) : Level (ι ⊕ Fin 2) :=
  (Sum.elim (γo x.1) (placed (ctr x.1) ![((1 - x.2) • -polar (r x.1) (φ x.1) + x.2 • (P x.1 0).1,
      (P x.1 0).2),
      ((1 - x.2) • polar (r x.1) (φ x.1) + x.2 • (P x.1 1).1, (P x.1 1).2)]))

private theorem norm_convex_le {u v : ℝ × ℝ} {M t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : ‖u‖ ≤ M)
    (hv : ‖v‖ ≤ M) : ‖(1 - t) • u + t • v‖ ≤ M := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]
  nlinarith [norm_nonneg u, norm_nonneg v, ht.1, ht.2]

variable (e) in
/-- Two legs near a moving point among moving others, opposed all along and flat at both ends,
have the word of flat legs carried along, then whole turns of the pair and opposite curls. -/
theorem exists_wordIsotopic_turningLegs (hγ : ContinuousOn γo (Icc 0 1))
    (hc : ContinuousOn ctr (Icc 0 1)) (hP : ContinuousOn P (Icc 0 1))
    (hlev : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel (γo s))
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, 4 * ‖(P s j).1‖ < ‖(γo s i).1 - ctr s‖)
    (hopp : ∀ s ∈ Icc (0 : ℝ) 1, IsOpposed (P s 0) (P s 1))
    (hflat : ∀ s ∈ ({0, 1} : Set ℝ), IsFlatPair a (P s 0) (P s 1))
    (hside : ∀ s ∈ ({0, 1} : Set ℝ), ∀ i, frameArg (e i) (γo s i).2 ≠ π)
    (hx : ∀ s ∈ ({0, 1} : Set ℝ), ∀ i j, |(P s j).1.1| < |(γo s i).1.1 - (ctr s).1|) :
    ∃ (r : ℝ → ℝ) (k m : ℤ), ContinuousOn r (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < r s ∧ ∀ i, 4 * r s < ‖(γo s i).1 - ctr s‖) ∧
      (∀ s ∈ ({0, 1} : Set ℝ), ∀ i, r s < |(γo s i).1.1 - (ctr s).1|) ∧
      levelEnds (Sum.elim e (pairEnds a)) ((Sum.elim (γo 0) (placed (ctr 0) (P 0)))) =
        levelEnds (Sum.elim e (pairEnds a)) ((Sum.elim (γo 0) (placed (ctr 0) (turningLegs
            (r 0) 1 1 0 (drawnAngle a) (drawnAngle a.flip))))) ∧
      levelEnds (Sum.elim e (pairEnds a)) ((Sum.elim (γo 1) (placed (ctr 1) (P 1)))) =
        levelEnds (Sum.elim e (pairEnds a)) ((Sum.elim (γo 1) (placed (ctr 1) (turningLegs
            (r 1) 1 1 0 (drawnAngle a) (drawnAngle a.flip))))) ∧
      WordIsotopic (Coupon := Coupon)
        (levelEnds (Sum.elim e (pairEnds a)) ((Sum.elim (γo 0) (placed (ctr 0) (P 0)))))
        (levelEnds (Sum.elim e (pairEnds a)) ((Sum.elim (γo 1) (placed (ctr 1) (P 1)))))
        (levelWord (Sum.elim e (pairEnds a)) (fun s => (Sum.elim (γo s) (placed (ctr s)
            (P s)))) 0 1)
        (levelWord (Sum.elim e (pairEnds a)) (fun s => (Sum.elim (γo s) (placed (ctr s)
            (turningLegs (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip))))) 0 1 ++
          (levelWord (Sum.elim e (pairEnds a)) (fun u => (Sum.elim (γo 1) (placed (ctr 1)
              (turningLegs (r 1) 1 1 (2 * π * k * u) (drawnAngle a + 2 * π * k * u)
                (drawnAngle a.flip + 2 * π * k * u))))) 0 1 ++
            ((curlPower a (-m)).map (Slice.whisker · [] [a.flip]) ++
              (curlPower a.flip m).map (Slice.whisker · [a] [])).map
                (Slice.whisker ·
                  ((leftPart (γo 1) (ctr 1).1).map e)
                  ((rightPart (γo 1) (ctr 1).1).map e)))) := by
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨φ, α, β, k, m, hφc, hαc, hβc, hφ0, hα0, hβ0, hφ1, hα1, hβ1, hpol⟩ :=
    exists_angles hP hopp (hflat 0 (by simp)) (hflat 1 (by simp))
  set r : ℝ → ℝ := fun s => ‖planeComplex ((P s 1).1 - (P s 0).1)‖ / 4 with hr
  set ρ : ℝ → ℝ := fun s => ‖planeComplex (P s 0).2‖ with hρ
  set ρ' : ℝ → ℝ := fun s => ‖planeComplex (P s 1).2‖ with hρ'
  have hrc : ContinuousOn r (Icc 0 1) := by simp only [hr]; fun_prop
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < r s ∧ 0 < ρ s ∧ 0 < ρ' s := fun s hs => by
    obtain ⟨h, h', h''⟩ := (hopp s hs).ne
    refine ⟨div_pos (norm_pos_iff.2 fun e => h (sub_eq_zero.1 (planeComplex_eq_zero.1 e)).symm)
      four_pos, norm_pos_iff.2 fun e => h' (planeComplex_eq_zero.1 e),
      norm_pos_iff.2 fun e => h'' (planeComplex_eq_zero.1 e)⟩
  have hrle : ∀ s, r s ≤ max ‖(P s 0).1‖ ‖(P s 1).1‖ := fun s =>
    norm_planeComplex_sub_div_four_le _ _
  have hmax : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 4 * max ‖(P s 0).1‖ ‖(P s 1).1‖ <
      ‖(γo s i).1 - ctr s‖ := fun s hs i => by
    rcases max_choice ‖(P s 0).1‖ ‖(P s 1).1‖ with h | h <;> rw [h]
    exacts [hn s hs i 0, hn s hs i 1]
  have hrn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, 4 * r s < ‖(γo s i).1 - ctr s‖ := fun s hs i => by
    linarith [hrle s, hmax s hs i]
  -- at a flat end the quarter of the distance is within the gap
  have hflat_end : ∀ s ∈ ({0, 1} : Set ℝ), (P s 1).1 - (P s 0).1 = (4 * r s, 0) ∧
      ρ s = 1 ∧ ρ' s = 1 ∧ ∀ i, r s < |(γo s i).1.1 - (ctr s).1| := by
    intro s hs
    obtain ⟨hz, hz', hlt, hf, hf'⟩ := hflat s hs
    have hd : (P s 1).1 - (P s 0).1 = polar ((P s 1).1.1 - (P s 0).1.1) 0 := by
      simp [polar, Prod.ext_iff, hz, hz']
    have hr' : r s = ((P s 1).1.1 - (P s 0).1.1) / 4 := by
      rw [hr]
      simp only [hd, planeComplex_polar, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (sub_pos.2 hlt).le]
    refine ⟨by rw [hd, hr', polar_zero]; ring_nf, ?_, ?_, fun i => ?_⟩
    · simp [hρ, hf, ← polar_drawnAngle, planeComplex_polar, Complex.norm_exp_ofReal_mul_I]
    · simp [hρ', hf', ← polar_drawnAngle, planeComplex_polar, Complex.norm_exp_ofReal_mul_I]
    · rw [hr']
      linarith [hx s hs i 0, hx s hs i 1, neg_abs_le (P s 0).1.1, le_abs_self (P s 1).1.1]
  have hmem : ∀ s ∈ ({0, 1} : Set ℝ), s ∈ Icc (0 : ℝ) 1 := by
    rintro s (rfl | rfl)
    exacts [h0, h1]
  have hper : ∀ (b : ℝ) (z : ℤ) (R : ℝ), polar R (b + 2 * π * z) = polar R b := fun b z R => by
    rw [show 2 * π * (z : ℝ) = (z : ℝ) * (2 * π) by ring]
    simp [polar, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have hper' : ∀ (z : ℤ) (R : ℝ), polar R (2 * π * z) = (R, 0) := fun z R => by
    simpa [polar_zero] using hper 0 z R
  have hφend : ∀ s ∈ ({0, 1} : Set ℝ), ∀ R, polar R (φ s) = (R, 0) := by
    rintro s (rfl | rfl) R
    · rw [hφ0, polar_zero]
    · rw [hφ1, hper']
  -- the legs may as well be symmetric about their point
  set H₁ := straightened γo ctr P r φ with hH₁
  have hcP : ∀ j, ContinuousOn (fun x : ℝ × ℝ => P x.1 j) (Icc 0 1 ×ˢ Icc 0 1) := fun j =>
    ((continuous_apply j).comp_continuousOn hP).comp continuousOn_fst fun _ hx => hx.1
  have hco : ∀ i, ContinuousOn (fun x : ℝ × ℝ => γo x.1 i) (Icc 0 1 ×ˢ Icc 0 1) := fun i =>
    ((continuous_apply i).comp_continuousOn hγ).comp continuousOn_fst fun _ hx => hx.1
  have hcc : ContinuousOn (fun x : ℝ × ℝ => ctr x.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    hc.comp continuousOn_fst fun _ hx => hx.1
  have hcr : ContinuousOn (fun x : ℝ × ℝ => r x.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    hrc.comp continuousOn_fst fun _ hx => hx.1
  have hc₁ : ContinuousOn H₁ (Icc 0 1 ×ˢ Icc 0 1) := by
    refine continuousOn_pi.2 fun i => ?_
    rcases i with i | j
    · exact hco i
    · have hpo := continuousOn_polar hcr (hφc.comp continuous_fst).continuousOn
      have hmix : ∀ {u v : ℝ × ℝ → ℝ × ℝ}, ContinuousOn u (Icc 0 1 ×ˢ Icc 0 1) →
          ContinuousOn v (Icc 0 1 ×ˢ Icc 0 1) →
          ContinuousOn (fun x : ℝ × ℝ => (1 - x.2) • u x + x.2 • v x) (Icc 0 1 ×ˢ Icc 0 1) :=
        fun hu hv => ((continuousOn_const.sub continuousOn_snd).smul hu).add
          (continuousOn_snd.smul hv)
      fin_cases j
      exacts [(hcc.add (hmix hpo.neg (hcP 0).fst)).prodMk (hcP 0).snd,
        (hcc.add (hmix hpo (hcP 1).fst)).prodMk (hcP 1).snd]
  have hl₁ : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (H₁ x) := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    refine isLevel_placed (hlev s hs) ⟨?_, ?_⟩ fun i j => ?_
    · have hd : (1 - u) • -polar (r s) (φ s) + u • (P s 0).1 ≠
          (1 - u) • polar (r s) (φ s) + u • (P s 1).1 := by
        intro h
        have e : polar (4 * r s) (φ s) = (P s 1).1 - (P s 0).1 := by
          rw [show 4 * r s = ‖planeComplex ((P s 1).1 - (P s 0).1)‖ by simp [hr]; ring]
          exact (hpol s hs).1
        have e' : ((1 - u) / 2 + u) • ((P s 1).1 - (P s 0).1) = 0 := by
          rw [← sub_eq_zero] at h
          rw [← neg_eq_zero, ← h, show polar (r s) (φ s) = (1 / 4 : ℝ) • polar (4 * r s) (φ s) by
            simp [polar, Prod.ext_iff]; constructor <;> ring, e]
          module
        have h2 : (1 - u) / 2 + u ≠ 0 := by linarith [hu.1, hu.2]
        exact (hopp s hs).ne.1 (sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_left h2)).symm
      intro i j e
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e hd | exact absurd e.symm hd
    · intro j
      fin_cases j
      exacts [(hopp s hs).ne.2.1, (hopp s hs).ne.2.2]
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hmax s hs i)
      have hp := (norm_polar_le (r s) (φ s)).trans ((abs_of_pos (hpos s hs).1).le.trans (hrle s))
      fin_cases j
      · exact norm_convex_le hu (by rwa [norm_neg]) (le_max_left _ _)
      · exact norm_convex_le hu hp (le_max_right _ _)
  have hnil₁ : ∀ s ∈ ({0, 1} : Set ℝ), ∀ w : List (Slice κ Coupon),
      IsLevelWord (Sum.elim e (pairEnds a)) (fun u => H₁ (s, u)) 0 1 w →
      WordIsotopic (levelEnds (Sum.elim e (pairEnds a)) (H₁ (s, 0)))
        (levelEnds (Sum.elim e (pairEnds a)) (H₁ (s, 1))) w [] := by
    intro s hs w hw
    obtain ⟨hd, -, -, hgap⟩ := hflat_end s hs
    obtain ⟨hz, hz', hlt, hf, hf'⟩ := hflat s hs
    have hrs := (hpos s (hmem s hs)).1
    refine wordIsotopic_nil_of_axis (γ := fun u => ![((1 - u) • -polar (r s) (φ s) +
      u • (P s 0).1, (P s 0).2), ((1 - u) • polar (r s) (φ s) + u • (P s 1).1, (P s 1).2)])
      ?_ (hlev s (hmem s hs)) (fun u hu i j => ?_) (fun u hu => ?_) (fun u hu i j => ?_)
      (fun i h => ?_) hw (hside s hs)
    · refine (continuous_pi fun j => ?_).continuousOn
      fin_cases j <;> dsimp <;> fun_prop
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hmax s (hmem s hs) i)
      have hp := (norm_polar_le (r s) (φ s)).trans ((abs_of_pos hrs).le.trans (hrle s))
      fin_cases j
      · exact norm_convex_le hu (by rwa [norm_neg]) (le_max_left _ _)
      · exact norm_convex_le hu hp (le_max_right _ _)
    · have hd1 : (P s 1).1.1 - (P s 0).1.1 = 4 * r s := congrArg Prod.fst hd
      refine ⟨?_, ?_, ?_, hf, hf'⟩
      · simp [hφend s hs, hz]
      · simp [hφend s hs, hz']
      · simp [hφend s hs]
        nlinarith [hu.1, hu.2]
    · have hl0 := abs_lt.1 (hx s hs i 0)
      have hl1 := abs_lt.1 (hx s hs i 1)
      have hg := hgap i
      fin_cases j <;> simp [hφend s hs, abs_lt] <;> rcases hu.2.eq_or_lt with rfl | hu' <;>
        constructor <;>
          first
            | linarith
            | nlinarith [mul_lt_mul_of_pos_left hg (sub_pos.2 hu'),
                mul_le_mul_of_nonneg_left hl0.1.le hu.1, mul_le_mul_of_nonneg_left hl0.2.le hu.1,
                mul_le_mul_of_nonneg_left hl1.1.le hu.1, mul_le_mul_of_nonneg_left hl1.2.le hu.1,
                mul_pos (sub_pos.2 hu') hrs]
    · have := hgap i
      rw [h, sub_self, abs_zero] at this
      linarith
  have S₁ := wordIsotopic_of_square (Coupon := Coupon) (e' := Sum.elim e (pairEnds a)) hc₁ hl₁
      (hnil₁ 0 (by simp))
  -- they are carried along while they turn
  set H₂ : ℝ × ℝ → Level (ι ⊕ Fin 2) := fun x => (Sum.elim (γo x.1) (placed (ctr x.1) (turningLegs
      (r x.1) ((1 - x.2) + x.2 * ρ x.1) ((1 - x.2) + x.2 * ρ' x.1) (x.2 * φ x.1)
      (drawnAngle a + x.2 * (α x.1 - drawnAngle a))
      (drawnAngle a.flip + x.2 * (β x.1 - drawnAngle a.flip))))) with hH₂
  have hc₂ : ContinuousOn H₂ (Icc 0 1 ×ˢ Icc 0 1) := by
    refine continuousOn_pi.2 fun i => ?_
    rcases i with i | j
    · exact hco i
    · have hpo := continuousOn_polar hcr
        (continuous_snd.mul (hφc.comp continuous_fst)).continuousOn
      have hlen : ∀ j, ContinuousOn (fun x : ℝ × ℝ =>
          (1 - x.2) + x.2 * ‖planeComplex (P x.1 j).2‖) (Icc 0 1 ×ˢ Icc 0 1) := fun j =>
        (continuousOn_const.sub continuousOn_snd).add
          (continuousOn_snd.mul (continuous_planeComplex.comp_continuousOn (hcP j).snd).norm)
      have hang : ∀ {g : ℝ → ℝ} (b : ℝ), Continuous g →
          ContinuousOn (fun x : ℝ × ℝ => b + x.2 * (g x.1 - b)) (Icc 0 1 ×ˢ Icc 0 1) :=
        fun b hg => (continuous_const.add
          (continuous_snd.mul ((hg.comp continuous_fst).sub continuous_const))).continuousOn
      fin_cases j
      exacts [(hcc.add hpo.neg).prodMk (continuousOn_polar (hlen 0) (hang _ hαc)),
        (hcc.add hpo).prodMk (continuousOn_polar (hlen 1) (hang _ hβc))]
  have hl₂ : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (H₂ x) := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    obtain ⟨hr', hp, hp'⟩ := hpos s hs
    refine isLevel_placed (hlev s hs) (isLevel_turningLegs hr' ?_ ?_ _ _ _) fun i j =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_turningLegs_le _ _ _ _ _ _ j).trans
        (abs_of_pos hr').le) (by norm_num)) (hrn s hs i)
    all_goals
      rcases hu.1.eq_or_lt with rfl | hu'
      · norm_num
      · nlinarith [hu.2]
  have S₂ := wordIsotopic_of_square (Coupon := Coupon) (e' := Sum.elim e (pairEnds a)) hc₂ hl₂
      (fun w hw => by
    refine wordIsotopic_nil_of_const (Coupon := Coupon) hw (hl₂ _ ⟨h0, h0⟩) fun u _ => ?_
    obtain ⟨-, e₀, e₀', -⟩ := hflat_end 0 (by simp)
    simp [hH₂, hφ0, hα0, hβ0, e₀, e₀'])
  -- at the end the turn of the pair and the winding of the framings separate
  set H₃ : ℝ × ℝ → Level (ι ⊕ Fin 2) := fun x => (Sum.elim (γo 1) (placed (ctr 1) (turningLegs
      (r 1) 1 1 (2 * π * k * x.1) (drawnAngle a + 2 * π * (k + m * x.2) * x.1)
      (drawnAngle a.flip + 2 * π * (k - m * x.2) * x.1)))) with hH₃
  have hc₃ : ContinuousOn H₃ (Icc 0 1 ×ˢ Icc 0 1) := by
    refine continuousOn_pi.2 fun i => ?_
    rcases i with i | j
    · exact continuousOn_const
    · fin_cases j <;> simp only [hH₃, placed, Sum.elim_inr, turningLegs, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, polar] <;> fun_prop
  have hr1 := (hpos 1 h1).1
  have hl₃ : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (H₃ x) := fun x _ =>
    isLevel_placed (hlev 1 h1) (isLevel_turningLegs hr1 one_pos one_pos _ _ _) fun i j =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_turningLegs_le _ _ _ _ _ _ j).trans
        (abs_of_pos hr1).le) (by norm_num)) (hrn 1 h1 i)
  have S₃ := wordIsotopic_of_square (Coupon := Coupon) (e' := Sum.elim e (pairEnds a)) hc₃ hl₃
      (fun w hw => by
    refine wordIsotopic_nil_of_const (Coupon := Coupon) hw (hl₃ _ ⟨h0, h0⟩) fun u _ => ?_
    simp [hH₃])
  -- the sides are the paths of the statement
  obtain ⟨d0, e₀, e₀', hgap0⟩ := hflat_end 0 (by simp)
  obtain ⟨d1, e₁, e₁', hgap1⟩ := hflat_end 1 (by simp)
  set base := turningLegs (r 0) 1 1 0 (drawnAngle a) (drawnAngle a.flip)
  have t₁ : (fun s => H₁ (s, 1)) = fun s => (Sum.elim (γo s) (placed (ctr s) (P s))) := funext
      fun s => by
    funext i
    rcases i with i | j
    · rfl
    · fin_cases j <;> simp [hH₁, straightened, placed]
  have b₁ : EqOn (fun s => H₁ (s, 0)) (fun s => H₂ (s, 1)) (Icc 0 1) := fun s hs => by
    obtain ⟨-, hp, hp'⟩ := hpol s hs
    funext i
    rcases i with i | j
    · rfl
    · fin_cases j <;> simp [hH₁, hH₂, straightened, placed, turningLegs, hρ, hρ', hp, hp']
  have r₂ : (fun u => H₂ (1, u)) = fun u => H₃ (u, 1) := funext fun u => by
    have ea : drawnAngle a + u * (α 1 - drawnAngle a) = drawnAngle a + 2 * π * (k + m * 1) * u := by
      rw [hα1]; ring
    have eb : drawnAngle a.flip + u * (β 1 - drawnAngle a.flip) =
        drawnAngle a.flip + 2 * π * (k - m * 1) * u := by
      rw [hβ1]; ring
    simp only [hH₂, hH₃, e₁, e₁', mul_one, sub_add_cancel, hφ1, ea, eb]
    rw [show u * (2 * π * k) = 2 * π * k * u by ring]
  have r₃ : (fun v => H₃ (1, v)) = fun v => (Sum.elim (γo 1) (placed (ctr 1) (turningLegs
      (r 1) 1 1 0
      (drawnAngle a + 2 * π * m * v) (drawnAngle a.flip - 2 * π * m * v)))) := funext fun v => by
    have ea : drawnAngle a + 2 * π * (k + m * v) * 1 =
        drawnAngle a + 2 * π * m * v + 2 * π * k := by ring
    have eb : drawnAngle a.flip + 2 * π * (k - m * v) * 1 =
        drawnAngle a.flip - 2 * π * m * v + 2 * π * k := by ring
    simp only [hH₃, ea, eb]
    simp only [turningLegs, mul_one, hper, hper', polar_zero]
  have hwind := wordIsotopic_windingLegs (e := e) (a := a) (Coupon := Coupon) hr1 (hlev 1 h1)
    (hrn 1 h1) hgap1 m
    (w := levelWord (Sum.elim e (pairEnds a)) (fun v => H₃ (1, v)) 0 1) (by
      rw [← r₃]
      exact isLevelWord_levelWord zero_le_one
        (hc₃.comp (Continuous.prodMk_right 1).continuousOn fun _ hu => ⟨h1, hu⟩)
        fun _ hu => hl₃ _ ⟨h1, hu⟩)
  have b₂ : (fun s => H₂ (s, 0)) = fun s => (Sum.elim (γo s) (placed (ctr s) (turningLegs
      (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip)))) := funext fun s => by simp [hH₂]
  have b₃ : (fun u => H₃ (u, 0)) = fun u => (Sum.elim (γo 1) (placed (ctr 1) (turningLegs (r 1) 1 1
      (2 * π * k * u) (drawnAngle a + 2 * π * k * u)
        (drawnAngle a.flip + 2 * π * k * u)))) := funext fun u => by simp [hH₃]
  have c₀ : levelEnds (Sum.elim e (pairEnds a)) (H₁ (0, 0)) =
      levelEnds (Sum.elim e (pairEnds a)) (H₁ (0, 1)) :=
    (hnil₁ 0 (by simp) _ (isLevelWord_levelWord zero_le_one
      (hc₁.comp (Continuous.prodMk_right 0).continuousOn fun _ hu => ⟨h0, hu⟩)
      fun _ hu => hl₁ _ ⟨h0, hu⟩)).isPath_right
  have n₁ := hnil₁ 1 (by simp) _ (isLevelWord_levelWord (Coupon := Coupon) zero_le_one
      (hc₁.comp (Continuous.prodMk_right 1).continuousOn fun _ hu => ⟨h1, hu⟩)
      fun _ hu => hl₁ _ ⟨h1, hu⟩)
  have c₁ : levelEnds (Sum.elim e (pairEnds a)) (H₁ (1, 0)) =
      levelEnds (Sum.elim e (pairEnds a)) (H₁ (1, 1)) := n₁.isPath_right
  have g₀ : H₂ (0, 1) = H₁ (0, 0) := (b₁ h0).symm
  have g₁ : H₂ (1, 1) = H₁ (1, 0) := (b₁ h1).symm
  have g₀' : H₁ (0, 0) = (Sum.elim (γo 0) (placed (ctr 0) base)) := by
    rw [← g₀]; simp [hH₂, base, hφ0, hα0, hβ0, e₀, e₀']
  have g₁' : H₁ (1, 0) = (Sum.elim (γo 1) (placed (ctr 1) (turningLegs (r 1) 1 1 0 (drawnAngle a)
      (drawnAngle a.flip)))) := by
    rw [← g₁, show H₂ (1, 1) = H₃ (1, 1) from congrFun r₂ 1, congrFun r₃ 1]
    simp only [turningLegs, mul_one, hper]
    rw [show drawnAngle a.flip - 2 * π * m = drawnAngle a.flip + 2 * π * (-m : ℤ) by
      push_cast; ring, hper]
  have p1 : (Sum.elim (γo 1) (placed (ctr 1) (P 1))) = H₁ (1, 1) := (congrFun t₁ 1).symm
  have p0 : (Sum.elim (γo 0) (placed (ctr 0) (P 0))) = H₁ (0, 1) := (congrFun t₁ 0).symm
  refine ⟨r, k, m, hrc, fun s hs => ⟨(hpos s hs).1, hrn s hs⟩, fun s hs i =>
    (hflat_end s hs).2.2.2 i, by rw [p0, ← c₀, g₀'], by rw [p1, ← c₁, g₁'], ?_⟩
  set X₀ := (Sum.elim (γo 0) (placed (ctr 0) base))
  set X₁ := (Sum.elim (γo 1) (placed (ctr 1) (turningLegs (r 1) 1 1 0 (drawnAngle a)
      (drawnAngle a.flip))))
  set E : Level (ι ⊕ Fin 2) → List (TangleEnd κ) := levelEnds (Sum.elim e (pairEnds a))
  have q₀ : H₂ (0, 0) = X₀ := congrFun b₂ 0
  have q₁ : H₂ (1, 0) = X₁ := congrFun b₂ 1
  have u₀ : H₃ (0, 0) = X₁ := by simpa [X₁] using congrFun b₃ 0
  have u₁ : H₃ (1, 0) = X₁ := by simpa [X₁] using congrFun r₃ 0
  have v₀ : H₃ (0, 1) = X₁ := (congrFun r₂ 0).symm.trans q₁
  have v₁ : H₃ (1, 1) = X₁ := (congrFun r₂ 1).symm.trans (g₁.trans g₁')
  have A₁ : WordIsotopic (Coupon := Coupon) (E X₀) (E X₁)
      (levelWord (Sum.elim e (pairEnds a)) (fun s => (Sum.elim (γo s) (placed (ctr s) (P s)))) 0 1)
      (levelWord (Sum.elim e (pairEnds a)) (fun s => H₂ (s, 1)) 0 1) := by
    have hp : IsPath (Coupon := Coupon) (E X₀)
        (levelWord (Sum.elim e (pairEnds a)) (fun s => H₂ (s, 1)) 0 1) (E X₁) := by
      have hp := isPath_levelWord (Coupon := Coupon) (e := Sum.elim e (pairEnds a)) zero_le_one
        (γ := fun s => H₂ (s, 1))
        (hc₂.comp (Continuous.prodMk_left 1).continuousOn fun _ hs => ⟨hs, h1⟩)
        fun _ hs => hl₂ _ ⟨hs, h1⟩
      simp only [g₀, g₁, g₀', g₁'] at hp
      exact hp
    have e1 : E (H₁ (0, 1)) = E X₀ := by rw [← c₀, g₀']
    have e2 : E (H₁ (1, 1)) = E X₁ := by rw [← c₁, g₁']
    have h := (S₁.cast e1 e2).trans (WordIsotopic.of_eq (S₁.cast e1 e2).isPath_right rfl)
    rw [t₁, levelWord_congr b₁] at h
    exact h.trans (by simpa using (n₁.cast (by rw [g₁']) e2).appendLeft hp)
  have A₂ : WordIsotopic (Coupon := Coupon) (E X₀) (E X₁)
      (levelWord (Sum.elim e (pairEnds a)) (fun s => H₂ (s, 1)) 0 1)
      (levelWord (Sum.elim e (pairEnds a)) (fun s => (Sum.elim (γo s) (placed (ctr s) (turningLegs
          (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip))))) 0 1 ++
        levelWord (Sum.elim e (pairEnds a)) (fun u => H₃ (u, 1)) 0 1) := by
    have h := S₂.cast (congrArg E (g₀.trans g₀')) (congrArg E (g₁.trans g₁'))
    rwa [b₂, r₂] at h
  have hk : IsPath (Coupon := Coupon) (E X₀)
      (levelWord (Sum.elim e (pairEnds a)) (fun s => (Sum.elim (γo s) (placed (ctr s) (turningLegs
          (r s) 1 1 0 (drawnAngle a) (drawnAngle a.flip))))) 0 1) (E X₁) := by
    have hp := isPath_levelWord (Coupon := Coupon) (e := Sum.elim e (pairEnds a)) zero_le_one
      (γ := fun s => H₂ (s, 0))
      (hc₂.comp (Continuous.prodMk_left 0).continuousOn fun _ hs => ⟨hs, h0⟩)
      fun _ hs => hl₂ _ ⟨hs, h0⟩
    simp only [q₀, q₁] at hp
    rwa [b₂] at hp
  have hk' : IsPath (Coupon := Coupon) (E X₁)
      (levelWord (Sum.elim e (pairEnds a)) (fun u => H₃ (u, 0)) 0 1) (E X₁) := by
    have hp := isPath_levelWord (Coupon := Coupon) (e := Sum.elim e (pairEnds a)) zero_le_one
      (γ := fun u => H₃ (u, 0))
      (hc₃.comp (Continuous.prodMk_left 0).continuousOn fun _ hs => ⟨hs, h0⟩)
      fun _ hs => hl₃ _ ⟨hs, h0⟩
    simp only [u₀, u₁] at hp
    exact hp
  have A₃ := ((S₃.cast (congrArg E v₀) (congrArg E v₁)).trans
    (hwind.appendLeft hk')).appendLeft hk
  rw [b₃] at A₃
  exact (A₁.trans (A₂.trans A₃)).cast
    (by rw [p0]; exact (congrArg E g₀'.symm).trans c₀)
    (by rw [p1]; exact (congrArg E g₁'.symm).trans c₁)

end Decomposition

end Path

end Canon.Skein.RibbonLevel

end
