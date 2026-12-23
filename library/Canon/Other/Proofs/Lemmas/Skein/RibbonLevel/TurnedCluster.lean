import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClusterWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Placement
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedCoupon

/-!
# Whole turns round an event cancel

A cluster whose legs make whole turns one way below and back above has the word of the cluster:
at a standard cluster a turn is the full turn of its bundle between the other strands, which is
natural, and turns are carried along the path to a standard cluster.

## Main definitions

* `Canon.Skein.RibbonLevel.Cluster.turn`: the legs turned round the vertical through the event.

## Main statements

* `Canon.Skein.RibbonLevel.Cluster.IsWord.wordIsotopic_turn`: whole turns round an event cancel.
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

namespace Cluster

variable {g : Event κ Coupon} (C : Cluster g ι)

/-- The legs of a cluster turned clockwise `θ` times round the vertical through its point. -/
def turn (θ : ℝ) : Cluster g ι :=
  (C.others, C.centre,
    fun j => (rotate (2 * π * θ) (C.below j).1, rotate (2 * π * θ) (C.below j).2),
    fun j => (rotate (2 * π * θ) (C.above j).1, rotate (2 * π * θ) (C.above j).2))

@[simp]
theorem turn_zero : C.turn 0 = C := by
  simp [turn, others, centre, below, above]

theorem periodic_turn : Function.Periodic C.turn 1 := fun θ => by
  simp [turn, rotate, mul_add]

theorem continuous_turn : Continuous fun x : Cluster g ι × ℝ => x.1.turn x.2 := by
  unfold turn rotate others centre below above
  fun_prop

variable {C}

private theorem rotate_injective (φ : ℝ) : Function.Injective (rotate φ) := fun p q h => by
  simp only [rotate, Prod.mk.injEq] at h
  have := sin_sq_add_cos_sq φ
  ext
  · linear_combination cos φ * h.1 - sin φ * h.2 - (p.1 - q.1) * this
  · linear_combination sin φ * h.1 + cos φ * h.2 - (p.2 - q.2) * this

private theorem norm_rotate_le (φ : ℝ) (p : ℝ × ℝ) : ‖rotate φ p‖ ≤ 2 * ‖p‖ := by
  have hm : ∀ x y : ℝ, |x| ≤ ‖p‖ → |y| ≤ 1 → |x * y| ≤ ‖p‖ := fun x y hx hy => by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have h1 := norm_fst_le p
  have h2 := norm_snd_le p
  rw [Real.norm_eq_abs] at h1 h2
  refine norm_prod_le_iff.2 ⟨(abs_add_le _ _).trans ?_, (abs_sub _ _).trans ?_⟩
  · linarith [hm _ _ h1 (abs_cos_le_one φ), hm _ _ h2 (abs_sin_le_one φ)]
  · linarith [hm _ _ h2 (abs_cos_le_one φ), hm _ _ h1 (abs_sin_le_one φ)]

private theorem isLevel_turn_legs {n : ℕ} {b : Level (Fin n)} (ho : IsLevel C.others)
    (hb : IsLevel b) (hn : ∀ i j, 4 * ‖(b j).1‖ < ‖(C.others i).1 - C.centre‖) (φ : ℝ) :
    IsLevel (Sum.elim C.others fun j => (C.centre + rotate φ (b j).1, rotate φ (b j).2)) := by
  have h0 : rotate φ 0 = 0 := by simp [rotate]
  have key : ∀ i j, (C.others i).1 ≠ C.centre + rotate φ (b j).1 := fun i j e => by
    have := hn i j
    rw [e, add_sub_cancel_left] at this
    linarith [norm_rotate_le φ (b j).1, norm_nonneg (b j).1]
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (ho.1 e)
    · exact absurd e (key i j)
    · exact absurd e.symm (key j i)
    · exact congrArg Sum.inr (hb.1 (rotate_injective φ (add_left_cancel e)))
  · rintro (i | i)
    exacts [ho.2 i, fun h => hb.2 i (rotate_injective φ (h.trans h0.symm))]

/-- A turned valid cluster still has levels just below and just above it. -/
theorem IsValid.isLevel_turn (h : C.IsValid) (θ : ℝ) :
    IsLevel (C.turn θ).belowLevel ∧ IsLevel (C.turn θ).aboveLevel :=
  ⟨isLevel_turn_legs h.isLevel_others h.shaped.isLevel.1 h.near_below _,
    isLevel_turn_legs h.isLevel_others h.shaped.isLevel.2 h.near_above _⟩

variable [Fintype ι] {e : ι → TangleEnd κ}

private theorem wordIsotopic_levelWord_turn {n : ℕ} {b : Level (Fin n)}
    {f : Fin n → TangleEnd κ} (hC : C.IsStandard e)
    (hn : ∀ i j, 4 * ‖(b j).1‖ < ‖(C.others i).1 - C.centre‖)
    (hax : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (f j))
    (hmono : StrictMono fun j => (b j).1.1) (o : Bool) :
    WordIsotopic (Coupon := Coupon)
      (C.leftEnds e ++ List.ofFn f ++ C.rightEnds e) (C.leftEnds e ++ List.ofFn f ++ C.rightEnds e)
      (levelWord (Sum.elim e f) (fun u => Sum.elim C.others fun j =>
        (C.centre + rotate (bif o then 2 * π * u else -(2 * π * u)) (b j).1,
          rotate (bif o then 2 * π * u else -(2 * π * u)) (b j).2)) 0 1)
      ((fullTurnWord o (List.ofFn f)).map (Slice.whisker · (C.leftEnds e) (C.rightEnds e))) := by
  rw [List.ofFn_eq_map, List.append_assoc]
  refine wordIsotopic_levelWord_turned_beside f o hax hmono C.centre hC.isLevel_others
    (fun i e' => hC.ne_centre i (Prod.ext e' ((hC.others_axis i).1.trans hC.centre_axis.symm)))
    fun i j => ?_
  have h := hn i j
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, (hax j).1,
    (hC.others_axis i).1, hC.centre_axis, abs_zero, sub_zero,
    max_eq_left (abs_nonneg ((b j).1.1)),
    max_eq_left (abs_nonneg ((C.others i).1.1 - C.centre.1))] at h
  linarith [abs_nonneg ((b j).1.1)]

/-- Turns below and above a standard cluster cancel. -/
private theorem IsStandard.wordIsotopic_turn (h : C.IsStandard e) (m : ℤ) :
    WordIsotopic (levelEnds (belowEnd e g) C.belowLevel) (levelEnds (aboveEnd e g) C.aboveLevel)
      (levelWord (belowEnd e g) (fun u => (C.turn (m * (1 - u))).belowLevel) 0 1 ++
        (C.paddedWord e ++ levelWord (aboveEnd e g) (fun u => (C.turn (m * u)).aboveLevel) 0 1))
      (C.paddedWord e) := by
  have hl := h.toIsValid.isLevel_turn
  have hc : Continuous fun θ => C.turn θ := continuous_turn.comp (by fun_prop : Continuous
    fun θ : ℝ => (C, θ))
  have := wordIsotopic_turns (Coupon := Coupon) (e := belowEnd e g) (e' := aboveEnd e g)
    (P := fun θ => (C.turn θ).belowLevel) (P' := fun θ => (C.turn θ).aboveLevel)
    (v := C.paddedWord e) (continuous_belowLevel.comp hc) (fun θ => (hl θ).1)
    (C.periodic_turn.comp belowLevel) (continuous_aboveLevel.comp hc) (fun θ => (hl θ).2)
    (C.periodic_turn.comp aboveLevel) ?_ m
  · simpa using this
  intro σ hσ
  obtain ⟨o, rfl⟩ : ∃ o : Bool, σ = bif o then 1 else -1 := by
    rcases hσ with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have B := wordIsotopic_levelWord_turn (Coupon := Coupon) (f := g.src.get) h h.near_below
    h.below_axis h.strictMono_below (!o)
  have A := wordIsotopic_levelWord_turn (Coupon := Coupon) (f := g.tgt.get) h h.near_above
    h.above_axis h.strictMono_above o
  have eB : (fun u : ℝ => (C.turn ((bif o then 1 else -1) * (1 - u))).belowLevel) =
      fun u => Sum.elim C.others fun j =>
        (C.centre + rotate (bif !o then 2 * π * u else -(2 * π * u)) (C.below j).1,
          rotate (bif !o then 2 * π * u else -(2 * π * u)) (C.below j).2) := by
    funext u i
    have hu : C.turn ((bif o then 1 else -1) * (1 - u)) = C.turn (bif o then -u else u) := by
      cases o
      · rw [show (bif false then (1 : ℝ) else -1) * (1 - u) = u - 1 by simp,
          C.periodic_turn.sub_eq]; rfl
      · rw [show (bif true then (1 : ℝ) else -1) * (1 - u) = -u + 1 by simp; ring,
          C.periodic_turn]; rfl
    rw [hu]
    rcases i with i | j
    · rfl
    · cases o <;> simp [turn, belowLevel, others, centre, below]
  have eA : (fun u : ℝ => (C.turn ((bif o then 1 else -1) * u)).aboveLevel) =
      fun u => Sum.elim C.others fun j =>
        (C.centre + rotate (bif o then 2 * π * u else -(2 * π * u)) (C.above j).1,
          rotate (bif o then 2 * π * u else -(2 * π * u)) (C.above j).2) := by
    funext u i
    rcases i with i | j
    · rfl
    · cases o <;> simp [turn, aboveLevel, others, centre, above, mul_neg]
  rw [← eB] at B
  rw [← eA] at A
  rw [List.ofFn_get] at A B
  have hw : IsPath (C.leftEnds e ++ g.src ++ C.rightEnds e) (C.paddedWord e)
      (C.leftEnds e ++ g.tgt ++ C.rightEnds e) := by
    simpa [paddedWord] using g.isPath_drawnWord.whisker (C.leftEnds e) (C.rightEnds e)
  simp only [turn_zero, h.levelEnds_belowLevel, h.levelEnds_aboveLevel]
  have t1 := B.append (A.appendLeft hw)
  have n1 := ((wordIsotopic_fullTurnWord_natural o g.isPath_drawnWord).appendLeft
    (isPath_fullTurnWord (Coupon := Coupon) (!o) g.src)).whisker (C.leftEnds e) (C.rightEnds e)
  have n2 := (((wordIsotopic_fullTurnWord_cancel (!o) g.src).appendRight
    g.isPath_drawnWord).whisker (C.leftEnds e) (C.rightEnds e))
  simp only [paddedWord, Bool.not_not, List.map_append, List.append_assoc, List.nil_append]
    at t1 n1 n2 ⊢
  exact (t1.trans n1).trans n2

/-- Whole turns round an event, one way below and back above, leave a word of its cluster. -/
theorem IsWord.wordIsotopic_turn {w : List (Slice κ Coupon)} (h : C.IsWord e w) (m : ℤ) :
    WordIsotopic (levelEnds (belowEnd e g) C.belowLevel) (levelEnds (aboveEnd e g) C.aboveLevel)
      (levelWord (belowEnd e g) (fun u => (C.turn (m * (1 - u))).belowLevel) 0 1 ++
        (w ++ levelWord (aboveEnd e g) (fun u => (C.turn (m * u)).aboveLevel) 0 1)) w := by
  obtain ⟨γ, hγ, hv, rfl, hstd, rfl⟩ := h
  have hc : ContinuousOn (fun x : ℝ × ℝ => (γ x.1).turn x.2) (Icc 0 1 ×ˢ univ) :=
    continuous_turn.comp_continuousOn
      ((hγ.comp continuousOn_fst fun _ hx => hx.1).prodMk continuousOn_snd)
  have := wordIsotopic_turns_push (Coupon := Coupon) (e := belowEnd e g) (e' := aboveEnd e g)
    (H := fun x => ((γ x.1).turn x.2).belowLevel) (H' := fun x => ((γ x.1).turn x.2).aboveLevel)
    (continuous_belowLevel.comp_continuousOn hc) (fun x hx => ((hv _ hx.1).isLevel_turn _).1)
    (fun s => (γ s).periodic_turn.comp belowLevel)
    (continuous_aboveLevel.comp_continuousOn hc) (fun x hx => ((hv _ hx.1).isLevel_turn _).2)
    (fun s => (γ s).periodic_turn.comp aboveLevel) m (v := (γ 1).paddedWord e)
    (by simpa using hstd.wordIsotopic_turn m)
  simpa using this

end Cluster

end Canon.Skein.RibbonLevel

end
