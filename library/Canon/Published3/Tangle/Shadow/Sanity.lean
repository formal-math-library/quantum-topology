/-
Tests for the shadow of a tangle isotopy.
-/
import Canon.Published3.Knot.MovingCurves.Sanity
import Canon.Published3.Tangle.Shadow

/-!
# Tests for `Published3.tangleShadow`

* The shadow is generic at the times at which the tangle is in generic position.
* Example: two strands, one of which slides over the other.  Their projections touch at one moment,
  as in Reidemeister's second move.
-/

namespace Published3

namespace TangleShadowSanity

open Set
open scoped Manifold ContDiff

variable {a c : ℕ} {F : ℝ → TangleB a c}

/-- The components of a tangle. -/
def curve (T : TangleB a c) : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ := Sum.elim T.arc T.circle

/-- The point of the tangle over a point of the shadow. -/
def up (hF : IsTangleIsotopy F) (t : ℝ) (x : (tangleShadow hF).Point) : ℝ × ℝ × ℝ :=
  curve (F t) x.1 x.2

theorem up_injective (hF : IsTangleIsotopy F) (t : ℝ) : Function.Injective (up hF t) := by
  rintro ⟨i | i, x⟩ ⟨j | j, y⟩ h
  · obtain ⟨rfl, h⟩ := (F t).arc_injective i j x x.2 y y.2 h
    exact congrArg _ (Subtype.ext h)
  · exact absurd h ((F t).arc_ne_circle i j x x.2 y)
  · exact absurd h.symm ((F t).arc_ne_circle j i y y.2 x)
  · obtain ⟨rfl, h⟩ := (F t).circle_injective i j x x.2 y y.2 h
    exact congrArg _ (Subtype.ext h)

/-- The velocity of the tangle over a point of the shadow. -/
noncomputable def velocity (hF : IsTangleIsotopy F) (t : ℝ) (x : (tangleShadow hF).Point) :
    ℝ × ℝ × ℝ :=
  deriv (curve (F t) x.1) x.2

/-- The points of a closed component all lie over the parameters in `[0, 1)`. -/
theorem exists_circle_eq (T : TangleB a c) (j : Fin c) (s : ℝ) : ∃ s' ∈ Ico (0 : ℝ) 1,
    T.circle j s' = T.circle j s ∧ deriv (T.circle j) s' = deriv (T.circle j) s := by
  have h := T.circle_periodic j
  have h' : Function.Periodic (deriv (T.circle j)) 1 := fun x => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · x) (funext h)
  exact ⟨Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, by
    rw [Int.fract, ← mul_one (⌊s⌋ : ℝ)]
    exact ⟨h.sub_int_mul_eq _, h'.sub_int_mul_eq _⟩⟩

theorem jets_eq (hF : IsTangleIsotopy F) (t : ℝ) :
    (F t).jets = range fun x => (up hF t x, velocity hF t x) := by
  ext j
  constructor
  · rintro (⟨i, s, hs, rfl⟩ | ⟨k, s, rfl⟩)
    · exact ⟨⟨.inl i, s, hs⟩, rfl⟩
    · obtain ⟨s', hs', h1, h2⟩ := exists_circle_eq (F t) k s
      exact ⟨⟨.inr k, s', hs'⟩, Prod.ext h1 h2⟩
  · rintro ⟨⟨i | k, s⟩, rfl⟩
    · exact Or.inl ⟨i, s, s.2, rfl⟩
    · exact Or.inr ⟨k, s, rfl⟩

theorem carrier_eq (hF : IsTangleIsotopy F) (t : ℝ) : (F t).carrier = range (up hF t) := by
  ext p
  constructor
  · rintro (h | h)
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 h
      exact ⟨⟨.inl i, s, hs⟩, rfl⟩
    · obtain ⟨k, s, rfl⟩ := mem_iUnion.1 h
      obtain ⟨s', hs', h1, -⟩ := exists_circle_eq (F t) k s
      exact ⟨⟨.inr k, s', hs'⟩, h1⟩
  · rintro ⟨⟨i | k, s⟩, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, s, s.2, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨k, s, rfl⟩)

theorem pos_eq (hF : IsTangleIsotopy F) (t : ℝ) (x : (tangleShadow hF).Point) :
    (tangleShadow hF).pos t x = TangleB.proj (up hF t x) := by
  rcases x with ⟨i | k, s⟩ <;> rfl

theorem partialDeriv_eq (hF : IsTangleIsotopy F) (t : ℝ) (x : (tangleShadow hF).Point) :
    (tangleShadow hF).partialDeriv 0 1 t x = TangleB.proj (velocity hF t x) := by
  rw [MovingCurvesSanity.partialDeriv_eq, iteratedDeriv_zero, iteratedDeriv_one]
  have h (f : ℝ → ℝ × ℝ × ℝ) (s : ℝ) (hf : ContDiff ℝ ∞ f) :
      deriv (fun s => TangleB.proj (f s)) s = TangleB.proj (deriv f s) := by
    let P : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    exact (P.hasFDerivAt.comp_hasDerivAt s (hf.differentiable (by simp) s).hasDerivAt).deriv
  rcases x with ⟨i | k, s⟩
  · exact h _ _ ((F t).arc_contDiff i)
  · exact h _ _ ((F t).circle_contDiff k)

/-- **The shadow is generic** at the time `t` exactly if the tangle `F t` is in generic position. -/
theorem isGenericAt_iff (hF : IsTangleIsotopy F) (t : ℝ) :
    (tangleShadow hF).IsGenericAt t ↔ (F t).HasGenericProjection := by
  have hinj := up_injective hF t
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [jets_eq hF]
      rintro _ ⟨x, rfl⟩
      exact partialDeriv_eq hF t x ▸ h.tangent_ne_zero x
    · rw [jets_eq hF]
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy hp
      have := h.transversal x y (fun e => hxy (congrArg (up hF t) e)) (by rwa [pos_eq, pos_eq])
      rwa [MovingCurvesSanity.linearIndependent_iff, partialDeriv_eq, partialDeriv_eq] at this
    · rw [carrier_eq hF]
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ hxy hyz
      rw [hinj.eq_iff, hinj.eq_iff, hinj.eq_iff]
      exact h.hasNoTriplePoint x y z (by rwa [pos_eq, pos_eq]) (by rwa [pos_eq, pos_eq])
  · rintro ⟨h1, h2, h3⟩
    rw [jets_eq hF] at h1 h2
    rw [carrier_eq hF] at h3
    refine ⟨fun x => ?_, fun x y hxy hp => ?_, fun x y z hxy hyz => ?_⟩
    · exact partialDeriv_eq hF t x ▸ h1 _ ⟨x, rfl⟩
    · rw [MovingCurvesSanity.linearIndependent_iff, partialDeriv_eq, partialDeriv_eq]
      exact h2 _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ (hinj.ne hxy) (by rwa [pos_eq, pos_eq] at hp)
    · rw [pos_eq, pos_eq] at hxy hyz
      simpa only [hinj.eq_iff] using h3 _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ hxy hyz

/-! ### Two strands that slide over each other -/

/-- The distance by which the second strand is bent to the left at the time `t`. -/
noncomputable def bend (t : ℝ) : ℝ := 1 - Real.cos (Real.pi * t) / 2

theorem bend_pos (t : ℝ) : 0 < bend t := by
  unfold bend
  linarith [Real.cos_le_one (Real.pi * t)]

theorem bend_lt (t : ℝ) : bend t < 2 := by
  unfold bend
  linarith [Real.neg_one_le_cos (Real.pi * t)]

theorem bend_half : bend (1 / 2) = 1 := by
  unfold bend
  rw [mul_one_div, Real.cos_pi_div_two]
  norm_num

/-- A vertical strand at `x = 1`, and a strand behind it that is bent to the left in the middle. -/
noncomputable def strand (t : ℝ) : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![fun s => (1, 0, s), fun s => (2 - bend t * (4 * s * (1 - s)), s * (1 - s), s)]

theorem contDiff_strand (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => strand p.1 i p.2 := by
  fin_cases i
  · exact contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)
  · refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ contDiff_snd)
    · unfold bend
      fun_prop
    · fun_prop

theorem contDiff_strand_right (t : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (strand t i) :=
  (contDiff_strand i).comp (f := fun s : ℝ => (t, s)) (contDiff_const.prodMk contDiff_id)

theorem strand_snd_snd (t : ℝ) (i : Fin 2) (s : ℝ) : (strand t i s).2.2 = s := by
  fin_cases i <;> rfl

/-- The two strands, as a tangle. -/
noncomputable def strands (t : ℝ) : TangleB 2 0 where
  width := 3
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  arc := strand t
  circle := fun j => j.elim0
  arc_contDiff := contDiff_strand_right t
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i s _ h := by
    have h1 := ((contDiff_strand_right t i).differentiable (by simp) s).hasDerivAt
    rw [h] at h1
    have h2 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s h1).unique
        ((hasDerivAt_id s).congr_of_eventuallyEq (.of_forall fun s' => strand_snd_snd t i s'))
    simp at h2
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' s hs s' hs' h := by
    obtain rfl : s = s' := by rw [← strand_snd_snd t i s, h, strand_snd_snd]
    refine ⟨?_, rfl⟩
    have hb := bend_pos t
    fin_cases i <;> fin_cases i' <;> simp [strand] at h ⊢
    · obtain ⟨h1, h | h⟩ := h
      · rw [h] at h1
        norm_num at h1
      · rw [h] at h1
        norm_num at h1
    · obtain ⟨h1, h | h⟩ := h
      · rw [h] at h1
        norm_num at h1
      · rw [h] at h1
        norm_num at h1
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox i s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hb := bend_pos t
    have hb' := bend_lt t
    have h2 : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have h3 : 4 * s * (1 - s) ≤ 1 := by nlinarith [sq_nonneg (2 * s - 1)]
    fin_cases i
    · change (0 : ℝ) < 1 ∧ (1 : ℝ) < 3 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ 0 < s ∧ s < 1
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, h0, h1⟩
    · change 0 < 2 - bend t * (4 * s * (1 - s)) ∧ 2 - bend t * (4 * s * (1 - s)) < 3 ∧
        -1 < s * (1 - s) ∧ s * (1 - s) < 1 ∧ 0 < s ∧ s < 1
      exact ⟨by nlinarith, by nlinarith, by linarith, by linarith, h0, h1⟩
  circle_mem_openBox j := j.elim0
  arc_zero_mem i := by fin_cases i <;> norm_num [strand, TangleB.endLines]
  arc_one_mem i := by fin_cases i <;> norm_num [strand, TangleB.endLines]

theorem isTangleIsotopy_strands : IsTangleIsotopy (a := 2) (c := 0) strands where
  isSmoothFamily := ⟨fun _ => rfl, fun _ => rfl, contDiff_strand, fun j => j.elim0⟩
  hasFixedEnds t i := by fin_cases i <;> simp [strand, strands]

/-- The projection of a strand: both lie over the height, and the horizontal coordinate is a
quadratic polynomial in it. -/
theorem toFun_strands (t : ℝ) (i : Fin 2) :
    (tangleShadow isTangleIsotopy_strands).toFun t (.inl i) =
      fun s => (1 + i * (1 - bend t * (4 * s * (1 - s))), s) := by
  ext s
  · fin_cases i
    · change (1 : ℝ) = _
      simp
    · change 2 - bend t * (4 * s * (1 - s)) = _
      simp
      ring
  · exact strand_snd_snd t i s

theorem hasDerivAt_strands (t : ℝ) (i : Fin 2) (s : ℝ) :
    HasDerivAt ((tangleShadow isTangleIsotopy_strands).toFun t (.inl i))
      (-(i * bend t * (4 - 8 * s)), 1) s := by
  rw [toFun_strands]
  refine HasDerivAt.prodMk ?_ (hasDerivAt_id s)
  have h := ((((hasDerivAt_id s).const_mul 4).mul ((hasDerivAt_id s).const_sub 1)).const_mul
    (bend t)).const_sub 1
  refine ((h.const_mul (i : ℝ)).const_add 1).congr_deriv ?_
  simp
  ring

theorem tangent_strands (t : ℝ) (i : Fin 2) (s : (Icc 0 1 : Set ℝ)) :
    (tangleShadow isTangleIsotopy_strands).partialDeriv 0 1 t ⟨.inl i, s⟩ =
      (-(i * bend t * (4 - 8 * s)), 1) := by
  rw [MovingCurvesSanity.partialDeriv_eq, iteratedDeriv_zero, iteratedDeriv_one]
  exact (hasDerivAt_strands t i s).deriv

/-- The middle of a strand. -/
noncomputable def middle (i : Fin 2) : (tangleShadow isTangleIsotopy_strands).Point :=
  ⟨.inl i, 1 / 2, by norm_num, by norm_num⟩

/-- At the time `1/2` the two strands have only their middles in common. -/
theorem eq_or_eq_middle {x y : (tangleShadow isTangleIsotopy_strands).Point}
    (h : (tangleShadow isTangleIsotopy_strands).pos (1 / 2) x =
      (tangleShadow isTangleIsotopy_strands).pos (1 / 2) y) :
    x = y ∨ s(x, y) = s(middle 0, middle 1) := by
  rcases x with ⟨i | j, s⟩
  · rcases y with ⟨i' | j, s'⟩
    · change (tangleShadow isTangleIsotopy_strands).toFun (1 / 2) (.inl i) s =
        (tangleShadow isTangleIsotopy_strands).toFun (1 / 2) (.inl i') s' at h
      rw [toFun_strands, toFun_strands, bend_half, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl : s = s' := Subtype.ext h2
      by_cases hi : i = i'
      · exact Or.inl (by rw [hi])
      · have h0 : (1 - 2 * (s : ℝ)) ^ 2 = 0 := by
          fin_cases i <;> fin_cases i' <;> simp at hi h1 <;> linarith
        have hs : (s : ℝ) = 1 / 2 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 h0]
        have hm (i : Fin 2) : (⟨.inl i, s⟩ : (tangleShadow isTangleIsotopy_strands).Point) =
            middle i := congrArg (Sigma.mk (Sum.inl i)) (Subtype.ext hs)
        right
        rw [hm, hm]
        fin_cases i <;> fin_cases i' <;> simp at hi ⊢
    · exact j.elim0
  · exact j.elim0

/-- **Reidemeister's second move.** When the second strand is bent further and further to the left,
its projection touches the one of the first strand at the time `1/2`. -/
theorem isTangencyAt_strands :
    (tangleShadow isTangleIsotopy_strands).IsTangencyAt (1 / 2) (middle 0) (middle 1) := by
  have hacc (i : Fin 2) : (tangleShadow isTangleIsotopy_strands).partialDeriv 0 2 (1 / 2)
      (middle i) = (8 * (i : ℝ), 0) := by
    have h : deriv ((tangleShadow isTangleIsotopy_strands).toFun (1 / 2) (.inl i)) =
        fun s => (-(i * bend (1 / 2) * (4 - 8 * s)), 1) :=
      funext fun s => (hasDerivAt_strands (1 / 2) i s).deriv
    rw [MovingCurvesSanity.partialDeriv_eq, iteratedDeriv_zero, iteratedDeriv_succ,
      iteratedDeriv_one]
    change deriv (deriv ((tangleShadow isTangleIsotopy_strands).toFun (1 / 2) (.inl i))) _ = _
    rw [h, bend_half]
    refine HasDerivAt.deriv (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
    refine ((((hasDerivAt_id _).const_mul (8 : ℝ)).const_sub 4).const_mul _).neg.congr_deriv ?_
    ring
  have hvel (i : Fin 2) : (tangleShadow isTangleIsotopy_strands).partialDeriv 1 0 (1 / 2)
      (middle i) = (-(i * (Real.pi / 2)), 0) := by
    rw [MovingCurvesSanity.partialDeriv_eq, iteratedDeriv_one]
    have h : (fun t => iteratedDeriv 0 ((tangleShadow isTangleIsotopy_strands).toFun t
        (middle i).1) (middle i).2) = fun t => (1 + i * (1 - bend t), 1 / 2) := by
      ext t
      · rw [iteratedDeriv_zero]
        change ((tangleShadow isTangleIsotopy_strands).toFun t (.inl i) (1 / 2)).1 = _
        rw [toFun_strands]
        norm_num
      · exact strand_snd_snd t i (1 / 2)
    rw [h]
    have hb : HasDerivAt bend (Real.pi / 2) (1 / 2) := by
      refine (((Real.hasDerivAt_cos _).comp (1 / 2 : ℝ) ((hasDerivAt_id _).const_mul
        Real.pi)).div_const 2).const_sub 1 |>.congr_deriv ?_
      simp only [id, mul_one_div, Real.sin_pi_div_two]
      ring
    refine HasDerivAt.deriv (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
    refine (((hb.const_sub 1).const_mul (i : ℝ)).const_add 1).congr_deriv ?_
    ring
  have htan (i : Fin 2) : (tangleShadow isTangleIsotopy_strands).partialDeriv 0 1 (1 / 2)
      (middle i) = (0, 1) := (tangent_strands _ i _).trans (by norm_num)
  have hne : middle 0 ≠ middle 1 := fun h => by
    have := congrArg Sigma.fst h
    simp [middle] at this
  refine ⟨hne, ?_, ⟨1, ?_, ?_⟩, ?_, ?_, fun z w hzw hp hs => ?_, fun x y z hxy hyz => ?_⟩
  · change (tangleShadow isTangleIsotopy_strands).toFun (1 / 2) (.inl 0) (1 / 2) =
      (tangleShadow isTangleIsotopy_strands).toFun (1 / 2) (.inl 1) (1 / 2)
    rw [toFun_strands, toFun_strands, bend_half]
    norm_num
  · rw [htan, htan, one_smul]
  · rw [htan, hacc, hacc, MovingCurvesSanity.linearIndependent_iff]
    simp
  · rw [htan, hvel, hvel, MovingCurvesSanity.linearIndependent_iff]
    simp [Real.pi_ne_zero]
  · rintro ⟨i | j, s⟩
    · exact fun h => one_ne_zero (congrArg Prod.snd ((tangent_strands _ i s).symm.trans h))
    · exact j.elim0
  · exact absurd ((eq_or_eq_middle hp).resolve_left hzw) hs
  · refine (eq_or_eq_middle hxy).imp_right fun h1 => (eq_or_eq_middle hyz).imp_right fun h2 => ?_
    rw [← h1, Sym2.eq_swap (a := x)] at h2
    exact (Sym2.congr_right.1 h2).symm

end TangleShadowSanity

end Published3
