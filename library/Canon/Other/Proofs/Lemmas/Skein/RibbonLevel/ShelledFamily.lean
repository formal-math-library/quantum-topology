import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WithLegs

/-!
# The families of curves of ribbon graphs with shells

With legs from the centres of the squares to the places, a family of ribbon graphs with shells
clear of the rest is, along any path of parameters, a family of framed curves between points that
is a ribbon graph at all times.

## Main definitions

* `Canon.Skein.RibbonLevel.CouponGraph.Shelling.family`: the family of curves.

## Main statements

* `Canon.Skein.RibbonLevel.CouponGraph.Shelling.isRibbon_family`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {A : Type w} [TopologicalSpace A] {K : Strands κ Coupon}

lemma linearIndependent_neg_left {v x : Point} (h : LinearIndependent ℝ ![v, x]) :
    LinearIndependent ℝ ![-v, x] :=
  LinearIndependent.pair_iff.2 fun r w hrw => by
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (-r) w
      (by rw [neg_smul, ← smul_neg]; exact hrw)
    exact ⟨neg_eq_zero.1 h1, h2⟩

namespace Strands

variable (K) {p : Σ c, (K.label c).Port} {i i' : Fin K.numEdges}

lemma tail_ne_head (i i' : Fin K.numEdges) : (K.tail i).1 ≠ (K.head i').1 := fun h => by
  have := (K.tail i).2
  rw [h, (K.head i').2] at this
  exact Bool.noConfusion this

/-- A place belongs to one arc only. -/
lemma eq_of_stop_mem (h : Sum.inl p = (K.tail i).1 ∨ Sum.inl p = (K.head i).1)
    (h' : Sum.inl p = (K.tail i').1 ∨ Sum.inl p = (K.head i').1) : i = i' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact K.tail.injective (Subtype.ext (h.symm.trans h'))
  · exact absurd (h.symm.trans h') (K.tail_ne_head i i')
  · exact absurd (h'.symm.trans h) (K.tail_ne_head i' i)
  · exact K.head.injective (Subtype.ext (h.symm.trans h'))

end Strands

namespace CouponGraph

namespace Shelling

variable {G : CouponGraph A K} (S : G.Shelling)

lemma restParam_one (s : Stop K.label K.numBottom K.numTop) : restParam s 1 = 1 := by
  cases s <;> norm_num [restParam]

/-- A point of the square on a leg. -/
lemma legArg_mem (p : Σ c, (K.label c).Port) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ((centredPlace (K.label p.1) p.2).1 * (σ * (2 - σ)),
      σ * (centredPlace (K.label p.1) p.2).2) ∈ legCone :=
  legPath_mem (abs_centredPlace_lt _ _)
    (by simp only [centredPlace]; split_ifs <;> norm_num) hσ

/-- A point of a leg is on the square or near the centre. -/
lemma legPoint_cases (p : Σ c, (K.label c).Port) (a : A) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (∃ q ∈ centredSquare, q.2 = σ * (centredPlace (K.label p.1) p.2).2 ∧
        S.legPoint p a σ = G.squarePoint p.1 a q) ∨
      dist (S.legPoint p a σ) (G.centre p.1 a) < S.radius := by
  rcases (S.isFine p.1).eq_or_lt a _ (legArg_mem p hσ) with h | h
  · exact Or.inl ⟨_, (legArg_mem p hσ).1, rfl, by rw [legPoint, squarePoint, h]⟩
  · refine Or.inr ?_
    rwa [legPoint, dist_eq_norm, add_sub_cancel_left]

lemma legPoint_ne_loop (p : Σ c, (K.label c).Port) (a : A) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (i : Fin K.numLoops) (t : ℝ) : S.legPoint p a σ ≠ (G.loop i a t).1 := fun he => by
  rcases S.legPoint_cases p a hσ with ⟨q, hq, -, h⟩ | h
  · exact G.loop_notMem i a t p.1 q hq (he.symm.trans h)
  · rw [he] at h
    exact lt_asymm h (S.loop_far p.1 i a t)

lemma legPoint_ne_edge (p : Σ c, (K.label c).Port) (a : A) {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1)
    (i : Fin K.numEdges) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    S.legPoint p a σ ≠ ((G.edge i).curve a u).1 := fun he => by
  rcases S.legPoint_cases p a (Ico_subset_Icc_self hσ) with ⟨q, hq, hq₂, h⟩ | h
  swap
  · rw [he] at h
    exact lt_asymm h (S.edge_far p.1 i a u hu)
  have key : ∀ {f : TimedArc A} {s : Stop K.label K.numBottom K.numTop},
      StartsAt G.centre G.shell G.bottom G.top f s → (f.curve a 0).1 ≠ G.squarePoint p.1 a q := by
    intro f s hs h0
    rcases s with p' | x
    · obtain ⟨k, e, -, -, hc, -⟩ := hs a
      rw [hc] at h0
      have h1 := G.disjoint_squares a _ _ _ (centredPlace_mem (K.label p'.1) p'.2) q hq h0
      obtain ⟨c, p⟩ := p
      obtain ⟨c', p'⟩ := p'
      subst h1
      have h2 := congrArg Prod.snd ((G.shell c').injOn_square a
        (centredPlace_mem (K.label c') p') hq (add_left_cancel h0))
      rw [hq₂] at h2
      simp only [centredPlace] at h2
      split_ifs at h2 <;> linarith [hσ.1, hσ.2]
    · have h1 := G.abs_faceData_height x
      rw [← (hs a).1, h0] at h1
      exact absurd h1 (abs_lt.2 (G.square_mem p.1 a q hq)).ne
  have h' : ((G.edge i).curve a u).1 = G.squarePoint p.1 a q := he.symm.trans h
  rcases hu.1.eq_or_lt with rfl | h0
  · exact key (G.start_tail i) h'
  rcases hu.2.eq_or_lt with rfl | h1
  · exact key (G.start_head i) (by simpa using h')
  exact G.edge_notMem i a u ⟨h0, h1⟩ p.1 q hq h'

/-- Legs of different coupons are apart. -/
lemma legPoint_ne_legPoint (p p' : Σ c, (K.label c).Port) (a : A) {σ σ' : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1) (hne : p.1 ≠ p'.1) :
    S.legPoint p a σ ≠ S.legPoint p' a σ' := fun he => by
  have far : ∀ c c', c ≠ c' → 2 * S.radius < dist (G.centre c' a) (G.centre c a) :=
    fun c c' h => by simpa [G.squarePoint_zero] using S.square_far c c' a h 0 zero_mem_centredSquare
  rcases S.legPoint_cases p a hσ with ⟨q, hq, -, h⟩ | h <;>
    rcases S.legPoint_cases p' a hσ' with ⟨q', hq', -, h'⟩ | h'
  · exact hne (G.disjoint_squares a _ _ q hq q' hq' (h.symm.trans (he.trans h')))
  · rw [← he, h] at h'
    have := S.square_far p'.1 p.1 a hne.symm q hq
    linarith [dist_nonneg (x := G.squarePoint p.1 a q) (y := G.centre p'.1 a)]
  · rw [he, h'] at h
    have := S.square_far p.1 p'.1 a hne q' hq'
    linarith [dist_nonneg (x := G.squarePoint p'.1 a q') (y := G.centre p.1 a)]
  · rw [he] at h
    have := far _ _ hne
    linarith [dist_triangle_left (G.centre p'.1 a) (G.centre p.1 a) (S.legPoint p' a σ')]

/-- Legs meet only at the centres. -/
lemma legPoint_inj (p p' : Σ c, (K.label c).Port) (a : A) {σ σ' : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hσ' : σ' ∈ Icc (0 : ℝ) 1) (he : S.legPoint p a σ = S.legPoint p' a σ') :
    (p = p' ∧ σ = σ') ∨ (p.1 = p'.1 ∧ σ = 0 ∧ σ' = 0) := by
  have hc : p.1 = p'.1 := by_contra fun h => S.legPoint_ne_legPoint p p' a hσ hσ' h he
  obtain ⟨c, p⟩ := p
  obtain ⟨c', p'⟩ := p'
  subst hc
  have h := (S.isFine c).injOn a (legArg_mem ⟨c, p⟩ hσ) (legArg_mem ⟨c, p'⟩ hσ')
    (add_left_cancel he)
  obtain ⟨hx, hy⟩ := Prod.mk.inj h
  rcases hσ.1.eq_or_lt with rfl | hpos
  · refine Or.inr ⟨rfl, rfl, ?_⟩
    simp only [zero_mul, centredPlace] at hy
    split_ifs at hy <;> linarith
  left
  have hσσ : σ = σ' ∧ (centredPlace (K.label c) p).2 = (centredPlace (K.label c) p').2 := by
    simp only [centredPlace] at hy ⊢
    split_ifs at hy ⊢ <;> constructor <;> linarith [hσ'.1]
  obtain ⟨rfl, hside⟩ := hσσ
  have hne : σ * (2 - σ) ≠ 0 := mul_ne_zero hpos.ne' (by linarith [hσ.2])
  obtain rfl := centredPlace_injective (K.label c) (Prod.ext (mul_right_cancel₀ hne hx) hside)
  exact ⟨rfl, rfl⟩

lemma legPoint_eq_centre (p : Σ c, (K.label c).Port) (a : A) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (c : Fin K.numCoupons) (he : S.legPoint p a σ = G.centre c a) : p.1 = c ∧ σ = 0 := by
  have hc : p.1 = c := by
    by_contra hne
    rcases S.legPoint_cases p a hσ with ⟨q, hq, -, h⟩ | h
    · exact hne (G.disjoint_squares a _ _ q hq 0 zero_mem_centredSquare
        (h.symm.trans (he.trans (G.squarePoint_zero c a).symm)))
    · rw [he] at h
      have := S.square_far p.1 c a hne 0 zero_mem_centredSquare
      rw [G.squarePoint_zero] at this
      linarith [dist_nonneg (x := G.centre c a) (y := G.centre p.1 a)]
  obtain ⟨d, p⟩ := p
  subst hc
  refine ⟨rfl, ?_⟩
  have h0 : (0 : ℝ × ℝ) ∈ legCone := ⟨zero_mem_centredSquare, by simp⟩
  have h := (S.isFine d).injOn a (legArg_mem ⟨d, p⟩ hσ) h0
    (by simpa [legPoint, ShellData.map_zero] using he)
  have hy : σ * (centredPlace (K.label d) p).2 = 0 := congrArg Prod.snd h
  simp only [centredPlace] at hy
  split_ifs at hy <;> linarith

lemma legPoint_height (p : Σ c, (K.label c).Port) (a : A) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    S.legPoint p a σ 1 ∈ Ioo (-1 : ℝ) 1 := by
  rcases S.legPoint_cases p a hσ with ⟨q, hq, -, h⟩ | h
  · rw [h]; exact G.square_mem p.1 a q hq
  · have h1 : |S.legPoint p a σ 1 - G.centre p.1 a 1| ≤
        dist (S.legPoint p a σ) (G.centre p.1 a) := by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (S.legPoint p a σ - G.centre p.1 a) 1
    have := S.height_lt p.1 a
    exact abs_lt.1 (by
      linarith [abs_sub_abs_le_abs_sub (S.legPoint p a σ 1) (G.centre p.1 a 1)])

/-- An arc between the sides, continued at its beginning. -/
def tailArc (i : Fin K.numEdges) : TimedArc A := S.withLeg (G.edge i) (K.tail i).1 (G.start_tail i)

lemma startsAt_tailArc (i : Fin K.numEdges) :
    StartsAt G.centre G.shell G.bottom G.top (S.tailArc i).reverse (K.head i).1 :=
  S.startsAt_reverse_withLeg _ _ _ _ (G.start_head i)

/-- An arc continued by its legs at both ends, backwards. -/
def backArc (i : Fin K.numEdges) : TimedArc A :=
  S.withLeg (S.tailArc i).reverse (K.head i).1 (S.startsAt_tailArc i)

/-- An arc continued by its legs at both ends. -/
def fullArc (i : Fin K.numEdges) : TimedArc A := (S.backArc i).reverse

lemma fullArc_cases (i : Fin K.numEdges) (a : A) :
    ∃ (T : (Σ c, (K.label c).Port) → ℝ → ℝ) (U : ℝ → ℝ),
      (∀ p, Sum.inl p = (K.tail i).1 → T p 0 = 0) ∧
      (∀ p, Sum.inl p = (K.head i).1 → T p 0 = 1) ∧
      (∀ x, Sum.inr x = (K.tail i).1 → U 0 = 0) ∧
      (∀ x, Sum.inr x = (K.head i).1 → U 1 = 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (∃ p, (Sum.inl p = (K.tail i).1 ∨ Sum.inl p = (K.head i).1) ∧ ∃ σ ∈ Ico (0 : ℝ) 1,
          ((S.fullArc i).curve a t).1 = S.legPoint p a σ ∧ t = T p σ) ∨
        ∃ u ∈ Icc (0 : ℝ) 1,
          ((S.fullArc i).curve a t).1 = ((G.edge i).curve a u).1 ∧ t = U u := by
  classical
  obtain ⟨T₁, h₁, c₁⟩ := S.withLeg_cases (G.edge i) (K.tail i).1 (G.start_tail i) a
  obtain ⟨T₂, h₂, c₂⟩ :=
    S.withLeg_cases (S.tailArc i).reverse (K.head i).1 (S.startsAt_tailArc i) a
  refine ⟨fun p σ => if Sum.inl p = (K.tail i).1 then 1 - restParam (K.head i).1 (1 - T₁ σ)
      else 1 - T₂ σ, fun u => 1 - restParam (K.head i).1 (1 - restParam (K.tail i).1 u),
    fun p hp => ?_, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_, fun t ht => ?_⟩ <;>
    dsimp only
  · simp [hp, h₁, restParam_one]
  · rw [if_neg fun h => K.tail_ne_head i i (h.symm.trans hp), h₂, sub_zero]
  · rw [← hx]
    show 1 - restParam _ (1 - 0) = 0
    rw [sub_zero, restParam_one, sub_self]
  · rw [← hx, restParam_one, sub_self]
    show 1 - 0 = (1 : ℝ)
    norm_num
  rcases c₂ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ with
    ⟨p, hp, σ, hσ, he, htT⟩ | ⟨u, hu, he, htu⟩
  · refine Or.inl ⟨p, Or.inr hp.symm, σ, hσ, he, ?_⟩
    rw [if_neg fun h => K.tail_ne_head i i (h.symm.trans hp.symm)]
    linarith
  · rcases c₁ (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ with
      ⟨p, hp, σ, hσ, he', huT⟩ | ⟨v, hv, he', huv⟩
    · refine Or.inl ⟨p, Or.inl hp.symm, σ, hσ, (congrArg Prod.fst he).trans he', ?_⟩
      rw [if_pos hp.symm, show 1 - T₁ σ = u by linarith]
      linarith
    · refine Or.inr ⟨v, hv, congrArg Prod.fst (he.trans he'), ?_⟩
      show t = 1 - restParam _ (1 - restParam _ v)
      rw [show 1 - restParam (K.tail i).1 v = u by linarith]
      linarith

lemma fullArc_independent (i : Fin K.numEdges) (a : A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![(S.fullArc i).velocity a t, ((S.fullArc i).curve a t).2] := by
  refine linearIndependent_neg_left (S.withLeg_independent _ _ _ a ?_
    (TimedArc.mapsTo_one_sub ht))
  intro u hu
  exact linearIndependent_neg_left
    (S.withLeg_independent _ _ _ a (G.independent_edge i a) (TimedArc.mapsTo_one_sub hu))

/-- The family of curves along a path of parameters. -/
def family (g : ℝ → A) (hg : Continuous g) : K.Family where
  loop i p := G.loop i (g p.1) p.2
  edge i p := (S.fullArc i).curve (g p.1) p.2
  coupon c s := G.centre c (g s)
  bottom := G.bottom
  top := G.top
  continuous_loop i := (G.continuous_loop i).comp ((hg.comp continuous_fst).prodMk continuous_snd)
  differentiable_loop i s t := (G.hasDerivAt_loop i (g s) t).differentiableAt
  continuous_deriv_loop i := by
    simp only [fun (s t : ℝ) => (G.hasDerivAt_loop i (g s) t).deriv]
    exact (G.continuous_loopVelocity i).comp ((hg.comp continuous_fst).prodMk continuous_snd)
  periodic i s t := G.periodic i (g s) t
  continuous_edge i := (S.fullArc i).continuous_curve.comp
    ((hg.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ hp => ⟨mem_univ _, hp.2⟩
  differentiable_edge i s t ht :=
    ((S.fullArc i).hasDerivWithinAt (g s) t ht).differentiableWithinAt
  continuous_deriv_edge i :=
    ((S.fullArc i).continuous_velocity.comp
      ((hg.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp => ⟨mem_univ _, hp.2⟩).congr
      fun p hp => (S.fullArc i).derivWithin_eq (g p.1) hp.2
  continuous_coupon c := (G.continuous_centre c).comp hg

variable {g : ℝ → A} (hg : Continuous g) (s : ℝ)

lemma family_velocity_edge (i : Fin K.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (S.family g hg).velocity (.inr i) s t = (S.fullArc i).velocity (g s) t :=
  (S.fullArc i).derivWithin_eq (g s) ht

lemma family_velocity_loop (i : Fin K.numLoops) (t : ℝ) :
    (S.family g hg).velocity (.inl i) s t = G.loopVelocity i (g s) t :=
  (G.hasDerivAt_loop i (g s) t).deriv

/-- A continued arc starts with the data of its stop. -/
lemma withLeg_zero (f : TimedArc A) (x : Stop K.label K.numBottom K.numTop)
    (h : StartsAt G.centre G.shell G.bottom G.top f x) :
    (S.withLeg f x h).curve (g s) 0 = (S.family g hg).stopData s x := by
  rcases x with p | x
  · rw [(S.withLeg_zero_coupon f p h (g s)).1]
    rfl
  · rcases x with j | j <;> exact (h (g s)).1

/-- The arc at a stop leaves it as some arc continued there. -/
lemma exists_outward_eq (x : Stop K.label K.numBottom K.numTop) :
    ∃ r : ℝ, 0 < r ∧ ∃ (f : TimedArc A) (h : StartsAt G.centre G.shell G.bottom G.top f x),
      (S.family g hg).outward s x = r • (S.withLeg f x h).velocity (g s) 0 := by
  by_cases hx : stopArrives K.bottom K.top x = true
  · obtain ⟨i, hi⟩ := K.head.surjective ⟨x, hx⟩
    have hv : (S.family g hg).outward s x = (S.backArc i).velocity (g s) 0 := by
      rw [Strands.Family.outward, dif_pos hx, ← hi, Equiv.symm_apply_apply,
        S.family_velocity_edge hg s i (right_mem_Icc.2 zero_le_one)]
      simp [fullArc]
    obtain rfl : (K.head i).1 = x := congrArg Subtype.val hi
    exact ⟨1, one_pos, _, S.startsAt_tailArc i, by rw [hv, one_smul]; rfl⟩
  · have hx' : stopArrives K.bottom K.top x = false := by simpa using hx
    obtain ⟨i, hi⟩ := K.tail.surjective ⟨x, hx'⟩
    have hv : (S.family g hg).outward s x =
        restRate (K.head i).1 • (S.tailArc i).velocity (g s) 0 := by
      rw [Strands.Family.outward, dif_neg hx, ← hi, Equiv.symm_apply_apply,
        S.family_velocity_edge hg s i (left_mem_Icc.2 zero_le_one)]
      simp [fullArc, backArc,
        (S.withLeg_one (S.tailArc i).reverse (K.head i).1 (S.startsAt_tailArc i) (g s)).2]
    obtain rfl : (K.tail i).1 = x := congrArg Subtype.val hi
    exact ⟨_, restRate_pos (K.head i).1, _, G.start_tail i, hv⟩

/-- The arc at a place leaves the centre as a leg of a flat coupon. -/
lemma exists_outward_coupon (c : Fin K.numCoupons) : ∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧
    ∀ p : (K.label c).Port, ∃ r : ℝ, 0 < r ∧ (S.family g hg).outward s (.inl ⟨c, p⟩) =
      r • !₂[(centredPlace (K.label c) p).1 * X, (centredPlace (K.label c) p).2 * Y, 0] := by
  obtain ⟨x, y, hx, hy, he⟩ := G.isFlat c (g s)
  refine ⟨2 * x, y, by positivity, hy, fun p => ?_⟩
  obtain ⟨r, hr, f, h, hv⟩ := S.exists_outward_eq hg s (.inl ⟨c, p⟩)
  obtain ⟨r', hr', hv'⟩ := (S.withLeg_zero_coupon f ⟨c, p⟩ h (g s)).2
  refine ⟨r * r', mul_pos hr hr', ?_⟩
  rw [hv, hv', smul_smul]
  ext k; fin_cases k <;> simp [he]; left; ring

lemma exists_outward_face (x : Fin K.numBottom ⊕ Fin K.numTop) :
    0 < (if x.isRight then -1 else 1) * (S.family g hg).outward s (.inr x) 1 := by
  obtain ⟨r, hr, f, h, hv⟩ := S.exists_outward_eq hg s (.inr x)
  rw [hv, PiLp.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_pos hr (h (g s)).2

/-- The family of curves is a ribbon graph at all times. -/
theorem isRibbon_family : (S.family g hg).IsRibbon s where
  edge_zero i := by
    rw [← S.withLeg_zero hg s (G.edge i) _ (G.start_tail i)]
    show (S.backArc i).curve (g s) (1 - 0) = _
    rw [sub_zero]
    exact (S.withLeg_one _ _ (S.startsAt_tailArc i) (g s)).1.trans (by simp [tailArc])
  edge_one i := by
    rw [← S.withLeg_zero hg s _ _ (S.startsAt_tailArc i)]
    show (S.backArc i).curve (g s) (1 - 1) = _
    rw [sub_self]
    rfl
  independent e t ht := by
    rcases e with i | i
    · rw [S.family_velocity_loop hg]
      exact G.independent_loop i (g s) t
    · rw [S.family_velocity_edge hg s i ht]
      exact S.fullArc_independent i (g s) ht
  embedded e e' t ht t' ht' he := by
    rcases e with i | i <;> rcases e' with i' | i'
    · have h := G.injOn (g s) (x₁ := (Sum.inl i, t)) ht (x₂ := (Sum.inl i', t')) ht' he
      exact Or.inl (Prod.mk.inj h)
    · obtain ⟨T, U, -, -, -, -, hcases⟩ := S.fullArc_cases i' (g s)
      rcases hcases t' ht' with ⟨p, -, σ, hσ, he', -⟩ | ⟨u, hu, he', -⟩
      · exact absurd ((he.trans he').symm)
          (S.legPoint_ne_loop p (g s) (Ico_subset_Icc_self hσ) i t)
      · exact absurd (G.injOn (g s) (x₁ := (Sum.inl i, t)) ht (x₂ := (Sum.inr i', u)) hu
          (he.trans he')) (by simp)
    · obtain ⟨T, U, -, -, -, -, hcases⟩ := S.fullArc_cases i (g s)
      rcases hcases t ht with ⟨p, -, σ, hσ, he', -⟩ | ⟨u, hu, he', -⟩
      · exact absurd (he'.symm.trans he)
          (S.legPoint_ne_loop p (g s) (Ico_subset_Icc_self hσ) i' t')
      · exact absurd (G.injOn (g s) (x₁ := (Sum.inr i, u)) hu (x₂ := (Sum.inl i', t')) ht'
          (he'.symm.trans he)) (by simp)
    choose T U hT₀ hT₁ _ _ hcases using fun j => S.fullArc_cases j (g s)
    rcases hcases i t ht with ⟨p, hp, σ, hσ, h, htT⟩ | ⟨u, hu, h, htU⟩ <;>
      rcases hcases i' t' ht' with ⟨p', hp', σ', hσ', h', htT'⟩ | ⟨u', hu', h', htU'⟩
    · rcases S.legPoint_inj p p' (g s) (Ico_subset_Icc_self hσ) (Ico_subset_Icc_self hσ')
        (h.symm.trans (he.trans h')) with ⟨rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
      · obtain rfl := K.eq_of_stop_mem hp hp'
        exact Or.inl ⟨rfl, htT.trans htT'.symm⟩
      · refine Or.inr ⟨?_, ?_, p.1, h.trans (S.legPoint_zero p (g s)), rfl, rfl⟩
        · exact hp.imp (fun hp => htT.trans (hT₀ i p hp)) fun hp => htT.trans (hT₁ i p hp)
        · exact hp'.imp (fun hp => htT'.trans (hT₀ i' p' hp))
            fun hp => htT'.trans (hT₁ i' p' hp)
    · exact absurd (h.symm.trans (he.trans h')) (S.legPoint_ne_edge p (g s) hσ i' hu')
    · exact absurd (h'.symm.trans (he.symm.trans h)) (S.legPoint_ne_edge p' (g s) hσ' i hu)
    · have e := G.injOn (g s) (x₁ := (Sum.inr i, u)) hu (x₂ := (Sum.inr i', u')) hu'
        (h.symm.trans (he.trans h'))
      obtain ⟨h1, rfl⟩ := Prod.mk.inj e
      obtain rfl := Sum.inr_injective h1
      exact Or.inl ⟨rfl, htU.trans htU'.symm⟩
  loop_ne_coupon i t c h :=
    G.loop_notMem i (g s) t c 0 zero_mem_centredSquare (h.trans (G.squarePoint_zero c (g s)).symm)
  edge_ne_coupon i t ht c h := by
    obtain ⟨T, U, hT₀, hT₁, -, -, hcases⟩ := S.fullArc_cases i (g s)
    rcases hcases t (Ioo_subset_Icc_self ht) with ⟨p, hp, σ, hσ, h', htT⟩ | ⟨u, hu, h', -⟩
    · obtain ⟨-, rfl⟩ := S.legPoint_eq_centre p (g s) (Ico_subset_Icc_self hσ) c (h'.symm.trans h)
      rcases hp with hp | hp
      · exact ht.1.ne' (htT.trans (hT₀ p hp))
      · exact ht.2.ne (htT.trans (hT₁ p hp))
    · exact G.edge_ne_centre i (g s) hu c (h'.symm.trans h)
  coupon_injective c c' h := G.disjoint_squares (g s) c c' 0 zero_mem_centredSquare 0
    zero_mem_centredSquare
    ((G.squarePoint_zero c (g s)).trans (h.trans (G.squarePoint_zero c' (g s)).symm))
  isLevel_bottom := G.isLevel_bottom
  isLevel_top := G.isLevel_top
  loop_mem i t := G.loop_mem i (g s) t
  edge_mem i t ht := by
    obtain ⟨T, U, -, -, hU₀, hU₁, hcases⟩ := S.fullArc_cases i (g s)
    show ((S.fullArc i).curve (g s) t).1 1 ∈ _
    rcases hcases t (Ioo_subset_Icc_self ht) with ⟨p, -, σ, hσ, h', -⟩ | ⟨u, hu, h', htU⟩
    · rw [h']; exact S.legPoint_height p (g s) (Ico_subset_Icc_self hσ)
    rw [h']
    have key : ∀ {f : TimedArc A} {x : Stop K.label K.numBottom K.numTop},
        StartsAt G.centre G.shell G.bottom G.top f x → (∀ y, x ≠ .inr y) →
        (f.curve (g s) 0).1 1 ∈ Ioo (-1 : ℝ) 1 := by
      intro f x hs hne
      rcases x with p | y
      · obtain ⟨k, e, -, -, hc, -⟩ := hs (g s)
        rw [hc]
        exact G.square_mem p.1 (g s) _ (centredPlace_mem _ _)
      · exact absurd rfl (hne y)
    rcases hu.1.eq_or_lt with rfl | h0
    · exact key (G.start_tail i) fun y hy => ht.1.ne' (htU.trans (hU₀ y hy.symm))
    rcases hu.2.eq_or_lt with rfl | h1
    · simpa using key (G.start_head i) fun y hy => ht.2.ne (htU.trans (hU₁ y hy.symm))
    exact G.edge_mem i (g s) u ⟨h0, h1⟩
  coupon_mem c := G.centre_mem c (g s)
  outward_bottom c i := by
    obtain ⟨X, Y, -, hY, h⟩ := S.exists_outward_coupon hg s c
    obtain ⟨r, hr, e⟩ := h (.inl i)
    rw [e]
    simp [centredPlace]
    nlinarith [mul_pos hr hY]
  outward_top c j := by
    obtain ⟨X, Y, -, hY, h⟩ := S.exists_outward_coupon hg s c
    obtain ⟨r, hr, e⟩ := h (.inr j)
    rw [e]
    simp [centredPlace]
    positivity
  outward_start i := by simpa using S.exists_outward_face hg s (.inl i)
  outward_finish j := by simpa using S.exists_outward_face hg s (.inr j)
  order_bottom c i j hij := by
    obtain ⟨X, Y, hX, hY, h⟩ := S.exists_outward_coupon hg s c
    obtain ⟨r, hr, e⟩ := h (.inl i)
    obtain ⟨r', hr', e'⟩ := h (.inl j)
    have hlt : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    simp only [e, e']
    simp [centredPlace, CouponLabel.portPoint]
    field_simp
    nlinarith [mul_pos hX hY]
  order_top c i j hij := by
    obtain ⟨X, Y, hX, hY, h⟩ := S.exists_outward_coupon hg s c
    obtain ⟨r, hr, e⟩ := h (.inr i)
    obtain ⟨r', hr', e'⟩ := h (.inr j)
    have hlt : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    simp only [e, e']
    simp [centredPlace, CouponLabel.portPoint]
    field_simp
    nlinarith [mul_pos hX hY]

end Shelling

end CouponGraph

end Canon.Skein.RibbonLevel

end
