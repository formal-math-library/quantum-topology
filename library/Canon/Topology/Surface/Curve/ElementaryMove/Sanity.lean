import Canon.Lemmas.Surface.LimaconArc
import Canon.Lemmas.Surface.SwungCurves
import Canon.Topology.Surface.Curve.ElementaryMove
import Canon.Topology.Surface.Curve.GoldmanBracket

/-!
# Tests for `Surface.GenericCurve.IsElementaryMove`

* Properties of the moves. The relation is symmetric, which gives the two directions of a move;
  it holds for `j = 1`, `2`, `3` only; both curves are generic immersions; a move changes the
  curve, and the two curves agree somewhere. In the move `(w1)` the two curves agree off an
  interval on which one of them is injective and the other has exactly one double point. A move
  of an injective curve makes a curve which is not injective, and it is not the move `(w3)`.
* Example: the birth of a monogon. The limaçon `z ↦ (1 + (5/3) Re z) z` with its inner loop
  arises by the move `(w1)` from the curve without the loop, which agrees with it on the right
  half of the circle; the embedded disc is the unit disc of the plane. In the other direction the
  loop dies. The limaçon arises from the curve without the loop by no other move.
* Non-examples. No curve is related to itself. The curve without the loop is not related to a
  translate of it, which differs from it everywhere. A constant map and the circle run four
  times are not generic and are related to nothing. The move from the curve without the loop to
  the limaçon is neither `(w2)` nor `(w3)`.
* Examples: the bigon and the jump over a double point. Two disjoint circles, one of which is
  pushed across the other near `-1`, are related by the move `(w2)` and by no other; two
  crossing curves and a third one, which swings over their crossing, are related by `(w3)`, and
  neither triple is related to itself.
* Link: the generic immersions are those of `IsGenericImmersion`.
-/

namespace Surface.GenericCurve.Sanity

open Set ClosedCurve
open scoped Manifold ContDiff

section Pictures

variable {j : ℕ} {a b : Picture j}

/-- The crossings of a picture depend only on its arcs on `[0, 1]`. -/
theorem crossings_congr (h : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, a k t = b k t) (k l : Fin j) :
    crossings a k l = crossings b k l := by
  ext ⟨s, t⟩
  constructor
  · rintro ⟨hs, ht, hst, hne⟩
    exact ⟨hs, ht, by rw [← h k s hs, ← h l t ht]; exact hst, hne⟩
  · rintro ⟨hs, ht, hst, hne⟩
    exact ⟨hs, ht, by rw [h k s hs, h l t ht]; exact hst, hne⟩

/-- No picture is paired with a picture which has the same crossings. -/
theorem not_isPicturePair_of_crossings_eq (h : ∀ k l, crossings a k l = crossings b k l) :
    ¬ IsPicturePair j a b := by
  rcases j with _ | _ | _ | _ | j
  · exact id
  · rintro ⟨h1, h2⟩
    rw [← h, h1, ncard_empty] at h2
    exact absurd h2 (by norm_num)
  · rintro ⟨-, h1, h2⟩
    rw [← h, h1, ncard_empty] at h2
    exact absurd h2 (by norm_num)
  · rintro ⟨-, h1, h2⟩
    obtain ⟨⟨s, t⟩, hst⟩ : (crossings a 0 1).Nonempty :=
      nonempty_of_ncard_ne_zero (by rw [(h1 0 1 (by decide)).1]; exact one_ne_zero)
    obtain ⟨⟨s', t'⟩, hst'⟩ : (crossings a 0 2).Nonempty :=
      nonempty_of_ncard_ne_zero (by rw [(h1 0 2 (by decide)).1]; exact one_ne_zero)
    rcases h2 0 1 2 (by decide) (by decide) (by decide) s t s' t' s t s' t' hst hst'
      (h 0 1 ▸ hst) (h 0 2 ▸ hst') with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact lt_asymm h3 h4
    · exact lt_asymm h3 h4
  · exact id

end Pictures

section Carried

variable {M S : Type*} {j : ℕ} {f g : M → S}

/-- A crossing of a picture is a double point of the curve which carries the picture. -/
theorem not_injective_of_mem_crossings {φ : EuclideanSpace ℝ (Fin 2) → S} {e : Fin j → ℝ → M}
    {a : Picture j} (he : InjOn (fun kt : Fin j × ℝ => e kt.1 kt.2) (univ ×ˢ Icc 0 1))
    (hf : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, f (e k t) = φ (a k t)) {k l : Fin j} {s t : ℝ}
    (h : (s, t) ∈ crossings a k l) : ¬ Function.Injective f := by
  obtain ⟨hs, ht, hst, hne⟩ := h
  intro hinj
  have h1 : e k s = e l t := hinj (by rw [hf k s hs, hf l t ht, hst])
  have h2 := Prod.mk.inj (@he (k, s) (mk_mem_prod (mem_univ _) hs) (l, t)
    (mk_mem_prod (mem_univ _) ht) h1)
  exact hne h2.1 h2.2

/-- In the move `(w1)` the curve which carries the picture without crossings is injective on
the interval, and the other curve has exactly one double point on it. -/
theorem injOn_and_existsUnique_of_isPicturePair {φ : EuclideanSpace ℝ (Fin 2) → S}
    (hφ : Function.Injective φ) {e : ℝ → M} {a b : Picture 1}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, f (e t) = φ (a 0 t))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, g (e t) = φ (b 0 t)) (h : IsPicturePair 1 a b) :
    InjOn (f ∘ e) (Icc 0 1) ∧
      ∃! p, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s ≠ t ∧ g (e s) = p ∧ g (e t) = p := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro s hs t ht hst
    by_contra hne
    have h3 : (s, t) ∈ crossings a 0 0 :=
      ⟨hs, ht, hφ (by rw [← hf s hs, ← hf t ht]; exact hst), fun _ => hne⟩
    rw [h1] at h3
    exact h3
  · obtain ⟨⟨s₀, t₀⟩, q, hpq, hset⟩ := ncard_eq_two.1 h2
    have hp : (s₀, t₀) ∈ crossings b 0 0 := hset ▸ mem_insert _ _
    have hne : s₀ ≠ t₀ := hp.2.2.2 rfl
    have heq : b 0 s₀ = b 0 t₀ := hp.2.2.1
    have hswap : (t₀, s₀) ∈ crossings b 0 0 := ⟨hp.2.1, hp.1, heq.symm, fun _ => hne.symm⟩
    have hq : q = (t₀, s₀) := by
      rw [hset] at hswap
      rcases hswap with h' | h'
      · exact absurd (congrArg Prod.fst h') hne.symm
      · exact (mem_singleton_iff.1 h').symm
    have hg0 : g (e t₀) = g (e s₀) := by rw [hg s₀ hp.1, hg t₀ hp.2.1, heq]
    refine ⟨g (e s₀), ⟨s₀, hp.1, t₀, hp.2.1, hne, rfl, hg0⟩, ?_⟩
    rintro P ⟨s, hs, t, ht, hst, rfl, hP⟩
    have hmem : (s, t) ∈ crossings b 0 0 :=
      ⟨hs, ht, hφ (by rw [← hg s hs, ← hg t ht]; exact hP.symm), fun _ => hst⟩
    rw [hset, hq] at hmem
    rcases hmem with h' | h'
    · rw [(Prod.mk.inj h').1]
    · rw [(Prod.mk.inj (mem_singleton_iff.1 h')).1, hg0]

end Carried

section Move

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  [T2Space M] [CompactSpace M] [IsManifold (𝓡 1) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [T2Space S]
  [IsManifold (𝓡 2) ∞ S] {j : ℕ} {f g : M → S}

/-- Both curves of an elementary move are generic immersions. -/
theorem isGeneric_of_isElementaryMove (h : IsElementaryMove j f g) : IsGeneric f ∧ IsGeneric g :=
  ⟨h.1, h.2.1⟩

/-- **Either direction.** The relation is symmetric: if `g` arises from `f` by the move `(wj)`,
then `f` arises from `g` by the same move in the other direction. -/
theorem isElementaryMove_comm : IsElementaryMove j f g ↔ IsElementaryMove j g f := by
  have key : ∀ f g : M → S, IsElementaryMove j f g → IsElementaryMove j g f := by
    rintro f g ⟨hf, hg, φ, e, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨hg, hf, φ, e, b, a, h1, h2, h3, h4, h5, fun x hx => (h6 x hx).symm,
      fun k t ht => ⟨(h7 k t ht).2, (h7 k t ht).1⟩, fun k => ?_, h9.symm⟩
    obtain ⟨ha, hb, h0, h1', hn0, hn1, hlt⟩ := h8 k
    exact ⟨hb, ha, h0.symm, h1'.symm, h0 ▸ hn0, h1' ▸ hn1,
      fun t ht => ⟨(hlt t ht).2, (hlt t ht).1⟩⟩
  exact ⟨key f g, key g f⟩

/-- **Three moves.** There is a move `(wj)` for `j = 1`, `2` and `3` only. -/
theorem eq_one_or_of_isElementaryMove (h : IsElementaryMove j f g) : j = 1 ∨ j = 2 ∨ j = 3 := by
  obtain ⟨-, -, φ, e, a, b, -, -, -, -, -, -, -, -, h9⟩ := h
  rcases j with _ | _ | _ | _ | j
  · exact (h9.elim id id).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact (h9.elim id id).elim

/-- **A move changes the curve.** No generic immersion arises from itself by an elementary
move: the two pictures of a move are different. -/
theorem ne_of_isElementaryMove (h : IsElementaryMove j f g) : f ≠ g := by
  rintro rfl
  obtain ⟨-, -, φ, e, a, b, -, -, h3, -, -, -, h7, -, h9⟩ := h
  have hab : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, a k t = b k t := fun k t ht =>
    h3 ((h7 k t ht).1.symm.trans (h7 k t ht).2)
  rcases h9 with h9 | h9
  · exact not_isPicturePair_of_crossings_eq (crossings_congr hab) h9
  · exact not_isPicturePair_of_crossings_eq (fun k l => (crossings_congr hab k l).symm) h9

/-- **The curves agree at the ends of the intervals.** The two curves of an elementary move
agree at some point. -/
theorem exists_eq_of_isElementaryMove (h : IsElementaryMove j f g) : ∃ x, f x = g x := by
  have hj := eq_one_or_of_isElementaryMove h
  obtain ⟨-, -, φ, e, a, b, -, -, -, -, -, -, h7, h8, -⟩ := h
  have hpos : 0 < j := by
    rcases hj with rfl | rfl | rfl <;> norm_num
  refine ⟨e ⟨0, hpos⟩ 0, ?_⟩
  rw [(h7 _ 0 (left_mem_Icc.2 zero_le_one)).1, (h7 _ 0 (left_mem_Icc.2 zero_le_one)).2,
    (h8 _).2.2.1]

/-- **The monogon move.** In the move `(w1)` the two curves agree off one interval of `M`. On
that interval one of them is injective, and the other has exactly one double point: the arc
without crossings is embedded in the surface, and the other arc makes one loop. -/
theorem exists_injOn_of_isElementaryMove_one (h : IsElementaryMove 1 f g) :
    ∃ e : ℝ → M, Continuous e ∧ InjOn e (Icc 0 1) ∧ (∀ x, x ∉ e '' Icc 0 1 → f x = g x) ∧
      ((InjOn (f ∘ e) (Icc 0 1) ∧
          ∃! p, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s ≠ t ∧ g (e s) = p ∧ g (e t) = p) ∨
        (InjOn (g ∘ e) (Icc 0 1) ∧
          ∃! p, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s ≠ t ∧ f (e s) = p ∧ f (e t) = p)) := by
  obtain ⟨-, -, φ, e, a, b, -, -, h3, h4, h5, h6, h7, -, h9⟩ := h
  refine ⟨e 0, (h4 0).continuous, fun s hs t ht hst => ?_,
    fun x hx => h6 x fun k t ht hk => hx ⟨t, ht, ?_⟩, ?_⟩
  · exact (Prod.mk.inj (@h5 (0, s) (mk_mem_prod (mem_univ _) hs) (0, t)
      (mk_mem_prod (mem_univ _) ht) hst)).2
  · rw [← hk, Subsingleton.elim k 0]
  · rcases h9 with h9 | h9
    · exact Or.inl (injOn_and_existsUnique_of_isPicturePair h3 (fun t ht => (h7 0 t ht).1)
        (fun t ht => (h7 0 t ht).2) h9)
    · exact Or.inr (injOn_and_existsUnique_of_isPicturePair h3 (fun t ht => (h7 0 t ht).2)
        (fun t ht => (h7 0 t ht).1) h9)

/-- **Moves of an embedded curve.** An elementary move of an injective generic immersion makes
a curve which is not injective, and it is not the move `(w3)`: it is the birth of a monogon or of
a bigon. -/
theorem not_injective_of_isElementaryMove (h : IsElementaryMove j f g)
    (hf : Function.Injective f) : ¬ Function.Injective g ∧ j ≠ 3 := by
  have hj := eq_one_or_of_isElementaryMove h
  obtain ⟨-, -, φ, e, a, b, -, -, -, -, h5, -, h7, -, h9⟩ := h
  have hfa : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, f (e k t) = φ (a k t) := fun k t ht => (h7 k t ht).1
  have hgb : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, g (e k t) = φ (b k t) := fun k t ht => (h7 k t ht).2
  rcases hj with rfl | rfl | rfl
  · refine ⟨?_, by decide⟩
    rcases h9 with ⟨-, h2⟩ | ⟨-, h2⟩
    · obtain ⟨⟨s, t⟩, hst⟩ : (crossings b 0 0).Nonempty :=
        nonempty_of_ncard_ne_zero (by rw [h2]; exact two_ne_zero)
      exact not_injective_of_mem_crossings h5 hgb hst
    · obtain ⟨⟨s, t⟩, hst⟩ : (crossings a 0 0).Nonempty :=
        nonempty_of_ncard_ne_zero (by rw [h2]; exact two_ne_zero)
      exact absurd hf (not_injective_of_mem_crossings h5 hfa hst)
  · refine ⟨?_, by decide⟩
    rcases h9 with ⟨-, -, h2⟩ | ⟨-, -, h2⟩
    · obtain ⟨⟨s, t⟩, hst⟩ : (crossings b 0 1).Nonempty :=
        nonempty_of_ncard_ne_zero (by rw [h2]; exact two_ne_zero)
      exact not_injective_of_mem_crossings h5 hgb hst
    · obtain ⟨⟨s, t⟩, hst⟩ : (crossings a 0 1).Nonempty :=
        nonempty_of_ncard_ne_zero (by rw [h2]; exact two_ne_zero)
      exact absurd hf (not_injective_of_mem_crossings h5 hfa hst)
  · exfalso
    rcases h9 with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · obtain ⟨⟨s, t⟩, hst⟩ : (crossings a 0 1).Nonempty :=
        nonempty_of_ncard_ne_zero (by rw [(h2 0 1 (by decide)).1]; exact one_ne_zero)
      exact not_injective_of_mem_crossings h5 hfa hst hf
    · obtain ⟨⟨s, t⟩, hst⟩ : (crossings a 0 1).Nonempty :=
        nonempty_of_ncard_ne_zero (by rw [(h2 0 1 (by decide)).2]; exact one_ne_zero)
      exact not_injective_of_mem_crossings h5 hfa hst hf

end Move

section Limacon

/-- The limaçon with its loop removed is a generic immersion: it is an injective immersion. -/
theorem isGeneric_limaconOval : IsGeneric (limaconOval : Circle → EuclideanSpace ℝ (Fin 2)) :=
  ⟨limaconOval.contMDiff, injective_mfderiv_limaconOval,
    fun _ _ hxy h => absurd (injective_limaconOval h) hxy,
    fun p => (encard_preimage_limaconOval_le_one p).trans (by norm_num)⟩

/-- The limaçon is a generic immersion: its only self-intersection is a transverse double point
at the origin. -/
theorem isGeneric_limacon : IsGeneric (limacon : Circle → EuclideanSpace ℝ (Fin 2)) :=
  ⟨limacon.contMDiff, injective_mfderiv_limacon, fun _ _ hxy h => range_sup_range_limacon hxy h,
    encard_preimage_limacon_le⟩

/-- **Example: the birth of a monogon.** The limaçon `z ↦ (1 + (5/3) Re z) z` arises by the
move `(w1)` from the curve without its inner loop. The two curves agree on the right half of the
circle; along the left half, from `i` through `-1` to `-i`, both run inside the unit disc of the
plane from `(0, 1)` to `(0, -1)`, the one without crossing itself, the limaçon crossing itself
once, at the origin. -/
theorem isElementaryMove_limaconOval_limacon :
    IsElementaryMove 1 (limaconOval : Circle → EuclideanSpace ℝ (Fin 2)) limacon := by
  refine ⟨isGeneric_limaconOval, isGeneric_limacon, id, fun _ => leftArc, fun _ => ovalArc,
    fun _ => loopArc, contMDiff_id, fun u => ?_, Function.injective_id,
    fun _ => contMDiff_leftArc, injOn_leftArc_prod,
    fun x hx => limaconOval_eq_limacon_of_forall_ne (hx 0), fun _ t _ => ⟨rfl, rfl⟩,
    fun _ => ⟨continuous_ovalArc, continuous_loopArc, ovalArc_zero, ovalArc_one,
      mem_sphere_zero_iff_norm.2 norm_ovalArc_zero, mem_sphere_zero_iff_norm.2 norm_ovalArc_one,
      fun t ht => ⟨mem_ball_zero_iff.2 (norm_ovalArc_lt ht),
        mem_ball_zero_iff.2 (norm_loopArc_lt ht)⟩⟩,
    Or.inl ⟨setOf_ovalArc_eq, ncard_setOf_loopArc_eq⟩⟩
  rw [mfderiv_id]
  exact Function.injective_id

/-- **Example: the death of a monogon.** In the other direction, the curve without the loop
arises from the limaçon by the move `(w1)`. -/
theorem isElementaryMove_limacon_limaconOval :
    IsElementaryMove 1 (limacon : Circle → EuclideanSpace ℝ (Fin 2)) limaconOval :=
  isElementaryMove_comm.1 isElementaryMove_limaconOval_limacon

/-- **Non-example: no move.** The curve without the loop does not arise from itself by an
elementary move. -/
theorem not_isElementaryMove_limaconOval_self (j : ℕ) :
    ¬ IsElementaryMove j (limaconOval : Circle → EuclideanSpace ℝ (Fin 2)) limaconOval :=
  fun h => ne_of_isElementaryMove h rfl

/-- **Non-example: no move.** The limaçon does not arise from itself by an elementary move. -/
theorem not_isElementaryMove_limacon_self (j : ℕ) :
    ¬ IsElementaryMove j (limacon : Circle → EuclideanSpace ℝ (Fin 2)) limacon :=
  fun h => ne_of_isElementaryMove h rfl

/-- **Non-example: the wrong move.** The limaçon does not arise from the curve without the loop
by the move `(w3)`: that curve has no double point. -/
theorem not_isElementaryMove_three_limaconOval (g : Circle → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsElementaryMove 3 (limaconOval : Circle → EuclideanSpace ℝ (Fin 2)) g :=
  fun h => (not_injective_of_isElementaryMove h injective_limaconOval).2 rfl

/-- **Non-example: the wrong move.** The limaçon does not arise from the curve without the loop
by the move `(w2)`: the limaçon has one double point only, and a bigon has two corners. -/
theorem not_isElementaryMove_two_limaconOval_limacon :
    ¬ IsElementaryMove 2 (limaconOval : Circle → EuclideanSpace ℝ (Fin 2)) limacon := by
  rintro ⟨-, -, φ, e, a, b, -, -, -, -, h5, -, h7, -, h9⟩
  rcases h9 with ⟨-, -, h2⟩ | ⟨-, -, h2⟩
  · obtain ⟨p, q, hpq, hset⟩ := ncard_eq_two.1 h2
    have hp : p ∈ crossings b 0 1 := hset ▸ mem_insert _ _
    have hq : q ∈ crossings b 0 1 := hset ▸ mem_insert_of_mem _ rfl
    have key : ∀ r ∈ crossings b 0 1,
        (e 0 r.1 : ℂ).re = -3 / 5 ∧ e 1 r.2 = (e 0 r.1)⁻¹ := fun r hr => by
      have h1 : limacon (e 0 r.1) = limacon (e 1 r.2) := by
        rw [(h7 0 r.1 hr.1).2, (h7 1 r.2 hr.2.1).2, hr.2.2.1]
      have hne : e 0 r.1 ≠ e 1 r.2 := fun h' =>
        absurd (Prod.mk.inj (@h5 (0, r.1) (mk_mem_prod (mem_univ _) hr.1) (1, r.2)
          (mk_mem_prod (mem_univ _) hr.2.1) h')).1 (by decide)
      exact limacon_eq_imp h1 hne
    obtain ⟨hp1, hp2⟩ := key p hp
    obtain ⟨hq1, hq2⟩ := key q hq
    rcases eq_or_eq_inv_of_re_eq (hp1.trans hq1.symm) with h' | h'
    · have e1 : q.1 = p.1 := (Prod.mk.inj (@h5 (0, q.1) (mk_mem_prod (mem_univ _) hq.1)
        (0, p.1) (mk_mem_prod (mem_univ _) hp.1) h')).2
      have e2 : e 1 q.2 = e 1 p.2 := by rw [hq2, hp2, h']
      have e3 : q.2 = p.2 := (Prod.mk.inj (@h5 (1, q.2) (mk_mem_prod (mem_univ _) hq.2.1)
        (1, p.2) (mk_mem_prod (mem_univ _) hp.2.1) e2)).2
      exact hpq (Prod.ext e1.symm e3.symm)
    · exact absurd (Prod.mk.inj (@h5 (0, q.1) (mk_mem_prod (mem_univ _) hq.1) (1, p.2)
        (mk_mem_prod (mem_univ _) hp.2.1) (h'.trans hp2.symm))).1 (by decide)
  · obtain ⟨⟨s, t⟩, hst⟩ : (crossings a 0 1).Nonempty :=
      nonempty_of_ncard_ne_zero (by rw [h2]; exact two_ne_zero)
    exact not_injective_of_mem_crossings h5 (fun k t ht => (h7 k t ht).1) hst
      injective_limaconOval

/-- **Example: the move is `(w1)` and no other.** The limaçon arises from the curve without
the loop by the move `(wj)` exactly for `j = 1`. -/
theorem isElementaryMove_limaconOval_limacon_iff (j : ℕ) :
    IsElementaryMove j (limaconOval : Circle → EuclideanSpace ℝ (Fin 2)) limacon ↔ j = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ isElementaryMove_limaconOval_limacon⟩
  rcases eq_one_or_of_isElementaryMove h with rfl | rfl | rfl
  · rfl
  · exact absurd h not_isElementaryMove_two_limaconOval_limacon
  · exact absurd h (not_isElementaryMove_three_limaconOval _)

/-- **Non-example: a translate.** The curve without the loop and a translate of it by a vector
other than zero are homotopic generic immersions which differ at every point; they are not
related by an elementary move. -/
theorem not_isElementaryMove_translate (j : ℕ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ¬ IsElementaryMove j (limaconOval : Circle → EuclideanSpace ℝ (Fin 2))
      (fun z => limaconOval z + v) := fun h => by
  obtain ⟨x, hx⟩ := exists_eq_of_isElementaryMove h
  exact hv (left_eq_add.1 hx)

/-- **Non-example: a constant map.** A constant map of the circle is not an immersion, and no
map arises from it by an elementary move. -/
theorem not_isElementaryMove_const (j : ℕ) (p : EuclideanSpace ℝ (Fin 2))
    (g : Circle → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsElementaryMove j (fun _ : Circle => p) g := fun h => by
  have h1 := h.1.2.1 1
  rw [mfderiv_const] at h1
  have h2 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = 0 := h1 rfl
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h2
  simp at h3

/-- **Non-example: a curve which is not generic.** The circle run four times is an immersion
with four preimages over each of its points, not a generic one, and no map arises from it by an
elementary move. -/
theorem not_isElementaryMove_unitCirclePow_four (j : ℕ) (g : Circle → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsElementaryMove j (unitCirclePow 4 : Circle → EuclideanSpace ℝ (Fin 2)) g := fun h =>
  absurd (h.1.2.2.2 (planeEquiv 1)) (not_le.2 two_lt_encard_preimage_unitCirclePow_four)

end Limacon

section Bigon

/-- **Example: the birth of a bigon.** Two disjoint circles in the plane, and the same circles
with the first pushed across the second near `-1`, are related by the move `(w2)`. The second
curve has two crossings, which bound the bigon. -/
theorem isElementaryMove_bigon : IsElementaryMove 2 bigonBefore bigonAfter :=
  ⟨generic_bigonBefore, generic_bigonAfter,
    exists_disc_bigon (P := fun a b => IsPicturePair 2 a b ∨ IsPicturePair 2 b a)
      (Or.inl ⟨bigonArcs_self, bigonArcs_before, ncard_bigonArcs_after⟩)⟩

/-- **Example: the death of a bigon.** In the other direction the pushed circle is pulled
back. -/
theorem isElementaryMove_bigon_symm : IsElementaryMove 2 bigonAfter bigonBefore :=
  isElementaryMove_comm.1 isElementaryMove_bigon

/-- **Value.** The pushed circle has a double point, and the disjoint circles have none. -/
theorem injective_bigonBefore_and_not_injective_bigonAfter :
    Function.Injective bigonBefore ∧ ¬ Function.Injective bigonAfter := by
  have h : Function.Injective bigonBefore :=
    (injective_radialCurve _).sumElim (injective_radialCurve _) fun x y h =>
      absurd ((radialCurve_eq_iff _ _ _ _).1 h).2 (by norm_num [bigonLevelsBefore])
  exact ⟨h, (not_injective_of_isElementaryMove isElementaryMove_bigon h).1⟩

/-- **Non-example: the wrong move.** The birth of a bigon is not the move `(w3)`. -/
theorem not_isElementaryMove_three_bigon : ¬ IsElementaryMove 3 bigonBefore bigonAfter :=
  fun h => (not_injective_of_isElementaryMove h
    injective_bigonBefore_and_not_injective_bigonAfter.1).2 rfl

/-- **Non-example: no move.** The circles after the push do not arise from themselves. -/
theorem not_isElementaryMove_bigonAfter_self (j : ℕ) :
    ¬ IsElementaryMove j bigonAfter bigonAfter :=
  fun h => ne_of_isElementaryMove h rfl

end Bigon

section Triangle

/-- **Example: the jump over a double point.** Two crossing curves and a third one, and the same
curves with the third swung over the crossing, are related by the move `(w3)`. -/
theorem isElementaryMove_triple : IsElementaryMove 3 tripleBefore tripleAfter :=
  ⟨generic_tripleBefore, generic_tripleAfter,
    exists_disc_triple (P := fun a b => IsPicturePair 3 a b ∨ IsPicturePair 3 b a)
      (Or.inl ⟨tripleArcs_self, tripleArcs_meet⟩)⟩

/-- **Value.** Neither triple of curves of the jump is injective. -/
theorem not_injective_tripleBefore :
    ¬ Function.Injective tripleBefore ∧ ¬ Function.Injective tripleAfter :=
  ⟨fun h => (not_injective_of_isElementaryMove isElementaryMove_triple h).2 rfl,
    fun h => (not_injective_of_isElementaryMove
      (isElementaryMove_comm.1 isElementaryMove_triple) h).2 rfl⟩

/-- **Non-example: no move.** The triple after the jump does not arise from itself. -/
theorem not_isElementaryMove_tripleAfter_self (j : ℕ) :
    ¬ IsElementaryMove j tripleAfter tripleAfter :=
  fun h => ne_of_isElementaryMove h rfl

end Triangle

section Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {f : M → S}

/-- **Link with `IsGenericImmersion`.** The generic immersions are those of the structure
`IsGenericImmersion`. -/
theorem isGeneric_iff_isGenericImmersion : IsGeneric f ↔ IsGenericImmersion f :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩,
    fun h => ⟨h.contMDiff, h.injective_mfderiv, h.transverse, h.encard_fiber_le⟩⟩

end Link

end Surface.GenericCurve.Sanity
