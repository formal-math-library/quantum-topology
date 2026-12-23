/-
Tests for cutting and pasting polygonal presentations.
-/
import Canon.Lemmas.Links2.PolygonPresentation.Pasting
import Canon.Lemmas.Links2.PolygonPresentation.Separation
import Canon.Lemmas.Links2.PolygonPresentation.Sphere
import Canon.Published2.PolygonPresentation.Recutting

/-!
# Tests for cutting and pasting

Pasting is reflexive and transitive, and the sides that remain are glued as before.  Examples: every
polygon is turned over, and two hemispheres are pasted together to one polygon.  The converse of the
second is no pasting, but a cut.
-/

namespace Published2.PolygonPresentation.RecuttingSanity

open Set Topology unitInterval

variable {X : Type*} [TopologicalSpace X] (P : PolygonPresentation X)

/-- Example. If the polygons stay as they are, nothing is pasted. -/
theorem isPasting_refl : P.IsPasting P :=
  fun s => ⟨s, true, fun _ => rfl⟩

variable {P}

/-- Property. Pasting can be repeated. -/
theorem isPasting_trans {Q R : PolygonPresentation X} (h : P.IsPasting Q) (h' : Q.IsPasting R) :
    P.IsPasting R := fun s => by
  obtain ⟨q, b, hb⟩ := h' s
  obtain ⟨r, c, hc⟩ := h q
  refine ⟨r, b == c, fun t => ?_⟩
  rw [hb, hc]
  cases b <;> cases c <;> simp

/-- Property. Different sides after pasting are different sides of the old polygons, and they are
glued as before. -/
theorem exists_side {Q : PolygonPresentation X} (h : P.IsPasting Q) :
    ∃ (side : (Σ f, Fin (Q.numSides f)) → Σ f, Fin (P.numSides f))
      (b : (Σ f, Fin (Q.numSides f)) → Bool), Function.Injective side ∧
        (∀ s, side (Q.pair s) = P.pair (side s)) ∧
          ∀ s t, Q.map (sidePoint s t) = P.map (sidePoint (side s) (cond (b s) t (σ t))) :=
  h.exists_side

/-- Property. The number of sides does not increase. -/
theorem card_side_le {Q : PolygonPresentation X} (h : P.IsPasting Q) :
    Nat.card (Σ f, Fin (Q.numSides f)) ≤ Nat.card (Σ f, Fin (P.numSides f)) := by
  obtain ⟨side, -, hs, -⟩ := h.exists_side
  have := P.finite_face
  exact Nat.card_le_card_of_injective side hs

variable (P)

/-- An inner point of a polygon is not glued to any other point. -/
private theorem eq_of_map_eq {a b : Σ _ : P.Face, Metric.closedBall (0 : ℂ) 1}
    (ha : ‖(a.2 : ℂ)‖ < 1) (h : P.map a = P.map b) : a = b := by
  rcases P.eq_or_of_map_eq a b h with h | ⟨s, t, rfl, -⟩ | ⟨s, -, rfl, -⟩
  · exact h
  · exact absurd (norm_sidePoint s t) ha.ne
  · exact absurd (norm_sidePoint s 0) ha.ne

/-! ### New polygons -/

section NewPolygons

variable {P} {F : Type} {n : F → ℕ} {m : (Σ _ : F, Metric.closedBall (0 : ℂ) 1) → X}
  {side : (Σ f, Fin (n f)) → Σ f, Fin (P.numSides f)} {b : (Σ f, Fin (n f)) → Bool}
  {pair : (Σ f, Fin (n f)) → Σ f, Fin (n f)}

/-- An inner point of a new side is glued to no other point than to the corresponding one. -/
private theorem eq_or_of_map_sidePoint_eq (hside : Function.Injective side)
    (hb : ∀ s t, m (sidePoint s t) = P.map (sidePoint (side s) (cond (b s) t (σ t))))
    (hpair : ∀ s, side (pair s) = P.pair (side s)) {s s' : Σ f, Fin (n f)} {t t' : I}
    (ht : ¬ (t = 0 ∨ t = 1)) (h : m (sidePoint s t) = m (sidePoint s' t')) :
    s = s' ∧ t = t' ∨ s' = pair s ∧
      t' = cond ((b s == b (pair s)) == P.isParallel (side s)) t (σ t) := by
  have hu : ¬ (cond (b s) t (σ t) = 0 ∨ cond (b s) t (σ t) = 1) := (cond_symm_eq_iff _ t).not.2 ht
  rw [hb, hb] at h
  rcases P.eq_or_of_map_eq _ _ h with h | ⟨q, r, h1, h2⟩ | ⟨q, -, h1, -⟩
  · obtain ⟨h1, h2⟩ := eq_of_sidePoint_eq (fun h => hu (Or.inl h)) (fun h => hu (Or.inr h)) h
    obtain rfl := hside h1
    refine Or.inl ⟨rfl, ?_⟩
    cases hs : b s <;> simpa [hs] using h2
  · obtain ⟨rfl, rfl⟩ := eq_of_sidePoint_eq (fun h => hu (Or.inl h)) (fun h => hu (Or.inr h)) h1
    have hv := (cond_symm_eq_iff (P.isParallel (side s)) _).not.2 hu
    obtain ⟨h3, h4⟩ := eq_of_sidePoint_eq (fun h => hv (Or.inl h)) (fun h => hv (Or.inr h)) h2.symm
    obtain rfl := hside ((hpair s).trans h3)
    refine Or.inr ⟨rfl, ?_⟩
    cases hs : b s <;> cases hp : b (pair s) <;>
      cases hq : P.isParallel (side s) <;> simp [hs, hp, hq] at h4 ⊢ <;> simp [h4]
  · exact absurd (Or.inl
      (eq_of_sidePoint_eq (fun h => hu (Or.inl h)) (fun h => hu (Or.inr h)) h1).2) hu

/-- Property. Other polygons of which the space is a quotient form a presentation, and it arises by
pasting, when their sides are different sides of `P` and are glued in pairs. -/
theorem exists_isPasting [hF : Finite F] (hn : ∀ f, 2 ≤ n f) (hm : IsQuotientMap m)
    (hi : ∀ a a', ‖(a.2 : ℂ)‖ < 1 → m a = m a' → a = a') (hside : Function.Injective side)
    (hb : ∀ s t, m (sidePoint s t) = P.map (sidePoint (side s) (cond (b s) t (σ t))))
    (hpair : ∀ s, side (pair s) = P.pair (side s)) :
    ∃ (h₁ : ∀ s, pair (pair s) = s) (h₂ : ∀ s, pair s ≠ s) (b' : (Σ f, Fin (n f)) → Bool)
      (h₃ : ∀ s, b' (pair s) = b' s) (h₄ : ∀ a a', m a = m a' ↔
        Relation.EqvGen (Glued pair b') a a'),
      P.IsPasting ⟨F, hF, n, hn, pair, h₁, h₂, b', h₃, m, hm, h₄⟩ := by
  have h₁ (s) : pair (pair s) = s := hside (by rw [hpair, hpair, P.pair_pair])
  refine ⟨h₁, fun s h => P.pair_ne (side s) (by rw [← hpair, h]),
    fun s => (b s == b (pair s)) == P.isParallel (side s), fun s => ?_, ?_,
    fun s => ⟨side s, b s, hb s⟩⟩
  · beta_reduce
    rw [h₁, hpair, P.isParallel_pair, BEq.comm (a := b s)]
  have := P.t2Space
  have hn' (f : F) : n f ≠ 0 := by have := hn f; omega
  refine eq_iff_eqvGen_glued P.isNonseparating hm.continuous hm.surjective (fun s t => ?_)
    fun a a' h => ?_
  · rw [hb, hb, hpair, ← P.map_pair (side s)]
    congr 2
    cases b s <;> cases b (pair s) <;> cases P.isParallel (side s) <;> simp
  rcases (mem_closedBall_zero_iff.1 a.2.2).lt_or_eq with ha | ha
  · exact Or.inl (hi a a' ha h)
  rcases (mem_closedBall_zero_iff.1 a'.2.2).lt_or_eq with ha' | ha'
  · exact Or.inl (hi a' a ha' h.symm).symm
  obtain ⟨s, t, rfl⟩ := exists_sidePoint_eq (hn' a.1) ha
  obtain ⟨s', t', rfl⟩ := exists_sidePoint_eq (hn' a'.1) ha'
  by_cases ht : t = 0 ∨ t = 1
  · by_cases ht' : t' = 0 ∨ t' = 1
    · obtain ⟨q, hq⟩ := exists_eq_corner s ht
      obtain ⟨q', hq'⟩ := exists_eq_corner s' ht'
      exact Or.inr (Or.inr ⟨q, q', hq, hq'⟩)
    · rcases eq_or_of_map_sidePoint_eq hside hb hpair ht' h.symm with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exact absurd ht ht'
      · exact absurd ((cond_symm_eq_iff _ _).1 ht) ht'
  · rcases eq_or_of_map_sidePoint_eq hside hb hpair ht h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨s, t, rfl, rfl⟩)

end NewPolygons

/-! ### Turning over -/

/-- The closed disc is symmetric about the real axis. -/
private theorem star_mem (z : Metric.closedBall (0 : ℂ) 1) :
    star z.1 ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 ((norm_star z.1).trans_le (mem_closedBall_zero_iff.1 z.2))

/-- The polygons are turned over by complex conjugation. -/
private noncomputable def conj {F : Type} : (Σ _ : F, Metric.closedBall (0 : ℂ) 1) ≃ₜ
    Σ _ : F, Metric.closedBall (0 : ℂ) 1 where
  toFun a := ⟨a.1, star a.2.1, star_mem a.2⟩
  invFun a := ⟨a.1, star a.2.1, star_mem a.2⟩
  left_inv a := Sigma.ext rfl (heq_of_eq (Subtype.ext (star_star a.2.1)))
  right_inv a := Sigma.ext rfl (heq_of_eq (Subtype.ext (star_star a.2.1)))
  continuous_toFun := continuous_sigma fun _ => continuous_sigmaMk.comp
    (continuous_subtype_val.star.subtype_mk _)
  continuous_invFun := continuous_sigma fun _ => continuous_sigmaMk.comp
    (continuous_subtype_val.star.subtype_mk _)

/-- Conjugation sends the side `k` to the side `n - 1 - k`, backwards. -/
private theorem conj_sidePoint {F : Type} {n : F → ℕ} (s : Σ f, Fin (n f)) (t : I) :
    conj (sidePoint s t) = sidePoint (⟨s.1, s.2.rev⟩ : Σ f, Fin (n f)) (σ t) := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  have hn : (0 : ℝ) < n s.1 := cast_pos s
  have h : 2 * Real.pi * ((s.2.rev : ℕ) + (1 - t)) / n s.1 =
      -(2 * Real.pi * ((s.2 : ℕ) + t) / n s.1) + 2 * Real.pi := by
    have h1 : ((s.2.rev : ℕ) : ℝ) + (s.2 : ℕ) + 1 = n s.1 := by
      exact_mod_cast (by rw [Fin.val_rev]; omega : (s.2.rev : ℕ) + s.2 + 1 = n s.1)
    field_simp
    linear_combination h1
  show star (Circle.exp (2 * Real.pi * ((s.2 : ℕ) + t) / n s.1) : ℂ) =
    Circle.exp (2 * Real.pi * ((s.2.rev : ℕ) + (1 - t)) / n s.1)
  rw [h, Circle.exp_add_two_pi, Circle.exp_neg, Circle.coe_inv_eq_conj]
  rfl

/-- Example. When every polygon is turned over, nothing is pasted: side number `k` of a polygon with
`n` sides is then the old side number `n - 1 - k`, run through backwards. -/
theorem exists_turnOver : ∃ Q : PolygonPresentation X, P.IsPasting Q ∧ Q.IsPasting P ∧
    ∃ e : Q.Face ≃ P.Face, (∀ f, Q.numSides f = P.numSides (e f)) ∧
      ∀ f (z w : Metric.closedBall (0 : ℂ) 1), (w : ℂ) = star (z : ℂ) →
        Q.map ⟨f, z⟩ = P.map ⟨e f, w⟩ := by
  let rv : (Σ f, Fin (P.numSides f)) → Σ f, Fin (P.numSides f) := fun s => ⟨s.1, s.2.rev⟩
  have hrv : Function.Involutive rv := fun s => Sigma.ext rfl (heq_of_eq (Fin.rev_rev s.2))
  obtain ⟨h₁, h₂, b, h₃, h₄, h⟩ := exists_isPasting (P := P) (hF := P.finite_face) P.two_le_numSides
    (m := fun a => P.map (conj a)) (P.isQuotientMap_map.comp conj.isQuotientMap)
    (fun a a' ha h => conj.injective (eq_of_map_eq P ((norm_star a.2.1).trans_lt ha) h))
    (side := rv) (b := fun _ => false) (pair := fun s => rv (P.pair (rv s))) hrv.injective
    (fun s t => congrArg P.map (conj_sidePoint s t)) fun s => hrv _
  refine ⟨_, h, fun s => ⟨rv s, false, fun t => ?_⟩, Equiv.refl _, fun _ => rfl, fun f z w hw =>
    congrArg P.map (Sigma.ext rfl (heq_of_eq (Subtype.ext hw.symm)))⟩
  refine (congrArg P.map ((conj_sidePoint (rv s) (σ t)).trans ?_)).symm
  rw [unitInterval.symm_symm]
  exact congrArg (fun s => sidePoint s t) (hrv s)

/-! ### Two hemispheres -/

/-- Complex conjugation of the closed disc. -/
private def starDisc (z : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨star z.1, star_mem z⟩

/-- Half the length of the vertical chord through a point. -/
private theorem abs_im_le (z : Metric.closedBall (0 : ℂ) 1) : |z.1.im| ≤ √(1 - z.1.re ^ 2) := by
  refine Real.abs_le_sqrt ?_
  have h := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  linarith

/-- The square of half the length of the vertical chord through a point. -/
private theorem sq_sqrt_chord (z : Metric.closedBall (0 : ℂ) 1) :
    √(1 - z.1.re ^ 2) ^ 2 = 1 - z.1.re ^ 2 := by
  refine Real.sq_sqrt ?_
  have h := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  nlinarith [mul_self_nonneg z.1.im]

/-- The map of the closed disc onto its upper half that shrinks every vertical chord to its upper
half: it fixes the upper half circle and sends the lower one to the diameter. -/
private noncomputable def half (z : Metric.closedBall (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨⟨z.1.re, (z.1.im + √(1 - z.1.re ^ 2)) / 2⟩, by
    have h := abs_le.1 (abs_im_le z)
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply]
    simp only
    nlinarith [sq_sqrt_chord z]⟩

/-- The image lies in the upper half. -/
private theorem im_half_nonneg (z : Metric.closedBall (0 : ℂ) 1) : 0 ≤ (half z).1.im := by
  have h := abs_le.1 (abs_im_le z)
  show 0 ≤ (z.1.im + √(1 - z.1.re ^ 2)) / 2
  linarith

/-- Different points have different images. -/
private theorem half_injective : Function.Injective half := by
  intro z w h
  have hre : z.1.re = w.1.re := congrArg (fun z => z.1.re) h
  have him : (z.1.im + √(1 - z.1.re ^ 2)) / 2 = (w.1.im + √(1 - w.1.re ^ 2)) / 2 :=
    congrArg (fun z => z.1.im) h
  rw [hre] at him
  exact Subtype.ext (Complex.ext hre (by linarith))

/-- Every point of the upper half is an image. -/
private theorem exists_half_eq {w : Metric.closedBall (0 : ℂ) 1} (hw : 0 ≤ w.1.im) :
    ∃ z, half z = w := by
  have h1 := abs_le.1 (abs_im_le w)
  refine ⟨⟨⟨w.1.re, 2 * w.1.im - √(1 - w.1.re ^ 2)⟩, ?_⟩, Subtype.ext (Complex.ext rfl ?_)⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply]
    simp only
    nlinarith [sq_sqrt_chord w]
  · show (2 * w.1.im - √(1 - w.1.re ^ 2) + √(1 - w.1.re ^ 2)) / 2 = w.1.im
    ring

/-- Only boundary points are sent to the boundary of the half disc. -/
private theorem norm_eq_one_of_half {z : Metric.closedBall (0 : ℂ) 1}
    (h : (half z).1.im = 0 ∨ ‖(half z).1‖ = 1) : ‖z.1‖ = 1 := by
  have h1 := abs_le.1 (abs_im_le z)
  have h2 := sq_sqrt_chord z
  have h3 : z.1.im ^ 2 = √(1 - z.1.re ^ 2) ^ 2 := by
    rcases h with h | h
    · have h4 : (z.1.im + √(1 - z.1.re ^ 2)) / 2 = 0 := h
      rw [show z.1.im = -√(1 - z.1.re ^ 2) by linarith, neg_sq]
    · have h4 : z.1.re ^ 2 + ((z.1.im + √(1 - z.1.re ^ 2)) / 2) ^ 2 = 1 := by
        have h5 := congrArg (· ^ 2) h
        simp only [Complex.sq_norm, Complex.normSq_apply, half, one_pow] at h5
        linarith
      have h5 : z.1.im = √(1 - z.1.re ^ 2) := by
        by_contra hne
        have h6 : z.1.im < √(1 - z.1.re ^ 2) := lt_of_le_of_ne h1.2 hne
        nlinarith
      rw [← h5]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- A point of the circle is fixed if it lies above, and sent to the diameter if it lies below. -/
private theorem half_of_norm_eq_one {z : Metric.closedBall (0 : ℂ) 1} (hz : ‖z.1‖ = 1) :
    (0 ≤ z.1.im → half z = z) ∧ (z.1.im ≤ 0 → (half z).1.im = 0) := by
  have h1 : 1 - z.1.re ^ 2 = z.1.im ^ 2 := by
    have h := congrArg (· ^ 2) hz
    simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
    linarith
  constructor
  · intro h
    refine Subtype.ext (Complex.ext rfl ?_)
    show (z.1.im + √(1 - z.1.re ^ 2)) / 2 = z.1.im
    rw [h1, Real.sqrt_sq h]
    ring
  · intro h
    show (z.1.im + √(1 - z.1.re ^ 2)) / 2 = 0
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonpos h]
    ring

/-- The two hemispheres. -/
private noncomputable def hemisphere (a : Σ _ : Bool, Metric.closedBall (0 : ℂ) 1) : OnePoint ℂ :=
  fold (cond a.1 (half a.2) (starDisc (half a.2)))

/-- Conjugation is an involution. -/
private theorem starDisc_starDisc (z : Metric.closedBall (0 : ℂ) 1) : starDisc (starDisc z) = z :=
  Subtype.ext (star_star z.1)

/-- Inverse points of the disc are conjugate points of the circle. -/
private theorem eq_starDisc_of_mul_eq_one {z w : Metric.closedBall (0 : ℂ) 1}
    (h : (z * w : ℂ) = 1) : w = starDisc z ∧ ‖z.1‖ = 1 := by
  have hz : ‖(z : ℂ)‖ = 1 := by
    have h3 := congrArg norm h
    rw [norm_mul, norm_one] at h3
    have h4 := mem_closedBall_zero_iff.1 z.2
    have h5 := mem_closedBall_zero_iff.1 w.2
    nlinarith [norm_nonneg (z : ℂ), norm_nonneg (w : ℂ)]
  have h0 : (z : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  refine ⟨Subtype.ext (mul_left_cancel₀ h0 (h.trans ?_)), hz⟩
  have h1 := Complex.mul_conj (z : ℂ)
  rw [Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one] at h1
  exact h1.symm

/-- Two points of the upper half are conjugate only if they are equal and real. -/
private theorem eq_of_eq_starDisc {z w : Metric.closedBall (0 : ℂ) 1} (hz : 0 ≤ z.1.im)
    (hw : 0 ≤ w.1.im) (h : w = starDisc z) : z = w ∧ z.1.im = 0 := by
  have h1 : w.1.im = -z.1.im := congrArg (fun z => z.1.im) h
  have h2 : w.1.re = z.1.re := congrArg (fun z => z.1.re) h
  exact ⟨Subtype.ext (Complex.ext h2.symm (by linarith)), by linarith⟩

/-- The hemispheres have only boundary points in common, and these correspond to each other. -/
private theorem eq_of_hemisphere_eq {a b : Σ _ : Bool, Metric.closedBall (0 : ℂ) 1}
    (h : hemisphere a = hemisphere b) : a.2 = b.2 ∧ (a.1 = b.1 ∨ ‖a.2.1‖ = 1) := by
  obtain ⟨p, z⟩ := a
  obtain ⟨q, w⟩ := b
  have hu := im_half_nonneg z
  have hv := im_half_nonneg w
  suffices h' : half z = half w ∧ (p = q ∨ (half z).1.im = 0 ∨ ‖(half z).1‖ = 1) from
    ⟨half_injective h'.1, h'.2.imp_right norm_eq_one_of_half⟩
  have hinj {z w : Metric.closedBall (0 : ℂ) 1} (h : starDisc z = starDisc w) : z = w := by
    rw [← starDisc_starDisc z, h, starDisc_starDisc]
  cases p <;> cases q <;> rcases (fold_eq_iff _ _).1 h with h | h
  · exact ⟨hinj h, Or.inl rfl⟩
  · have h1 := (eq_starDisc_of_mul_eq_one h).1
    exact ⟨(eq_of_eq_starDisc hu hv (hinj h1)).1, Or.inl rfl⟩
  · have h1 := eq_of_eq_starDisc hu hv (show half w = starDisc (half z) from h.symm)
    exact ⟨h1.1, Or.inr (Or.inl h1.2)⟩
  · obtain ⟨h1, h2⟩ := eq_starDisc_of_mul_eq_one h
    exact ⟨((starDisc_starDisc (half z)).symm.trans h1.symm),
      Or.inr (Or.inr ((norm_star _).symm.trans h2))⟩
  · have h1 := eq_of_eq_starDisc hv hu (show half z = starDisc (half w) from h)
    exact ⟨h1.1.symm, Or.inr (Or.inl (h1.1 ▸ h1.2))⟩
  · obtain ⟨h1, h2⟩ := eq_starDisc_of_mul_eq_one h
    exact ⟨(hinj h1).symm, Or.inr (Or.inr h2)⟩
  · exact ⟨h, Or.inl rfl⟩
  · have h1 := (eq_starDisc_of_mul_eq_one h).1
    exact ⟨(eq_of_eq_starDisc hu hv h1).1, Or.inl rfl⟩

/-- The sphere is a quotient of the two hemispheres. -/
private theorem isQuotientMap_hemisphere : IsQuotientMap hemisphere := by
  have h1 : Continuous half := by
    have hre : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => z.1.re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => z.1.im :=
      Complex.continuous_im.comp continuous_subtype_val
    exact (Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk
      ((him.add (continuous_const.sub (hre.pow 2)).sqrt).div_const 2))).subtype_mk _
  have h2 : Continuous starDisc := continuous_subtype_val.star.subtype_mk _
  have h3 : Continuous hemisphere := by
    refine continuous_sigma fun p => continuous_fold.comp ?_
    cases p
    · exact h2.comp h1
    · exact h1
  refine h3.isClosedMap.isQuotientMap h3 fun u => ?_
  obtain ⟨w, rfl⟩ := isQuotientMap_fold.surjective u
  rcases le_total 0 w.1.im with h | h
  · obtain ⟨z, hz⟩ := exists_half_eq h
    exact ⟨⟨true, z⟩, congrArg fold hz⟩
  · obtain ⟨z, hz⟩ := exists_half_eq (w := starDisc w) (neg_nonneg.2 h)
    exact ⟨⟨false, z⟩, congrArg fold ((congrArg starDisc hz).trans (starDisc_starDisc w))⟩

/-- Conjugate points of the circle have the same image on the sphere. -/
private theorem fold_starDisc {z : Metric.closedBall (0 : ℂ) 1} (hz : ‖z.1‖ = 1) :
    fold (starDisc z) = fold z := by
  have h1 := Complex.mul_conj (z : ℂ)
  rw [Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one] at h1
  exact ((fold_eq_iff _ _).2 (Or.inr h1)).symm

/-- The hemispheres agree on their boundary. -/
private theorem hemisphere_not (b : Bool) {z : Metric.closedBall (0 : ℂ) 1} (hz : ‖z.1‖ = 1) :
    hemisphere ⟨!b, z⟩ = hemisphere ⟨b, z⟩ := by
  have h : fold (starDisc (half z)) = fold (half z) := by
    rcases le_total 0 z.1.im with h | h
    · rw [(half_of_norm_eq_one hz).1 h, fold_starDisc hz]
    · refine congrArg fold (Subtype.ext (Complex.ext rfl ?_))
      have h1 := (half_of_norm_eq_one hz).2 h
      show -(half z).1.im = (half z).1.im
      rw [h1, neg_zero]
  cases b
  · exact h.symm
  · exact h

/-- The sphere as two polygons with two sides, glued along their boundaries. -/
private noncomputable def hemispheres : PolygonPresentation (OnePoint ℂ) where
  Face := Bool
  finite_face := inferInstance
  numSides _ := 2
  two_le_numSides _ := le_rfl
  pair s := ⟨!s.1, s.2⟩
  pair_pair s := Sigma.ext (Bool.not_not s.1) HEq.rfl
  pair_ne s h := absurd (congrArg Sigma.fst h) (Bool.not_ne_self s.1)
  isParallel _ := true
  isParallel_pair _ := rfl
  map := hemisphere
  isQuotientMap_map := isQuotientMap_hemisphere
  map_eq_map_iff a b := by
    refine ⟨fun h => ?_, map_eq_of_eqvGen fun s t => hemisphere_not s.1 (norm_sidePoint s t)⟩
    obtain ⟨h1, h2⟩ := eq_of_hemisphere_eq h
    by_cases h3 : a.1 = b.1
    · exact (Sigma.ext h3 (heq_of_eq h1) : a = b) ▸ .refl a
    · obtain ⟨s, t, rfl⟩ := exists_sidePoint_eq (n := fun _ : Bool => 2) two_ne_zero
        (h2.resolve_left h3)
      exact .rel _ _ ⟨s, t, rfl, Sigma.ext (Bool.not_eq.2 h3).symm (heq_of_eq h1.symm)⟩

/-- Example. The two hemispheres are pasted together along one of their two common sides, and the
sphere becomes one polygon, which is folded along the other side.  Conversely, the sphere is cut. -/
theorem exists_paste : ∃ P : PolygonPresentation (OnePoint ℂ), Nat.card P.Face = 2 ∧
    P.IsPasting digonSphere ∧ ¬digonSphere.IsPasting P := by
  have h0 (t : I) : half (edge (0 : Fin 2) t) = edge (0 : Fin 2) t := by
    refine (half_of_norm_eq_one (norm_sidePoint _ _)).1 ?_
    show 0 ≤ (Circle.exp (2 * Real.pi * (((0 : Fin 2) : ℕ) + t) / (2 : ℕ)) : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have h1 : 2 * Real.pi * (((0 : Fin 2) : ℕ) + t) / (2 : ℕ) = Real.pi * t := by
      simp
      ring
    rw [h1]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg t.2.1)
      (mul_le_of_le_one_right Real.pi_nonneg t.2.2)
  have hside (k : Fin 2) (t : I) : fold (edge k t) =
      hemisphere ⟨k == 0, edge (0 : Fin 2) (cond (k == 0) t (σ t))⟩ := by
    match k with
    | 0 => exact congrArg fold (h0 t).symm
    | 1 => exact ((congrArg (fun z => fold (starDisc z)) (h0 (σ t))).trans
        ((fold_starDisc (norm_sidePoint _ _)).trans (fold_edge_rev 1 t))).symm
  refine ⟨hemispheres, by simp [hemispheres],
    fun (s : Σ _ : Unit, Fin 2) => ⟨⟨s.2 == 0, (0 : Fin 2)⟩, s.2 == 0, fun t => hside s.2 t⟩,
    fun h => ?_⟩
  have h₁ := card_side_le h
  have h₂ : Nat.card (Σ f, Fin (hemispheres.numSides f)) = 4 := by
    show Nat.card (Σ _ : Bool, Fin 2) = 4
    simp
  have h₃ : Nat.card (Σ f, Fin (digonSphere.numSides f)) = 2 := by
    show Nat.card (Σ _ : Unit, Fin 2) = 2
    simp
  omega

end Published2.PolygonPresentation.RecuttingSanity
