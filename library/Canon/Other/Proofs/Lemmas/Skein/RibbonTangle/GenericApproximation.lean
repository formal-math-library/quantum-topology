import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.LeftFraming
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ProjectionFiniteness
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ProjectionStability
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PushStability

/-!
# Tangles with a projection in general position

A boxed tangle with flat coupons is isotopic to one whose projection is immersed and misses the
middles of the coupons, and, once the coupons have clear surroundings and the framing is that of
a drawing, to one whose strands are in general position for the height.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ η : ℝ}

/-- The height of an attached end is not that of the middle of a coupon. -/
lemma attached_end_height_ne (hflat : HasFlatCoupons G) (hsep : HasSeparatedCentres G)
    {i : Fin G.numEdges} {b : Fin 2} (hb : ¬IsFreeEnd G i b) (c : Fin G.numCoupons) :
    G.curve (Sum.inr i) ((b : ℕ) : ℝ) 1 ≠ couponCentre G c 1 := by
  obtain ⟨⟨c', p⟩, hcp⟩ : ∃ q, G.endpoint (i, b) = Sum.inl q := by
    rcases h : G.endpoint (i, b) with q | k
    exacts [⟨q, rfl⟩, absurd ⟨k, h⟩ hb]
  obtain ⟨-, -, hpt, -⟩ := G.attached i b c' p hcp
  obtain ⟨q, r, h, hr, hh, hq⟩ := hflat c'
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ × ℝ) 1 := by simp [mem_Icc, Prod.le_def]
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ Icc (0 : ℝ × ℝ) 1 := by simp [mem_Icc, Prod.le_def]
  have hhalf : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Icc (0 : ℝ × ℝ) 1 := by
    simp [mem_Icc, Prod.le_def]; norm_num
  have hy : G.curve (Sum.inr i) ((b : ℕ) : ℝ) 1 = q 1 + h * ((G.label c').portPoint p).2 := by
    show (G.edge i _).proj 1 = _
    rw [hpt, hq _ (CouponLabel.portPoint_mem _ p)]
    simp [RibbonExamples.flatCoupon_apply]
  have hp2 : ((G.label c').portPoint p).2 = 0 ∨ ((G.label c').portPoint p).2 = 1 := by
    rcases p with j | j <;> simp [CouponLabel.portPoint]
  intro he
  rw [hy] at he
  rcases eq_or_ne c c' with rfl | hne
  · rw [couponCentre, hq _ hhalf] at he
    simp [RibbonExamples.flatCoupon_apply, hh.ne'] at he
    rcases hp2 with h2 | h2 <;> rw [h2] at he <;> norm_num at he
  · obtain ⟨-, hs0, hs1⟩ := hsep hne
    rw [hq _ h00] at hs0
    rw [hq _ h01] at hs1
    rcases hp2 with h2 | h2 <;> rw [h2] at he
    · exact hs0 (by simpa [RibbonExamples.flatCoupon_apply] using he.symm)
    · exact hs1 (by simpa [RibbonExamples.flatCoupon_apply] using he.symm)

/-- The velocity at an attached end is not level. -/
lemma speed_one_ne_zero_of_attached (hflat : HasFlatCoupons G) {i : Fin G.numEdges} {b : Fin 2}
    (hb : ¬IsFreeEnd G i b) : speed G (Sum.inr i) ((b : ℕ) : ℝ) 1 ≠ 0 := by
  obtain ⟨c, lo, hi, -, -, hne, -⟩ := exists_attached_data hflat hb
  exact hne

/-- Moved parameters that are different representatives are apart. -/
lemma isApart_of_ne {a b : G.Strand × ℝ} (ha : a.2 ∈ paramSet G a.1) (hb : b.2 ∈ paramSet G b.1)
    (hma : a.2 ∈ movingSet G η a.1) (hmb : b.2 ∈ movingSet G η b.1) (hne : a ≠ b) :
    IsApart G a b := by
  intro he n hn
  rcases a with ⟨e, s⟩
  rcases b with ⟨e', t⟩
  simp only at he hn ha hb hma hmb
  subst he
  have key : s ∈ Ico (0 : ℝ) 1 ∧ t ∈ Ico (0 : ℝ) 1 := by
    rcases e with i | i
    · exact ⟨ha, hb⟩
    · have hs : s ∈ interior (Icc (0 : ℝ) 1) := hma.1
      have ht : t ∈ interior (Icc (0 : ℝ) 1) := hmb.1
      rw [interior_Icc] at hs ht
      exact ⟨Ioo_subset_Ico_self hs, Ioo_subset_Ico_self ht⟩
  obtain ⟨⟨hs0, hs1⟩, ht0, ht1⟩ := key
  have h1 : n < 1 := by
    have : (n : ℝ) < 1 := by linarith
    exact_mod_cast this
  have h2 : -1 < n := by
    have : (-1 : ℝ) < n := by linarith
    exact_mod_cast this
  obtain rfl : n = 0 := by omega
  exact hne (Prod.ext rfl (by simp [hn]))

/-- The conditional form of the stability of a framing to the left. -/
lemma eventuallyClose_left_imp (G : Tangle κ Coupon) :
    EventuallyClose G fun p f => IsLeftFramed G → ∀ e, ∀ t ∈ G.domain e,
      0 < derivWithin (p e) (G.domain e) t 0 * f e t 1 -
        derivWithin (p e) (G.domain e) t 1 * f e t 0 := by
  by_cases hl : IsLeftFramed G
  · filter_upwards [eventuallyClose_left hl] with ε h p f hp hc _
    exact h p f hp hc
  · exact Eventually.of_forall fun ε p f _ _ h => absurd h hl

/-- A push that keeps the side of the framings keeps a framing to the left. -/
lemma isLeftFramed_push (hleft : IsLeftFramed G) {a : PushCoefficients G}
    (h : IsReplacement G (pushCurve G η a) (framing G))
    (hdet : ∀ e, ∀ t ∈ G.domain e,
      0 < derivWithin (pushCurve G η a e) (G.domain e) t 0 * framing G e t 1 -
        derivWithin (pushCurve G η a e) (G.domain e) t 1 * framing G e t 0) :
    IsLeftFramed (replace G _ _ h) := by
  intro e t ht
  have key : ∀ e : G.Strand, ∀ t ∈ G.domain e,
      IsFramedLeft (ribbonPointAt (replace G _ _ h) e t) := fun e t ht => by
    obtain ⟨-, hf, hs⟩ := replace_apply h e t
    refine (isFramedLeft_iff (replace G _ _ h) e t).2 ?_
    rw [hf, hs]
    exact ⟨((isFramedLeft_iff G e t).1 (hleft e t ht)).1, hdet e t ht⟩
  rcases e with i | i <;> exact key _ t ht

/-- The projection of replaced strands is in general position if that of the replacing curves
is. -/
lemma IsGenericMoving.replace {p f : G.Strand → ℝ → Space} {Q : Set (ℝ × ℝ)} {H : Set ℝ}
    (h : IsReplacement G p f) (hgen : IsGenericMoving G η p Q H) :
    IsGenericMoving (RibbonTangle.replace G p f h) η (RibbonTangle.replace G p f h).curve Q H := by
  rw [show (RibbonTangle.replace G p f h).curve = p from
    funext fun e => by rcases e with i | i <;> rfl]
  exact ⟨hgen.regular, hgen.simple, hgen.transversal, hgen.two_critical, hgen.critical_double,
    hgen.critical_beside_double, hgen.no_triple, hgen.two_doubles, hgen.critical_notMem,
    hgen.double_notMem, hgen.avoids⟩

/-- A parameter at which the height is stationary is moved. -/
lemma mem_movingSet_of_level {y₀ : ℝ} (hη : 0 ≤ η) (hflat : HasFlatCoupons G)
    (hcol : ∀ i (b : Fin 2), IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| ≤ η → y₀ ≤ |G.curve (Sum.inr i) t 1|)
    (hcolv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      y₀ ≤ |G.curve (Sum.inr i) t 1| → speed G (Sum.inr i) t 1 ≠ 0)
    {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) (h0 : speed G e t 1 = 0) :
    t ∈ movingSet G η e := by
  rcases mem_movingSet_or G η e ht with hm | ⟨i, b, rfl, rfl⟩ | ⟨i, b, rfl, hb, htb⟩
  · exact hm
  · by_cases hb : IsFreeEnd G i b
    · exact absurd h0 (hcolv i _ ht (hcol i b hb _ ht (by simpa using hη)))
    · exact absurd h0 (speed_one_ne_zero_of_attached hflat hb)
  · exact absurd h0 (hcolv i t ht (hcol i b hb t ht htb))

/-- The plane velocity at a moved parameter. -/
lemma planeVelocity_of_mem {a : G.Strand × ℝ} (ha : a.2 ∈ movingSet G η a.1) :
    planeVelocity G.curve a = (speed G a.1 a.2 0, speed G a.1 a.2 1) := by
  rw [planeVelocity_eq G ha.1, planePart_apply]

/-- A projection in general position at the moved parameters is immersed. -/
lemma IsGenericMoving.isRegularProjection {y₀ : ℝ} {Q : Set (ℝ × ℝ)} {H : Set ℝ} (hη : 0 ≤ η)
    (hflat : HasFlatCoupons G) (hgen : IsGenericMoving G η G.curve Q H)
    (hcol : ∀ i (b : Fin 2), IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| ≤ η → y₀ ≤ |G.curve (Sum.inr i) t 1|)
    (hcolv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      y₀ ≤ |G.curve (Sum.inr i) t 1| → speed G (Sum.inr i) t 1 ≠ 0) :
    IsRegularProjection G := by
  intro e t ht
  refine or_iff_not_imp_right.2 fun h1 => ?_
  rw [not_not] at h1
  have hm := mem_movingSet_of_level hη hflat hcol hcolv ht h1
  have hne := hgen.regular (e, t) hm
  rw [planeVelocity_of_mem hm] at hne
  simpa [h1] using hne

/-- A projection in general position at the moved parameters misses the middles of the coupons,
if these are between the outer halves of the collars. -/
lemma IsGenericMoving.avoids_centres {y₀ : ℝ} {Q : Set (ℝ × ℝ)} {H : Set ℝ} (hη : 0 ≤ η)
    (hflat : HasFlatCoupons G) (hsep : HasSeparatedCentres G)
    (hgen : IsGenericMoving G η G.curve Q H)
    (hQ : ∀ c, (couponCentre G c 0, couponCentre G c 1) ∈ Q)
    (hmid : ∀ c, |couponCentre G c 1| < y₀)
    (hcol : ∀ i (b : Fin 2), IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| ≤ η → y₀ ≤ |G.curve (Sum.inr i) t 1|)
    (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) (c : Fin G.numCoupons) :
    ¬(G.curve e t 0 = couponCentre G c 0 ∧ G.curve e t 1 = couponCentre G c 1) := by
  rintro ⟨h0, h1⟩
  rcases mem_movingSet_or G η e ht with hm | ⟨i, b, rfl, rfl⟩ | ⟨i, b, rfl, hb, htb⟩
  · refine hgen.avoids (e, t) hm ?_
    rw [planeCurve, planePart_apply, h0, h1]
    exact hQ c
  · by_cases hb : IsFreeEnd G i b
    · exact (hmid c).not_ge (h1 ▸ hcol i b hb _ ht (by simpa using hη))
    · exact attached_end_height_ne hflat hsep hb c h1
  · exact (hmid c).not_ge (h1 ▸ hcol i b hb t ht htb)

/-- Of two different points over one point of the plane the first is moved: an attached end lies
in a clear rectangle and the outer halves of the collars have no double points. -/
lemma mem_movingSet_of_double {y₀ : ℝ} {ρ τ : Fin G.numCoupons → ℝ} (hη : 0 ≤ η)
    (hflat : HasFlatCoupons G) (hclear : IsClear G ρ τ)
    (hloop : ∀ i t, |G.curve (Sum.inl i) t 1| < y₀)
    (hcol : ∀ i (b : Fin 2), IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| ≤ η → y₀ ≤ |G.curve (Sum.inr i) t 1|)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      G.curve (Sum.inr i) s 0 = G.curve (Sum.inr j) t 0 →
        G.curve (Sum.inr i) s 1 = G.curve (Sum.inr j) t 1 →
          y₀ ≤ |G.curve (Sum.inr i) s 1| → i = j ∧ s = t)
    {x y : G.Strand × ℝ} (hx : x.2 ∈ Icc (0 : ℝ) 1) (hy : y.2 ∈ Icc (0 : ℝ) 1)
    (hns : ¬SameParam G x y) (hxy : planeCurve G.curve x = planeCurve G.curve y) :
    x.2 ∈ movingSet G η x.1 := by
  rcases x with ⟨e, s⟩
  rcases y with ⟨e', t⟩
  simp only [planeCurve, planePart_apply, Prod.mk.injEq] at hxy
  obtain ⟨h0, h1⟩ := hxy
  have low : ∀ i, e = Sum.inr i → y₀ ≤ |G.curve e s 1| → False := by
    rintro i rfl hy₀
    rcases e' with j | j
    · exact (hloop j t).not_ge (h1 ▸ hy₀)
    · obtain ⟨rfl, rfl⟩ := hinj i j s hx t hy h0 h1 hy₀
      exact hns ⟨rfl, Or.inl rfl⟩
  rcases mem_movingSet_or G η e (unit_subset_domain G e hx) with
    hm | ⟨i, b, rfl, rfl⟩ | ⟨i, b, rfl, hb, htb⟩
  · exact hm
  · by_cases hb : IsFreeEnd G i b
    · exact (low i rfl (hcol i b hb _ hx (by simpa using hη))).elim
    · obtain ⟨c, lo, hi, ⟨q, hq, hqe⟩, -⟩ := exists_attached_data hflat hb
      obtain ⟨g0, g1⟩ := hclear.coupon_mem c q hq
      rw [hqe] at g0 g1
      have a0 : |G.curve (Sum.inr i) ((b : ℕ) : ℝ) 0 - couponCentre G c 0| ≤ ρ c := by
        linarith [(hclear.pos c).1]
      refine absurd (sameParam_of_curve_eq G (a := (Sum.inr i, _)) (b := (e', t))
        hx (unit_subset_domain G e' hy) ?_) hns
      ext k
      fin_cases k
      exacts [h0, h1, (hclear.over c (Sum.inr i) _ hx a0 g1.le).1.trans
        (hclear.over c e' t (unit_subset_domain G e' hy) (h0 ▸ a0) (h1 ▸ g1.le)).1.symm]
  · exact (low i rfl (hcol i b hb s hx htb)).elim

/-- Two plane vectors with determinant zero, the second not zero, are proportional. -/
lemma exists_eq_smul_of_det {v w : ℝ × ℝ} (hw : w ≠ 0) (h : v.1 * w.2 - v.2 * w.1 = 0) :
    ∃ μ : ℝ, v = μ • w := by
  rcases eq_or_ne w.1 0 with h1 | h1
  · have h2 : w.2 ≠ 0 := fun h2 => hw (Prod.ext h1 h2)
    refine ⟨v.2 / w.2, Prod.ext ?_ (by simp [h2])⟩
    rw [h1, mul_zero, sub_zero] at h
    simp [h1, (mul_eq_zero.1 h).resolve_right h2]
  · refine ⟨v.1 / w.1, Prod.ext (by simp [h1]) ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linarith

/-- Clear coupons, a framing of a drawing and general position at the moved parameters give
strands in general position. -/
lemma IsGenericMoving.isGenericStrands {y₀ : ℝ} {Q : Set (ℝ × ℝ)} {H : Set ℝ}
    {ρ τ : Fin G.numCoupons → ℝ} (hη : 0 ≤ η) (hflat : HasFlatCoupons G) (hleft : IsLeftFramed G)
    (hclear : IsClear G ρ τ) (hgen : IsGenericMoving G η G.curve Q H)
    (hH : ∀ c, couponCentre G c 1 ∈ H) (hloop : ∀ i t, |G.curve (Sum.inl i) t 1| < y₀)
    (hcol : ∀ i (b : Fin 2), IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| ≤ η → y₀ ≤ |G.curve (Sum.inr i) t 1|)
    (hcolv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      y₀ ≤ |G.curve (Sum.inr i) t 1| → speed G (Sum.inr i) t 1 ≠ 0)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      G.curve (Sum.inr i) s 0 = G.curve (Sum.inr j) t 0 →
        G.curve (Sum.inr i) s 1 = G.curve (Sum.inr j) t 1 →
          y₀ ≤ |G.curve (Sum.inr i) s 1| → i = j ∧ s = t) :
    IsGenericStrands G := by
  have hlevel : ∀ x : G.Strand × ℝ, x.2 ∈ Icc (0 : ℝ) 1 → speed G x.1 x.2 1 = 0 →
      x.2 ∈ movingSet G η x.1 ∧ (planeVelocity G.curve x).2 = 0 := fun x hx h0 => by
    have hm := mem_movingSet_of_level hη hflat hcol hcolv (unit_subset_domain G x.1 hx) h0
    exact ⟨hm, by rw [planeVelocity_of_mem hm]; exact h0⟩
  have hcr : ∀ x, IsCriticalPoint G x →
      x.2 ∈ movingSet G η x.1 ∧ (planeVelocity G.curve x).2 = 0 :=
    fun x hx => hlevel x (paramSet_subset_unit G x.1 hx.1) hx.2
  have hdp : ∀ x y, IsDoublePoint G x y →
      x.2 ∈ movingSet G η x.1 ∧ y.2 ∈ movingSet G η y.1 ∧ IsApart G x y ∧
        planeCurve G.curve x = planeCurve G.curve y := by
    rintro x y ⟨hx, hy, hne, h0, h1⟩
    have hpc : planeCurve G.curve x = planeCurve G.curve y := by simp [planeCurve, h0, h1]
    have mx := mem_movingSet_of_double hη hflat hclear hloop hcol hinj
      (paramSet_subset_unit G x.1 hx) (paramSet_subset_unit G y.1 hy)
      (fun hs => hne (eq_of_sameParam hx hy hs)) hpc
    have my := mem_movingSet_of_double hη hflat hclear hloop hcol hinj
      (paramSet_subset_unit G y.1 hy) (paramSet_subset_unit G x.1 hx)
      (fun hs => hne (eq_of_sameParam hy hx hs).symm) hpc.symm
    exact ⟨mx, my, isApart_of_ne hx hy mx my hne, hpc⟩
  have hdet : ∀ x y, x.2 ∈ movingSet G η x.1 → y.2 ∈ movingSet G η y.1 → IsApart G x y →
      planeCurve G.curve x = planeCurve G.curve y →
      speed G x.1 x.2 0 * speed G y.1 y.2 1 - speed G x.1 x.2 1 * speed G y.1 y.2 0 ≠ 0 := by
    intro x y mx my hap hpc h0
    obtain ⟨μ, hμ⟩ := exists_eq_smul_of_det (v := planeVelocity G.curve x) (hgen.regular y my)
      (by rw [planeVelocity_of_mem mx, planeVelocity_of_mem my]; exact h0)
    exact hgen.transversal x y mx my hap hpc μ hμ
  have apart : ∀ {u w : G.Strand × ℝ}, u.2 ∈ paramSet G u.1 → w.2 ∈ paramSet G w.1 →
      u.2 ∈ movingSet G η u.1 → w.2 ∈ movingSet G η w.1 → u ≠ w → IsApart G u w :=
    fun pu pw mu mw hne => isApart_of_ne pu pw mu mw hne
  have hy2 : ∀ x : G.Strand × ℝ, (planeCurve G.curve x).2 = G.curve x.1 x.2 1 := fun x => rfl
  refine
    { regular := hleft.isRegularProjection
      finite_critical := finite_critical_of_simple fun e t ht h0 => ?_
      finite_double := finite_double_of_transversal hleft.isRegularProjection
        fun e e' s t hs ht hns hpc => ?_
      extremum := fun x hx => ?_
      transversal := fun x y hxy => ?_
      critical_ne := fun x y hx hy hne he => ?_
      double_ne := fun x y x' y' hxy hxy' he => ?_
      critical_ne_double := fun x x' y' hx hxy' he => ?_
      critical_ne_centre := fun x c hx he => ?_
      double_ne_centre := fun x y c hxy he => ?_ }
  · obtain ⟨hm, h0'⟩ := hlevel (e, t) ht h0
    exact ⟨hm.1, hgen.simple (e, t) hm h0'⟩
  · have mx := mem_movingSet_of_double hη hflat hclear hloop hcol hinj (x := (e, s))
      (y := (e', t)) hs ht hns hpc
    have hns' : ¬SameParam G (e', t) (e, s) := fun hh => hns <| by
      obtain ⟨rfl, k, hk, hk'⟩ := hh.exists_shift
      refine sameParam_of_shift (k := -k) ?_ (by push_cast; linarith)
      rcases e' with i | i
      · trivial
      · obtain rfl : k = 0 := hk
        rfl
    have my := mem_movingSet_of_double hη hflat hclear hloop hcol hinj (x := (e', t))
      (y := (e, s)) ht hs hns' hpc.symm
    have hap : IsApart G (e, s) (e', t) := by
      intro he n hn
      simp only at he hn
      subst he
      refine hns (sameParam_of_shift (k := n) ?_ hn)
      rcases e with i | i
      · trivial
      · have h1 : s ∈ interior (Icc (0 : ℝ) 1) := mx.1
        have h2 : t ∈ interior (Icc (0 : ℝ) 1) := my.1
        rw [interior_Icc] at h1 h2
        have a1 : n < 1 := by
          have : (n : ℝ) < 1 := by linarith [h1.1, h2.2]
          exact_mod_cast this
        have a2 : -1 < n := by
          have : (-1 : ℝ) < n := by linarith [h1.2, h2.1]
          exact_mod_cast this
        show n = 0
        omega
    exact ⟨mx.1, my.1, hdet (e, s) (e', t) mx my hap hpc⟩
  · obtain ⟨mx, hx0⟩ := hcr x hx
    exact exists_sign_change mx.1 hx.2 (hgen.simple x mx hx0)
  · obtain ⟨mx, my, hap, hpc⟩ := hdp x y hxy
    exact hdet x y mx my hap hpc
  · obtain ⟨mx, hx0⟩ := hcr x hx
    obtain ⟨my, hy0⟩ := hcr y hy
    exact hgen.two_critical x y mx my (apart hx.1 hy.1 mx my hne) hx0 hy0 he
  · obtain ⟨mx, my, hap, hpc⟩ := hdp x y hxy
    obtain ⟨mx', my', hap', hpc'⟩ := hdp x' y' hxy'
    obtain ⟨px, py, -⟩ := hxy
    obtain ⟨px', py', -⟩ := hxy'
    by_cases h1 : x = x'
    · subst h1
      by_cases h2 : y = y'
      · exact Or.inl ⟨rfl, h2⟩
      · exact absurd hpc' (hgen.no_triple x y y' mx my my' hap hap' (apart py py' my my' h2) hpc)
    by_cases h2 : x = y'
    · subst h2
      by_cases h3 : y = x'
      · exact Or.inr ⟨rfl, h3⟩
      · exact absurd hpc'.symm
          (hgen.no_triple x y x' mx my mx' hap hap'.symm (apart py px' my mx' h3) hpc)
    by_cases h3 : y = x'
    · subst h3
      exact absurd hpc'
        (hgen.no_triple y x y' my mx my' hap.symm hap' (apart px py' mx my' h2) hpc.symm)
    by_cases h4 : y = y'
    · subst h4
      exact absurd hpc'.symm
        (hgen.no_triple y x x' my mx mx' hap.symm hap'.symm (apart px px' mx mx' h1) hpc.symm)
    exact absurd he (hgen.two_doubles x y x' y' mx my mx' my' hap (apart px px' mx mx' h1)
      (apart px py' mx my' h2) (apart py px' my mx' h3) (apart py py' my my' h4) hap' hpc hpc')
  · obtain ⟨mx, hx0⟩ := hcr x hx
    obtain ⟨mx', my', hap', hpc'⟩ := hdp x' y' hxy'
    obtain ⟨px', py', -⟩ := hxy'
    by_cases h1 : x = x'
    · subst h1
      exact hgen.critical_double x y' mx my' hap' hpc' hx0
    by_cases h2 : x = y'
    · subst h2
      exact hgen.critical_double x x' mx mx' hap'.symm hpc'.symm hx0
    exact hgen.critical_beside_double x x' y' mx mx' my' (apart hx.1 px' mx mx' h1)
      (apart hx.1 py' mx my' h2) hap' hx0 hpc' he
  · obtain ⟨mx, hx0⟩ := hcr x hx
    refine hgen.critical_notMem x mx hx0 ?_
    rw [hy2, he]
    exact hH c
  · obtain ⟨mx, my, hap, hpc⟩ := hdp x y hxy
    refine hgen.double_notMem x y mx my hap hpc ?_
    rw [hy2, he]
    exact hH c

/-- A boxed tangle with flat coupons moves to one with an immersed projection that misses the
middles of the coupons. -/
theorem exists_avoiding (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) (hplane : HasPlanarEnds G)
    (hsep : HasSeparatedCentres G) :
    ∃ (G' : Tangle κ Coupon) (δ' : ℝ), RelIsotopic G G' ∧ IsBoxed G' δ' ∧ HasFlatCoupons G' ∧
      HasPlanarEnds G' ∧ HasSeparatedCentres G' ∧ IsRegularProjection G' ∧
      (∀ e, ∀ t ∈ G'.domain e, ∀ c,
        ¬(G'.curve e t 0 = couponCentre G' c 0 ∧ G'.curve e t 1 = couponCentre G' c 1)) ∧
      (IsLeftFramed G → IsLeftFramed G') := by
  obtain ⟨η, hη, hcol⟩ := exists_collar_margin hG
  have hP : EventuallyClose G fun p f =>
      (∃ h : IsReplacement G p f,
        Nonempty (Motion G (RibbonTangle.replace G p f h)) ∧
          ∃ δ' > 0, IsBoxed (RibbonTangle.replace G p f h) δ') ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ / 2 ≤ |p (Sum.inr i) t 1| →
        derivWithin (p (Sum.inr i)) (Icc 0 1) t 1 ≠ 0) ∧
      (IsLeftFramed G → ∀ e, ∀ t ∈ G.domain e,
        0 < derivWithin (p e) (G.domain e) t 0 * f e t 1 -
          derivWithin (p e) (G.domain e) t 1 * f e t 0) := by
    filter_upwards [eventuallyClose_motion hG hflat, eventuallyClose_collar hG,
      eventuallyClose_left_imp G] with ε h1 h2 h3 p f hp hc
    exact ⟨h1 p f hp hc, (h2 p f hp hc).2, h3 p f hp hc⟩
  obtain ⟨a, hgen, ⟨h, ⟨m⟩, δ', -, hbox⟩, hcolv, hl⟩ := exists_generic_push hη
    (Set.finite_range fun c => (couponCentre G c 0, couponCentre G c 1))
    (finite_empty (α := ℝ)) hP
  have hgen' := hgen.replace h
  have hcolv' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      1 - δ / 2 ≤ |(RibbonTangle.replace G _ _ h).curve (Sum.inr i) t 1| →
        speed (RibbonTangle.replace G _ _ h) (Sum.inr i) t 1 ≠ 0 := fun i t ht hy => by
    refine fun h0 => hcolv i t ht hy ?_
    exact (congrArg (fun v : Space => v 1) (replace_apply h (Sum.inr i) t).2.2).symm.trans h0
  have hcol' : ∀ i (b : Fin 2), IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| ≤ η →
        1 - δ / 2 ≤ |(RibbonTangle.replace G _ _ h).curve (Sum.inr i) t 1| :=
    fun i b hb t ht htb => by
    show _ ≤ |pushCurve G η a (Sum.inr i) t 1|
    rw [pushCurve_of_weight_eq_zero a (weight_eq_zero_of_free hb htb)]
    exact hcol i b hb t ht htb
  refine ⟨RibbonTangle.replace G _ _ h, δ', m.relIsotopic, hbox, hflat, ?_, hsep,
    IsGenericMoving.isRegularProjection (G := RibbonTangle.replace G _ _ h) hη.le hflat hgen'
      hcol' hcolv',
    fun e t ht c => IsGenericMoving.avoids_centres (G := RibbonTangle.replace G _ _ h) hη.le hflat
      hsep hgen' (fun c => ⟨c, rfl⟩) ?_ hcol' e ht c,
    fun hleft => isLeftFramed_push hleft h (hl hleft)⟩
  · intro i b hb
    obtain ⟨η', hη', hz⟩ := hplane i b hb
    refine ⟨η', hη', fun t ht htb => ?_⟩
    show pushCurve G η a (Sum.inr i) t 2 = pushCurve G η a (Sum.inr i) ((b : ℕ) : ℝ) 2
    rw [pushCurve_two, pushCurve_two]
    exact hz t ht htb
  · intro c'
    have := (hG.coupon_mem c' (1 / 2, 1 / 2) (by simp [mem_Icc, Prod.le_def]; norm_num)).2
    show |G.coupon c' (1 / 2, 1 / 2) 1| < 1 - δ / 2
    linarith [hG.pos]

/-- A boxed tangle with clear coupons, framed as in a drawing, moves to one whose strands are
moreover in general position. -/
theorem exists_isGenericStrands (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (hleft : IsLeftFramed G) {ρ τ : Fin G.numCoupons → ℝ} (hclear : IsClear G ρ τ) :
    ∃ (G' : Tangle κ Coupon) (δ' : ℝ) (ρ' τ' : Fin G'.numCoupons → ℝ),
      RelIsotopic G G' ∧ IsBoxed G' δ' ∧ HasFlatCoupons G' ∧ IsLeftFramed G' ∧
        IsClear G' ρ' τ' ∧ IsGenericStrands G' := by
  obtain ⟨η, hη, hcol⟩ := exists_collar_margin hG
  obtain ⟨ρ', τ', hpos, hmem, hdis, hov⟩ := exists_eventuallyClose_clear hclear
  have hP : EventuallyClose G fun p f =>
      (∃ h : IsReplacement G p f,
        Nonempty (Motion G (RibbonTangle.replace G p f h)) ∧
          ∃ δ' > 0, IsBoxed (RibbonTangle.replace G p f h) δ') ∧
      ((∀ i, ∀ t, |p (Sum.inl i) t 1| < 1 - δ / 2) ∧
        ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ / 2 ≤ |p (Sum.inr i) t 1| →
          derivWithin (p (Sum.inr i)) (Icc 0 1) t 1 ≠ 0) ∧
      (∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, p (Sum.inr i) s 0 = p (Sum.inr j) t 0 →
        p (Sum.inr i) s 1 = p (Sum.inr j) t 1 → 1 - δ / 2 ≤ |p (Sum.inr i) s 1| → i = j ∧ s = t) ∧
      (∀ e, ∀ t ∈ G.domain e, 0 < derivWithin (p e) (G.domain e) t 0 * f e t 1 -
        derivWithin (p e) (G.domain e) t 1 * f e t 0) ∧
      ((∀ e t, p e t 2 = G.curve e t 2) →
        ∀ c e, ∀ t ∈ G.domain e, |p e t 0 - couponCentre G c 0| ≤ ρ' c →
          |p e t 1 - couponCentre G c 1| ≤ τ' c →
            p e t 2 = couponCentre G c 2 ∧ derivWithin (p e) (G.domain e) t 1 ≠ 0 ∧
              |p e t 0 - couponCentre G c 0| < ρ' c / 2) := by
    filter_upwards [eventuallyClose_motion hG hflat, eventuallyClose_collar hG,
      eventuallyClose_collar_injective hG, eventuallyClose_left hleft, hov]
      with ε h1 h2 h3 h4 h5 p f hp hc
    exact ⟨h1 p f hp hc, h2 p f hp hc, h3 p f hp hc, h4 p f hp hc, h5 p f hp hc⟩
  obtain ⟨a, hgen, ⟨h, ⟨m⟩, δ', -, hbox⟩, ⟨hloop, hcolv⟩, hinj, hl, hover⟩ :=
    exists_generic_push hη (finite_empty (α := ℝ × ℝ))
      (Set.finite_range fun c => couponCentre G c 1) hP
  have hclear' : IsClear (RibbonTangle.replace G _ _ h) ρ' τ' := by
    refine ⟨hpos, hmem, hdis, fun c e t ht h0 h1 => ?_⟩
    rcases e with i | i
    all_goals
      obtain ⟨g1, g2, g3⟩ := hover (pushCurve_two G η a) c _ t ht h0 h1
      refine ⟨g1, fun h00 => g2 ?_, g3⟩
      exact (congrArg (fun v : Space => v 1) (replace_apply h _ t).2.2).symm.trans h00
  refine ⟨RibbonTangle.replace G _ _ h, δ', ρ', τ', m.relIsotopic, hbox, hflat,
    isLeftFramed_push hleft h hl, hclear',
    IsGenericMoving.isGenericStrands (G := RibbonTangle.replace G _ _ h) (y₀ := 1 - δ / 2) hη.le
      hflat (isLeftFramed_push hleft h hl) hclear' (hgen.replace h) (fun c => ⟨c, rfl⟩) hloop ?_ ?_
      hinj⟩
  · intro i b hb t ht htb
    exact (hcol i b hb t ht htb).trans (congrArg (fun x : Space => |x 1|)
      (pushCurve_of_weight_eq_zero a (weight_eq_zero_of_free (G := G) hb htb)) :).ge
  · intro i t ht hy h0
    exact hcolv i t ht hy
      ((congrArg (fun v : Space => v 1) (replace_apply h (Sum.inr i) t).2.2).symm.trans h0)

end Canon.Skein.RibbonTangle
