import Canon.Topology.Knot.KnottedTrivalentGraph

open Set Metric Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace RibbonTrivalentGraph

variable {X : Type*} [TopologicalSpace X]

/-- Every vertex is trivalent, so a KTG has `2 · #edges = 3 · #vertices` (handshake).
Catalogue: qt-def-knotted-trivalent-graph. -/
theorem two_mul_nE (Γ : RibbonTrivalentGraph X) : 2 * Γ.nE = 3 * Γ.nV := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv Γ.ends)
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  have h3 : ∀ v, Fintype.card {p // Γ.ends p = v} = 3 := fun v ↦ by
    rw [← Nat.card_eq_fintype_card]; exact Γ.card_ends v
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- The thickened Möbius band in `ℂ × ℝ`, `(t, s, u) ↦ (r e^{2πit}, s sin πt + u cos πt)`
with `r = 3 + s cos πt - u sin πt`; the Möbius band is its slice `u = 0`. -/
def mobius (q : (ℝ × ℝ) × ℝ) : ℂ × ℝ :=
  (((3 + q.1.2 * cos (π * q.1.1) - q.2 * sin (π * q.1.1) : ℝ) : ℂ) *
      Complex.exp (((2 * π * q.1.1 : ℝ) : ℂ) * Complex.I),
    q.1.2 * sin (π * q.1.1) + q.2 * cos (π * q.1.1))

private theorem mobius_periodic (t s u : ℝ) : mobius ((t + 1, s), u) = mobius ((t, -s), -u) := by
  have h1 : π * (t + 1) = π * t + π := by ring
  have h2 : (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by push_cast; ring
  simp only [mobius, h1, h2, cos_add_pi, sin_add_pi, Complex.exp_add, Complex.exp_two_pi_mul_I,
    mul_one, Prod.mk.injEq]
  constructor
  · congr 2; ring
  · ring

private theorem mobius_injOn : InjOn mobius ((Ico 0 1 ×ˢ Icc (-1) 1) ×ˢ Icc (-1) 1) := by
  rintro ⟨⟨t, s⟩, u⟩ ⟨⟨ht, hs⟩, hu⟩ ⟨⟨t', s'⟩, u'⟩ ⟨⟨ht', hs'⟩, hu'⟩ h
  simp only [mem_Ico, mem_Icc] at ht hs hu ht' hs' hu'
  simp only [mobius, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hr : ∀ t s u : ℝ, -1 ≤ s → s ≤ 1 → -1 ≤ u → u ≤ 1 →
      0 < 3 + s * cos (π * t) - u * sin (π * t) := fun t s u h h' k k' ↦ by
    nlinarith [neg_one_le_cos (π * t), cos_le_one (π * t), neg_one_le_sin (π * t),
      sin_le_one (π * t)]
  have hn := congrArg norm h1
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hr t s u hs.1 hs.2 hu.1 hu.2).le,
    Real.norm_of_nonneg (hr t' s' u' hs'.1 hs'.2 hu'.1 hu'.2).le, mul_one, mul_one] at hn
  rw [hn] at h1
  have hne : ((3 + s' * cos (π * t') - u' * sin (π * t') : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (hr t' s' u' hs'.1 hs'.2 hu'.1 hu'.2).ne'
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hne h1)
  have him := congrArg Complex.im hn'
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.mul_im, Complex.mul_re,
    Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
    zero_mul, add_zero, Complex.I_im, mul_one, Complex.I_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, sub_self] at him
  have h0 : (2 * π) * (t - t' - n) = 0 := by linear_combination him
  have htt : t - t' - n = 0 := (mul_eq_zero.1 h0).resolve_left (by positivity)
  have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have hn2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have : n = 0 := by omega
  subst this
  have ht : t = t' := by simpa only [Int.cast_zero, sub_zero, sub_eq_zero] using htt
  subst ht
  have hsq : (s - s') ^ 2 + (u - u') ^ 2 = 0 := by
    nlinarith [sin_sq_add_cos_sq (π * t)]
  have hs0 : s = s' := by nlinarith [sq_nonneg (s - s'), sq_nonneg (u - u')]
  have hu0 : u = u' := by nlinarith [sq_nonneg (s - s'), sq_nonneg (u - u')]
  rw [hs0, hu0]

/-- Half-integer framings are allowed: a Möbius band (a circle closing with twist `-1`), the slice
of a thickened Möbius band (so tame), is a vertex-free KTG (a link component).
Catalogue: qt-def-knotted-trivalent-graph. -/
theorem exists_twisted_circle :
    ∃ Γ : RibbonTrivalentGraph (ℂ × ℝ), Γ.nV = 0 ∧ Γ.nC = 1 ∧ ∀ j, Γ.twist j = -1 := by
  have hc : Continuous mobius := by unfold mobius; fun_prop
  have hp : ∀ t s u : ℝ, mobius ((t + 1, s), u) =
      mobius ((t, (((-1 : ℤˣ) : ℤ) : ℝ) * s), (((-1 : ℤˣ) : ℤ) : ℝ) * u) := fun t s u ↦ by
    rw [mobius_periodic]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  refine ⟨{
    nV := 0
    nE := 0
    nC := 1
    ends := fun p ↦ Fin.elim0 p.1
    card_ends := fun v ↦ Fin.elim0 v
    disc := Fin.elim0
    band := Fin.elim0
    ring := fun _ q ↦ mobius (q, 0)
    twist := fun _ ↦ -1
    continuousOn_disc := fun v ↦ Fin.elim0 v
    continuousOn_band := fun i ↦ Fin.elim0 i
    continuous_ring := fun _ ↦ hc.comp (by fun_prop)
    ring_periodic := fun _ t s ↦ by rw [hp, mul_zero]
    band_end := fun i ↦ Fin.elim0 i
    injOn_end := by rintro ⟨⟨i, _⟩, _⟩; exact Fin.elim0 i
    injOn := ?_
    tame := ⟨Fin.elim0, Fin.elim0, fun _ ↦ mobius, fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i,
      fun _ ↦ hc, fun _ ↦ hp, fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i, fun _ _ ↦ rfl, ?_⟩ },
    rfl, rfl, fun _ ↦ rfl⟩
  · rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
    rcases c with v | i | j
    · exact v.elim0
    · exact i.elim0
    rcases c' with v | i | j'
    · exact v.elim0
    · exact i.elim0
    obtain rfl := Subsingleton.elim j j'
    simp only [mem_ofPred_eq, Sum.elim_inr] at hq hq' h
    have := mobius_injOn (x₁ := (q, 0)) (x₂ := (q', 0)) ⟨hq, by norm_num⟩ ⟨hq', by norm_num⟩ h
    rw [(Prod.mk.inj this).1]
  · rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
    rcases c with v | i | j
    · exact v.elim0
    · exact i.elim0
    rcases c' with v | i | j'
    · exact v.elim0
    · exact i.elim0
    obtain rfl := Subsingleton.elim j j'
    simp only [mem_ofPred_eq, Sum.elim_inr] at hq hq' h
    rw [mobius_injOn hq hq' h]

private theorem discs_subset_of_right {e : (ℝ × ℝ) × ℝ → X} {P D P' : Set (ℝ × ℝ)}
    {Γ Γ' : RibbonTrivalentGraph X} (h : ReplacesIn e P D P' ∅ Γ Γ') : Γ'.discs ⊆ Γ.discs := by
  obtain ⟨-, -, -, -, hD', -, hoff⟩ := h
  intro x hx
  by_cases hxe : x ∈ e '' LocalMove.box
  · have : x ∈ Γ'.discs ∩ e '' LocalMove.box := ⟨hx, hxe⟩
    rw [hD'] at this; simp only [flat, empty_prod, image_empty, mem_empty_iff_false] at this
  · have : x ∈ Γ'.discs \ e '' LocalMove.box := ⟨hx, hxe⟩
    rw [← hoff] at this; exact this.1

private theorem discs_subset_of_left {e : (ℝ × ℝ) × ℝ → X} {P P' D' : Set (ℝ × ℝ)}
    {Γ Γ' : RibbonTrivalentGraph X} (h : ReplacesIn e P ∅ P' D' Γ Γ') : Γ.discs ⊆ Γ'.discs := by
  obtain ⟨-, -, hD, -, -, -, hoff⟩ := h
  intro x hx
  by_cases hxe : x ∈ e '' LocalMove.box
  · have : x ∈ Γ.discs ∩ e '' LocalMove.box := ⟨hx, hxe⟩
    rw [hD] at this; simp only [flat, empty_prod, image_empty, mem_empty_iff_false] at this
  · have : x ∈ Γ.discs \ e '' LocalMove.box := ⟨hx, hxe⟩
    rw [hoff] at this; exact this.1

private theorem mem_bar : ((1 / 2, 5 / 16), (0 : ℝ)) ∈ LocalMove.box ∧
    ((1 / 2, 5 / 16), (0 : ℝ)) ∈ flat bars := by
  simp only [LocalMove.box, flat, bars, mem_prod, mem_Icc, mem_union, mem_singleton_iff]
  norm_num

/-- Unzip deletes the two vertex discs of the unzipped edge and creates none.
Catalogue: qt-con-the-four-ktg-operations. -/
theorem IsUnzipMove.discs_ssubset {Γ Γ' : RibbonTrivalentGraph X} (h : IsUnzipMove Γ Γ') :
    Γ'.discs ⊂ Γ.discs := by
  obtain ⟨e, he⟩ := h
  refine (ssubset_iff_of_subset (discs_subset_of_right he)).2 ⟨e ((1 / 2, 5 / 16), 0), ?_, ?_⟩
  · have : e ((1 / 2, 5 / 16), 0) ∈ Γ.discs ∩ e '' LocalMove.box := by
      rw [he.2.2.1]; exact mem_image_of_mem e mem_bar.2
    exact this.1
  · intro hx
    have : e ((1 / 2, 5 / 16), 0) ∈ Γ'.discs ∩ e '' LocalMove.box :=
      ⟨hx, mem_image_of_mem e mem_bar.1⟩
    rw [he.2.2.2.2.1] at this
    simp only [flat, empty_prod, image_empty, one_div, mem_empty_iff_false] at this

/-- Bubbling creates two vertex discs and deletes none.
Catalogue: qt-con-the-four-ktg-operations. -/
theorem IsBubblingMove.discs_ssubset {Γ Γ' : RibbonTrivalentGraph X} (h : IsBubblingMove Γ Γ') :
    Γ.discs ⊂ Γ'.discs := by
  obtain ⟨e, he⟩ := h
  refine (ssubset_iff_of_subset (discs_subset_of_left he)).2 ⟨e ((1 / 2, 5 / 16), 0), ?_, ?_⟩
  · have : e ((1 / 2, 5 / 16), 0) ∈ Γ'.discs ∩ e '' LocalMove.box := by
      rw [he.2.2.2.2.1]; exact mem_image_of_mem e mem_bar.2
    exact this.1
  · intro hx
    have : e ((1 / 2, 5 / 16), 0) ∈ Γ.discs ∩ e '' LocalMove.box :=
      ⟨hx, mem_image_of_mem e mem_bar.1⟩
    rw [he.2.2.1] at this
    simp only [flat, empty_prod, image_empty, one_div, mem_empty_iff_false] at this

/-- The band sum move joins two separate ribbon graphs: the ribbon before it is never connected.
Catalogue: qt-con-the-four-ktg-operations. -/
theorem IsBandSumMove.not_isPreconnected {Γ Γ' : RibbonTrivalentGraph X}
    (h : IsBandSumMove Γ Γ') : ¬ IsPreconnected Γ.ribbon := by
  obtain ⟨e, hsep, he, hP, -⟩ := h
  have hmem : ∀ a : ℝ, a ∈ Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8) (7 / 8) →
      e ((a, 1 / 2), 0) ∈ Γ.ribbon := fun a ha ↦ by
    have : e ((a, 1 / 2), 0) ∈ Γ.ribbon ∩ e '' LocalMove.box := by
      rw [hP]; refine mem_image_of_mem e ⟨⟨ha, ?_⟩, rfl⟩; norm_num
    exact this.1
  intro hc
  obtain ⟨x, -, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ := hc (e '' {p | p.1.1 < 1 / 2})
    (e '' {p | 1 / 2 < p.1.1})
    (he.isOpenMap _ (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const))
    (he.isOpenMap _ (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)))
    (fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := hsep hx
      rcases lt_or_gt_of_ne (show p.1.1 ≠ 1 / 2 from hp) with hl | hl
      exacts [Or.inl ⟨p, hl, rfl⟩, Or.inr ⟨p, hl, rfl⟩])
    ⟨_, hmem (1 / 4) (Or.inl (by norm_num)), _, show (1 / 4 : ℝ) < 1 / 2 by norm_num, rfl⟩
    ⟨_, hmem (3 / 4) (Or.inr (by norm_num)), _, show (1 / 2 : ℝ) < 3 / 4 by norm_num, rfl⟩
  rw [he.injective hab] at hb
  exact lt_asymm (show a.1.1 < 1 / 2 from ha) hb

/-- The unknot operation yields a link: no vertices, no edges, at least one circle.
Catalogue: qt-con-the-four-ktg-operations. -/
theorem IsUnknotMove.nV_eq_zero {Γ Γ' : RibbonTrivalentGraph X} (h : IsUnknotMove Γ Γ') :
    Γ'.nV = 0 ∧ Γ'.nE = 0 ∧ 0 < Γ'.nC := by
  obtain ⟨h0, e, -, -, -, hP', hD', -, hoff⟩ := h
  have hd : Γ'.discs = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    by_cases hxe : x ∈ e '' LocalMove.box
    · have : x ∈ Γ'.discs ∩ e '' LocalMove.box := ⟨hx, hxe⟩
      rw [hD'] at this; simp only [flat, empty_prod, image_empty, mem_empty_iff_false] at this
    · have : x ∈ Γ'.discs \ e '' LocalMove.box := ⟨hx, hxe⟩
      rw [← hoff] at this
      have hr : x ∈ Γ.ribbon := by simp only [ribbon, mem_union]; exact Or.inl (Or.inl this.1)
      rw [h0] at hr; exact hr
  have hV : Γ'.nV = 0 := by
    by_contra hne
    have : Γ'.disc ⟨0, Nat.pos_of_ne_zero hne⟩ 0 ∈ Γ'.discs :=
      mem_iUnion.2 ⟨_, mem_image_of_mem _ (mem_closedBall_self zero_le_one)⟩
    rw [hd] at this; exact this
  have hE : Γ'.nE = 0 := by
    by_contra hne
    have := (Γ'.ends (⟨0, Nat.pos_of_ne_zero hne⟩, true)).isLt
    omega
  refine ⟨hV, hE, Nat.pos_of_ne_zero fun hC ↦ ?_⟩
  have hq : e ((1 / 8, 1 / 2), 0) ∈ Γ'.ribbon ∩ e '' LocalMove.box := by
    rw [hP']; refine mem_image_of_mem e ⟨?_, rfl⟩; simp only [mem_sdiff, mem_prod, mem_Icc, mem_Ioo]
    norm_num
  simp only [ribbon, hd, mem_inter_iff, mem_union, mem_iUnion, mem_empty_iff_false, false_or] at hq
  obtain ⟨⟨i, -⟩ | ⟨j, -⟩, -⟩ := hq
  · exact absurd i.isLt (by omega)
  · exact absurd j.isLt (by omega)

end RibbonTrivalentGraph

namespace Kuperberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Rank one: `SL₂` has no trilinear invariant of its fundamental module, so with one
self-dual label and no trilinear generators every vertex of a web is external: a web is a family
of arcs between points of `B` and circles, a Temperley–Lieb diagram.
Catalogue: qt-def-web. -/
theorem Web.V_eq_of_rankOne {B : Set M} {σ : Empty → Multiset Unit}
    (W : Web I M (id : Unit → Unit) σ B) : W.V = B := by
  refine Eq.trans (Subset.antisymm (fun v hv ↦ ?_) inter_subset_left) W.extVertices_eq
  by_contra hb
  exact (W.gen ⟨v, hv, fun h ↦ hb (show v ∈ W.V ∩ I.boundary M from ⟨hv, h⟩)⟩).elim

/-- Every internal vertex of a web is trivalent (a trilinear invariant).
Catalogue: qt-def-web. -/
theorem Web.valence_eq_three {Λ Ω : Type*} {τ : Λ → Λ} {σ : Ω → Multiset Λ} {B : Set M}
    (W : Web I M τ σ B) {v : M} (hv : v ∈ W.V \ I.boundary M) :
    W.toManifoldGraph.valence v = 3 := by
  obtain ⟨e, -⟩ := W.gen_type ⟨v, hv⟩
  show Nat.card _ = 3
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The theta arcs `t ↦ (2t - 1) + i (k - 1) sin πt` from `-1` to `1` in `ℂ`. -/
def thetaArc (k : Fin 3) (t : ℝ) : ℂ :=
  ((2 * t - 1 : ℝ) : ℂ) + (((k - 1 : ℝ) * sin (π * t) : ℝ) : ℂ) * Complex.I

private theorem thetaArc_re (k : Fin 3) (t : ℝ) : (thetaArc k t).re = 2 * t - 1 := by
  rw [thetaArc, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

private theorem thetaArc_im (k : Fin 3) (t : ℝ) :
    (thetaArc k t).im = ((k : ℝ) - 1) * sin (π * t) := by
  rw [thetaArc, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

private theorem thetaArc_end (k : Fin 3) (b : Bool) :
    thetaArc k (if b then 1 else 0) = if b then 1 else -1 := by
  cases b <;> apply Complex.ext <;> norm_num [thetaArc_re, thetaArc_im]

private theorem thetaArc_hasDerivAt (k : Fin 3) (t : ℝ) :
    HasDerivAt (thetaArc k)
      ((2 : ℝ) + (((k - 1 : ℝ) * (cos (π * t) * π) : ℝ) : ℂ) * Complex.I) t := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 t := by
    simpa only [hasDerivAt_sub_const_iff, mul_one] using
      ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1
  have h2 : HasDerivAt (fun y : ℝ ↦ ((k : ℝ) - 1) * sin (π * y))
      (((k : ℝ) - 1) * (cos (π * t) * π)) t := by
    have := (Real.hasDerivAt_sin (π * t)).comp t ((hasDerivAt_id' t).const_mul π)
    simpa only [Function.comp_apply, mul_one] using this.const_mul ((k : ℝ) - 1)
  exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)

private theorem thetaArc_contDiff (k : Fin 3) : ContDiff ℝ ∞ (thetaArc k) := by
  unfold thetaArc
  have h1 : ContDiff ℝ ∞ (fun y : ℝ ↦ ((2 * y - 1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (f := fun y : ℝ ↦ 2 * y - 1) (by fun_prop)
  have h2 : ContDiff ℝ ∞ (fun y : ℝ ↦ ((((k : ℝ) - 1) * sin (π * y) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (f := fun y : ℝ ↦ ((k : ℝ) - 1) * sin (π * y))
      (by fun_prop)
  exact h1.add (h2.mul contDiff_const)

/-- The ends of the theta arcs at the vertex `±1`, one per arc. -/
def thetaEnds (b₀ : Bool) :
    Fin 3 ≃ {p : Fin 3 × Bool // thetaArc p.1 (if p.2 then 1 else 0) = if b₀ then 1 else -1} where
  toFun k := ⟨(k, b₀), thetaArc_end k b₀⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, b⟩, hp⟩
    rw [thetaArc_end] at hp
    have : b = b₀ := by revert hp; cases b <;> cases b₀ <;> norm_num
    subst this; rfl

private theorem thetaArc_valence (b₀ : Bool) :
    Nat.card {p : Fin 3 × Bool // thetaArc p.1 (if p.2 then 1 else 0) =
      if b₀ then 1 else -1} = 3 := by
  rw [← Nat.card_congr (thetaEnds b₀), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The A2 vertex types, `true` a sink `{1, 1, 1}`, `false` a source `{-1, -1, -1}`. -/
def a2Type (b : Bool) : Multiset SignType := Multiset.replicate 3 (if b then 1 else -1)

/-- Non-vacuity with interior vertices: the A2 theta web in the plane, vertices `±1`, three arcs
oriented `-1 → 1`, `-1` a source and `1` a sink; a closed web (`B = ∅`), the source's Kuperberg
theta graph. Both vertices are internal, each carrying an A2 trilinear generator.
Catalogue: qt-def-web. -/
theorem Web.exists_a2Theta :
    ∃ W : Web 𝓘(ℝ, ℂ) ℂ (Neg.neg : SignType → SignType) a2Type ∅,
      W.V \ 𝓘(ℝ, ℂ).boundary ℂ = {-1, 1} := by
  refine ⟨{
    V := {-1, 1}
    finite_V := (finite_singleton _).insert _
    nE := 3
    nC := 0
    edge := thetaArc
    loop := Fin.elim0
    contMDiffOn_edge k := (contMDiff_iff_contDiff.2 (thetaArc_contDiff k)).contMDiffOn
    mfderivWithin_edge_ne_zero k t ht h := by
      rw [mfderivWithin_eq_fderivWithin, (thetaArc_hasDerivAt k t).hasDerivWithinAt
        |>.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] at h
      have key : ∀ L : ℝ →L[ℝ] ℂ, L = 0 → L 1 = 0 := fun L hL ↦ by rw [hL]; rfl
      have := congrArg Complex.re (key _ h)
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Complex.add_re, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im] at this
      norm_num at this
    contMDiff_loop j := j.elim0
    mfderiv_loop_ne_zero j := j.elim0
    periodic_loop j := j.elim0
    edge_end_mem k b := by
      rw [thetaArc_end]; cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    cell_notMem := by
      rintro (k | j) s hs
      · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
        rintro (e | e) <;> have := congrArg Complex.re e <;>
          simp only [Sum.elim_inl, thetaArc_re] at this <;> norm_num at this <;>
          linarith [hs.1, hs.2]
      · exact j.elim0
    cell_inj := by
      rintro (k | j) (k' | j') s s' hs hs' h
      · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
        have h : thetaArc k s = thetaArc k' s' := h
        have hre := congrArg Complex.re h
        rw [thetaArc_re, thetaArc_re] at hre
        have hss : s = s' := by linarith
        subst hss
        have him := congrArg Complex.im h
        rw [thetaArc_im, thetaArc_im] at him
        have hsin : 0 < sin (π * s) :=
          Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1, pi_pos]) (by nlinarith [hs.2, pi_pos])
        have hk : (k : ℝ) = k' := by
          have := mul_right_cancel₀ hsin.ne' him; linarith
        exact ⟨congrArg _ (Fin.ext (by exact_mod_cast hk)), rfl⟩
      · exact j'.elim0
      · exact j.elim0
      · exact j.elim0
    valence_ne_two v hv := by
      rcases hv with rfl | rfl
      · have := thetaArc_valence false
        simp only [Bool.false_eq_true, if_false] at this
        rw [this]; decide
      · have := thetaArc_valence true
        simp only [if_true] at this
        rw [this]; decide
    valence_ext _ _ hb := by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb; exact hb.elim
    label c b := Sum.elim (fun _ ↦ if b then 1 else -1) (fun j ↦ j.elim0) c
    involutive := neg_neg
    label_not := by
      rintro (k | j) b
      · cases b <;> rfl
      · exact j.elim0
    extVertices_eq := by
      show ({-1, 1} : Set ℂ) ∩ 𝓘(ℝ, ℂ).boundary ℂ = ∅
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty]
    gen v := decide (v.1 = 1)
    gen_type := by
      rintro ⟨v, hv, -⟩
      rcases hv with rfl | rfl
      · refine ⟨(thetaEnds false).trans (Equiv.subtypeEquivRight fun p ↦ by
          simp only [Bool.false_eq_true, ↓reduceIte]), ?_⟩
        have : ((-1 : ℂ) = 1) = False := eq_false (by norm_num)
        simp only [a2Type, this, decide_false, Bool.false_eq_true, ↓reduceIte,
          Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_zero, ↓dreduceIte,
          thetaEnds, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.subtypeEquivRight_apply_coe,
          Sum.elim_inl, List.ofFn_succ, List.ofFn_zero]
        rfl
      · refine ⟨(thetaEnds true).trans (Equiv.subtypeEquivRight fun p ↦ by
          simp only [↓reduceIte]), ?_⟩
        simp only [a2Type, decide_true, ↓reduceIte, Multiset.replicate_succ,
          Multiset.replicate_zero, Multiset.cons_zero, ↓dreduceIte, thetaEnds, Equiv.trans_apply,
          Equiv.coe_fn_mk, Equiv.subtypeEquivRight_apply_coe, Sum.elim_inl, List.ofFn_succ,
          List.ofFn_zero]
        rfl }, ?_⟩
  show ({-1, 1} : Set ℂ) \ 𝓘(ℝ, ℂ).boundary ℂ = {-1, 1}
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]

/-- Inhabitant: the A2 theta web of `Kuperberg.Web.exists_a2Theta` inhabits `Web`.
Catalogue: qt-def-web. -/
theorem Web.nonempty_a2Theta : Nonempty (Web 𝓘(ℝ, ℂ) ℂ (Neg.neg : SignType → SignType)
    a2Type ∅) := ⟨exists_a2Theta.choose⟩

end Kuperberg

namespace RibbonTrivalentGraph

/-- The vertex-free KTG of `exists_twisted_circle`: one circle band, a Möbius band in `ℂ × ℝ` with
twist `-1` (framing `½`). A link component, not a trivalent graph: a degenerate witness only.
Catalogue: qt-def-knotted-trivalent-graph. -/
def twistedCircle : RibbonTrivalentGraph (ℂ × ℝ) := exists_twisted_circle.choose

end RibbonTrivalentGraph

namespace Kuperberg

/-- The closed A2 theta web of `Web.exists_a2Theta` (vertices `±1`, three arcs oriented `-1 → 1`, a
source and a sink) with its external vertex set written as the boundary of the plane,
`𝓘(ℝ, ℂ).boundary ℂ`, which is empty: a closed web has no external vertices.
Catalogue: qt-def-web. -/
def Web.a2ThetaWeb :
    Web 𝓘(ℝ, ℂ) ℂ (Neg.neg : SignType → SignType) a2Type (𝓘(ℝ, ℂ).boundary ℂ) :=
  { Web.exists_a2Theta.choose with
    extVertices_eq := by
      rw [Web.exists_a2Theta.choose.extVertices_eq,
        ModelWithCorners.Boundaryless.boundary_eq_empty] }

end Kuperberg

