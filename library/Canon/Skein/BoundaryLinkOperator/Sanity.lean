/-
Tests for the operator of a framed link of the boundary.
-/
import Canon.Skein.BoundaryLinkOperator
import Canon.Lemmas.Skein.BoundaryLinkOperator
import Canon.Lemmas.Skein.TorusAnnulus
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.UnknotComplement.MeridianCore
import Canon.Lemmas.Skein.UnknotComplement.PowerBasis

/-!
# Tests for the operator of a framed link of the boundary

* The values: the class of a framed link `L` goes to the class of `e (Φ × {2}) ∪ s (L)`; such a
  union is always a framed link; for `L` off the collar neighbourhood `e (F × [0, ∞))` it is
  `e (Φ × {2}) ∪ L`, the formula of the source, and for `L` off the whole collar the copy of `Φ`
  may be taken at the height `0` as well.  The shrinking moves every link off the part of the
  collar where the copy of `Φ` lies and does not change classes.
* The values determine the operator.
* The empty link of the boundary gives the identity.
* The collar matters only through its part at the heights `t ≥ 0`: two end collars which agree
  there give the same operator.  Its heights may be rescaled and shifted: the collar
  `(x, t) ↦ e (x, a t + b)`, for `a > 0` and `b ≥ 0`, gives the same operator, so the copy of `Φ`
  may be put at any positive height.
* The operator is the action of the class of the flat framed link `Φ × {0}` under the module
  structure over the skein algebra of the boundary surface, and also of the vertical bands over
  the cores of `Φ`: the framing is the one of the surface.
* Examples: on the thickened surface the operator is a left multiplication; the annulus around
  the curve of slope `(1, 0)` of the torus multiplies by `(1, 0)_T`, sends `(0, 1)_T` to
  `A (1, 1)_T + A⁻¹ (1, -1)_T`, and is not the identity.
* A manifold with boundary: on the solid torus the operator of the annulus around a longitude of
  the boundary torus, applied `k` times to the class of the empty link, gives a basis of the
  skein module.
-/

namespace Skein.BoundaryLinkOperatorSanity

open Set Function
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

variable (R : Type*) [CommRing R] (A : Rˣ) [T2Space F] [T2Space M]

/-! ### The values -/

/-- The value on the class of a framed link `L` of `M`: the class of the union of the copy
`e (Φ × {2})` of `Φ` in the collar with the shrunk copy of `L`. -/
theorem boundaryLinkOperator_mk (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F)
    {L K : FramedLink I' M}
    (hK : (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ Collar.shrink e '' (L : Set M)) :
    boundaryLinkOperator h R A Φ (SkeinModule.mk o R A L) = SkeinModule.mk o R A K :=
  h.boundaryLinkOperator_mk R A Φ hK

/-- The union is always a framed link: for every framed link `Φ` of the surface and every
framed link `L` of `M` there is a framed link of `M` with the underlying set
`e (Φ × {2}) ∪ s (L)`, so the value of the operator on every class is given. -/
theorem exists_union (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F) (L : FramedLink I' M) :
    ∃ K : FramedLink I' M,
      (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ Collar.shrink e '' (L : Set M) := by
  obtain ⟨Φ₀, hΦ₀⟩ := Φ.exists_coe_eq_prod_zero
  obtain ⟨K, hK⟩ := FramedLink.exists_coe_eq_image_union_image
    (Collar.contMDiff_level h.1.contMDiff Collar.contDiff_lift)
    (Collar.injective_level h.2.1 Collar.deriv_lift_pos)
    (Collar.preserves_level h.1.contMDiff h.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
    (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2) (Collar.injective_shrink h.2.1)
    (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
    (Collar.disjoint_range_outer_shrink h.2.1) Φ₀ L
  refine ⟨K, ?_⟩
  rw [hK, hΦ₀, ← Collar.outer_image_prod_zero]
  rfl

/-- The formula of the source: a framed link `L` of `M` which does not meet the collar
neighbourhood `N = e (F × [0, ∞))` goes to the union of `L` with the copy `Φ' = e (Φ × {2})` of
`Φ` inside `N`. -/
theorem boundaryLinkOperator_mk_of_disjoint (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F)
    {L K : FramedLink I' M} (hd : Disjoint (e '' {p | 0 ≤ p.2}) (L : Set M))
    (hK : (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ (L : Set M)) :
    boundaryLinkOperator h R A Φ (SkeinModule.mk o R A L) = SkeinModule.mk o R A K :=
  h.boundaryLinkOperator_mk_of_disjoint R A Φ hd hK

/-- The level does not matter: for a framed link `L` of `M` which does not meet the collar, the
copy of `Φ` at the height `0` gives the same class as the copy at the height `2`. -/
theorem boundaryLinkOperator_mk_of_disjoint_range (h : IsCollarOfEnd oF o e)
    (Φ : FramedLink I F) {L K : FramedLink I' M} (hd : Disjoint (range e) (L : Set M))
    (hK : (K : Set M) = e '' ((Φ : Set F) ×ˢ {0}) ∪ (L : Set M)) :
    boundaryLinkOperator h R A Φ (SkeinModule.mk o R A L) = SkeinModule.mk o R A K :=
  h.boundaryLinkOperator_mk_of_disjoint_range R A Φ hd hK

/-- The value on the empty link of `M` is the class of the copy `e (Φ × {2})` of `Φ`. -/
theorem boundaryLinkOperator_mk_empty (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F)
    {K : FramedLink I' M} (hK : (K : Set M) = e '' ((Φ : Set F) ×ˢ {2})) :
    boundaryLinkOperator h R A Φ (SkeinModule.mk o R A ∅) = SkeinModule.mk o R A K :=
  h.boundaryLinkOperator_mk R A Φ
    (by rw [hK, FramedLink.coe_empty, image_empty, union_empty])

/-- Every framed link can be moved off the copy of `Φ`: the shrinking along the collar maps `M`
off the part of the collar at the heights `t ≥ 1`, where the copy `e (Φ × {2})` lies. -/
theorem disjoint_range_shrink (h : IsCollarOfEnd oF o e) :
    Disjoint (range (Collar.shrink e)) (e '' {p | 1 ≤ p.2}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, rfl⟩ ⟨p, hp, hpw⟩
  by_cases hw : w ∈ range e
  · obtain ⟨q, rfl⟩ := hw
    have h1 : Collar.shrink e (e q) = e (q.1, Collar.squeeze q.2) := Collar.push_apply h.2.1 _ q
    rw [h1] at hpw
    have h2 : p.2 = Collar.squeeze q.2 := congrArg Prod.snd (h.2.1 hpw)
    have h3 : (1 : ℝ) ≤ p.2 := hp
    rw [h2] at h3
    exact absurd (Collar.squeeze_lt_one q.2) (not_lt.2 h3)
  · rw [show Collar.shrink e w = w from Collar.push_of_notMem_range hw _] at hpw
    exact hw ⟨p, hpw⟩

/-- The shrinking does not change the class of a framed link: it induces the identity of the
skein module. -/
theorem map_shrink (h : IsCollarOfEnd oF o e) :
    SkeinModule.map o o R A (Collar.shrink e) = LinearMap.id :=
  Collar.map_shrink R A h.1 h.2.1 h.2.2.1 h.2.2.2

/-! ### Uniqueness and the empty link -/

/-- The values determine the operator: a linear endomorphism of the skein module which sends
the class of every framed link `L` to the class of `e (Φ × {2}) ∪ s (L)` is the operator. -/
theorem boundaryLinkOperator_unique (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F)
    {T : Module.End R (SkeinModule o R A)}
    (hT : ∀ L K : FramedLink I' M,
      (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ Collar.shrink e '' (L : Set M) →
        T (SkeinModule.mk o R A L) = SkeinModule.mk o R A K) :
    T = boundaryLinkOperator h R A Φ :=
  h.eq_boundaryLinkOperator R A Φ hT

/-- The empty link of the boundary gives the identity. -/
theorem boundaryLinkOperator_empty (h : IsCollarOfEnd oF o e) :
    boundaryLinkOperator h R A (∅ : FramedLink I F) = LinearMap.id :=
  h.boundaryLinkOperator_empty R A

/-! ### The choice of the collar -/

/-- The collar matters only through its part `e (F × [0, ∞))`, the collar neighbourhood of the
boundary: two end collars of `M` which agree at the heights `t ≥ 0` give the same operator.
The copies of `Φ` at the height `2` are the same, and so are the two shrinkings, which move
only the points at the positive heights, and keep them at positive heights. -/
theorem boundaryLinkOperator_congr_collar {e' : F × ℝ → M} (h : IsCollarOfEnd oF o e)
    (h' : IsCollarOfEnd oF o e') (heq : ∀ p : F × ℝ, 0 ≤ p.2 → e p = e' p)
    (Φ : FramedLink I F) : boundaryLinkOperator h R A Φ = boundaryLinkOperator h' R A Φ := by
  -- a shrinking fixes the points outside the part of its collar at the positive heights
  have hfix : ∀ {c : F × ℝ → M}, Injective c → ∀ w ∉ c '' {p | 0 < p.2},
      Collar.shrink c w = w := by
    intro c hc w hw
    by_cases hwc : w ∈ range c
    · obtain ⟨p, rfl⟩ := hwc
      have hp : p.2 ≤ 0 := by
        by_contra hp
        exact hw ⟨p, not_le.1 hp, rfl⟩
      rw [show Collar.shrink c (c p) = c (p.1, Collar.squeeze p.2) from
        Collar.push_apply hc _ p, Collar.squeeze_of_nonpos hp]
    · exact Collar.push_of_notMem_range hwc _
  have hpos : e '' {p | 0 < p.2} = e' '' {p | 0 < p.2} :=
    image_congr fun p hp => heq p (le_of_lt hp)
  have hs : Collar.shrink e = Collar.shrink e' := by
    funext w
    by_cases hw : w ∈ e '' {p | 0 < p.2}
    · obtain ⟨p, hp, rfl⟩ := hw
      have hp' : 0 < p.2 := hp
      have hsq : 0 < Collar.squeeze p.2 := by
        have := Collar.strictMono_squeeze hp'
        rwa [Collar.squeeze_of_nonpos le_rfl] at this
      rw [show Collar.shrink e (e p) = e (p.1, Collar.squeeze p.2) from
        Collar.push_apply h.2.1 _ p, heq p hp'.le,
        show Collar.shrink e' (e' p) = e' (p.1, Collar.squeeze p.2) from
          Collar.push_apply h'.2.1 _ p]
      exact heq (p.1, Collar.squeeze p.2) hsq.le
    · rw [hfix h.2.1 w hw, hfix h'.2.1 w (hpos ▸ hw)]
  have himg : e '' ((Φ : Set F) ×ˢ {2}) = e' '' ((Φ : Set F) ×ˢ {2}) :=
    image_congr fun p hp => heq p (by rw [(mem_prod.1 hp).2]; norm_num)
  exact h'.eq_boundaryLinkOperator R A Φ fun L K hK =>
    h.boundaryLinkOperator_mk R A Φ (by rw [hK, hs, himg])

/-- An end collar with its heights rescaled and shifted outwards, `(x, t) ↦ e (x, a t + b)` with
`a > 0` and `b ≥ 0`, is an end collar. -/
theorem isCollarOfEnd_comp_affine {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : IsCollarOfEnd oF o e) :
    IsCollarOfEnd oF o fun p : F × ℝ => e (p.1, a * p.2 + b) := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => a * t + b :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hd : ∀ t : ℝ, 0 < deriv (fun t : ℝ => a * t + b) t := fun t => by
    have hd : HasDerivAt (fun t : ℝ => a * t + b) (a * 1 + 0) t :=
      ((hasDerivAt_id t).const_mul a).add (hasDerivAt_const t b)
    rw [hd.deriv]
    simpa using ha
  -- the change of heights is a diffeomorphism of the thickened surface
  let α : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun t => a * t + b
      invFun := fun u => (u - b) / a
      left_inv := fun t => by
        change (a * t + b - b) / a = t
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']
      right_inv := fun u => by
        change a * ((u - b) / a) + b = u
        rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]
      contMDiff_toFun := hc.contMDiff
      contMDiff_invFun :=
        ((contDiff_id.sub contDiff_const).div_const a).contMDiff }
  let Ψ : (F × ℝ) ≃ₘ^∞⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (F × ℝ) :=
    (Diffeomorph.refl I F ∞).prodCongr α
  have hΨ : (fun p : F × ℝ => e (p.1, a * p.2 + b)) = e ∘ Ψ := rfl
  refine ⟨?_, Collar.injective_level h.2.1 hd,
    Collar.preserves_level h.1.contMDiff h.2.2.1 hc hd, ?_⟩
  · rw [hΨ]
    exact fun x => (Ψ.isLocalDiffeomorph x).comp _ _ (h.1 (Ψ x))
  · -- the part of the new collar at the heights `t ≥ 0` is the part of `e` at the heights `≥ b`
    have himg : (fun p : F × ℝ => e (p.1, a * p.2 + b)) '' {p | 0 ≤ p.2} = e '' {p | b ≤ p.2} := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : 0 ≤ p.2 := hp
        exact ⟨(p.1, a * p.2 + b), by
          change b ≤ a * p.2 + b
          nlinarith, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        have hp' : b ≤ p.2 := hp
        refine ⟨(p.1, (p.2 - b) / a), ?_, ?_⟩
        · change 0 ≤ (p.2 - b) / a
          exact div_nonneg (sub_nonneg.2 hp') ha.le
        · change e (p.1, a * ((p.2 - b) / a) + b) = e p
          rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]
    rw [himg]
    have hemb := (h.1.isLocalHomeomorph.isOpenEmbedding_of_injective h.2.1).isEmbedding
    have hT : IsClosed {p : F × ℝ | b ≤ p.2} := isClosed_le continuous_const continuous_snd
    have hsub : e '' {p | b ≤ p.2} ⊆ e '' {p | 0 ≤ p.2} :=
      image_mono fun p hp => le_trans hb hp
    refine isClosed_of_closure_subset fun w hw => ?_
    have hwZ : w ∈ e '' {p | 0 ≤ p.2} := h.2.2.2.closure_subset_iff.2 hsub hw
    obtain ⟨p, -, rfl⟩ := hwZ
    have hp : p ∈ closure {p : F × ℝ | b ≤ p.2} := by
      rw [hemb.isInducing.closure_eq_preimage_closure_image]
      exact hw
    exact ⟨p, hT.closure_subset hp, rfl⟩

/-- The heights of the collar may be rescaled and shifted: if `e` and `(x, t) ↦ e (x, a t + b)`,
with `a > 0`, are both end collars of `M`, they give the same operator.  So the height of the
copy of `Φ` is no choice: the second collar puts the copy at the height `2 a + b` of the first
and moves the links off the heights `t ≥ a + b`. -/
theorem boundaryLinkOperator_comp_affine {a b : ℝ} (ha : 0 < a) (h : IsCollarOfEnd oF o e)
    (h' : IsCollarOfEnd oF o fun p : F × ℝ => e (p.1, a * p.2 + b)) (Φ : FramedLink I F) :
    boundaryLinkOperator h' R A Φ = boundaryLinkOperator h R A Φ := by
  set e' : F × ℝ → M := fun p => e (p.1, a * p.2 + b) with he'
  set ψ : ℝ → ℝ := fun u => a * Collar.squeeze ((u - b) / a) + b with hψ
  have hψlt : ∀ u, ψ u < a + b := fun u => by
    have h1 := Collar.squeeze_lt_one ((u - b) / a)
    simp only [hψ]
    nlinarith
  -- the shrinking along the new collar is a push along the old one
  have hs' : Collar.shrink e' = Collar.push e ψ := by
    funext w
    by_cases hw : w ∈ range e
    · obtain ⟨p, rfl⟩ := hw
      have hp : e p = e' (p.1, (p.2 - b) / a) := by
        simp only [he']
        rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]
      rw [Collar.push_apply h.2.1, hp]
      exact Collar.push_apply h'.2.1 _ _
    · have hw' : w ∉ range e' := fun ⟨q, hq⟩ => hw ⟨_, hq⟩
      rw [Collar.push_of_notMem_range hw,
        show Collar.shrink e' w = w from Collar.push_of_notMem_range hw' _]
  refine (h'.eq_boundaryLinkOperator R A Φ fun L K hK => ?_).symm
  obtain ⟨Φ₀, hΦ₀⟩ := Φ.exists_coe_eq_prod_zero
  -- the shrunk copies of `L` and of `K`
  have hsh : ∀ {c : F × ℝ → M} (hc : IsCollarOfEnd oF o c) (N : FramedLink I' M),
      ∃ N' : FramedLink I' M, (N' : Set M) = Collar.shrink c '' (N : Set M) ∧
        SkeinModule.mk o R A N = SkeinModule.mk o R A N' := by
    intro c hc N
    obtain ⟨N', hN'⟩ := exists_union hc (∅ : FramedLink I F) N
    have h1 := boundaryLinkOperator_mk R A hc (∅ : FramedLink I F) hN'
    rw [boundaryLinkOperator_empty, LinearMap.id_apply] at h1
    exact ⟨N', by rw [hN', FramedLink.coe_empty, empty_prod, image_empty, empty_union], h1⟩
  obtain ⟨L₁, hL₁, c1⟩ := hsh h' L
  obtain ⟨C, hC, -⟩ := hsh h L₁
  obtain ⟨K₃, hK₃, c3⟩ := hsh h K
  obtain ⟨K₂, hK₂⟩ := exists_union h Φ L₁
  have c2 := boundaryLinkOperator_mk R A h Φ hK₂
  rw [c1, c2, c3]
  -- the two framed links are the copies of `Φ` at two heights, with the same rest `C`
  set c₀ : ℝ := Collar.squeeze (a + b) with hc₀
  set k : ℝ := Collar.squeeze (a * 2 + b) - c₀ with hk
  have hkpos : 0 < k := sub_pos.2 (Collar.strictMono_squeeze (by linarith))
  set h₀ : ℝ → ℝ := fun t => c₀ + k * Real.exp t with hh₀
  have hK₂l : (K₂ : Set M) =
      (fun p : F × ℝ => e (p.1, Collar.lift p.2)) '' (Φ₀ : Set (F × ℝ)) ∪ (C : Set M) := by
    rw [hK₂, hC, hΦ₀, ← Collar.outer_image_prod_zero]
    rfl
  have hK₃l : (K₃ : Set M) =
      (fun p : F × ℝ => e (p.1, h₀ p.2)) '' (Φ₀ : Set (F × ℝ)) ∪ (C : Set M) := by
    rw [hK₃, hK, image_union, hC, hL₁, hΦ₀]
    congr 1
    ext w
    constructor
    · rintro ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
      have ht' : t = 2 := ht
      subst ht'
      refine ⟨(x, 0), ⟨hx, rfl⟩, ?_⟩
      rw [show Collar.shrink e (e' (x, 2)) = e (x, Collar.squeeze (a * 2 + b)) from
        Collar.push_apply h.2.1 _ (x, a * 2 + b)]
      simp [hh₀, hk]
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht' : t = 0 := ht
      subst ht'
      refine ⟨e' (x, 2), ⟨(x, 2), ⟨hx, rfl⟩, rfl⟩, ?_⟩
      rw [show Collar.shrink e (e' (x, 2)) = e (x, Collar.squeeze (a * 2 + b)) from
        Collar.push_apply h.2.1 _ (x, a * 2 + b)]
      simp [hh₀, hk]
  have hd0 : ∀ t, 0 < deriv h₀ t := fun t => by
    have hd : HasDerivAt h₀ (0 + k * Real.exp t) t :=
      (hasDerivAt_const t c₀).add ((Real.hasDerivAt_exp t).const_mul k)
    rw [hd.deriv, zero_add]
    exact mul_pos hkpos (Real.exp_pos t)
  have hS : ∀ u t, Height.mix h₀ Collar.lift u t ∈ Ioi c₀ := fun u t => by
    have h1 : c₀ < h₀ t := by
      have := mul_pos hkpos (Real.exp_pos t)
      simp only [hh₀]
      linarith
    have h2 : c₀ < Collar.lift t := (Collar.squeeze_lt_one _).trans (Collar.one_lt_lift t)
    have hs0 := Real.smoothTransition.nonneg u
    have hs1 := Real.smoothTransition.le_one u
    simp only [Height.mix, mem_Ioi]
    rcases le_or_gt (Real.smoothTransition u) (1 / 2) with hle | hgt
    · nlinarith
    · nlinarith
  have hCd : Disjoint (e '' {p | p.2 ∈ Ioi c₀}) (C : Set M) := by
    rw [hC, hL₁, hs', image_image]
    have hfun : (fun w => Collar.shrink e (Collar.push e ψ w)) =
        Collar.push e (Collar.squeeze ∘ ψ) := funext fun w => Collar.push_push h.2.1 _ _ w
    rw [hfun]
    exact Collar.disjoint_image_push h.2.1
      (fun t => Collar.strictMono_squeeze (hψlt t)) (fun s hs => le_of_lt hs) _
  exact (Collar.mk_eq_of_level_family R A h.1.contMDiff h.2.1 h.2.2.1
    (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)) Collar.contDiff_lift hd0
    Collar.deriv_lift_pos hS hCd Φ₀ hK₃l hK₂l).symm

/-- For `a > 0` and `b ≥ 0` the rescaled and shifted collar is an end collar, so the statement
above is about a collar that exists: the copy of `Φ` may be put at any positive height of the
collar. -/
theorem boundaryLinkOperator_comp_affine_of_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F) :
    boundaryLinkOperator (isCollarOfEnd_comp_affine ha hb h) R A Φ =
      boundaryLinkOperator h R A Φ :=
  boundaryLinkOperator_comp_affine R A ha h _ Φ

/-! ### The module structure over the skein algebra of the boundary -/

/-- The operator of `Φ` is the action of the class of the flat framed link `Φ × {0}` of the
thickened surface under the module structure of the skein module of `M` over the skein algebra
of the boundary surface. -/
theorem boundaryLinkOperator_eq_collarAction (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F)
    {Φ₀ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hΦ₀ : (Φ₀ : Set (F × ℝ)) = (Φ : Set F) ×ˢ {0}) :
    boundaryLinkOperator h R A Φ =
      collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A Φ₀) :=
  h.boundaryLinkOperator_eq_collarAction R A Φ hΦ₀

omit [FiniteDimensional ℝ E] in
/-- The flat copy exists: the annuli of a framed link of the surface, at the height `0`, form a
framed link of the thickened surface. -/
theorem exists_flat (Φ : FramedLink I F) :
    ∃ Φ₀ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (Φ₀ : Set (F × ℝ)) = (Φ : Set F) ×ˢ {0} :=
  Φ.exists_coe_eq_prod_zero

/-- The framing is the one of the surface, which agrees with the vertical framing: the operator
of `Φ`, with annuli parametrised by the bands `τ`, is the action of the class of the vertical
bands of heights `[-1, 1]` over the core curves `t ↦ τ i (t, 0)`. -/
theorem boundaryLinkOperator_eq_collarAction_vertical (h : IsCollarOfEnd oF o e)
    (Φ : FramedLink I F) {n : ℕ} {τ : Fin n → ℝ × ℝ → F} (hτ : IsBandFamily I τ)
    (hΦ : (Φ : Set F) = bandSet τ) {L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL' : (L' : Set (F × ℝ)) = (⋃ i, range fun t : ℝ => τ i (t, 0)) ×ˢ Icc (-1 : ℝ) 1) :
    boundaryLinkOperator h R A Φ =
      collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A L') :=
  h.boundaryLinkOperator_eq_collarAction_vertical R A Φ hτ hΦ hL'

/-! ### Examples -/

/-- Example: the thickened surface `F × ℝ`, with the identity as the collar of its upper end.
The operator of a framed link `Φ` of `F` is the left multiplication by the class of the flat
framed link `Φ × {0}` in the skein algebra of `F`. -/
theorem boundaryLinkOperator_thickened (oF : Manifold.Orientation I F) (Φ : FramedLink I F)
    {Φ₀ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hΦ₀ : (Φ₀ : Set (F × ℝ)) = (Φ : Set F) ×ˢ {0}) (y : SkeinAlgebra oF R A) :
    boundaryLinkOperator (isCollarOfEnd_id oF) R A Φ y =
      SkeinModule.mk (thickenedOrientation oF) R A Φ₀ * y :=
  boundaryLinkOperator_id R A oF Φ hΦ₀ y

/-- Example: the annulus of the points `(w, exp (i θ))`, `-1 ≤ θ ≤ 1`, of the torus, a
neighbourhood of the curve of slope `(1, 0)`, is a framed link of the torus. -/
theorem exists_torus_annulus :
    ∃ Φ : FramedLink ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      (Φ : Set (Circle × Circle)) =
        range fun x : Circle × Icc (-1 : ℝ) 1 => (x.1, Circle.exp x.2) :=
  exists_framedLink_torus_annulus

/-- Example: on the cylinder over the torus, the operator of the annulus around the curve of
slope `(1, 0)` is the left multiplication by the threaded element `(1, 0)_T` of the skein algebra
of the torus. -/
theorem boundaryLinkOperator_torus_annulus
    {Φ : FramedLink ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (hΦ : (Φ : Set (Circle × Circle)) =
      range fun x : Circle × Icc (-1 : ℝ) 1 => (x.1, Circle.exp x.2))
    (y : SkeinAlgebra Surface.torusOrientation R A) :
    boundaryLinkOperator (isCollarOfEnd_id Surface.torusOrientation) R A Φ y =
      torusThreaded R A (1, 0) * y := by
  obtain ⟨Φ₀, hΦ₀⟩ := Φ.exists_coe_eq_prod_zero
  rw [boundaryLinkOperator_id R A Surface.torusOrientation Φ hΦ₀,
    mk_torus_annulus_prod_zero R A (by rw [hΦ₀, hΦ])]

/-- A value of the source's kind: the operator of the annulus around the curve of slope `(1, 0)`
sends the curve of slope `(0, 1)` of the cylinder over the torus to
`A (1, 1)_T + A⁻¹ (1, -1)_T`, by the product-to-sum formula of Frohman and Gelca. -/
theorem boundaryLinkOperator_torus_annulus_zero_one
    {Φ : FramedLink ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (hΦ : (Φ : Set (Circle × Circle)) =
      range fun x : Circle × Icc (-1 : ℝ) 1 => (x.1, Circle.exp x.2)) :
    boundaryLinkOperator (isCollarOfEnd_id Surface.torusOrientation) R A Φ
        (torusThreaded R A (0, 1)) =
      (A : R) • torusThreaded R A (1, 1) + ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, -1) := by
  rw [boundaryLinkOperator_torus_annulus R A hΦ]
  have h := (torusThreaded_isThreadedFamily R A).2.2 (1, 0) (0, 1)
  simpa [TorusProductToSum.det, TorusProductToSum.zp] using h

/-- Non-example: over a nontrivial ring the identity is not the operator of the annulus around
the curve of slope `(1, 0)` of the torus: the operator sends the class of the empty link to
`(1, 0)_T`, which is not the class of the empty link. -/
theorem boundaryLinkOperator_torus_annulus_ne_id [Nontrivial R]
    {Φ : FramedLink ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (hΦ : (Φ : Set (Circle × Circle)) =
      range fun x : Circle × Icc (-1 : ℝ) 1 => (x.1, Circle.exp x.2)) :
    boundaryLinkOperator (isCollarOfEnd_id Surface.torusOrientation) R A Φ ≠ LinearMap.id := by
  intro h
  have h1 := boundaryLinkOperator_torus_annulus R A hΦ 1
  rw [h, mul_one] at h1
  exact torusThreaded_ne_one R A (v := (1, 0)) (by simp) h1.symm

/-! ### A manifold with boundary: the solid torus -/

open Knot.SphereTube in
/-- Example of the source's kind, a manifold with boundary: the solid torus, the complement of
the great circle of the 3-sphere, with the collar of its boundary torus along which the curves
of slope `(0, 1)` bound discs.  For one of its two orientations this is an end collar, and the
operator of the annulus around the curve of slope `(1, 0)` of the boundary, applied `k` times to
the class of the empty link, gives the `k`-th element of a basis of the skein module. -/
theorem exists_basis_boundaryLinkOperator_solidTorus
    {Φ : FramedLink ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (hΦ : (Φ : Set (Circle × Circle)) =
      range fun x : Circle × Icc (-1 : ℝ) 1 => (x.1, Circle.exp x.2)) :
    ∃ (o : Manifold.Orientation (𝓡 3) greatCircle.complement)
      (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0)))
      (b : Module.Basis ℕ R (SkeinModule o R A)), ∀ k : ℕ,
        b k = (boundaryLinkOperator h R A Φ ^ k) (SkeinModule.mk o R A ∅) := by
  obtain ⟨o, h⟩ := UnknotComplement.exists_isCollarOfEnd_tubeCollar
  obtain ⟨Φ₀, hΦ₀⟩ := Φ.exists_coe_eq_prod_zero
  obtain ⟨b, hb⟩ := UnknotComplement.exists_basis_collarAction_pow_empty h R A
  refine ⟨o, h, b, fun k => ?_⟩
  rw [hb, h.boundaryLinkOperator_eq_collarAction R A Φ hΦ₀,
    mk_torus_annulus_prod_zero R A (by rw [hΦ₀, hΦ])]

end Skein.BoundaryLinkOperatorSanity
