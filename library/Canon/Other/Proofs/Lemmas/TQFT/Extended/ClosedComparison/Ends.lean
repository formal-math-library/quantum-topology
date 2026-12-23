import Canon.Other.Proofs.Lemmas.Analysis.PlaneShear
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace
import Canon.Other.Proofs.TQFT.Extended.Sum
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Ends of 2-bordisms between closed Moore bordisms

A Moore bordism from the empty object to itself is compact and lies strictly inside its interval of
time, and a 2-bordism between two of them is compact over intervals of height. Far enough out it
is straight: the cylinder on its source below and on its target above. A straight slab can be
stretched to a longer one by a signed map of the surface which translates the two ends.

## Main definitions

* `TwoBordism.IsStraight S a b`: `S` is cylindrical below `a + 1` and above `b - 1`.

## Main results

* `TwoBordism.exists_isStraight`: straight intervals of arbitrary width exist.
* `TwoBordism.IsStraight.exists_stretch`: the stretching.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε]
  {M N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}

namespace MooreBordism

/-- A closed Moore bordism lives strictly between its two ends. -/
theorem time_mem_Ioo (M : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty)
    {q : ℝ × BordismAmbient} (hq : q ∈ M.toSubmanifold.carrier) : q.1 ∈ Ioo 0 M.length := by
  constructor <;> by_contra h
  · exact ((M.mem_iff_of_neg (not_lt.1 h)).1.1 hq).2
  · exact ((M.mem_iff_of_length_le (not_lt.1 h)).1.1 hq).2

/-- A closed Moore bordism is compact. -/
theorem isCompact_carrier (M : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty) :
    IsCompact M.toSubmanifold.carrier := by
  rw [← inter_eq_left.2 fun q hq ↦ (⟨Ioo_subset_Icc_self (M.time_mem_Ioo hq), trivial⟩ :
    q ∈ Icc 0 M.length ×ˢ (univ : Set BordismAmbient))]
  exact M.isCompact_slab

instance (M : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty) :
    CompactSpace M.toSubmanifold.Space :=
  isCompact_iff_compactSpace.1 M.isCompact_carrier

end MooreBordism

/-- The points with height in an interval. -/
def heightSlab (a b : ℝ) : Set SurfaceAmbient := {q | q.1 ∈ Icc a b}

namespace TwoBordism

/-- A 2-bordism between closed Moore bordisms is compact over intervals of height. -/
theorem isCompact_inter_heightSlab (S : TwoBordism M N) (a b : ℝ) :
    IsCompact (S.toSubmanifold.carrier ∩ heightSlab a b) := by
  obtain ⟨δ, -, hl⟩ := S.exists_left
  obtain ⟨R, hr⟩ := S.exists_right
  have he : S.toSubmanifold.carrier ∩ heightSlab a b =
      S.toSubmanifold.carrier ∩ heightTime ⁻¹' (Icc a b ×ˢ Icc δ R) := by
    ext q
    refine ⟨fun ⟨hq, hab⟩ ↦ ⟨hq, hab, ?_, ?_⟩, fun ⟨hq, h⟩ ↦ ⟨hq, h.1⟩⟩
    · by_contra h
      exact ((hl q ⟨trivial, lt_of_not_ge h, trivial⟩).1.1 hq).2.2
    · by_contra h
      exact ((hr q ⟨trivial, lt_of_not_ge h, trivial⟩).1.1 hq).2.2
  rw [he]
  exact S.isCompact_inter _ (isCompact_Icc.prod isCompact_Icc)

/-- `S` is the cylinder on its source below `a + 1` and on its target above `b - 1`. -/
structure IsStraight (S : TwoBordism M N) (a b : ℝ) : Prop where
  le : a + 2 ≤ b
  bottom : SignedSubmanifold.AgreeOn (belowHeight (a + 1)) S.toSubmanifold M.toSubmanifold.cylinder
  top : SignedSubmanifold.AgreeOn (aboveHeight (b - 1)) S.toSubmanifold N.toSubmanifold.cylinder

/-- Straight intervals of arbitrary width exist. -/
theorem exists_isStraight (S : TwoBordism M N) (R : ℝ) :
    ∃ a b, a < -R ∧ R < b ∧ S.IsStraight a b := by
  obtain ⟨a, ha⟩ := S.exists_below
  obtain ⟨b, hb⟩ := S.exists_above
  refine ⟨min (a - 1) (min (-R) 0 - 1), max (b + 1) (max R 0 + 1), ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · exact (min_le_right _ _).trans_lt (by linarith [min_le_left (-R) 0])
  · exact lt_of_lt_of_le (by linarith [le_max_left R 0]) (le_max_right _ _)
  · linarith [min_le_right (a - 1) (min (-R) 0 - 1), min_le_right (-R) 0,
      le_max_right (b + 1) (max R 0 + 1), le_max_right R 0]
  · exact ha.mono fun q (hq : q.1 < _) ↦ show q.1 < a by
      linarith [min_le_left (a - 1) (min (-R) 0 - 1)]
  · exact hb.mono fun q (hq : _ < q.1) ↦ show b < q.1 by
      linarith [le_max_left (b + 1) (max R 0 + 1)]

variable {S : TwoBordism M N} {a b : ℝ}

/-- A point below `a + 1` of a straight surface is over a point of the source. -/
theorem IsStraight.mem_bottom (h : S.IsStraight a b) {q : SurfaceAmbient} (hq : q.1 < a + 1) :
    q ∈ S.toSubmanifold.carrier ↔ q.2 ∈ M.toSubmanifold.carrier :=
  (h.bottom q hq).1.trans ⟨And.right, fun h ↦ ⟨trivial, h⟩⟩

/-- A point above `b - 1` of a straight surface is over a point of the target. -/
theorem IsStraight.mem_top (h : S.IsStraight a b) {q : SurfaceAmbient} (hq : b - 1 < q.1) :
    q ∈ S.toSubmanifold.carrier ↔ q.2 ∈ N.toSubmanifold.carrier :=
  (h.top q hq).1.trans ⟨And.right, fun h ↦ ⟨trivial, h⟩⟩

/-- A straight interval can be widened. -/
theorem IsStraight.mono (h : S.IsStraight a b) {A B : ℝ} (hA : A ≤ a) (hB : b ≤ B) :
    S.IsStraight A B :=
  ⟨by linarith [h.le], h.bottom.mono fun q (hq : q.1 < _) ↦ show q.1 < a + 1 by linarith,
    h.top.mono fun q (hq : _ < q.1) ↦ show b - 1 < q.1 by linarith⟩

end TwoBordism

/-- A diffeomorphism of the plane keeping the second coordinate and increasing in the first, which
translates by `-D₀` below `p₀` and by `D₁` above `p₁ + 1 / 2` and fixes the band between
`p₀ + 1 / 2` and `p₁`. -/
theorem exists_heightSlide {p₀ p₁ D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hp : p₀ + 1 / 2 ≤ p₁) :
    ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧ (∀ x, (θ x).2 = x.2) ∧
      (∀ x, 0 < (fderiv ℝ θ.symm x (1, 0)).1) ∧
      (∀ x, x.1 ≤ p₀ → θ x = (x.1 - D₀, x.2)) ∧
      (∀ x, x.1 ∈ Icc (p₀ + 1 / 2) p₁ → θ x = x) ∧
      (∀ x, p₁ + 1 / 2 ≤ x.1 → θ x = (x.1 + D₁, x.2)) ∧
      (∀ x, x.1 - D₀ ≤ (θ x).1 ∧ (θ x).1 ≤ x.1 + D₁) ∧
      (∀ x, p₀ + 1 / 2 ≤ x.1 → x.1 ≤ (θ x).1) ∧ ∀ x, x.1 ≤ p₁ → (θ x).1 ≤ x.1 := by
  set T := Real.smoothTransition
  set g : ℝ × ℝ → ℝ := fun p ↦ -D₀ * (1 - T (2 * (p.2 - p₀))) + D₁ * T (2 * (p.2 - p₁))
  have hT : ∀ x, 0 ≤ T x ∧ T x ≤ 1 := fun x ↦
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_snd.sub contDiff_const))))).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_snd.sub contDiff_const))))
  have hb : ∀ p, |g p| ≤ D₀ + D₁ := fun p ↦ abs_le.2
    ⟨by simp only [g]; nlinarith [(hT (2 * (p.2 - p₀))).1, (hT (2 * (p.2 - p₁))).1],
      by simp only [g]; nlinarith [(hT (2 * (p.2 - p₀))).2, (hT (2 * (p.2 - p₁))).2]⟩
  have hd : ∀ p, -1 < fderiv ℝ g p (0, 1) := fun p ↦ by
    obtain ⟨C, hC⟩ := exists_smoothTransition_deriv_le
    have h : ∀ c, HasDerivAt (fun t ↦ T (2 * (t - c))) (deriv T (2 * (p.2 - c)) * 2) p.2 :=
      fun c ↦ (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
          _).hasDerivAt).comp
        p.2 (by simpa using ((hasDerivAt_id p.2).sub_const c).const_mul 2)
    have h1 : HasDerivAt (fun t ↦ g (p.1, t))
        (-D₀ * -(deriv T (2 * (p.2 - p₀)) * 2) + D₁ * (deriv T (2 * (p.2 - p₁)) * 2)) p.2 :=
      (((h p₀).const_sub 1).const_mul (-D₀)).add ((h p₁).const_mul D₁)
    have h2 : HasDerivAt (fun t ↦ g (p.1, t)) (fderiv ℝ g p (0, 1)) p.2 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (p.1, t)) p.2
        (hg.differentiable (by simp) p).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
    rw [h2.unique h1]
    nlinarith [mul_nonneg hD₀ (hC (2 * (p.2 - p₀))).1, mul_nonneg hD₁ (hC (2 * (p.2 - p₁))).1]
  obtain ⟨θ₀, h₀, h₀', hpos, hθ₀⟩ := exists_homeomorph_shear hg hb hd
  set sw := Homeomorph.prodComm ℝ ℝ
  have hsw : ContDiff ℝ ∞ sw := contDiff_snd.prodMk contDiff_fst
  have happ : ∀ x : ℝ × ℝ, (sw.trans (θ₀.trans sw)) x = (x.1 + g (x.2, x.1), x.2) := fun x ↦ by
    simp [sw, hθ₀, Prod.swap]
  have hder : ∀ x, fderiv ℝ (sw.trans (θ₀.trans sw)).symm x (1, 0) =
      ((fderiv ℝ θ₀.symm (x.2, x.1) (0, 1)).2, (fderiv ℝ θ₀.symm (x.2, x.1) (0, 1)).1) := by
    intro x
    have hs : ∀ y : ℝ × ℝ, HasFDerivAt sw
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) y :=
      fun y ↦ hasFDerivAt_snd.prodMk hasFDerivAt_fst
    exact DFunLike.congr_fun ((hs _).comp x
      ((h₀'.differentiable (by simp) _).hasFDerivAt.comp x (hs x))).fderiv (1, 0)
  have hzero : ∀ x : ℝ, x ≤ 0 → T (2 * x) = 0 := fun x hx ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hone : ∀ x : ℝ, 1 / 2 ≤ x → T (2 * x) = 1 := fun x hx ↦
    Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨sw.trans (θ₀.trans sw), hsw.comp (h₀.comp hsw), hsw.comp (h₀'.comp hsw),
    fun x ↦ by rw [happ], fun x ↦ by rw [hder]; exact hpos _, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    simp only [happ, g]
  · rw [hzero (x.1 - p₀) (by linarith), hzero (x.1 - p₁) (by linarith)]
    exact Prod.ext (by simp; ring) rfl
  · rw [hone (x.1 - p₀) (by linarith [hx.1]), hzero (x.1 - p₁) (by linarith [hx.2])]
    exact Prod.ext (by simp) rfl
  · rw [hone (x.1 - p₀) (by linarith), hone (x.1 - p₁) (by linarith)]
    exact Prod.ext (by simp) rfl
  · exact ⟨by nlinarith [(hT (2 * (x.1 - p₀))).1, (hT (2 * (x.1 - p₁))).1],
      by nlinarith [(hT (2 * (x.1 - p₀))).2, (hT (2 * (x.1 - p₁))).2]⟩
  · rw [hone (x.1 - p₀) (by linarith)]
    nlinarith [(hT (2 * (x.1 - p₁))).1]
  · rw [hzero (x.1 - p₁) (by linarith)]
    nlinarith [(hT (2 * (x.1 - p₀))).2]

/-- A straight slab of a surface stretches to a wider one by a signed map of the surface which
translates near the two ends. -/
theorem TwoBordism.IsStraight.exists_stretch {S : TwoBordism M N} {a b A B : ℝ}
    (h : S.IsStraight a b) (hA : A ≤ a) (hB : b ≤ B) :
    ∃ f g : SurfaceAmbient → SurfaceAmbient,
      SignedSubmanifold.IsSignedMap f S.toSubmanifold S.toSubmanifold ∧
      SignedSubmanifold.IsSignedMap g S.toSubmanifold S.toSubmanifold ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      MapsTo f (heightSlab a b) (heightSlab A B) ∧ MapsTo g (heightSlab A B) (heightSlab a b) ∧
      (∀ q, q.1 ≤ a + 1 / 4 → f q = (q.1 + (A - a), q.2)) ∧
      ∀ q, b - 1 / 4 ≤ q.1 → f q = (q.1 + (B - b), q.2) := by
  have hab := h.le
  obtain ⟨θ, hθ, hθ', hsnd, hpos, hlow, hmid, hhigh, hbd, hup, hdown⟩ :=
    exists_heightSlide (p₀ := a + 1 / 4) (p₁ := b - 3 / 4) (sub_nonneg.2 hA) (sub_nonneg.2 hB)
      (by linarith)
  set e := planeProd BordismAmbient θ
  have he : ContDiff ℝ ∞ e := contDiff_planeProd hθ
  have he' : ContDiff ℝ ∞ e.symm := contDiff_planeProd_symm hθ'
  have happ : ∀ q : SurfaceAmbient, e q = ((θ (q.1, q.2.1)).1, q.2) := fun q ↦ by
    simp [e, planeProd_apply, hsnd]
  have hT : S.toSubmanifold.transport e he he' = S.toSubmanifold := by
    refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_
    have hback : (θ (θ.symm (q.1, q.2.1))).1 = q.1 := by rw [θ.apply_symm_apply]
    rcases lt_or_ge q.1 (a + 1) with hq | hq
    · have hM := h.bottom.transport e he he'
      rw [SignedSubmanifold.transport_planeProd_cylinder _ hθ hθ' hsnd hpos] at hM
      refine ((hM.mono inter_subset_left).trans (h.bottom.mono inter_subset_right).symm) q ⟨?_, hq⟩
      show (θ.symm (q.1, q.2.1)).1 < a + 1
      by_contra hc
      linarith [hup (θ.symm (q.1, q.2.1)) (by linarith)]
    rcases lt_or_ge (b - 1) q.1 with hq' | hq'
    · have hN := h.top.transport e he he'
      rw [SignedSubmanifold.transport_planeProd_cylinder _ hθ hθ' hsnd hpos] at hN
      refine ((hN.mono inter_subset_left).trans (h.top.mono inter_subset_right).symm) q ⟨?_, hq'⟩
      show b - 1 < (θ.symm (q.1, q.2.1)).1
      by_contra hc
      linarith [hdown (θ.symm (q.1, q.2.1)) (by linarith)]
    refine SignedSubmanifold.agreeOn_transport_self he he' _
      (U := {r | r.1 ∈ Ioo (a + 3 / 4) (b - 3 / 4)})
      (isOpen_Ioo.preimage continuous_fst) (fun r hr ↦ ?_) q ⟨by linarith, by linarith⟩
    rw [e.symm_apply_eq, happ, hmid _ ⟨by linarith [hr.1], hr.2.le⟩]
  have hf : SignedSubmanifold.IsSignedMap e S.toSubmanifold (S.toSubmanifold.transport e he he') :=
    SignedSubmanifold.isSignedMap_map _ _
  have hg : SignedSubmanifold.IsSignedMap e.symm (S.toSubmanifold.transport e he he')
      S.toSubmanifold :=
    SignedSubmanifold.isSignedMap_map_inv _ _
  rw [hT] at hf hg
  refine ⟨e, e.symm, hf, hg, e.symm_apply_apply, e.apply_symm_apply, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [happ]
    have := hbd (q.1, q.2.1)
    exact ⟨by dsimp only at this ⊢; linarith [hq.1], by dsimp only at this ⊢; linarith [hq.2]⟩
  · have hq' := happ (e.symm q)
    rw [e.apply_symm_apply] at hq'
    have hq1 : A ≤ q.1 ∧ q.1 ≤ B := hq
    rw [congrArg Prod.fst hq'] at hq1
    constructor <;> by_contra hc
    · rw [hlow _ (by dsimp only; linarith)] at hq1
      dsimp only at hq1
      linarith [hq1.1]
    · rw [hhigh _ (by dsimp only; linarith)] at hq1
      dsimp only at hq1
      linarith [hq1.2]
  · rw [happ, hlow _ hq]
    exact Prod.ext (by dsimp only; ring) rfl
  · rw [happ, hhigh _ (by dsimp only; linarith)]

end Canon
