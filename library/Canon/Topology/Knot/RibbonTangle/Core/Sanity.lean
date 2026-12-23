import Canon.Topology.Knot.RibbonTangle.Core
import Canon.Models.EmptyRibbonTangle
import Canon.Lemmas.Topology.RibbonModels
import Canon.Models.TangleStacking.VerticalTangle
import Canon.Models.TangleStacking.BandSide
import Canon.Models.TangleStacking.IsotopyRelation
import Canon.Models.TangleStacking.JuxtapositionVertical
import Canon.Models.TangleStacking.JuxtapositionExists
import Canon.Models.TangleStacking.JuxtapositionUnique
import Canon.Models.TangleStacking.StackingExists
import Canon.Models.TangleStacking.TangleCategory
import Canon.Models.TangleStacking.UnitLawRight
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Tests for the ribbon tangles of `Canon.Topology.Knot.RibbonTangle.Core`: labelled, directed
ribbons in the slab `ℝ² × [0, 1]`, going between the words of directed ribbon ends on the two
boundary levels.

The end of a ribbon at slot `k` of a level is the segment of width `1/2` about `(k, 0, ·)` in the
front plane, read left to right for an upward end and right to left for a downward one
(`ribbonEnd`). The tests compute these segments, check that a tangle meets the bottom and the top
level exactly in the ends listed by its source and its target, that every band has two ends and a
strand keeps its label and its direction, that closed components stay strictly inside the slab;
the examples are the empty tangle, the vertical tangle on a word and a closed cylinder. Forward
paths (`RibbonTangle.forwardPaths`) run along a band or around an annulus in the direction of
the core.
-/

namespace RibbonTangleSanity

open Set unitInterval TangleStacking

universe w

variable {Lab : Type w}

/-- The middle point `1/2` of the unit interval. -/
noncomputable def mid : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Value: the middle of the ribbon end at slot `k` of the level `h` is the point `(k, 0, h)`. -/
theorem ribbonEnd_mid (k : ℕ) (up : Bool) (h : ℝ) : ribbonEnd k up h mid = ((k : ℝ), 0, h) := by
  have e : ((mid : I) : ℝ) = 1 / 2 := rfl
  simp only [ribbonEnd, e, sub_self, mul_zero, zero_div, add_zero]

/-- Value: an upward end starts at `(k - 1/4, 0, h)`. -/
theorem ribbonEnd_true_zero (k : ℕ) (h : ℝ) :
    ribbonEnd k true h 0 = ((k : ℝ) - 1 / 4, 0, h) := by
  simp only [ribbonEnd, if_true, Icc.coe_zero]
  exact Prod.ext (by ring) rfl

/-- Value: an upward end stops at `(k + 1/4, 0, h)`. -/
theorem ribbonEnd_true_one (k : ℕ) (h : ℝ) :
    ribbonEnd k true h 1 = ((k : ℝ) + 1 / 4, 0, h) := by
  simp only [ribbonEnd, if_true, Icc.coe_one]
  exact Prod.ext (by ring) rfl

/-- Property: a downward end is the upward end read backwards. -/
theorem ribbonEnd_false (k : ℕ) (h : ℝ) (s : I) :
    ribbonEnd k false h s = ribbonEnd k true h (σ s) := by
  simp only [ribbonEnd, Bool.false_eq_true, if_false, if_true, coe_symm_eq]
  exact Prod.ext (by ring) rfl

/-- Characterisation: the ribbon end at slot `k` of the level `h` is the segment of width `1/2`
about `(k, 0, h)` in the front plane `y = 0`, whatever its direction. -/
theorem range_ribbonEnd (k : ℕ) (up : Bool) (h : ℝ) :
    range (ribbonEnd k up h) = {p : ℝ × ℝ × ℝ | |p.1 - k| ≤ 1 / 4 ∧ p.2.1 = 0 ∧ p.2.2 = h} := by
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨s, hs⟩
    have h1 : (k : ℝ) + (if up then 1 else -1) * ((s : ℝ) - 1 / 2) / 2 = x :=
      congrArg Prod.fst hs
    have h2 : (0 : ℝ) = y := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hs
    have h3 : h = z := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hs
    have hs0 := s.2.1
    have hs1 := s.2.2
    refine ⟨abs_le.2 ?_, h2.symm, h3.symm⟩
    show -(1 / 4) ≤ x - k ∧ x - k ≤ 1 / 4
    cases up
    · simp only [Bool.false_eq_true, if_false] at h1
      constructor <;> linarith
    · simp only [if_true] at h1
      constructor <;> linarith
  · rintro ⟨hx, hy, hz⟩
    change |x - k| ≤ 1 / 4 at hx
    change y = 0 at hy
    change z = h at hz
    obtain ⟨l, u⟩ := abs_le.1 hx
    subst hy hz
    cases up
    · refine ⟨⟨1 / 2 - 2 * (x - k), by linarith, by linarith⟩, ?_⟩
      simp only [ribbonEnd, Bool.false_eq_true, if_false]
      exact Prod.ext (by ring) rfl
    · refine ⟨⟨1 / 2 + 2 * (x - k), by linarith, by linarith⟩, ?_⟩
      simp only [ribbonEnd, if_true]
      exact Prod.ext (by ring) rfl

/-- Property: a ribbon end is an embedded segment. -/
theorem ribbonEnd_injective (k : ℕ) (up : Bool) (h : ℝ) :
    Function.Injective (ribbonEnd k up h) := by
  intro s s' e
  have h1 : (k : ℝ) + (if up then 1 else -1) * ((s : ℝ) - 1 / 2) / 2 =
      (k : ℝ) + (if up then 1 else -1) * ((s' : ℝ) - 1 / 2) / 2 := congrArg Prod.fst e
  refine Subtype.ext ?_
  cases up
  · simp only [Bool.false_eq_true, if_false] at h1
    linarith
  · simp only [if_true] at h1
    linarith

/-- Property: ribbon ends at different slots or on different levels do not meet, so that the ends
of a word fit side by side on a level. -/
theorem ribbonEnd_eq_imp {k k' : ℕ} {up up' : Bool} {h h' : ℝ} {s s' : I}
    (e : ribbonEnd k up h s = ribbonEnd k' up' h' s') : k = k' ∧ h = h' := by
  have h1 : (k : ℝ) + (if up then 1 else -1) * ((s : ℝ) - 1 / 2) / 2 =
      (k' : ℝ) + (if up' then 1 else -1) * ((s' : ℝ) - 1 / 2) / 2 := congrArg Prod.fst e
  have h3 : h = h' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  have hs0 := s.2.1
  have hs1 := s.2.2
  have hs0' := s'.2.1
  have hs1' := s'.2.2
  have hlt : (k : ℝ) < (k' : ℝ) + 1 := by
    cases up <;> cases up' <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 <;> linarith
  have hgt : (k' : ℝ) < (k : ℝ) + 1 := by
    cases up <;> cases up' <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 <;> linarith
  have a : k < k' + 1 := by exact_mod_cast hlt
  have b : k' < k + 1 := by exact_mod_cast hgt
  exact ⟨by omega, h3⟩

/-- The end `e` of the band `b`, when attached to the slot `k` of the bottom level. -/
theorem slot_inl (T : RibbonTangle Lab) {b : Fin T.bands} {e : Bool} {k : Fin T.source.length}
    (h : T.slot (b, e) = .inl k) :
    T.source[k] = (T.label (.inl b), !e) ∧
      ∀ s, T.toFun (.inl (b, if e then 1 else 0, s)) = ribbonEnd k (!e) 0 s := by
  have key := T.slot_spec b e
  rw [h] at key
  exact key

/-- The end `e` of the band `b`, when attached to the slot `k` of the top level. -/
theorem slot_inr (T : RibbonTangle Lab) {b : Fin T.bands} {e : Bool} {k : Fin T.target.length}
    (h : T.slot (b, e) = .inr k) :
    T.target[k] = (T.label (.inl b), e) ∧
      ∀ s, T.toFun (.inl (b, if e then 1 else 0, s)) = ribbonEnd k e 1 s := by
  have key := T.slot_spec b e
  rw [h] at key
  exact key

/-- Property: every band has two ends, and the ends of the bands are the ends listed in the
source and the target. -/
theorem two_mul_bands (T : RibbonTangle Lab) :
    2 * T.bands = T.source.length + T.target.length := by
  have h := Fintype.card_congr T.slot
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_bool] at h
  omega

/-- Property: a tangle without bands is closed: its source and its target are empty. -/
theorem eq_nil_of_bands_eq_zero (T : RibbonTangle Lab) (h : T.bands = 0) :
    T.source = [] ∧ T.target = [] := by
  have h2 := two_mul_bands T
  rw [h] at h2
  exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩

/-- Characterisation: a tangle meets the bottom level `z = 0` exactly in the ribbon ends listed
by its source, each at its slot and with its direction. -/
theorem bottom_eq (T : RibbonTangle Lab) :
    {p | p ∈ range T.toFun ∧ p.2.2 = 0} =
      ⋃ k : Fin T.source.length, range (ribbonEnd k (T.source[k]).2 0) := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨x, rfl⟩, hp⟩
    change (T.toFun x).2.2 = 0 at hp
    rcases T.mem_Ioo x with hx | ⟨b, e, s, rfl⟩
    · rw [hp] at hx
      exact absurd hx.1 (lt_irrefl _)
    · cases hslot : T.slot (b, e) with
      | inl k =>
        obtain ⟨h1, h2⟩ := slot_inl T hslot
        exact ⟨k, s, by rw [h1, h2]⟩
      | inr k =>
        obtain ⟨-, h2⟩ := slot_inr T hslot
        rw [h2] at hp
        exact absurd hp one_ne_zero
  · rintro ⟨k, s, rfl⟩
    obtain ⟨h1, h2⟩ := slot_inl T (b := (T.slot.symm (.inl k)).1) (e := (T.slot.symm (.inl k)).2)
      (k := k) (T.slot.apply_symm_apply _)
    rw [h1]
    exact ⟨⟨_, h2 s⟩, rfl⟩

/-- Characterisation: a tangle meets the top level `z = 1` exactly in the ribbon ends listed by
its target, each at its slot and with its direction. -/
theorem top_eq (T : RibbonTangle Lab) :
    {p | p ∈ range T.toFun ∧ p.2.2 = 1} =
      ⋃ k : Fin T.target.length, range (ribbonEnd k (T.target[k]).2 1) := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨x, rfl⟩, hp⟩
    change (T.toFun x).2.2 = 1 at hp
    rcases T.mem_Ioo x with hx | ⟨b, e, s, rfl⟩
    · rw [hp] at hx
      exact absurd hx.2 (lt_irrefl _)
    · cases hslot : T.slot (b, e) with
      | inl k =>
        obtain ⟨-, h2⟩ := slot_inl T hslot
        rw [h2] at hp
        exact absurd hp zero_ne_one
      | inr k =>
        obtain ⟨h1, h2⟩ := slot_inr T hslot
        exact ⟨k, s, by rw [h1, h2]⟩
  · rintro ⟨k, s, rfl⟩
    obtain ⟨h1, h2⟩ := slot_inr T (b := (T.slot.symm (.inr k)).1) (e := (T.slot.symm (.inr k)).2)
      (k := k) (T.slot.apply_symm_apply _)
    rw [h1]
    exact ⟨⟨_, h2 s⟩, rfl⟩

/-- Property: the closed components of a tangle, its annuli, lie strictly between the two
boundary levels. -/
theorem annulus_height_mem (T : RibbonTangle Lab) (j : Fin T.annuli) (z : Circle) (s : I) :
    (T.toFun (.inr (j, z, s))).2.2 ∈ Ioo (0 : ℝ) 1 := by
  rcases T.mem_Ioo (.inr (j, z, s)) with h | ⟨b, e, s', h⟩
  · exact h
  · exact absurd h Sum.inr_ne_inl

/-- Property: a strand keeps its label and its direction: if a tangle is a single band from a
one-letter source to a one-letter target, the two letters agree. -/
theorem strand_eq (T : RibbonTangle Lab) (hb : T.bands = 1) {x y : Lab × Bool}
    (hs : T.source = [x]) (ht : T.target = [y]) : x = y := by
  have hsl : T.source.length = 1 := by rw [hs]; rfl
  have htl : T.target.length = 1 := by rw [ht]; rfl
  have hsrc : ∀ k : Fin T.source.length, T.source[k] = x := fun k =>
    List.mem_singleton.1 (hs ▸ List.getElem_mem k.isLt)
  have htgt : ∀ k : Fin T.target.length, T.target[k] = y := fun k =>
    List.mem_singleton.1 (ht ▸ List.getElem_mem k.isLt)
  let b : Fin T.bands := ⟨0, by omega⟩
  have hne : T.slot (b, false) ≠ T.slot (b, true) := fun h => by
    have := T.slot.injective h
    simp at this
  cases h0 : T.slot (b, false) with
  | inl k =>
    cases h1 : T.slot (b, true) with
    | inl k' =>
      exact absurd (h0.trans (by rw [h1]; exact congrArg Sum.inl (Fin.ext (by omega)))) hne
    | inr k' =>
      rw [← hsrc k, ← htgt k', (slot_inl T h0).1, (slot_inr T h1).1]
      rfl
  | inr k =>
    cases h1 : T.slot (b, true) with
    | inl k' =>
      rw [← hsrc k', ← htgt k, (slot_inl T h1).1, (slot_inr T h0).1]
      rfl
    | inr k' =>
      exact absurd (h0.trans (by rw [h1]; exact congrArg Sum.inr (Fin.ext (by omega)))) hne

/-- Example: the empty tangle, from the empty word to the empty word, without components. -/
theorem emptyTangle_spec :
    (EmptyRibbonTangleModel.emptyTangle Lab).source = [] ∧
      (EmptyRibbonTangleModel.emptyTangle Lab).target = [] ∧
      (EmptyRibbonTangleModel.emptyTangle Lab).bands = 0 ∧
      (EmptyRibbonTangleModel.emptyTangle Lab).annuli = 0 ∧
      range (EmptyRibbonTangleModel.emptyTangle Lab).toFun = ∅ :=
  ⟨rfl, rfl, rfl, rfl, range_eq_empty_iff.2 ⟨fun x => by
    rcases x with ⟨b, -⟩ | ⟨j, -⟩
    · exact b.elim0
    · exact j.elim0⟩⟩

/-- Example: the vertical tangle on a word `w` goes from `w` to `w`, with one band for each
letter and no annulus; the band over the slot `k` is the vertical strip of width `1/2` about
`x = k` in the front plane, run through upwards or downwards as the letter says. -/
theorem verticalOn_band (v : List (Lab × Bool)) (k : Fin v.length) (t s : I) :
    (verticalOn v).source = v ∧ (verticalOn v).target = v ∧ (verticalOn v).annuli = 0 ∧
      (verticalOn v).toFun (.inl (k, t, s)) =
        ribbonEnd k (v.get k).2 (if (v.get k).2 then (t : ℝ) else 1 - t) s :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The cylinder `S¹ × [1/4, 1/2]` about the vertical axis, as a map of one annulus. -/
noncomputable def cylinderMap : C((Fin 0 × I × I) ⊕ (Fin 1 × Circle × I), ℝ × ℝ × ℝ) :=
  ⟨Sum.elim (fun x => x.1.elim0)
      (fun x => (((x.2.1 : Circle) : ℂ).re, ((x.2.1 : Circle) : ℂ).im, (1 + (x.2.2 : ℝ)) / 4)),
    continuous_sumElim.2 ⟨(Topology.IsEmbedding.of_subsingleton _).continuous, by
      have : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
      fun_prop⟩⟩

/-- The cylinder map is injective. -/
theorem cylinderMap_injective : Function.Injective cylinderMap := by
  rintro (⟨b, -⟩ | ⟨j, z, s⟩) (⟨b', -⟩ | ⟨j', z', s'⟩) h
  · exact b.elim0
  · exact b.elim0
  · exact b'.elim0
  · have h1 : (z : ℂ).re = (z' : ℂ).re := congrArg Prod.fst h
    have h2 : (z : ℂ).im = (z' : ℂ).im := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    have h3 : (1 + (s : ℝ)) / 4 = (1 + (s' : ℝ)) / 4 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    obtain rfl : z = z' := Circle.ext (Complex.ext h1 h2)
    obtain rfl : s = s' := Subtype.ext (by linarith)
    rw [Subsingleton.elim j j']

/-- The differential of the cylinder `(θ, s) ↦ (cos θ, sin θ, (1 + s) / 4)`. -/
theorem hasFDerivAt_cylinder (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => (Real.cos p.1, Real.sin p.1, (1 + p.2) / 4))
      (((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => Real.cos p.1)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => Real.sin p.1)
      (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => (1 + p.2) / 4)
      ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_add 1).const_mul (1 / 4 : ℝ)
    have e : (fun p : ℝ × ℝ => (1 + p.2) / 4) = fun p : ℝ × ℝ => 1 / 4 * (1 + p.2) := by
      funext q
      ring
    rw [e]
    exact h
  exact h1.prodMk (h2.prodMk h3)

/-- Example: a closed tangle, the cylinder `S¹ × [1/4, 1/2]` about the vertical axis: one annulus
labelled `a`, no band and no ends. -/
noncomputable def cylinder (a : Lab) : RibbonTangle Lab where
  source := []
  target := []
  bands := 0
  annuli := 1
  toFun := cylinderMap
  isEmbedding := (cylinderMap.continuous.isClosedEmbedding cylinderMap_injective).isEmbedding
  smooth_band b := b.elim0
  smooth_annulus j := by
    refine ⟨fun p => (Real.cos p.1, Real.sin p.1, (1 + p.2) / 4), by fun_prop, fun θ s => ?_,
      fun θ s => ?_⟩
    · show (Real.cos θ, Real.sin θ, (1 + (s : ℝ)) / 4) =
        ((Circle.exp θ : ℂ).re, (Circle.exp θ : ℂ).im, (1 + (s : ℝ)) / 4)
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · rw [(hasFDerivAt_cylinder (θ, (s : ℝ))).fderiv]
      rintro ⟨u, v⟩ ⟨u', v'⟩ h
      simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3⟩ := h
      have hcs := Real.sin_sq_add_cos_sq θ
      refine Prod.ext ?_ ?_
      · show u = u'
        linear_combination (-(Real.sin θ)) * e1 + Real.cos θ * e2 - (u - u') * hcs
      · show v = v'
        linarith
  label _ := a
  slot := Equiv.equivOfIsEmpty (Fin 0 × Bool) (Fin 0 ⊕ Fin 0)
  slot_spec b := b.elim0
  mem_Icc x := by
    rcases x with ⟨b, -⟩ | ⟨j, z, s⟩
    · exact b.elim0
    · show (1 + (s : ℝ)) / 4 ∈ Icc (0 : ℝ) 1
      constructor <;> linarith [s.2.1, s.2.2]
  mem_Ioo x := by
    rcases x with ⟨b, -⟩ | ⟨j, z, s⟩
    · exact b.elim0
    · left
      show (1 + (s : ℝ)) / 4 ∈ Ioo (0 : ℝ) 1
      constructor <;> linarith [s.2.1, s.2.2]
  straight := by
    refine ⟨1 / 8, by norm_num, fun b => b.elim0, fun x hx => ?_⟩
    rcases x with ⟨b, -⟩ | ⟨j, z, s⟩
    · exact b.elim0
    · exfalso
      have hx' : (1 + (s : ℝ)) / 4 < 1 / 8 ∨ 1 - 1 / 8 < (1 + (s : ℝ)) / 4 := hx
      rcases hx' with h | h <;> linarith [s.2.1, s.2.2]

/-- Value: the closed tangle `cylinder a` has no ends and no band, one annulus, and its ribbon
is the cylinder `x² + y² = 1`, `1/4 ≤ z ≤ 1/2`. -/
theorem cylinder_spec (a : Lab) :
    (cylinder a).source = [] ∧ (cylinder a).target = [] ∧ (cylinder a).bands = 0 ∧
      (cylinder a).annuli = 1 ∧
      range (cylinder a).toFun =
        {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 = 1 ∧ p.2.2 ∈ Icc (1 / 4 : ℝ) (1 / 2)} := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  ext ⟨x, y, h⟩
  constructor
  · rintro ⟨(⟨b, -⟩ | ⟨j, z, s⟩), hx⟩
    · exact b.elim0
    · have h1 : (z : ℂ).re = x := congrArg Prod.fst hx
      have h2 : (z : ℂ).im = y := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hx
      have h3 : (1 + (s : ℝ)) / 4 = h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hx
      have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
        rw [← Complex.normSq_apply, Circle.normSq_coe]
      refine ⟨?_, ?_, ?_⟩
      · show x ^ 2 + y ^ 2 = 1
        rw [← h1, ← h2]
        linarith
      · show 1 / 4 ≤ h
        linarith [s.2.1]
      · show h ≤ 1 / 2
        linarith [s.2.2]
  · rintro ⟨hxy, h1, h2⟩
    change x ^ 2 + y ^ 2 = 1 at hxy
    change 1 / 4 ≤ h at h1
    change h ≤ 1 / 2 at h2
    have hz : (⟨x, y⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        Complex.norm_eq_sqrt_sq_add_sq, hxy, Real.sqrt_one]
    refine ⟨.inr ((⟨0, Nat.zero_lt_one⟩ : Fin 1), ⟨⟨x, y⟩, hz⟩,
      ⟨4 * h - 1, by linarith, by linarith⟩), ?_⟩
    show (x, y, (1 + (4 * h - 1)) / 4) = (x, y, h)
    exact Prod.ext rfl (Prod.ext rfl (by ring))

/-- Example (directions): an upward strand. Some tangle is a single band whose end is directed
upwards in the source and in the target: the vertical tangle on a one-letter word. -/
theorem exists_upward_strand :
    ∃ T : RibbonTangle Unit, T.bands = 1 ∧ T.source = [((), true)] ∧ T.target = [((), true)] :=
  ⟨verticalOn [((), true)], rfl, rfl, rfl⟩

/-- Example: running along the core of a band from its first end to its last is a forward
path. -/
theorem core_mem_forwardPaths {n m : ℕ} (b : Fin n) :
    (fun u : I => (Sum.inl (b, u, mid) : (Fin n × I × I) ⊕ (Fin m × Circle × I))) ∈
      RibbonTangle.forwardPaths (.inl b) :=
  ⟨ContinuousMap.id I, ContinuousMap.const I mid, monotone_id, monotone_const, rfl⟩

/-- Non-example: running along the core of a band backwards is not a forward path. -/
theorem reversed_core_notMem_forwardPaths {n m : ℕ} (b : Fin n) :
    (fun u : I => (Sum.inl (b, σ u, mid) : (Fin n × I × I) ⊕ (Fin m × Circle × I))) ∉
      RibbonTangle.forwardPaths (.inl b) := by
  rintro ⟨t, s, ht, -, h⟩
  have h0 : σ (0 : I) = t 0 := congrArg Prod.fst (congrArg Prod.snd (Sum.inl.inj (congrFun h 0)))
  have h1 : σ (1 : I) = t 1 := congrArg Prod.fst (congrArg Prod.snd (Sum.inl.inj (congrFun h 1)))
  have hle : t 0 ≤ t 1 := ht zero_le_one
  rw [← h0, ← h1, unitInterval.symm_zero, unitInterval.symm_one] at hle
  exact absurd hle (not_le.2 zero_lt_one)

/-- Example: going once around the core of an annulus, anticlockwise, is a forward path. -/
theorem loop_mem_forwardPaths {n m : ℕ} (j : Fin m) :
    (fun u : I => (Sum.inr (j, Circle.exp (2 * Real.pi * u), mid) :
      (Fin n × I × I) ⊕ (Fin m × Circle × I))) ∈ RibbonTangle.forwardPaths (.inr j) :=
  ⟨⟨fun u => 2 * Real.pi * u, by fun_prop⟩, ContinuousMap.const I mid,
    fun _ _ h => mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 h) (by positivity),
    monotone_const, rfl⟩

/-- Property: a forward path stays in its component. -/
theorem forwardPaths_inl_apply {n m : ℕ} (b : Fin n)
    {γ : I → (Fin n × I × I) ⊕ (Fin m × Circle × I)}
    (h : γ ∈ RibbonTangle.forwardPaths (.inl b)) (u : I) : ∃ t s, γ u = .inl (b, t, s) := by
  obtain ⟨t, s, -, -, rfl⟩ := h
  exact ⟨t u, s u, rfl⟩

/-- Property: distinct points of the parameter domain go to distinct points of space. -/
theorem toFun_injective : ∀ T : RibbonTangle Lab, Function.Injective T.toFun :=
  fun T => T.isEmbedding.injective

/-- Property: a band is differentiable, up to its edges. -/
theorem band_differentiable : ∀ (T : RibbonTangle Lab) (b : Fin T.bands),
    ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ, Differentiable ℝ g ∧
      ∀ t s : I, g ((t : ℝ), (s : ℝ)) = T.toFun (.inl (b, t, s)) := fun T b =>
  let ⟨g, hg, hgT, _⟩ := T.smooth_band b
  ⟨g, hg.differentiable (by simp), hgT⟩

/-- Property: the components of a tangle are seen in space. The connected component of the point
set of `T` through a point of a ring is that ring. -/
theorem ring_eq_connectedComponentIn : ∀ (T : RibbonTangle Lab) (j : Fin T.annuli) (z : Circle),
    connectedComponentIn (range T.toFun) (T.toFun (.inr (j, z, 0))) =
      range fun p : Circle × I => T.toFun (.inr (j, p.1, p.2)) := by
  intro T j z
  let A : Set ((Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :=
    Sum.inr '' (Prod.fst ⁻¹' {j})
  have hA : IsClopen A :=
    ⟨Topology.IsClosedEmbedding.inr.isClosedMap _
        (isClosed_singleton.preimage continuous_fst),
      isOpenMap_inr _ ((isOpen_discrete {j}).preimage continuous_fst)⟩
  refine Subset.antisymm (fun p hp => ?_) ?_
  · have hC : IsPreconnected (T.toFun ⁻¹'
        connectedComponentIn (range T.toFun) (T.toFun (.inr (j, z, 0)))) := by
      rw [← T.isEmbedding.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset (connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn
    obtain ⟨x, rfl⟩ := connectedComponentIn_subset _ _ hp
    obtain ⟨⟨j', z', s'⟩, rfl : j' = j, rfl⟩ := hC.subset_isClopen hA
      ⟨.inr (j, z, 0), mem_connectedComponentIn (mem_range_self _), _, rfl, rfl⟩ hp
    exact ⟨(z', s'), rfl⟩
  · have : ConnectedSpace Circle := by
      refine connectedSpace_iff_univ.2 ?_
      rw [← Set.range_eq_univ.2
        (fun w => ⟨Complex.arg w, Circle.exp_arg w⟩ : Function.Surjective Circle.exp)]
      exact isConnected_range Circle.exp.continuous
    exact (isPreconnected_range (by fun_prop)).subset_connectedComponentIn ⟨(z, 0), rfl⟩
      (range_subset_iff.2 fun p => mem_range_self _)

/-- Property: direction and side have tangent vectors. At an inner point of a band the tangent
along the core direction and the tangent across it exist and span a plane, whose normal is the
preferred side. -/
theorem band_has_side : ∀ (T : RibbonTangle Lab) (b : Fin T.bands) (t s : I),
    (t : ℝ) ∈ Ioo (0 : ℝ) 1 → (s : ℝ) ∈ Ioo (0 : ℝ) 1 →
    ∃ v w : ℝ × ℝ × ℝ,
      HasDerivAt (fun u : ℝ => T.toFun (.inl (b, projIcc 0 1 zero_le_one u, s))) v (t : ℝ) ∧
      HasDerivAt (fun u : ℝ => T.toFun (.inl (b, t, projIcc 0 1 zero_le_one u))) w (s : ℝ) ∧
      LinearIndependent ℝ ![v, w] := by
  intro T b t s ht hs
  obtain ⟨g, hg, hgT, hinj⟩ := T.smooth_band b
  have hd := (hg.differentiable (by simp) ((t : ℝ), (s : ℝ))).hasFDerivAt
  refine ⟨fderiv ℝ g (t, s) (1, 0), fderiv ℝ g (t, s) (0, 1), ?_, ?_, ?_⟩
  · refine (hd.comp_hasDerivAt (t : ℝ) (HasDerivAt.prodMk (hasDerivAt_id (t : ℝ))
      (hasDerivAt_const (t : ℝ) (s : ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu)]
    exact (hgT ⟨u, Ioo_subset_Icc_self hu⟩ s).symm
  · refine (hd.comp_hasDerivAt (s : ℝ) (HasDerivAt.prodMk (hasDerivAt_const (s : ℝ) (t : ℝ))
      (hasDerivAt_id (s : ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu)]
    exact (hgT t ⟨u, Ioo_subset_Icc_self hu⟩).symm
  · refine LinearIndependent.pair_iff.2 fun a c h => ?_
    rw [← map_smul, ← map_smul, ← map_add, ← map_zero (fderiv ℝ g ((t : ℝ), (s : ℝ)))] at h
    simpa using hinj t s h

/-- Non-example: crossing a band against its preferred side is not a forward path. -/
theorem reversed_side_notMem_forwardPaths {n m : ℕ} (b : Fin n) :
    (fun u : I => (Sum.inl (b, mid, σ u) : (Fin n × I × I) ⊕ (Fin m × Circle × I))) ∉
      RibbonTangle.forwardPaths (.inl b) := by
  rintro ⟨t, s, -, hs, h⟩
  have h0 : σ (0 : I) = s 0 := congrArg Prod.snd (congrArg Prod.snd (Sum.inl.inj (congrFun h 0)))
  have h1 : σ (1 : I) = s 1 := congrArg Prod.snd (congrArg Prod.snd (Sum.inl.inj (congrFun h 1)))
  have hle : s 0 ≤ s 1 := hs zero_le_one
  rw [← h0, ← h1, unitInterval.symm_zero, unitInterval.symm_one] at hle
  exact absurd hle (not_le.2 zero_lt_one)

/-- Value: on the vertical tangle of one upward letter, running up the core and crossing the
bottom end from left to right are coloured forward paths of the band. -/
theorem core_and_end_mem_flagsOf (a : Lab) :
    ((fun u : I => ((0 : ℝ), (0 : ℝ), (u : ℝ))), a) ∈
        (verticalOn [(a, true)]).flagsOf (.inl (⟨0, Nat.zero_lt_one⟩ : Fin 1)) ∧
      (ribbonEnd 0 true 0, a) ∈
        (verticalOn [(a, true)]).flagsOf (.inl (⟨0, Nat.zero_lt_one⟩ : Fin 1)) := by
  refine ⟨⟨_, core_mem_forwardPaths _, ?_⟩,
    ⟨_, ⟨ContinuousMap.const I 0, ContinuousMap.id I, monotone_const, monotone_id, rfl⟩, ?_⟩⟩
  · refine Prod.ext (funext fun u => ?_) rfl
    show ((0 : ℝ), (0 : ℝ), (u : ℝ)) = ribbonEnd 0 true (dirHeight true u) mid
    rw [ribbonEnd_mid]
    simp [dirHeight]
  · refine Prod.ext (funext fun u => ?_) rfl
    show ribbonEnd 0 true 0 u = ribbonEnd 0 true (dirHeight true 0) u
    simp [dirHeight]

/-- Non-example: the core of an upward band run downwards is no coloured forward path of it, nor
is the upward run with another colour. -/
theorem notMem_flagsOf (a b : Lab) (h : b ≠ a) :
    ((fun u : I => ((0 : ℝ), (0 : ℝ), 1 - (u : ℝ))), a) ∉
        (verticalOn [(a, true)]).flagsOf (.inl (⟨0, Nat.zero_lt_one⟩ : Fin 1)) ∧
      ((fun u : I => ((0 : ℝ), (0 : ℝ), (u : ℝ))), b) ∉
        (verticalOn [(a, true)]).flagsOf (.inl (⟨0, Nat.zero_lt_one⟩ : Fin 1)) := by
  constructor
  · rintro ⟨γ, ⟨t, s, ht, -, rfl⟩, hq⟩
    have e : ∀ u : I, 1 - (u : ℝ) = (t u : ℝ) := fun u =>
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (congrFun (congrArg Prod.fst hq) u)
    have hle : (t 0 : ℝ) ≤ t 1 := ht zero_le_one
    rw [← e, ← e] at hle
    norm_num at hle
  · rintro ⟨γ, -, hq⟩
    exact h (congrArg Prod.snd hq)

/-- Value: pushing a coloured path through the squeeze into the lower half of the slab halves its
height, keeps its colour and keeps its sense. -/
theorem flagMap_squeeze (a : Lab) :
    RibbonTangle.flagMap (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 / 2))
      ((fun u : I => ((0 : ℝ), (0 : ℝ), (u : ℝ))), a) =
        ((fun u : I => ((0 : ℝ), (0 : ℝ), (u : ℝ) / 2)), a) :=
  rfl

/-- Property: the two squeezes used for the product fit together at the middle level: a path
that ends on the top level, pushed into the lower half, ends where a path starting below it on the
bottom level, pushed into the upper half, begins. -/
theorem flagMap_squeezes_meet (a : Lab) (γ δ : I → ℝ × ℝ × ℝ) (x y : ℝ)
    (hγ : γ 1 = (x, y, 1)) (hδ : δ 0 = (x, y, 0)) :
    (RibbonTangle.flagMap (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 / 2)) (γ, a)).1 1 =
      (RibbonTangle.flagMap (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (1 + p.2.2) / 2)) (δ, a)).1 0 := by
  simp [RibbonTangle.flagMap, hγ, hδ]

/-- Value: moving a standard end `n` slots to the right gives the standard end of that slot,
traversed the same way and with the same colour. -/
theorem flagMap_ribbonEnd (a : Lab) (k n : ℕ) (up : Bool) (h : ℝ) :
    RibbonTangle.flagMap (fun p : ℝ × ℝ × ℝ => (p.1 + (n : ℝ), p.2)) (ribbonEnd k up h, a) =
      (ribbonEnd (k + n) up h, a) := by
  refine Prod.ext (funext fun u => ?_) rfl
  simp only [RibbonTangle.flagMap, Function.comp, ribbonEnd, Nat.cast_add]
  ring_nf

/-- Property: pushing forward is functorial. -/
theorem flagMap_comp (f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (q : (I → ℝ × ℝ × ℝ) × Lab) :
    RibbonTangle.flagMap f (RibbonTangle.flagMap g q) = RibbonTangle.flagMap (f ∘ g) q :=
  rfl

/-- Example: every tangle is assembled from its own coloured forward paths. -/
theorem isAssembledFrom_self (T : RibbonTangle Lab) :
    T.IsAssembledFrom (⋃ c, T.flagsOf c) := by
  refine ⟨subset_rfl, fun q hq => ⟨0, fun i => if i = 0 then 0 else 1, ?_, rfl, rfl, fun i => ?_⟩⟩
  · intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := fun hj => hi (le_antisymm (hj ▸ hij) (Fin.zero_le _))
      simp [hi, hj]
  · obtain rfl : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    convert hq using 2
    show (fun v : I => q.1 (projIcc 0 1 zero_le_one _)) = q.1
    funext v
    simp

/-- Property: a tangle assembled from coloured paths has no points but theirs. -/
theorem exists_mem_of_isAssembledFrom : ∀ (T : RibbonTangle Lab)
    (F : Set ((I → ℝ × ℝ × ℝ) × Lab)), T.IsAssembledFrom F →
      ∀ x, ∃ q ∈ F, T.toFun x ∈ range q.1 := by
  intro T F hF x
  have hx : ∃ c, ((fun _ : I => T.toFun x), T.label c) ∈ T.flagsOf c := by
    rcases x with ⟨b, t, s⟩ | ⟨j, z, s⟩
    · exact ⟨.inl b, fun _ => .inl (b, t, s), ⟨ContinuousMap.const I t, ContinuousMap.const I s,
        monotone_const, monotone_const, rfl⟩, rfl⟩
    · exact ⟨.inr j, fun _ => .inr (j, z, s), ⟨ContinuousMap.const I (Complex.arg z),
        ContinuousMap.const I s, monotone_const, monotone_const,
        funext fun _ => by simp [Circle.exp_arg]⟩, rfl⟩
  obtain ⟨c, hc⟩ := hx
  obtain ⟨n, u, -, -, -, hu⟩ := hF.2 _ (mem_iUnion.2 ⟨c, hc⟩)
  exact ⟨_, hu 0, 0, rfl⟩

/-- Non-example: a closed cylinder is not assembled from no paths at all, nor from paths that all
carry another colour. -/
theorem cylinder_not_isAssembledFrom (a b : Lab) (h : b ≠ a) :
    ¬ (cylinder a).IsAssembledFrom ∅ ∧
      ¬ (cylinder a).IsAssembledFrom (⋃ c, (cylinder b).flagsOf c) := by
  constructor
  · intro hF
    obtain ⟨q, hq, -⟩ := exists_mem_of_isAssembledFrom _ _ hF
      (.inr ((⟨0, Nat.zero_lt_one⟩ : Fin 1), 1, 0))
    exact hq
  · intro hF
    obtain ⟨c, hc⟩ := mem_iUnion.1 (hF.1 (mem_iUnion.2
      ⟨.inr (⟨0, Nat.zero_lt_one⟩ : Fin 1), ⟨_, loop_mem_forwardPaths _, rfl⟩⟩))
    obtain ⟨γ, -, hγ⟩ := hc
    exact h (congrArg Prod.snd hγ)

/-- Property: the pieces from which a tangle is assembled lie in it. -/
theorem range_subset_of_isAssembledFrom : ∀ (T : RibbonTangle Lab)
    (F : Set ((I → ℝ × ℝ × ℝ) × Lab)), T.IsAssembledFrom F →
      ∀ q ∈ F, range q.1 ⊆ range T.toFun := by
  intro T F hF q hq
  obtain ⟨c, γ, -, rfl⟩ := mem_iUnion.1 (hF.1 hq)
  exact range_comp_subset_range γ T.toFun

/-- Non-example: the edge `s = 0` of a band, run against the core, is no coloured forward path of
that band. -/
theorem reversed_edge_notMem_flagsOf : ∀ (T : RibbonTangle Lab) (b : Fin T.bands),
    ((fun u : I => T.toFun (.inl (b, σ u, 0))), T.label (.inl b)) ∉ T.flagsOf (.inl b) := by
  rintro T b ⟨γ, ⟨t, s, ht, -, rfl⟩, hq⟩
  have e : ∀ u : I, σ u = t u := fun u => congrArg Prod.fst (congrArg Prod.snd
    (Sum.inl.inj (T.isEmbedding.injective (congrFun (congrArg Prod.fst hq) u))))
  have hle : t 0 ≤ t 1 := ht zero_le_one
  rw [← e, ← e, unitInterval.symm_zero, unitInterval.symm_one] at hle
  exact absurd hle (not_le.2 zero_lt_one)

/-- Property: in a product, what lies below the middle level is the first factor, squeezed into
the lower half. -/
theorem lower_of_isStacking : ∀ T₁ T₂ T : RibbonTangle Lab, T₁.IsStacking T₂ T →
    ∀ x, (T.toFun x).2.2 < 1 / 2 → ∃ y, (T.toFun x).1 = (T₁.toFun y).1 ∧
      (T.toFun x).2.2 = (T₁.toFun y).2.2 / 2 := by
  intro T₁ T₂ T hT x hx
  obtain ⟨q, hq, v, hv⟩ := exists_mem_of_isAssembledFrom T _ hT x
  rcases hq with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨c, γ, -, rfl⟩ := mem_iUnion.1 hq
    exact ⟨γ v, by rw [← hv]; exact ⟨rfl, rfl⟩⟩
  · obtain ⟨c, γ, -, rfl⟩ := mem_iUnion.1 hq
    exfalso
    rw [← hv] at hx
    have := (T₂.mem_Icc (γ v)).1
    change (1 + (T₂.toFun (γ v)).2.2) / 2 < 1 / 2 at hx
    linarith

/-- Example: two upward strands are the strand on the left tensor the strand on the right. -/
theorem isJuxtaposition_two_strands (a b : Lab) :
    (verticalOn [(a, true)]).IsJuxtaposition (verticalOn [(b, true)])
      (verticalOn [(a, true), (b, true)]) :=
  isJuxtaposition_verticalOn [(a, true)] [(b, true)]

/-- Property: a tangle without components is a right unit for juxtaposition. -/
theorem isJuxtaposition_empty_right : ∀ T E : RibbonTangle Lab, E.bands = 0 → E.annuli = 0 →
    T.IsJuxtaposition E T := by
  intro T E hb ha
  have hE : ∀ x : (Fin E.bands × I × I) ⊕ (Fin E.annuli × Circle × I), False := by
    rintro (⟨b, -⟩ | ⟨j, -⟩)
    · exact Fin.elim0 (hb ▸ b)
    · exact Fin.elim0 (ha ▸ j)
  obtain ⟨M, hM⟩ := (isCompact_range
    (continuous_fst.comp T.toFun.continuous)).bddAbove
  refine ⟨Prod.fst, Prod.fst, ContinuousMap.const ℝ (M + 1), contDiff_fst, contDiff_fst, ?_, ?_,
    fun x => ?_, fun x => (hE x).elim, ?_⟩
  · intro p
    rw [fderiv_fst]
    exact one_pos
  · intro p
    rw [fderiv_fst]
    exact one_pos
  · exact lt_of_le_of_lt (hM ⟨x, rfl⟩) (lt_add_one M)
  · convert isAssembledFrom_self T using 1
    have he : (⋃ c, E.flagsOf c) = ∅ := by
      rw [iUnion_eq_empty]
      rintro (b | j)
      · exact Fin.elim0 (hb ▸ b)
      · exact Fin.elim0 (ha ▸ j)
    rw [he, image_empty, union_empty]
    exact image_id' _

/-- Property (homogeneous): near each end of each band the ribbon lies in the plane `y = 0`, and
the product of the increases of height along the core and of `x` across it is positive, so that the
preferred side faces the front there, upward or downward. -/
theorem preferred_side_faces_front : ∀ (T : RibbonTangle Lab) (b : Fin T.bands) (e : Bool),
    ∃ ε : ℝ, 0 < ε ∧ ∀ t t' s s' : I, |(t : ℝ) - (if e then 1 else 0)| < ε →
      |(t' : ℝ) - (if e then 1 else 0)| < ε → t < t' → s < s' →
        (T.toFun (.inl (b, t, s))).2.1 = 0 ∧
        0 < ((T.toFun (.inl (b, t', s))).2.2 - (T.toFun (.inl (b, t, s))).2.2) *
          ((T.toFun (.inl (b, t, s'))).1 - (T.toFun (.inl (b, t, s))).1) := by
  intro T b e
  obtain ⟨ε, hε, hst, -⟩ := T.straight
  refine ⟨ε, hε, fun t t' s s' ht ht' htt hss => ?_⟩
  have k₁ := hst b e t s ht
  have k₂ := hst b e t' s ht'
  have k₃ := hst b e t s' ht
  have a : (0 : ℝ) < (t' : ℝ) - t := sub_pos.2 htt
  have c : (0 : ℝ) < (s' : ℝ) - s := sub_pos.2 hss
  have t0 := t.2.1; have t1 := t.2.2; have t0' := t'.2.1; have t1' := t'.2.2
  rcases hk : T.slot (b, e) with k | k <;> rw [hk] at k₁ k₂ k₃ <;> rw [k₁, k₂, k₃] <;>
    refine ⟨rfl, ?_⟩ <;> cases e <;>
    simp only [ribbonEnd, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false,
      sub_zero, abs_of_nonneg t0, abs_of_nonneg t0', abs_of_nonpos (sub_nonpos.2 t1),
      abs_of_nonpos (sub_nonpos.2 t1')] <;>
    nlinarith [mul_pos a c]

/-- Property: two tangles have a product whenever the top of the first is the bottom of the
second, and all their products with these ends are isotopic. -/
theorem exists_isStacking_unique : ∀ T₁ T₂ : RibbonTangle Lab, T₁.target = T₂.source →
    (∃ T : RibbonTangle Lab, T.source = T₁.source ∧ T.target = T₂.target ∧ T₁.IsStacking T₂ T) ∧
      ∀ T T' : RibbonTangle Lab, T₁.IsStacking T₂ T → T₁.IsStacking T₂ T' →
        T.source = T'.source → T.target = T'.target → T.Isotopic T' :=
  fun T₁ T₂ h => ⟨exists_isStacking T₁ T₂ h, fun _ _ => isotopic_of_isStacking⟩

/-- Example: any tangle, for instance an upward strand, has a product with the vertical tangle on
its top word, and this product is isotopic to it. -/
theorem isStacking_vertical_unit : ∀ T : RibbonTangle Lab, ∃ S : RibbonTangle Lab,
    T.IsStacking (verticalOn T.target) S ∧ S.Isotopic T := by
  intro T
  obtain ⟨S, hs, ht, h⟩ := exists_isStacking T (verticalOn T.target) rfl
  exact ⟨S, h, isStacking_vertical_right T (verticalOn T.target) S rfl rfl rfl
    (fun b t s => ⟨rfl, rfl⟩) hs ht h⟩

/-- Property: any two tangles have a tensor product, from the juxtaposed sources to the juxtaposed
targets. -/
theorem exists_isJuxtaposition_append : ∀ T₁ T₂ : RibbonTangle Lab, ∃ T : RibbonTangle Lab,
    T.source = T₁.source ++ T₂.source ∧ T.target = T₁.target ++ T₂.target ∧
      T₁.IsJuxtaposition T₂ T :=
  exists_isJuxtaposition

/-- Property: isotopy is an equivalence relation. -/
theorem isotopic_equivalence_test : Equivalence (@RibbonTangle.Isotopic Lab) :=
  isotopic_equivalence

/-- Property: every tangle is isotopic to itself. -/
theorem isotopic_self : ∀ T : RibbonTangle Lab, T.Isotopic T := isotopic_refl

/-- Property: isotopy does not change which ends on the two levels are connected by a band. -/
theorem connected_ends_of_isotopic : ∀ T T' : RibbonTangle Lab, T.Isotopic T' →
    ∀ b : Fin T.bands, ∃ b' : Fin T'.bands, ∀ (e : Bool) (s : I),
      T.toFun (.inl (b, (if e then 1 else 0), s)) =
        T'.toFun (.inl (b', (if e then 1 else 0), s)) := by
  intro T T' h b
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, -, -, -, ⟨ε, hε, hfix⟩, hl, hb, -, -⟩ := h
  refine ⟨eb b, fun e s => ?_⟩
  have hρ := reparam_end_fixed hs ht hε (fun p hp => hfix 1 p hp) eb
    (fun b => hl (.inl b)) (fun b => ρb b) hb b e s
  have hlev : (T.toFun (.inl (b, (if e then 1 else 0), s))).2.2 = 0 ∨
      (T.toFun (.inl (b, (if e then 1 else 0), s))).2.2 = 1 := by
    rcases hk : T.slot (b, e) with k | k
    · exact Or.inl (by rw [(slot_inl T hk).2 s]; rfl)
    · exact Or.inr (by rw [(slot_inr T hk).2 s]; rfl)
  have := hb b ((if e then 1 else 0), s)
  rw [hρ, hfix 1] at this
  · exact this
  · rcases hlev with h | h <;> rw [h]
    · exact Or.inl hε
    · exact Or.inr (by linarith)

/-- Non-example: cylinders of different colours are not isotopic, and a cylinder is not isotopic
to the empty tangle. -/
theorem not_isotopic_cylinder (a b : Lab) (h : b ≠ a) :
    ¬ (cylinder a).Isotopic (cylinder b) ∧
      ¬ (cylinder a).Isotopic (EmptyRibbonTangleModel.emptyTangle Lab) := by
  constructor
  · rintro ⟨-, -, φ, eb, ea, ρb, ρa, -, -, -, -, hl, -⟩
    exact h (hl (.inr (⟨0, Nat.zero_lt_one⟩ : Fin 1)))
  · rintro ⟨-, -, φ, eb, ea, -⟩
    exact (ea (⟨0, Nat.zero_lt_one⟩ : Fin 1)).elim0

/-- Non-example: running around the core of an annulus clockwise is not a forward path, nor is
crossing an annulus against its preferred side. -/
theorem reversed_annulus_notMem_forwardPaths : ∀ {n m : ℕ} (j : Fin m),
    (fun u : I => (Sum.inr (j, Circle.exp (-(u : ℝ)), 0) :
        (Fin n × I × I) ⊕ (Fin m × Circle × I))) ∉ RibbonTangle.forwardPaths (.inr j) ∧
      (fun u : I => (Sum.inr (j, 1, σ u) : (Fin n × I × I) ⊕ (Fin m × Circle × I))) ∉
        RibbonTangle.forwardPaths (.inr j) := by
  intro n m j
  constructor
  · rintro ⟨θ, s, hθ, -, h⟩
    have e : ∀ u : I, Circle.exp (θ u) = Circle.exp (-(u : ℝ)) := fun u =>
      (congrArg Prod.fst (congrArg Prod.snd (Sum.inr.inj (congrFun h u)))).symm
    have hc := RibbonModels.angle_sub_const θ.continuous (by fun_prop) e 1 0
    simp only [Icc.coe_one, Icc.coe_zero, neg_zero, sub_zero, sub_neg_eq_add] at hc
    linarith [hθ (zero_le_one : (0 : I) ≤ 1)]
  · rintro ⟨θ, s, -, hs, h⟩
    have e : ∀ u : I, σ u = s u := fun u =>
      congrArg Prod.snd (congrArg Prod.snd (Sum.inr.inj (congrFun h u)))
    have hle : s 0 ≤ s 1 := hs zero_le_one
    rw [← e, ← e, unitInterval.symm_zero, unitInterval.symm_one] at hle
    exact absurd hle (not_le.2 zero_lt_one)

/-- Property: in a tensor product, the first factor is on the left: if all components of `T₁` have
the colour `a` and none of `T₂` has it, then on each level the points of colour `a` are to the left
of all others. -/
theorem colour_left_of_isJuxtaposition : ∀ (T₁ T₂ T : RibbonTangle Lab) (a : Lab),
    T₁.IsJuxtaposition T₂ T → (∀ c, T₁.label c = a) → (∀ c, T₂.label c ≠ a) →
    ∀ (b b' : Fin T.bands) (t t' s s' : I), T.label (.inl b) = a → T.label (.inl b') ≠ a →
      (T.toFun (.inl (b, t, s))).2.2 = (T.toFun (.inl (b', t', s'))).2.2 →
      (T.toFun (.inl (b, t, s))).1 < (T.toFun (.inl (b', t', s'))).1 := by
  rintro T₁ T₂ T a ⟨f₁, f₂, g, -, -, -, -, h₁, h₂, hF⟩ hl₁ hl₂ b b' t t' s s' hb hb' hz
  have hm : ∀ (b : Fin T.bands) (t s : I),
      ((fun _ : I => T.toFun (.inl (b, t, s))), T.label (.inl b)) ∈ ⋃ c, T.flagsOf c :=
    fun b t s => mem_iUnion.2 ⟨.inl b, fun _ => .inl (b, t, s),
      ⟨ContinuousMap.const I t, ContinuousMap.const I s, monotone_const, monotone_const, rfl⟩,
      rfl⟩
  obtain ⟨n, u, -, -, -, hu⟩ := hF.2 _ (hm b t s)
  obtain ⟨n', u', -, -, -, hu'⟩ := hF.2 _ (hm b' t' s')
  have hL : ∃ y, T.toFun (.inl (b, t, s)) =
      (f₁ ((T₁.toFun y).1, (T₁.toFun y).2.2), (T₁.toFun y).2.1, (T₁.toFun y).2.2) := by
    rcases hu 0 with ⟨q, hq, e⟩ | ⟨q, hq, e⟩ <;> obtain ⟨c, γ, -, rfl⟩ := mem_iUnion.1 hq
    · exact ⟨γ 0, (congrFun (congrArg Prod.fst e) 0).symm⟩
    · exact absurd ((congrArg Prod.snd e).trans hb) (hl₂ c)
  have hR : ∃ y, T.toFun (.inl (b', t', s')) =
      (f₂ ((T₂.toFun y).1, (T₂.toFun y).2.2), (T₂.toFun y).2.1, (T₂.toFun y).2.2) := by
    rcases hu' 0 with ⟨q, hq, e⟩ | ⟨q, hq, e⟩ <;> obtain ⟨c, γ, -, rfl⟩ := mem_iUnion.1 hq
    · exact absurd ((congrArg Prod.snd e).symm.trans (hl₁ c)) hb'
    · exact ⟨γ 0, (congrFun (congrArg Prod.fst e) 0).symm⟩
  obtain ⟨y, hy⟩ := hL
  obtain ⟨y', hy'⟩ := hR
  rw [hy, hy'] at hz ⊢
  change (T₁.toFun y).2.2 = (T₂.toFun y').2.2 at hz
  exact (h₁ y).trans (hz ▸ h₂ y')

/-- Non-example: the strand `b` to the left of the strand `a` is not `a` tensor `b`, for `b`
different from `a`. -/
theorem not_isJuxtaposition_swapped (a b : Lab) (h : b ≠ a) :
    ¬ (verticalOn [(a, true)]).IsJuxtaposition (verticalOn [(b, true)])
      (verticalOn [(b, true), (a, true)]) := by
  intro hj
  have := colour_left_of_isJuxtaposition _ _ (verticalOn [(b, true), (a, true)]) a hj
    (Sum.rec (fun c => by fin_cases c; rfl) fun c => c.elim0)
    (Sum.rec (fun c => by fin_cases c; exact h) fun c => c.elim0)
    (1 : Fin 2) (0 : Fin 2) 0 0 mid mid rfl h rfl
  change (((1 : Fin 2) : ℕ) : ℝ) + (1 : ℝ) * (((mid : I) : ℝ) - 1 / 2) / 2 <
    (((0 : Fin 2) : ℕ) : ℝ) + (1 : ℝ) * (((mid : I) : ℝ) - 1 / 2) / 2 at this
  norm_num at this

/-- Property (linking): if the axis `x = y = 0` of the slab runs in a band of `T` while all bands
of `T'` are in `x < 1`, and a circle about this axis runs in an annulus of `T` while all annuli of
`T'` are in `1 ≤ x`, then `T` and `T'` are not isotopic: the circle cannot be unlinked. -/
theorem not_isotopic_of_linked : ∀ (T T' : RibbonTangle Lab) (c : ℝ),
    (∀ z ∈ Icc (0 : ℝ) 1, ∃ b t s, T.toFun (.inl (b, t, s)) = (0, 0, z)) →
    (∀ b t s, (T'.toFun (.inl (b, t, s))).1 < 1) →
    (∀ w : Circle, ∃ j z s, T.toFun (.inr (j, z, s)) = ((w : ℂ).re, (w : ℂ).im, c)) →
    (∀ j z s, 1 ≤ (T'.toFun (.inr (j, z, s))).1) → ¬ T.Isotopic T' := by
  rintro T T' c haxis hband hring hann
    ⟨-, -, φ, eb, ea, ρb, ρa, hφ, hinv, -, ⟨ε, hε, hfix⟩, -, hb, ha, -⟩
  obtain ⟨ψ, hψ, hl, hr⟩ := hinv 1
  let e : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ :=
    { toFun := fun p => φ (1, p)
      invFun := ψ
      left_inv := hl
      right_inv := hr
      continuous_toFun := hφ.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hψ.continuous }
  refine RibbonModels.linked_not_unlinked e c (fun z => ?_) fun w => ?_
  · show (φ (1, ((0 : ℝ), (0 : ℝ), z))).1 < 1
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · obtain ⟨b, t, s, hp⟩ := haxis z hz
      rw [← hp, hb b (t, s)]
      exact hband _ _ _
    · rw [hfix 1 _ (by
        rcases not_and_or.1 hz with h | h <;> [left; right] <;> linarith [not_le.1 h])]
      exact one_pos
  · show 1 ≤ (φ (1, ((w : ℂ).re, (w : ℂ).im, c))).1
    obtain ⟨j, z, s, hp⟩ := hring w
    rw [← hp, ha j (z, s)]
    exact hann _ _ _

/-- An upward strand over slot `0` and a ring of radius `1` about `(c, 0)`. -/
noncomputable def strandRing (a : Lab) (c : ℝ) (hc : c = 0 ∨ c = 3) : RibbonTangle Lab where
  source := [(a, true)]
  target := [(a, true)]
  bands := 1
  annuli := 1
  toFun := RibbonModels.strandRing c
  isEmbedding := ((RibbonModels.strandRing c).continuous.isClosedEmbedding
    (RibbonModels.strandRing_injective hc)).isEmbedding
  smooth_band := RibbonModels.strandRing_smooth_band c
  smooth_annulus := RibbonModels.strandRing_smooth_annulus c
  label _ := a
  slot :=
    { toFun := fun p => if p.2 then .inr 0 else .inl 0
      invFun := Sum.elim (fun _ => (0, false)) fun _ => (0, true)
      left_inv := fun p => by
        obtain ⟨b, e⟩ := p
        obtain rfl : b = 0 := Subsingleton.elim _ _
        cases e <;> rfl
      right_inv := fun k => by
        rcases k with k | k <;> fin_cases k <;> rfl }
  slot_spec b e := by
    cases e
    · exact ⟨rfl, fun s => by simp [RibbonModels.strandRing, ribbonEnd]⟩
    · exact ⟨rfl, fun s => by simp [RibbonModels.strandRing, ribbonEnd]⟩
  mem_Icc x := (RibbonModels.strandRing_height c x).1
  mem_Ioo x := (RibbonModels.strandRing_height c x).2
  straight := by
    refine ⟨1 / 8, by norm_num, fun b e t s ht => ?_, fun x hx => ?_⟩
    · cases e
      · simp [RibbonModels.strandRing, ribbonEnd, abs_of_nonneg t.2.1]
      · simp [RibbonModels.strandRing, ribbonEnd, abs_of_nonpos (sub_nonpos.2 t.2.2)]
    · rcases x with ⟨b, t, s⟩ | ⟨j, z, s⟩
      · rcases hx with hx | hx
        · refine ⟨b, false, t, s, ?_, rfl⟩
          simp only [Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg t.2.1]
          exact hx
        · refine ⟨b, true, t, s, ?_, rfl⟩
          simp only [if_true, abs_of_nonpos (sub_nonpos.2 t.2.2)]
          change 1 - 1 / 8 < (t : ℝ) at hx
          linarith
      · exfalso
        have hx' : (1 + (s : ℝ)) / 4 < 1 / 8 ∨ 1 - 1 / 8 < (1 + (s : ℝ)) / 4 := hx
        rcases hx' with h | h <;> linarith [s.2.1, s.2.2]

/-- Non-example: a strand with a ring around it is not isotopic to the strand with the ring
moved aside, although they are homotopic, component by component. -/
theorem linked_not_isotopic_unlinked (a : Lab) :
    ¬ (strandRing a 0 (Or.inl rfl)).Isotopic (strandRing a 3 (Or.inr rfl)) := by
  refine not_isotopic_of_linked _ _ (3 / 8) (fun z hz => ⟨(0 : Fin 1), ⟨z, hz⟩, mid, ?_⟩)
    (fun b t s => ?_) (fun w => ⟨(0 : Fin 1), w, mid, ?_⟩) fun j z s => ?_
  · show (((1 : ℝ) / 2 - 1 / 2) / 2, (0 : ℝ), z) = (0, 0, z)
    simp
  · show ((s : ℝ) - 1 / 2) / 2 < 1
    linarith [s.2.2]
  · show ((0 : ℝ) + (w : ℂ).re, (w : ℂ).im, (1 + (1 / 2 : ℝ)) / 4) = _
    norm_num
  · show 1 ≤ (3 : ℝ) + (z : ℂ).re
    have := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe] at this
    linarith [(abs_le.1 this).1]

/-- The annulus with one full twist whose edge `s = 0` is that of the cylinder. -/
noncomputable def twistedRing (a : Lab) : RibbonTangle Lab where
  source := []
  target := []
  bands := 0
  annuli := 1
  toFun := RibbonModels.twistedRing
  isEmbedding := (RibbonModels.twistedRing.continuous.isClosedEmbedding
    RibbonModels.twistedRing_injective).isEmbedding
  smooth_band b := b.elim0
  smooth_annulus := RibbonModels.twistedRing_smooth
  label _ := a
  slot := Equiv.equivOfIsEmpty (Fin 0 × Bool) (Fin 0 ⊕ Fin 0)
  slot_spec b := b.elim0
  mem_Icc x := by
    have := RibbonModels.twistedRing_height x
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  mem_Ioo x := by
    have := RibbonModels.twistedRing_height x
    exact Or.inl ⟨by linarith [this.1], by linarith [this.2]⟩
  straight := by
    refine ⟨1 / 16, by norm_num, fun b => b.elim0, fun x hx => ?_⟩
    exfalso
    have := RibbonModels.twistedRing_height x
    rcases hx with h | h <;> linarith [this.1, this.2]

/-- Value: the twisted ring and the cylinder have the same colour and the same edge `s = 0`, point
by point. -/
theorem twistedRing_edge (a : Lab) (w : Circle) :
    (twistedRing a).label = (cylinder a).label ∧
      (twistedRing a).toFun (.inr ((⟨0, Nat.zero_lt_one⟩ : Fin 1), w, 0)) =
        (cylinder a).toFun (.inr ((⟨0, Nat.zero_lt_one⟩ : Fin 1), w, 0)) :=
  ⟨rfl, Prod.ext
    (show (1 + (0 : ℝ) * (w : ℂ).re / 8) * (w : ℂ).re = (w : ℂ).re by ring)
    (Prod.ext (show (1 + (0 : ℝ) * (w : ℂ).re / 8) * (w : ℂ).im = (w : ℂ).im by ring)
      (show 1 / 4 + (0 : ℝ) * (w : ℂ).im / 8 = (1 + (0 : ℝ)) / 4 by ring))⟩

/-- Non-example (framing): a ring with one full twist is not isotopic to the cylinder, although
their colours agree and their edges `s = 0` are one directed circle. Isotopy of ribbons is finer
than isotopy of the curves they follow: the two edges of the twisted ring are linked. -/
theorem twistedRing_not_isotopic_cylinder (a : Lab) :
    ¬ (twistedRing a).Isotopic (cylinder a) := by
  rintro ⟨-, -, φ, eb, ea, ρb, ρa, hφ, hinv, -, -, -, -, ha, hann⟩
  obtain ⟨hside, Θ, hΘ, hwind⟩ := hann (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  set ρ := ρa (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  have honto : ∀ w : Circle, ∃ w', ρ (w', 0) = (w, 0) := fun w => by
    have hπ := Real.two_pi_pos
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (f := fun θ => Θ (θ, 0)) hπ.le
      (Continuous.continuousOn (by fun_prop))
      (show toIcoMod hπ (Θ (0, 0)) (Complex.arg w) ∈ Icc (Θ (0, 0)) (Θ (2 * Real.pi, 0)) by
        rw [hwind 0]
        exact Ico_subset_Icc_self (toIcoMod_mem_Ico hπ _ _))
    refine ⟨Circle.exp θ, Prod.ext ?_ (hside _)⟩
    rw [hΘ, show Θ (θ, 0) = _ from hθ]
    conv_rhs => rw [← Circle.exp_arg w]
    exact Circle.periodic_exp.sub_zsmul_eq (toIcoDiv hπ (Θ (0, 0)) (Complex.arg w))
  have hne : ∀ w : Circle, (0 : ℝ) < ((ρ (w, 1)).2 : ℝ) := fun w => by
    refine lt_of_le_of_ne (ρ (w, 1)).2.2.1 fun h => ?_
    obtain ⟨w', hw'⟩ := honto (ρ (w, 1)).1
    have he : ρ (w', 0) = ρ (w, 1) := hw'.trans (Prod.ext rfl (Subtype.ext h))
    exact zero_ne_one (α := I) (congrArg Prod.snd (ρ.injective he))
  obtain ⟨w₀, -, hw₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (show Continuous fun w : Circle => ((ρ (w, 1)).2 : ℝ) by
      have := ρ.continuous
      fun_prop).continuousOn
  obtain ⟨ψ, hψ, hl, hr⟩ := hinv 1
  let e : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ :=
    { toFun := fun p => φ (1, p)
      invFun := ψ
      left_inv := hl
      right_inv := hr
      continuous_toFun := hφ.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hψ.continuous }
  let m : C(Circle, ℝ × ℝ × ℝ) :=
    ⟨fun w => RibbonModels.twistedRing (.inr ((⟨0, Nat.zero_lt_one⟩ : Fin 1), w, 1)), by fun_prop⟩
  refine RibbonModels.meridian_not_separated e (1 / 4) ((1 + ((ρ (w₀, 1)).2 : ℝ)) / 4) (1 / 8)
    (by norm_num) m (fun p hp hz => ?_) (fun w => ?_) fun w => ?_
  · obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = ⟨p.1, p.2.1⟩ :=
      ⟨⟨⟨p.1, p.2.1⟩, by
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
          Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one, ← sq, ← sq, hp]⟩, rfl⟩
    have hpT : p = (twistedRing a).toFun (.inr ((⟨0, Nat.zero_lt_one⟩ : Fin 1), w, 0)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show p.1 = (1 + (0 : ℝ) * (w : ℂ).re / 8) * (w : ℂ).re
        rw [hw]; ring
      · show p.2.1 = (1 + (0 : ℝ) * (w : ℂ).re / 8) * (w : ℂ).im
        rw [hw]; ring
      · show p.2.2 = 1 / 4 + (0 : ℝ) * (w : ℂ).im / 8
        rw [hz]; ring
    refine lt_of_eq_of_lt ((congrArg (fun q => (φ (1, q)).2.2) hpT).trans
      (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (ha _ (w, 0)))) ?_
    show (1 + ((ρ (w, 0)).2 : ℝ)) / 4 < _
    rw [hside, Icc.coe_zero]
    linarith [hne w₀]
  · have hn : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
    have hpos : 0 ≤ 1 + (w : ℂ).re / 8 := by nlinarith [sq_nonneg ((w : ℂ).im)]
    simp only [m, ContinuousMap.coe_mk, RibbonModels.twistedRing, Sum.elim_inr, Icc.coe_one,
      one_mul, mul_pow, ← mul_add, hn, mul_one, Real.sqrt_sq hpos]
    constructor <;> ring
  · refine le_of_le_of_eq ?_
      (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (ha (⟨0, Nat.zero_lt_one⟩ : Fin 1) (w, 1))).symm
    show _ ≤ (1 + ((ρ (w, 1)).2 : ℝ)) / 4
    have := hw₀ (mem_univ w)
    change ((ρ (w₀, 1)).2 : ℝ) ≤ ((ρ (w, 1)).2 : ℝ) at this
    linarith

/-- The tangle with every closed component run through the other way, keeping its edges. -/
noncomputable def reverseAnnuli (T : RibbonTangle Lab) : RibbonTangle Lab where
  source := T.source
  target := T.target
  bands := T.bands
  annuli := T.annuli
  toFun := T.toFun.comp ⟨Sum.map id (Prod.map id (Prod.map Inv.inv id)), by fun_prop⟩
  isEmbedding := T.isEmbedding.comp
    ((Homeomorph.sumCongr (Homeomorph.refl _) ((Homeomorph.refl _).prodCongr
      ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl I)))).isEmbedding)
  smooth_band := T.smooth_band
  smooth_annulus j := by
    obtain ⟨g, hg, hgs, hgi⟩ := T.smooth_annulus j
    refine ⟨fun p => g (-p.1, p.2), hg.comp (by fun_prop), fun θ s => ?_, fun θ s => ?_⟩
    · show g (-θ, (s : ℝ)) = T.toFun (.inr (j, (Circle.exp θ)⁻¹, s))
      rw [hgs, Circle.exp_neg]
    · have hm : HasFDerivAt (fun p : ℝ × ℝ => (-p.1, p.2))
          ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (θ, (s : ℝ)) :=
        hasFDerivAt_fst.neg.prodMk hasFDerivAt_snd
      have hc : HasFDerivAt (fun p : ℝ × ℝ => g (-p.1, p.2)) _ (θ, (s : ℝ)) :=
        HasFDerivAt.comp (g := g) (θ, (s : ℝ))
          ((hg.differentiable (by simp)) (-θ, (s : ℝ))).hasFDerivAt hm
      rw [hc.fderiv]
      intro u v h
      have := hgi (-θ) s h
      change (-u.1, u.2) = (-v.1, v.2) at this
      simp only [Prod.mk.injEq, neg_inj] at this
      exact Prod.ext this.1 this.2
  label := T.label
  slot := T.slot
  slot_spec := T.slot_spec
  mem_Icc x := T.mem_Icc _
  mem_Ioo := by
    rintro (⟨b, t, s⟩ | ⟨j, z, s⟩)
    · exact T.mem_Ioo (.inl (b, t, s))
    · rcases T.mem_Ioo (.inr (j, z⁻¹, s)) with h | ⟨b, e, s', h⟩
      · exact Or.inl h
      · exact absurd h Sum.inr_ne_inl
  straight := by
    obtain ⟨ε, hε, h₁, h₂⟩ := T.straight
    refine ⟨ε, hε, h₁, ?_⟩
    rintro (⟨b, t, s⟩ | ⟨j, z, s⟩) hx
    · exact h₂ (.inl (b, t, s)) hx
    · obtain ⟨b, e, t, s', -, h⟩ := h₂ (.inr (j, z⁻¹, s)) hx
      exact absurd h Sum.inr_ne_inl

/-- Property (direction of closed components): let all bands of `T` lie within distance `1` of the
axis `x = y = 0`, let the axis of the slab run in the bands of `T'`, and let an edge `s = 0` of `T`
run anticlockwise around the axis while those of `T'` run clockwise in the same circle. Then `T`
and `T'` are not isotopic. -/
theorem not_isotopic_of_reversed_ring : ∀ (T T' : RibbonTangle Lab) (j : Fin T.annuli) (c : ℝ),
    (∀ b t s, (T.toFun (.inl (b, t, s))).1 ^ 2 + (T.toFun (.inl (b, t, s))).2.1 ^ 2 < 1) →
    (∀ z ∈ Icc (0 : ℝ) 1, ∃ b t s, T'.toFun (.inl (b, t, s)) = (0, 0, z)) →
    (∀ θ, T.toFun (.inr (j, Circle.exp θ, 0)) = (Real.cos θ, Real.sin θ, c)) →
    (∀ j' θ, T'.toFun (.inr (j', Circle.exp θ, 0)) = (Real.cos θ, -Real.sin θ, c)) →
    ¬ T.Isotopic T' := by
  rintro T T' j c hband haxis hring hring'
    ⟨-, -, φ, eb, ea, ρb, ρa, hφ, hinv, -, ⟨ε, hε, hfix⟩, -, hb, ha, hann⟩
  obtain ⟨hside, Θ, hΘ, hwind⟩ := hann j
  obtain ⟨ψ, -, hl, -⟩ := hinv 1
  refine RibbonModels.anticlockwise_ne_clockwise (fun p => φ (1, p))
    (hφ.continuous.comp (continuous_const.prodMk continuous_id)) c (fun θ => Θ (θ, 0))
    (by fun_prop) (hwind 0) (fun p hp h1 h2 => ?_)
    (fun θ => hfix 1 _ (Or.inl (lt_trans (by norm_num : (-1 : ℝ) < 0) hε))) fun θ => ?_
  · by_cases hz : (φ (1, p)).2.2 ∈ Icc (0 : ℝ) 1
    · obtain ⟨b, t, s, hq⟩ := haxis _ hz
      have hb' := hb (eb.symm b) ((ρb (eb.symm b)).symm (t, s))
      rw [Homeomorph.apply_symm_apply, Equiv.apply_symm_apply, hq] at hb'
      have hp' : p = T.toFun (.inl (eb.symm b, (ρb (eb.symm b)).symm (t, s))) := by
        rw [← hl p, ← hl (T.toFun _), hb']
        exact congrArg ψ (Prod.ext h1 (Prod.ext h2 rfl))
      have := hband (eb.symm b) ((ρb (eb.symm b)).symm (t, s)).1
        ((ρb (eb.symm b)).symm (t, s)).2
      rw [Prod.mk.eta, ← hp'] at this
      exact absurd this (not_lt.2 hp.ge)
    · have hq : φ (1, φ (1, p)) = φ (1, p) := hfix 1 _ (by
        rcases not_and_or.1 hz with h | h <;> [left; right] <;> linarith [not_le.1 h])
      have hfp : φ (1, p) = p := by rw [← hl (φ (1, p)), hq, hl]
      rw [hfp] at h1 h2
      rw [h1, h2] at hp
      norm_num at hp
  · show φ (1, (Real.cos θ, Real.sin θ, c)) = _
    rw [← hring θ, ha j (Circle.exp θ, 0)]
    have e : ρa j (Circle.exp θ, 0) = (Circle.exp (Θ (θ, 0)), 0) :=
      Prod.ext (hΘ θ 0) (hside _)
    rw [e]
    exact hring' _ _

/-- Non-example: a ring around a strand, run through anticlockwise, is not isotopic to the same
ring run through clockwise, although the two have the same points and colours. -/
theorem reversed_ring_not_isotopic (a : Lab) :
    ¬ (strandRing a 0 (Or.inl rfl)).Isotopic (reverseAnnuli (strandRing a 0 (Or.inl rfl))) := by
  refine not_isotopic_of_reversed_ring _ _ (0 : Fin 1) (1 / 4) (fun b t s => ?_)
    (fun z hz => ⟨(0 : Fin 1), ⟨z, hz⟩, mid, ?_⟩) (fun θ => ?_) fun j θ => ?_
  · show (((s : ℝ) - 1 / 2) / 2) ^ 2 + (0 : ℝ) ^ 2 < 1
    nlinarith [s.2.1, s.2.2]
  · show (((1 : ℝ) / 2 - 1 / 2) / 2, (0 : ℝ), z) = (0, 0, z)
    simp
  · show ((0 : ℝ) + (Circle.exp θ : ℂ).re, (Circle.exp θ : ℂ).im, (1 + (0 : ℝ)) / 4) = _
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · show ((0 : ℝ) + (((Circle.exp θ)⁻¹ : Circle) : ℂ).re, (((Circle.exp θ)⁻¹ : Circle) : ℂ).im,
      (1 + (0 : ℝ)) / 4) = _
    rw [← Circle.exp_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp

/-- Property: the tensor product is well defined on the two factors: any two juxtapositions of
`T₁` and `T₂` that go between the joined words are isotopic, whatever placings and wall are used. -/
theorem isotopic_of_isJuxtaposition : ∀ T₁ T₂ T T' : RibbonTangle Lab,
    T.source = T₁.source ++ T₂.source → T.target = T₁.target ++ T₂.target →
    T'.source = T₁.source ++ T₂.source → T'.target = T₁.target ++ T₂.target →
    T₁.IsJuxtaposition T₂ T → T₁.IsJuxtaposition T₂ T' → T.Isotopic T' :=
  fun _ _ _ _ => IsJuxtaposition.isotopic

/-- Property: the product is well defined on isotopy classes: products of isotopic factors are
isotopic. -/
theorem isotopic_of_isStacking_isotopic : ∀ T₁ T₁' T₂ T₂' T T' : RibbonTangle Lab,
    T₁.Isotopic T₁' → T₂.Isotopic T₂' → T.source = T₁.source → T.target = T₂.target →
    T'.source = T₁'.source → T'.target = T₂'.target →
    T₁.IsStacking T₂ T → T₁'.IsStacking T₂' T' → T.Isotopic T' :=
  fun _ _ _ _ _ _ => IsStacking.isotopic_of_isotopic

/-- Property: the product is associative up to isotopy. -/
theorem isotopic_of_isStacking_assoc : ∀ T₁ T₂ T₃ T₁₂ T₂₃ L R : RibbonTangle Lab,
    T₁₂.source = T₁.source → T₁₂.target = T₂.target → T₂₃.source = T₂.source →
    T₂₃.target = T₃.target → L.source = T₁.source → L.target = T₃.target →
    R.source = T₁.source → R.target = T₃.target →
    T₁.IsStacking T₂ T₁₂ → T₁₂.IsStacking T₃ L → T₂.IsStacking T₃ T₂₃ → T₁.IsStacking T₂₃ R →
    L.Isotopic R :=
  fun _ _ _ _ _ _ _ => IsStacking.assoc

/-- Property: the vertical tangle is a left unit too. -/
theorem isStacking_vertical_left_unit : ∀ T : RibbonTangle Lab, ∃ S : RibbonTangle Lab,
    (verticalOn T.source).IsStacking T S ∧ S.Isotopic T := by
  intro T
  obtain ⟨S, hs, ht, h⟩ := exists_isStacking (verticalOn T.source) T rfl
  exact ⟨S, h, isStacking_vertical_left (verticalOn T.source) T S rfl rfl rfl
    (fun b t s => ⟨rfl, rfl⟩) hs ht h⟩

open CategoryTheory in
/-- The category `Tang`: words are the objects, isotopy classes of tangles the morphisms; a
product gives the composite and the vertical tangle the identity. -/
theorem tangleCategory_comp_and_id (x y z : TangObj Lab)
    (T₁ : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (T₂ : {T : RibbonTangle Lab // T.source = y ∧ T.target = z})
    (T : {T : RibbonTangle Lab // T.source = x ∧ T.target = z}) :
    (T₁.1.IsStacking T₂.1 T.1 →
      CategoryStruct.comp (X := x) (Y := y) (Z := z) (TangHom.mk T₁) (TangHom.mk T₂) =
        TangHom.mk T) ∧
      𝟙 x = TangHom.mk (verticalAt x) := by
  refine ⟨fun h => Quot.sound ?_, rfl⟩
  exact isotopic_of_isStacking (isStacking_stackOn T₁ T₂) h 
    ((stackOn T₁ T₂).2.1.trans T.2.1.symm) ((stackOn T₁ T₂).2.2.trans T.2.2.symm)

end RibbonTangleSanity
