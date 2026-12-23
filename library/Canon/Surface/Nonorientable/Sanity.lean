/-
Tests of closed non-orientable surfaces of given genus.
-/
import Canon.Surface.Nonorientable
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.Surface.ClosedTypes.FoldedSphere
import Canon.Lemmas.Surface.ClosedTypesUnique
import Mathlib.Logic.Relation

/-!
# Tests of closed non-orientable surfaces

The polygon models themselves, the projective plane as the 2-sphere or the disc with antipodal
points identified, the sphere with `g` crosscaps, that is the connected sum of `g` projective
planes, the Klein bottle's pairing `a a b b` of sides, and non-examples.  The surface of a
genus is unique up to homeomorphism and determines the genus; it is compact, path connected, has
first cohomology of rank `g - 1` and is no orientable closed surface.
-/

namespace Surface.NonorientableTests

open Real Relation Metric

noncomputable section

/-- The closed unit disc. -/
abbrev D2 : Set ℂ := Metric.closedBall 0 1

/-- The point of angle `t` on the boundary of the disc. -/
def edge (t : ℝ) : D2 :=
  ⟨(Circle.exp t : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩

theorem re_im_exp (t : ℝ) :
    (Circle.exp t : ℂ).re = cos t ∧ (Circle.exp t : ℂ).im = sin t := by
  rw [Circle.coe_exp]
  exact ⟨Complex.exp_ofReal_mul_I_re t, Complex.exp_ofReal_mul_I_im t⟩

/-- For every positive genus the polygon model is a surface of that genus. -/
theorem polygon_model {g : ℕ} (hg : 0 < g) :
    IsNonorientableOfGenus (Quotient (EqvGen.setoid (CrosscapRel g))) g :=
  ⟨hg, Quotient.mk _, isQuotientMap_quotient_mk', fun _ _ => Quotient.eq⟩

/-- The notion is a topological invariant. -/
theorem of_homeomorph {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T)
    {g : ℕ} (h : IsNonorientableOfGenus S g) : IsNonorientableOfGenus T g := by
  obtain ⟨hg, f, hf, hf'⟩ := h
  exact ⟨hg, e ∘ f, e.isQuotientMap.comp hf, fun z w => e.injective.eq_iff.trans (hf' z w)⟩

/-- The genus of a non-orientable surface is not zero. -/
theorem not_genus_zero (S : Type*) [TopologicalSpace S] : ¬IsNonorientableOfGenus S 0 :=
  fun h => lt_irrefl 0 h.1

/-- One crosscap gives the projective plane: the disc with antipodal boundary points
identified. -/
theorem genus_one_antipodal (z w : D2) :
    EqvGen (CrosscapRel 1) z w ↔ z = w ∨ ‖(z : ℂ)‖ = 1 ∧ (w : ℂ) = -(z : ℂ) := by
  constructor
  · intro h
    induction h with
    | rel z w h =>
      obtain ⟨j, s, hs, hz, hw⟩ := h
      refine Or.inr ⟨by rw [hz, Circle.norm_coe], ?_⟩
      rw [hz, hw, Subsingleton.elim j 0]
      simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, div_one,
        Circle.coe_exp]
      push_cast
      rw [show (π : ℂ) * (1 + s) * Complex.I = π * Complex.I + π * s * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    | refl z => exact Or.inl rfl
    | symm z w _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨by rw [h2, norm_neg, h1], by rw [h2, neg_neg]⟩
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨h1, h2⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl (Subtype.ext (by rw [h4, h2, neg_neg]))
  · rintro (rfl | ⟨h1, h2⟩)
    · exact .refl _
    · obtain ⟨t, ht⟩ := Circle.exp_surjective (⟨(z : ℂ), by simp [Submonoid.unitSphere, h1]⟩)
      obtain ⟨n, hn⟩ : ∃ n : ℤ, t - 2 * π * n ∈ Set.Ico (0 : ℝ) (2 * π) :=
        ⟨⌊t / (2 * π)⌋, by
          have h2π : (0 : ℝ) < 2 * π := by positivity
          have hlo := Int.floor_le (t / (2 * π))
          have hhi := Int.lt_floor_add_one (t / (2 * π))
          rw [le_div_iff₀ h2π] at hlo
          rw [div_lt_iff₀ h2π] at hhi
          constructor <;> nlinarith⟩
      set a := t - 2 * π * n with ha
      have hza : (z : ℂ) = (Circle.exp a : ℂ) := by
        rw [show a = t + (-n : ℤ) * (2 * π) by push_cast; rw [ha]; ring,
          Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, ht]
      rcases le_or_gt a π with hle | hgt
      · refine .rel _ _ ⟨0, a / π, ⟨by have := hn.1; positivity,
          (div_le_one pi_pos).2 hle⟩, ?_, ?_⟩
        · simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, div_one]
          rw [hza, mul_div_cancel₀ _ pi_ne_zero]
        · simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, div_one]
          rw [show π * (1 + a / π) = a + π by field_simp; ring, h2, hza, Circle.exp_add]
          simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      · have hapi : (Circle.exp (a - π) : ℂ) = -(z : ℂ) := by
          rw [Circle.exp_sub, hza]
          simp [Circle.coe_div, Circle.coe_exp, Complex.exp_pi_mul_I, div_neg]
        refine .symm _ _ (.rel _ _ ⟨0, (a - π) / π, ⟨div_nonneg (by linarith) pi_pos.le,
          (div_le_one pi_pos).2 (by linarith [hn.2])⟩, ?_, ?_⟩)
        · simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, div_one]
          rw [mul_div_cancel₀ _ pi_ne_zero, hapi, h2]
        · simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, div_one]
          rw [show π * (1 + (a - π) / π) = a by field_simp; ring, hza]

/-- On the Klein bottle the first side is glued to the second, running the same way. -/
theorem genus_two_first_pair :
    EqvGen (CrosscapRel 2) (edge (π / 4)) (edge (3 * π / 4)) ∧
      EqvGen (CrosscapRel 2) (edge 0) (edge (π / 2)) := by
  constructor
  · refine .rel _ _ ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
      · simp [edge]; ring_nf
  · refine .rel _ _ ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩ <;> simp [edge]

/-- The first side is glued to the second, and the third to the fourth, at their midpoints. -/
theorem genus_two_midpoints (z w : Metric.closedBall (0 : ℂ) 1) :
    ((z : ℂ) = Circle.exp (π / 4) ∧ (w : ℂ) = Circle.exp (3 * π / 4) ∨
      (z : ℂ) = Circle.exp (5 * π / 4) ∧ (w : ℂ) = Circle.exp (7 * π / 4)) →
    EqvGen (CrosscapRel 2) z w := by
  rintro (⟨hz, hw⟩ | ⟨hz, hw⟩)
  · refine .rel _ _ ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · simp [hz]; ring_nf
    · simp [hw]; ring_nf
  · refine .rel _ _ ⟨1, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · simp [hz]; ring_nf
    · simp [hw]; ring_nf

/-- One crosscap gives a surface. -/
theorem exists_genus_one :
    IsNonorientableOfGenus (Quotient (EqvGen.setoid (CrosscapRel 1))) 1 :=
  polygon_model one_pos

/-- The first side is not glued to the third, as it would be for the word `a b a b`. -/
theorem genus_two_not_third :
    ¬EqvGen (CrosscapRel 2) (edge (π / 4)) (edge (5 * π / 4)) := by
  intro h
  have key : ∀ z w : D2, EqvGen (CrosscapRel 2) z w →
      |(z : ℂ).re| * (z : ℂ).im = |(w : ℂ).re| * (w : ℂ).im := by
    intro z w h
    induction h with
    | rel z w h =>
      obtain ⟨j, s, hs, hz, hw⟩ := h
      rw [hz, hw, (re_im_exp _).1, (re_im_exp _).2, (re_im_exp _).1, (re_im_exp _).2]
      set a := π * s / 2 with ha
      have ha0 : 0 ≤ a := by have := hs.1; positivity
      have ha1 : a ≤ π / 2 := by
        rw [ha]; have := mul_le_mul_of_nonneg_left hs.2 pi_pos.le; linarith
      have hc : 0 ≤ cos a := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ha1⟩
      have hsn : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [pi_pos])
      fin_cases j
      · rw [show π * (2 * ((0 : ℕ) : ℝ) + s) / (2 : ℕ) = a by push_cast; rw [ha]; ring,
          show π * (2 * ((0 : ℕ) : ℝ) + 1 + s) / (2 : ℕ) = a + π / 2 by push_cast; rw [ha]; ring,
          cos_add_pi_div_two, sin_add_pi_div_two, abs_neg, abs_of_nonneg hc, abs_of_nonneg hsn]
        ring
      · rw [show π * (2 * ((1 : ℕ) : ℝ) + s) / (2 : ℕ) = a + π by push_cast; rw [ha]; ring,
          show π * (2 * ((1 : ℕ) : ℝ) + 1 + s) / (2 : ℕ) = a + π / 2 + π by
            push_cast; rw [ha]; ring,
          cos_add_pi, sin_add_pi, cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two,
          neg_neg, abs_neg, abs_of_nonneg hc, abs_of_nonneg hsn]
        ring
    | refl z => rfl
    | symm z w _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h1 := key _ _ h
  simp only [edge, re_im_exp] at h1
  rw [show 5 * π / 4 = π / 4 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_four,
    sin_pi_div_four, abs_neg, abs_of_nonneg (by positivity)] at h1
  nlinarith [Real.sqrt_pos.2 two_pos]

/-- Interior points of the polygon are identified with no other point, so a one-point space is
no non-orientable surface. -/
theorem not_subsingleton (S : Type*) [TopologicalSpace S] [Subsingleton S] (g : ℕ) :
    ¬IsNonorientableOfGenus S g := by
  rintro ⟨-, f, -, hf⟩
  have key : ∀ z w : D2, EqvGen (CrosscapRel g) z w → z = w ∨ ‖(z : ℂ)‖ = 1 ∧ ‖(w : ℂ)‖ = 1 := by
    intro z w h
    induction h with
    | rel z w h =>
      obtain ⟨j, s, -, hz, hw⟩ := h
      exact Or.inr ⟨by rw [hz, Circle.norm_coe], by rw [hw, Circle.norm_coe]⟩
    | refl z => exact Or.inl rfl
    | symm z w _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1⟩
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨h1, h2⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩
  rcases key ⟨0, by simp⟩ ⟨1, by simp⟩ ((hf _ _).1 (Subsingleton.elim _ _)) with h | ⟨h, -⟩
  · simp [Subtype.ext_iff] at h
  · simp at h

/-- A space is a non-orientable surface of genus `g ≥ 1` exactly when it is homeomorphic to the
polygon model. -/
theorem iff_homeomorph_model {S : Type*} [TopologicalSpace S] {g : ℕ} (hg : 0 < g) :
    IsNonorientableOfGenus S g ↔
      Nonempty (S ≃ₜ Quotient (EqvGen.setoid (CrosscapRel g))) :=
  ⟨fun h => h.nonempty_homeomorph (polygon_model hg),
    fun ⟨e⟩ => (polygon_model hg).of_homeomorph e.symm⟩

/-- The number of crosscaps is determined by the space. -/
theorem genus_eq {S : Type*} [TopologicalSpace S] {g g' : ℕ} (h : IsNonorientableOfGenus S g)
    (h' : IsNonorientableOfGenus S g') : g = g' :=
  h.genus_unique h'

/-- Non-orientable surfaces are compact. -/
theorem compactSpace {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsNonorientableOfGenus S g) : CompactSpace S := by
  obtain ⟨-, f, hf, -⟩ := h
  have : CompactSpace D2 := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact hf.surjective.compactSpace hf.continuous

/-- Non-orientable surfaces are path connected. -/
theorem pathConnectedSpace {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsNonorientableOfGenus S g) : PathConnectedSpace S := by
  obtain ⟨-, f, hf, -⟩ := h
  have : PathConnectedSpace D2 := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall 0 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  exact hf.surjective.pathConnectedSpace hf.continuous

/-- The rank of the first cohomology `[S, S¹]` is `g - 1`: `0` for the projective plane, `1` for
the Klein bottle. -/
theorem finrank_H1 {S : Type*} [TopologicalSpace S] {g : ℕ} (h : IsNonorientableOfGenus S g) :
    Module.finrank ℤ (Bruschlinsky.H1 S) = g - 1 := by
  have := h.finrank_H1
  omega

/-- No non-orientable surface is an orientable closed surface. -/
theorem not_isOfType {S : Type*} [TopologicalSpace S] {g : ℕ} (h : IsNonorientableOfGenus S g)
    (k : ℕ) : ¬ IsOfType S k 0 0 :=
  h.not_isOfType k

/-- The plane, which is not compact, is no non-orientable surface. -/
theorem not_complex (g : ℕ) : ¬ IsNonorientableOfGenus ℂ g := fun h =>
  not_compactSpace_iff.2 inferInstance (compactSpace h)

/-- The upper hemisphere over the disc. -/
def hemisphere (z : D2) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[(z : ℂ).re, (z : ℂ).im, √(1 - ‖(z : ℂ)‖ ^ 2)], by
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h0 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
    have h2 : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp [Real.sq_sqrt h0]
    linarith⟩

/-- The 2-sphere with antipodal points identified is the projective plane, the surface of
genus one. -/
theorem projectivePlane_antipodal {Y : Type*} [TopologicalSpace Y]
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hq : Topology.IsQuotientMap q)
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x) : IsNonorientableOfGenus Y 1 := by
  have : CompactSpace D2 := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hh : Continuous hemisphere := by
    unfold hemisphere
    fun_prop
  have hlow : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ z, hemisphere z = x ∨ hemisphere z = -x := by
    intro x
    have hx : (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 = 1 := by
      have := mem_sphere_zero_iff_norm.1 x.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
      simpa using this
    have key : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → (⟨a, b⟩ : ℂ) ∈ D2 := fun a b h => by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_mk]
      linarith
    rcases le_total 0 (x.1 2) with h | h
    · refine ⟨⟨⟨x.1 0, x.1 1⟩, key _ _ (by nlinarith)⟩, Or.inl (Subtype.ext ?_)⟩
      ext i
      fin_cases i <;> simp [hemisphere, Complex.sq_norm, Complex.normSq_mk]
      rw [show 1 - (x.1 0 * x.1 0 + x.1 1 * x.1 1) = (x.1 2) ^ 2 by linarith, Real.sqrt_sq h]
    · refine ⟨⟨⟨-x.1 0, -x.1 1⟩, key _ _ (by nlinarith)⟩, Or.inr (Subtype.ext ?_)⟩
      ext i
      fin_cases i <;> simp [hemisphere, Complex.sq_norm, Complex.normSq_mk]
      rw [show 1 - (x.1 0 * x.1 0 + x.1 1 * x.1 1) = (-(x.1 2)) ^ 2 by linarith,
        Real.sqrt_sq (by linarith)]
  have hsurj : ∀ y, ∃ z, q (hemisphere z) = y := fun y => by
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨z, h | h⟩ := hlow x <;> refine ⟨z, ?_⟩
    · rw [h]
    · exact (hfib _ _).2 (Or.inr (by rw [h, neg_neg]))
  refine ⟨one_pos, q ∘ hemisphere, ?_, fun z w => ?_⟩
  · refine Topology.isQuotientMap_iff_isClosed.2 ⟨hsurj, fun C => ⟨fun hC => hC.preimage
      (hq.continuous.comp hh), fun hC => hq.isClosed_preimage.1 ?_⟩⟩
    have hK := (hC.isCompact.image hh).isClosed
    have : q ⁻¹' C = hemisphere '' ((q ∘ hemisphere) ⁻¹' C) ∪
        (fun x => -x) ⁻¹' (hemisphere '' ((q ∘ hemisphere) ⁻¹' C)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, h | h⟩ := hlow x
        · exact Or.inl ⟨z, by simpa [h] using hx, h⟩
        · refine Or.inr ⟨z, ?_, h⟩
          have : q (hemisphere z) = q x := (hfib _ _).2 (Or.inr (by rw [h, neg_neg]))
          simpa [this] using hx
      · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, hzx⟩)
        · exact hz
        · have : q (hemisphere z) = q x := (hfib _ _).2 (Or.inr (by rw [hzx, neg_neg]))
          simpa [this] using hz
    rw [this]
    exact hK.union (hK.preimage continuous_neg)
  · rw [genus_one_antipodal, Function.comp_apply, Function.comp_apply, hfib]
    constructor
    · rintro (h | h)
      · have h0 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (v : EuclideanSpace ℝ (Fin 3)) 0) h
        have h1 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (v : EuclideanSpace ℝ (Fin 3)) 1) h
        simp [hemisphere] at h0 h1
        exact Or.inl (Subtype.ext (Complex.ext h0.symm h1.symm))
      · have h0 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (v : EuclideanSpace ℝ (Fin 3)) 0) h
        have h1 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (v : EuclideanSpace ℝ (Fin 3)) 1) h
        have h2 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (v : EuclideanSpace ℝ (Fin 3)) 2) h
        simp [hemisphere] at h0 h1 h2
        have hz : ‖(z : ℂ)‖ = 1 := by
          have hle : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
          have ha := Real.sqrt_nonneg (1 - ‖(z : ℂ)‖ ^ 2)
          have hb := Real.sqrt_nonneg (1 - ‖(w : ℂ)‖ ^ 2)
          have := Real.sqrt_eq_zero'.1 (show √(1 - ‖(z : ℂ)‖ ^ 2) = 0 by linarith)
          nlinarith [norm_nonneg (z : ℂ)]
        exact Or.inr ⟨hz, Complex.ext (by simpa using h0) (by simpa using h1)⟩
    · rintro (rfl | ⟨h, hw⟩)
      · exact Or.inl rfl
      · refine Or.inr (Subtype.ext ?_)
        ext i
        fin_cases i <;> simp [hemisphere, hw, h]

/-- A sphere with `g` crosscaps, that is with `g` holes folded antipodally, is the non-orientable
surface of genus `g`: the connected sum of `g` projective planes, for `g = 2` two Möbius bands
glued along their boundary. -/
theorem sphere_with_crosscaps {g : ℕ} (hg : 0 < g) :
    (∀ (X : Type) [TopologicalSpace X] [T2Space X], IsClosedGluing X 0 g 0 →
      IsNonorientableOfGenus X g) ∧
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X),
      IsClosedGluing X 0 g 0 ∧ IsNonorientableOfGenus X g :=
  ⟨fun _ _ _ h => h.isNonorientableOfGenus hg, FoldedSphere.exists_model hg⟩

end

end Surface.NonorientableTests
