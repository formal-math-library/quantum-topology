/-
Tests for hyperelliptic curves.
-/
import Canon.Geometry.Manifold.RiemannSurface.PeriodMatrix
import Canon.Lemmas.Links2.Hyperelliptic.Genus
import Canon.Published2.Hyperelliptic.Curve

/-!
# Tests for `Published2.Hyperelliptic.Curve`

The curve is compact and connected, with one or two points over `x = ∞`.  It has an involution with
`2 g + 2` fixed points, and its genus is `g`.
-/

namespace Published2.Hyperelliptic.Curve

open Polynomial Set Topology Manifold

variable {g : ℕ} (E : Equation g)

/-- The equation `y ^ 2 = x ^ 3 - x` has genus one. -/
theorem exists_equation_one : ∃ E : Equation 1, E.1 = X ^ 3 - X := by
  refine ⟨⟨X ^ 3 - X, separable_iff.2 fun a => ?_, .inl (by compute_degree!)⟩, rfl⟩
  by_contra! h
  have h₁ : a ^ 3 - a = 0 := by simpa using h.1
  have h₂ : (2 + 1) * a ^ 2 - 1 = 0 := by simpa using h.2
  have h₃ : (2 : ℂ) = 0 := by linear_combination (-9 * a) * h₁ + (3 * a ^ 2 - 2) * h₂
  exact two_ne_zero h₃

/-- A polynomial with a multiple root is not allowed. -/
theorem not_exists_equation (q : ℂ[X]) (a : ℂ) :
    ¬ ∃ E : Equation g, E.1 = (X - C a) ^ 2 * q := by
  rintro ⟨E, hE⟩
  have h := separable_iff.1 E.2.1 a
  rw [hE] at h
  simp [derivative_mul, derivative_pow] at h

/-- The curve is compact. -/
theorem compactSpace : CompactSpace (Curve E) :=
  compactSpace_curve E

/-- It is connected. -/
theorem connectedSpace : ConnectedSpace (Curve E) :=
  connectedSpace_curve E

/-- The coordinates `x` and `y` are holomorphic functions on the affine curve. -/
theorem exists_mdifferentiableOn : ∃ x y : Curve E → ℂ,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) x (range (ofAffine E)) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) y (range (ofAffine E)) ∧
        ∀ z, (x (ofAffine E z), y (ofAffine E z)) = z.1 := by
  obtain ⟨x, y, u, v, h, hxy, -⟩ := exists_isModel_curve E
  exact ⟨x, y, h.affine.mdifferentiableOn_x, h.affine.mdifferentiableOn_y, hxy⟩

open TopologicalRecursion in
/-- Its genus is `g`: the space of holomorphic differentials has a basis of `g` elements. -/
theorem exists_basis : ∃ η : Fin g → Curve E → ℂ, (∀ i, IsHolomorphicForm (η i)) ∧
    ∀ f, IsHolomorphicForm f → ∃! c : Fin g → ℂ, f = ∑ i, c i • η i := by
  obtain ⟨x, y, u, v, h, -⟩ := exists_isModel_curve E
  exact h.exists_basis

/-- The value at zero of the polynomial at infinity is zero for odd degree only. -/
theorem eval_zero_atInfinity : E.atInfinity.1.eval 0 = 0 ↔ E.1.natDegree = 2 * g + 1 := by
  rw [← coeff_zero_eq_eval_zero]
  change (E.1.reflect (2 * g + 2)).coeff 0 = 0 ↔ _
  rw [coeff_reflect, revAt_zero]
  constructor
  · intro h
    refine E.2.2.resolve_right fun h' => E.2.1.ne_zero (leadingCoeff_eq_zero.1 ?_)
    rwa [leadingCoeff, h']
  · exact fun h => coeff_eq_zero_of_natDegree_lt (by omega)

/-- A point that is not on the affine curve is a point at infinity with `u = 0`. -/
theorem compl_range_ofAffine : (range (ofAffine E))ᶜ = ofInfinity E '' {w | w.1.1 = 0} := by
  ext c
  constructor
  · intro hc
    obtain ⟨w, rfl⟩ := (ofAffine_or_ofInfinity E c).resolve_left hc
    refine ⟨w, not_not.1 fun h => hc ?_, rfl⟩
    exact ⟨⟨_, change_mem' E w.2 h⟩, ((ofInfinity_eq_ofAffine_iff E w _).2 ⟨h, rfl⟩).symm⟩
  · rintro ⟨w, hw, rfl⟩ ⟨z, hz⟩
    exact ((ofInfinity_eq_ofAffine_iff E w z).1 hz.symm).1 hw

/-- There is one point over `x = ∞` if the degree of `p` is odd, and there are two if it is even. -/
theorem ncard_compl_range :
    (range (ofAffine E))ᶜ.ncard = if E.1.natDegree = 2 * g + 1 then 1 else 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (E.atInfinity.1.eval 0) two_pos
  have h₁ : (fun w : affineCurve E.atInfinity.1 => w.1.2) '' {w | w.1.1 = 0} = {s, -s} := by
    ext t
    rw [mem_insert_iff, mem_singleton_iff, ← sq_eq_sq_iff_eq_or_eq_neg, hs]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (show w.1.2 ^ 2 = _ from w.2).trans (by rw [show w.1.1 = 0 from hw])
    · exact fun h => ⟨⟨(0, t), h⟩, rfl, rfl⟩
  have h₂ : InjOn (fun w : affineCurve E.atInfinity.1 => w.1.2) {w | w.1.1 = 0} :=
    fun w hw w' hw' h => Subtype.ext (Prod.ext (hw.trans hw'.symm) h)
  rw [compl_range_ofAffine, ncard_image_of_injective _ (ofInfinity_injective E), ← h₂.ncard_image,
    h₁]
  split_ifs with h
  · rw [(eval_zero_atInfinity E).2 h, pow_eq_zero_iff two_ne_zero] at hs
    simp [hs]
  · rw [ncard_pair]
    intro hs'
    refine h ((eval_zero_atInfinity E).1 ?_)
    rw [← hs, self_eq_neg.1 hs', zero_pow two_ne_zero]

/-- The hyperelliptic involution `(x, y) ↦ (x, -y)` has `2 g + 2` fixed points. -/
theorem exists_involution : ∃ e : RiemannSurface.Biholomorph (Curve E) (Curve E),
    (∀ z, e.toEquiv (e.toEquiv z) = z) ∧ (∀ z w : affineCurve E.1, w.1 = (z.1.1, -z.1.2) →
      e.toEquiv (ofAffine E z) = ofAffine E w) ∧ {z | e.toEquiv z = z}.ncard = 2 * g + 2 := by
  obtain ⟨x, y, u, v, h, hx, hu⟩ := exists_isModel_curve E
  obtain ⟨e, he, he'⟩ := h.neg.exists_biholomorph
  have h₁ (z w : affineCurve E.1) (hw : w.1 = (z.1.1, -z.1.2)) :
      e.toEquiv (ofAffine E z) = ofAffine E w := by
    rw [he _ (mem_range_self z)]
    refine congrArg _ (Subtype.ext ?_)
    rw [hw, ← hx z]
    rfl
  have h₂ (z w : affineCurve E.atInfinity.1) (hw : w.1 = (z.1.1, -z.1.2)) :
      e.toEquiv (ofInfinity E z) = ofInfinity E w := by
    rw [he' _ (mem_range_self z)]
    refine congrArg _ (Subtype.ext ?_)
    rw [hw, ← hu z]
    rfl
  have hm {p : ℂ[X]} (z : affineCurve p) : (z.1.1, -z.1.2) ∈ affineCurve p := (neg_sq _).trans z.2
  refine ⟨e, fun c => ?_, h₁, ?_⟩
  · rcases ofAffine_or_ofInfinity E c with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · rw [h₁ z ⟨_, hm z⟩ rfl, h₁ _ z (by simp)]
    · rw [h₂ w ⟨_, hm w⟩ rfl, h₂ _ w (by simp)]
  have h₃ : {z | e.toEquiv z = z} =
      ofAffine E '' {z | z.1.2 = 0} ∪ ofInfinity E '' {w | w.1 = (0, 0)} := by
    ext c
    constructor
    · intro hc
      rcases ofAffine_or_ofInfinity E c with ⟨z, rfl⟩ | ⟨w, rfl⟩
      · have h₄ := ofAffine_injective E ((h₁ z ⟨_, hm z⟩ rfl).symm.trans hc)
        exact .inl ⟨z, neg_eq_self.1 (congrArg (fun z => z.1.2) h₄), rfl⟩
      · have h₄ := ofInfinity_injective E ((h₂ w ⟨_, hm w⟩ rfl).symm.trans hc)
        have h₅ : w.1.2 = 0 := neg_eq_self.1 (congrArg (fun z => z.1.2) h₄)
        by_cases h₆ : w.1.1 = 0
        · exact .inr ⟨w, Prod.ext h₆ h₅, rfl⟩
        · refine .inl ⟨⟨_, change_mem' E w.2 h₆⟩, ?_,
            ((ofInfinity_eq_ofAffine_iff E w _).2 ⟨h₆, rfl⟩).symm⟩
          change w.1.2 / _ = 0
          rw [h₅, zero_div]
    · rintro (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact h₁ z z (Prod.ext rfl (by rw [show z.1.2 = 0 from hz, neg_zero]))
      · exact h₂ w w (by rw [show w.1 = (0, 0) from hw, neg_zero])
  have h₄ : (fun z : affineCurve E.1 => z.1.1) '' {z | z.1.2 = 0} = E.1.rootSet ℂ := by
    ext a
    rw [mem_rootSet_of_ne E.2.1.ne_zero, coe_aeval_eq_eval]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (show z.1.2 ^ 2 = _ from z.2).symm.trans (by
        rw [show z.1.2 = 0 from hz, zero_pow two_ne_zero])
    · exact fun h => ⟨⟨(a, 0), (zero_pow two_ne_zero).trans h.symm⟩, rfl, rfl⟩
  have h₅ : InjOn (fun z : affineCurve E.1 => z.1.1) {z | z.1.2 = 0} :=
    fun z hz z' hz' h => Subtype.ext (Prod.ext h (hz.trans hz'.symm))
  have h₆ : (ofAffine E '' {z | z.1.2 = 0}).ncard = E.1.natDegree := by
    rw [ncard_image_of_injective _ (ofAffine_injective E), ← h₅.ncard_image, h₄,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_rootSet_eq_natDegree E.2.1
        (IsAlgClosed.splits _)]
  rw [h₃]
  rcases E.2.2 with h | h
  · have h₇ := (eval_zero_atInfinity E).2 h
    have h₈ : {w : affineCurve E.atInfinity.1 | w.1 = (0, 0)} =
        {⟨(0, 0), (zero_pow two_ne_zero).trans h₇.symm⟩} := by
      ext w
      simp [Subtype.ext_iff]
    rw [h₈, image_singleton, union_singleton, ncard_insert_of_notMem ?_
      (finite_of_ncard_ne_zero (by omega)), h₆, h]
    rintro ⟨z, -, hz⟩
    exact ((ofInfinity_eq_ofAffine_iff E _ z).1 hz.symm).1 rfl
  · have h₈ : {w : affineCurve E.atInfinity.1 | w.1 = (0, 0)} = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      have h₉ : E.atInfinity.1.eval 0 = 0 := by
        have := w.2
        rw [show w.1 = (0, 0) from hw] at this
        exact this.symm.trans (zero_pow two_ne_zero)
      have := (eval_zero_atInfinity E).1 h₉
      omega
    rw [h₈, image_empty, union_empty, h₆, h]

open RiemannSurface in
/-- For even degree the underlying space of the curve is the one that was defined before. -/
theorem exists_homeomorph (zs : Fin (2 * (g + 1)) ↪ ℂ) (hE : E.1 = ∏ i, (X - C (zs i))) :
    ∃ e : Curve E ≃ₜ CompactHyperellipticCurve zs, ∀ z w, z.1 = w.1 →
      e (ofAffine E z) = CompactHyperellipticCurve.ofAffine zs w := by
  have h₁ : affineCurve E.1 = hyperellipticCurve zs := by
    ext z
    simp [affineCurve, hyperellipticCurve, hE, eval_prod]
  have h₂ : affineCurve E.atInfinity.1 = hyperellipticCurveAtInfinity zs := by
    ext w
    suffices h : E.atInfinity.1.eval w.1 = ∏ i, (1 - zs i * w.1) by
      simp [affineCurve, hyperellipticCurveAtInfinity, h]
    change (E.1.reflect (2 * g + 2)).eval w.1 = _
    rcases eq_or_ne w.1 0 with h | h
    · have h₃ : E.1.natDegree = 2 * g + 2 := by
        rw [hE, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
        simp [mul_add]
      have h₄ : E.1.leadingCoeff = 1 := by
        rw [hE]
        exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
      rw [leadingCoeff, h₃] at h₄
      rw [h, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero, h₄]
      simp
    · rw [eval_reflect E.natDegree_le h, hE, eval_prod]
      have h₃ : w.1 ^ (2 * g + 2) = ∏ _i : Fin (2 * (g + 1)), w.1 := by
        simp [mul_add]
      rw [h₃, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [mul_sub, h, mul_comm]
  let e := (Homeomorph.setCongr h₁).sumCongr (Homeomorph.setCongr h₂)
  have he (a b) : Glue E a b ↔ HyperellipticGlue zs (e a) (e b) := by
    constructor
    · rintro ⟨z, w, rfl, rfl, hz, hw⟩
      refine ⟨?_, ?_⟩
      · change z.1.1 * w.1.1 = 1
        rw [hw]
        exact mul_inv_cancel₀ hz
      · change w.1.2 = z.1.2 * w.1.1 ^ (g + 1)
        rw [hw]
        change z.1.2 / _ = z.1.2 * z.1.1⁻¹ ^ (g + 1)
        rw [inv_pow, div_eq_mul_inv]
    · rcases a with z | z <;> rcases b with w | w
      · exact False.elim
      · rintro ⟨h₃, h₄⟩
        change z.1.1 * w.1.1 = 1 at h₃
        change w.1.2 = z.1.2 * w.1.1 ^ (g + 1) at h₄
        have h₅ := eq_inv_of_mul_eq_one_right h₃
        refine ⟨z, w, rfl, rfl, left_ne_zero_of_mul_eq_one h₃, Prod.ext h₅ ?_⟩
        rw [h₄, h₅, inv_pow]
        exact (div_eq_mul_inv _ _).symm
      · exact False.elim
      · exact False.elim
  refine ⟨⟨Quot.congr e.toEquiv he, ?_, ?_⟩, fun z w h => ?_⟩
  · exact isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp e.continuous)
  · exact isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp e.symm.continuous)
  · exact congrArg (CompactHyperellipticCurve.ofAffine zs) (Subtype.ext h)

end Published2.Hyperelliptic.Curve
