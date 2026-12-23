/-
Tests of the line bundles over the Riemann sphere.
-/
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Published3.Manifold.SphereLineBundle
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The line bundles over the Riemann sphere, tested

The total space is a Hausdorff space with a projection onto the Riemann sphere.  The monomial
`z ^ n` extends to a holomorphic section of `O(k)` exactly for `n ≤ k`.  The total space of `O(-2)`
is mapped onto the cone `a c = b²` of the singularity `A₁` by a proper map, which is injective
outside the zero section and contracts this sphere to the vertex.
-/

namespace Published3.SphereLineBundle.Sanity

open Topology OnePoint Canon.Models.RiemannSphereOnePoint

variable (k : ℤ)

/-- The total space has a projection to the Riemann sphere. -/
theorem exists_projection : ∃ π : SphereLineBundle k → OnePoint ℂ, Continuous π ∧
    (∀ p, π (ofCoord k false p) = p 0) ∧ ∀ p, p 0 = 0 → π (ofCoord k true p) = ∞ := by
  refine ⟨Quotient.lift (fun a => if a.1 then sphereInv (a.2 0) else (a.2 0 : OnePoint ℂ)) ?_,
    Continuous.quotient_lift ?_ _, fun _ => rfl, fun p hp => ?_⟩
  · rintro ⟨i, p⟩ ⟨j, q⟩ (h | ⟨hij, hp, rfl⟩)
    · rw [h]
    · have hp' : p 0 ≠ 0 := hp
      cases i <;> cases j <;> simp_all [coordChange, sphereInv_coe_of_ne]
  · refine continuous_prod_of_discrete_left.2 fun i => ?_
    cases i
    · exact OnePoint.continuous_coe.comp (by fun_prop)
    · exact continuous_sphereInv.comp (OnePoint.continuous_coe.comp (by fun_prop))
  · change sphereInv (p 0) = ∞
    simp [hp]

/-- Every point lies in one of the two copies of `ℂ²`. -/
theorem exists_ofCoord (x : SphereLineBundle k) : ∃ i p, ofCoord k i p = x :=
  ⟨_, _, Quotient.out_eq (s := setoid k) x⟩

/-- The total space is a Hausdorff space. -/
theorem t2Space : T2Space (SphereLineBundle k) := by
  obtain ⟨π, hπ, h0, h1⟩ := exists_projection k
  have same (i : Bool) (p q) (h : ofCoord k i p ≠ ofCoord k i q) :
      Disjoint (𝓝 (ofCoord k i p)) (𝓝 (ofCoord k i q)) := by
    have ho := isOpenEmbedding_ofCoord k i
    rw [← ho.map_nhds_eq, ← ho.map_nhds_eq, Filter.disjoint_map ho.injective]
    exact disjoint_nhds_nhds.2 fun e => h (congrArg _ e)
  have other (p q) (h : ofCoord k false p ≠ ofCoord k true q) :
      Disjoint (𝓝 (ofCoord k false p)) (𝓝 (ofCoord k true q)) := by
    by_cases hq : q 0 = 0
    · refine (hπ.tendsto _).disjoint (disjoint_nhds_nhds.2 ?_) (hπ.tendsto _)
      simp [h0, h1 q hq]
    · rw [(ofCoord_eq_iff k).2 (.inr ⟨Bool.true_eq_false_eq_False, hq, rfl⟩)] at h ⊢
      exact same _ _ _ h
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy => ?_
  obtain ⟨i, p, rfl⟩ := exists_ofCoord k x
  obtain ⟨j, q, rfl⟩ := exists_ofCoord k y
  cases i <;> cases j
  exacts [same _ _ _ hxy, other _ _ hxy, (other _ _ hxy.symm).symm, same _ _ _ hxy]

/-- The function `z ^ n` on `ℂ` extends to a holomorphic section of `O(k)` exactly for `n ≤ k`. -/
theorem monomial_section_iff (n : ℕ) :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, z ≠ 0 →
      ofCoord k false !₂[z, z ^ n] = ofCoord k true !₂[z⁻¹, g z⁻¹]) ↔ (n : ℤ) ≤ k := by
  have key (g : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
      ofCoord k false !₂[z, z ^ n] = ofCoord k true !₂[z⁻¹, g z⁻¹] ↔ g z⁻¹ = z ^ (n - k) := by
    rw [ofCoord_eq_iff, zpow_sub₀ hz, zpow_natCast]
    simp [coordChange, hz, ← WithLp.ofLp_injective 2 |>.eq_iff, funext_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    by_contra! hn
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hn.le)
    have h1 : (fun u : ℂ => g u * u ^ m) = fun _ => 1 :=
      Continuous.ext_on (dense_compl_singleton 0) (hg.continuous.mul (continuous_pow m))
        continuous_const fun u hu => by
        have := (key g (inv_ne_zero hu)).1 (h _ (inv_ne_zero hu))
        rw [inv_inv, hm, zpow_natCast] at this
        simp [this, show u ≠ 0 from hu]
    have h2 : g 0 * 0 ^ m = 1 := congrFun h1 0
    rw [zero_pow (by omega), mul_zero] at h2
    exact zero_ne_one h2
  · intro hn
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hn)
    refine ⟨fun u => u ^ m, by fun_prop, fun z hz => (key _ hz).2 (?_ : z⁻¹ ^ m = _)⟩
    rw [← neg_sub, hm, zpow_neg, zpow_natCast, inv_pow]

/-- The total space of `O(-2)` resolves the singularity `A₁`: it has a proper map onto the cone
`a c = b²`, which is injective outside the zero section and sends the zero section to the vertex. -/
theorem exists_resolution : ∃ f : SphereLineBundle (-2) → Fin 3 → ℂ, IsProperMap f ∧
    Set.range f = {x | x 0 * x 2 = x 1 ^ 2} ∧ (∀ x y, f x = f y → f x ≠ 0 → x = y) ∧
    ∀ i p, f (ofCoord (-2) i p) = 0 ↔ p 1 = 0 := by
  let g (a : Bool × EuclideanSpace ℂ (Fin 2)) : Fin 3 → ℂ :=
    if a.1 then ![a.2 0 ^ 2 * a.2 1, a.2 0 * a.2 1, a.2 1]
    else ![a.2 1, a.2 0 * a.2 1, a.2 0 ^ 2 * a.2 1]
  have hg (a b) (h : setoid (-2) a b) : g a = g b := by
    obtain h | ⟨hij, hp, h⟩ := h
    · rw [h]
    · obtain ⟨i, p⟩ := a
      obtain ⟨j, q⟩ := b
      have hp' : p 0 ≠ 0 := hp
      obtain rfl : q = coordChange (-2) p := h
      have h2 : p 0 ^ (-2 : ℤ) = (p 0 ^ 2)⁻¹ := by simp [zpow_neg]
      cases i <;> cases j <;> simp only [g, coordChange, h2] <;> funext l <;> fin_cases l <;>
        simp at hij ⊢ <;> field_simp
  have hf : Continuous (Quotient.lift g hg) := by
    refine Continuous.quotient_lift (continuous_prod_of_discrete_left.2 fun i => ?_) _
    refine continuous_pi fun l => ?_
    cases i <;> fin_cases l <;> simp [g] <;> fun_prop
  have hc (x : SphereLineBundle (-2)) : ∃ i p, ofCoord (-2) i p = x ∧ ‖p 0‖ ≤ 1 := by
    obtain ⟨i, p, rfl⟩ := exists_ofCoord (-2) x
    obtain h | h := le_total ‖p 0‖ 1
    · exact ⟨i, p, rfl, h⟩
    · have hp : p 0 ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h)
      refine ⟨!i, _, ((ofCoord_eq_iff (-2)).2 (.inr ⟨by simp, hp, rfl⟩)).symm, ?_⟩
      simpa [coordChange] using inv_le_one_of_one_le₀ h
  have h0 (i p) : g (i, p) = 0 ↔ p 1 = 0 := by
    cases i <;> simp +contextual [g, funext_iff, Fin.forall_fin_succ]
  have inj (i p q) (h : g (i, p) = g (i, q)) (hp : p 1 ≠ 0) : p = q := by
    have h1 : p 1 = q 1 := by cases i; exacts [congrFun h 0, congrFun h 2]
    have h2 : p 0 * p 1 = q 0 * q 1 := by cases i <;> exact congrFun h 1
    ext l
    fin_cases l
    exacts [mul_right_cancel₀ hp (h1 ▸ h2 : p 0 * p 1 = q 0 * p 1), h1]
  refine ⟨Quotient.lift g hg, isProperMap_iff_isCompact_preimage.2 ⟨hf, fun K hK => ?_⟩, ?_, ?_, h0⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have := t2Space (-2)
    have hB (i : Bool) : IsCompact ((fun q : ℂ × ℂ => ofCoord (-2) i !₂[q.1, q.2]) ''
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 R)) :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
        ((isOpenEmbedding_ofCoord (-2) i).continuous.comp (by fun_prop))
    refine ((hB false).union (hB true)).of_isClosed_subset (hK.isClosed.preimage hf) fun x hx => ?_
    obtain ⟨i, p, rfl, hp⟩ := hc x
    have h1 : ‖p 1‖ ≤ R := by
      cases i
      · exact (norm_le_pi_norm (g (false, p)) 0).trans (hR _ hx)
      · exact (norm_le_pi_norm (g (true, p)) 2).trans (hR _ hx)
    have h2 : ofCoord (-2) i p ∈ (fun q : ℂ × ℂ => ofCoord (-2) i !₂[q.1, q.2]) ''
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 R) :=
      ⟨(p 0, p 1), ⟨by simpa using hp, by simpa using h1⟩,
        congrArg _ (by ext l; fin_cases l <;> rfl)⟩
    cases i
    exacts [.inl h2, .inr h2]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, p, rfl⟩ := exists_ofCoord (-2) y
      cases i
      · exact (by ring : p 1 * (p 0 ^ 2 * p 1) = (p 0 * p 1) ^ 2)
      · exact (by ring : p 0 ^ 2 * p 1 * p 1 = (p 0 * p 1) ^ 2)
    · intro (hx : x 0 * x 2 = x 1 ^ 2)
      by_cases h0 : x 0 = 0
      · refine ⟨ofCoord (-2) true !₂[0, x 2], ?_⟩
        have h1 : x 1 = 0 := by simpa [h0] using hx.symm
        change ![(0 : ℂ) ^ 2 * x 2, 0 * x 2, x 2] = x
        ext l
        fin_cases l <;> simp [h0, h1]
      · refine ⟨ofCoord (-2) false !₂[x 1 / x 0, x 0], ?_⟩
        change ![x 0, x 1 / x 0 * x 0, (x 1 / x 0) ^ 2 * x 0] = x
        ext l
        fin_cases l <;> simp <;> field_simp
        exact hx.symm
  · intro x y h hx
    obtain ⟨i, p, rfl⟩ := exists_ofCoord (-2) x
    obtain ⟨j, q, rfl⟩ := exists_ofCoord (-2) y
    replace hx : p 1 ≠ 0 := fun e => hx ((h0 i p).2 e)
    by_cases hij : j = i
    · subst hij
      rw [inj j p q h hx]
    · have hq : q 0 ≠ 0 := fun e => hx <| by
        have h1 : p 1 = q 0 ^ 2 * q 1 := by
          cases i <;> cases j
          exacts [absurd rfl hij, congrFun h 0, congrFun h 2, absurd rfl hij]
        simpa [e] using h1
      have hy := (ofCoord_eq_iff (-2) (j := i)).2 (.inr ⟨hij, hq, rfl⟩)
      rw [hy] at h ⊢
      rw [inj i p _ h hx]

end Published3.SphereLineBundle.Sanity
