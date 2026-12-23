import Canon.Other.Proofs.Lemmas.Subfactor.RowData
import Canon.Other.Proofs.Lemmas.Subfactor.GraphNorm
import Canon.Other.Proofs.Lemmas.Subfactor.MinimalProjection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The trace vector of the principal graph of a row

In a row of finite dimensional algebras with Jones projections and a Markov trace of parameter
`τ`, the classes of minimal projections of the basic ideal of level `k + 2` are the `r e` with `r`
from level `k`, so the trace of a vertex at level `k`, scaled by `τ^{-k/2}`, is a positive vector
`w` of the principal graph with `A w = τ^{-1/2} w`.

## Main results

* `Canon.Subfactor.IsRowData.graphNorm_sq_le`
* `Canon.Subfactor.IsRowData.graphNorm_sq_eq`
-/

noncomputable section

open scoped ComplexOrder ENNReal

namespace Canon.Subfactor

universe u

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}

theorem mem_basicIdeal_of_partialIsometry {k : ℕ} {p q v : A k} (hq : IsStarProjection q)
    (h : star v * v = p) (h' : v * star v = q) (hp : p ∈ basicIdeal e k) :
    q ∈ basicIdeal e k := by
  have : v * p * star v = q := by
    rw [← h, show v * (star v * v) * star v = v * star v * (v * star v) by noncomm_ring, h',
      hq.isIdempotentElem.eq]
  rw [← this]
  exact mul_mem_basicIdeal_right e _ (mul_mem_basicIdeal_left e _ hp)

namespace IsRowData

variable (h : IsRowData e ι φ τ) [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)]

include h

/-- The minimal projections of the basic ideal are equivalent to reflected ones. -/
theorem exists_equivalent_reflect {k : ℕ} {q : A (k + 2)} (hq : IsMinimalProjection q)
    (hI : q ∈ basicIdeal e (k + 2)) :
    ∃ r : A k, IsMinimalProjection r ∧
      ∃ v, star v * v = q ∧ v * star v = ι (k + 1) (ι k r) * e k := by
  obtain ⟨a, ha⟩ : ∃ a, q * a * e k ≠ 0 := by
    by_contra! hall
    have : ∀ x ∈ basicIdeal e (k + 2), q * x = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hx
        rw [← mul_assoc, ← mul_assoc, hall, zero_mul]
      | zero => simp
      | add _ _ _ _ hx hy => rw [mul_add, hx, hy, add_zero]
      | smul r _ _ hx => rw [mul_smul_comm, hx, smul_zero]
    exact hq.2.1 (hq.1.isIdempotentElem.eq.symm.trans (this q hI))
  set x := q * a * e k
  have hxq : q * x = x := by simp only [x, ← mul_assoc, hq.1.isIdempotentElem.eq]
  obtain ⟨c, hc⟩ := hq.exists_mul_mul_eq_smul (h.trace_pos _) (a * e k * star a)
  have hxx : x * star x = c • q := by
    rw [← hc, star_mul, star_mul, h.proj_star, hq.1.isSelfAdjoint.star_eq]
    simp only [x, mul_assoc]
    rw [← mul_assoc (e k) (e k), h.proj_mul_self]
  have hc0 : c ≠ 0 := fun h0 => ha (star_eq_zero.1 (h.eq_zero_of_trace_eq_zero (by
    rw [star_star, hxx, h0, zero_smul, map_zero])))
  set P := c⁻¹ • (star x * x)
  have hP2 : P * P = P := by
    simp only [P, smul_mul_smul_comm]
    rw [show star x * x * (star x * x) = star x * (x * star x) * x by noncomm_ring, hxx,
      mul_smul_comm, smul_mul_assoc, mul_assoc, hxq, smul_smul, mul_assoc, inv_mul_cancel₀ hc0,
      mul_one]
  have hcs : star c = c := by
    refine smul_left_injective ℂ hq.2.1 ?_
    have h1 := congrArg star hxx
    rw [star_mul, star_star, hxx, star_smul, hq.1.isSelfAdjoint.star_eq] at h1
    exact h1.symm
  have hPs : star P = P := by
    simp [P, star_inv₀, hcs]
  have hP0 : P ≠ 0 := smul_ne_zero (inv_ne_zero hc0) fun h0 => ha
    (h.eq_zero_of_trace_eq_zero (by rw [h0, map_zero]))
  have hPe : e k * P * e k = P := by
    simp only [P, mul_smul_comm, smul_mul_assoc, x, star_mul, h.proj_star, mul_assoc]
    rw [h.proj_mul_self, ← mul_assoc (e k) (e k), h.proj_mul_self]
  obtain ⟨z, hz⟩ := h.exists_eq_of_mem_corner P
  rw [hPe] at hz
  have hzp : IsStarProjection z := by
    refine ⟨h.eq_of_map_map_mul_proj ?_, h.eq_of_map_map_mul_proj ?_⟩
    · rw [← h.map_map_mul_proj_mul, ← hz]; exact hP2
    · rw [← h.star_map_map_mul_proj, ← hz]; exact hPs
  have hz0 : z ≠ 0 := fun h0 => hP0 (by rw [hz, h0]; simp)
  obtain ⟨r, hr, hrz⟩ := exists_isMinimalProjection_le hzp hz0
  refine ⟨r, hr, hq.exists_partialIsometry_of_ne_zero (h.trace_pos _)
    (h.isMinimalProjection_reflect hr) (x := star (a * e k)) fun h0' =>
      (h.isMinimalProjection_reflect hr).2.1 ?_⟩
  have h0 : q * (a * e k) * (ι (k + 1) (ι k r) * e k) = 0 := by
    have := congrArg star h0'
    simp only [star_mul, star_star, star_zero, hq.1.isSelfAdjoint.star_eq,
      (h.isStarProjection_reflect hr.1).isSelfAdjoint.star_eq, h.proj_star] at this
    simpa only [← star_mul, star_star, mul_assoc, h.star_map_map_mul_proj,
      hr.1.isSelfAdjoint.star_eq] using this
  have hPw : P * (ι (k + 1) (ι k r) * e k) = ι (k + 1) (ι k r) * e k := by
    have : z * r = r := by
      simpa [hzp.isSelfAdjoint.star_eq, hr.1.isSelfAdjoint.star_eq] using congrArg star hrz
    rw [hz, h.map_map_mul_proj_mul, this]
  rw [← hPw, smul_mul_assoc, mul_assoc (star x), show x = q * (a * e k) by simp [x, mul_assoc], h0,
    mul_zero, smul_zero]

/-- A new projection has no edge to an old one below it. -/
theorem finrank_cornerSubspace_map_eq_zero {k : ℕ} {r : A k} {p : A (k + 1)}
    (hr : r ∈ basicIdeal e k) (hp : IsMinimalProjection p) (hpI : p ∉ basicIdeal e (k + 1)) :
    Module.finrank ℂ (cornerSubspace p (ι k r)) = 0 := by
  suffices cornerSubspace p (ι k r) = ⊥ by rw [this, finrank_bot]
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := mem_cornerSubspace_iff.1 hx
  obtain ⟨c, hc⟩ := hp.exists_mul_mul_eq_smul (h.trace_pos _) (y * ι k r * (star (ι k r) * star y))
  have hx : p * (y * ι k r) * star (p * (y * ι k r)) = c • p := by
    rw [← hc, star_mul, star_mul, hp.1.isSelfAdjoint.star_eq]
    noncomm_ring
  have hI : c • p ∈ basicIdeal e (k + 1) := hx ▸ mul_mem_basicIdeal_right e _
    (mul_mem_basicIdeal_left e _ (mul_mem_basicIdeal_left e _ (h.map_mem_basicIdeal hr)))
  have hc0 : c = 0 := by
    by_contra hne
    exact hpI ((Submodule.smul_mem_iff _ hne).1 hI)
  refine star_eq_zero.1 (h.eq_zero_of_trace_eq_zero ?_)
  rw [star_star, hx, hc0, zero_smul, map_zero]

omit [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)] in
theorem trace_eq_of_partialIsometry {k : ℕ} {p q v : A k} (hv : star v * v = p)
    (hv' : v * star v = q) : φ k p = φ k q := by
  rw [← hv, ← hv', h.trace_mul_comm]

theorem finite_vertices (k : ℕ) : Finite (Quotient (equivalenceSetoid e k)) := by
  classical
  obtain ⟨S, hS, hS'⟩ := exists_minimalProjection_representatives (h.trace_pos k)
  have : Finite {s : NewProjection e k // s.1 ∈ S} :=
    Finite.of_injective (β := S) (fun s => ⟨s.1.1, s.2⟩) fun s t hst =>
      Subtype.ext (Subtype.ext (Subtype.mk.injEq .. ▸ hst))
  refine Finite.of_surjective (α := {s : NewProjection e k // s.1 ∈ S})
    (fun s => Quotient.mk _ s.1) fun x => ?_
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  obtain ⟨s, ⟨hs, v, hv, hv'⟩, -⟩ := hS' p.1 p.2.1
  exact ⟨⟨⟨s, hS s hs, fun hI => p.2.2 (mem_basicIdeal_of_partialIsometry p.2.1.1
    (v := star v) (by rw [star_star, hv']) (by rw [star_star, hv]) hI)⟩, hs⟩,
    Quotient.sound ⟨star v, by simp [hv'], by simp [hv]⟩⟩

omit h [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)] in
/-- A sum over the representatives outside the basic ideal is a sum over vertices. -/
theorem sum_filter_notMem {k : ℕ} [Fintype (Quotient (equivalenceSetoid e k))] {S : Finset (A k)}
    (hS : ∀ s ∈ S, IsMinimalProjection s)
    (hS' : ∀ q, IsMinimalProjection q → ∃! s, s ∈ S ∧ ∃ v, star v * v = q ∧ v * star v = s)
    [DecidablePred (· ∈ basicIdeal e k)] (F : A k → ℂ) (G : Quotient (equivalenceSetoid e k) → ℂ)
    (hFG : ∀ p : NewProjection e k, G (Quotient.mk _ p) = F p.1) :
    ∑ s ∈ S.filter (· ∉ basicIdeal e k), F s = ∑ x, G x := by
  classical
  refine Finset.sum_bij (fun s hs => Quotient.mk _ ⟨s, hS s (Finset.mem_filter.1 hs).1,
    (Finset.mem_filter.1 hs).2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ fun s hs => (hFG ⟨s, _⟩).symm
  · intro s hs t ht hst
    obtain ⟨v, hv, hv'⟩ := Quotient.exact hst
    exact (hS' s (hS s (Finset.mem_filter.1 hs).1)).unique
      ⟨(Finset.mem_filter.1 hs).1,
        exists_partialIsometry_refl (hS s (Finset.mem_filter.1 hs).1).1⟩
      ⟨(Finset.mem_filter.1 ht).1, v, hv, hv'⟩
  · intro x _
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨s, ⟨hs, v, hv, hv'⟩, -⟩ := hS' p.1 p.2.1
    refine ⟨s, Finset.mem_filter.2 ⟨hs, fun hI => p.2.2 (mem_basicIdeal_of_partialIsometry p.2.1.1
      (v := star v) (by rw [star_star, hv']) (by rw [star_star, hv]) hI)⟩, ?_⟩
    exact Quotient.sound ⟨star v, by simp [hv'], by simp [hv]⟩

omit [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)] in
theorem exists_partialIsometry_reflect {k : ℕ} {r r' : A k} :
    (∃ u, star u * u = r ∧ u * star u = r') →
      ∃ v, star v * v = ι (k + 1) (ι k r) * e k ∧ v * star v = ι (k + 1) (ι k r') * e k :=
  fun ⟨u, hu, hu'⟩ => ⟨ι (k + 1) (ι k u) * e k,
    by rw [h.star_map_map_mul_proj, h.map_map_mul_proj_mul, hu],
    by rw [h.star_map_map_mul_proj, h.map_map_mul_proj_mul, hu']⟩

omit [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)] in
theorem exists_partialIsometry_of_reflect {k : ℕ} {r r' : A k} (hr : IsStarProjection r)
    (hr' : IsStarProjection r') :
    (∃ v, star v * v = ι (k + 1) (ι k r) * e k ∧ v * star v = ι (k + 1) (ι k r') * e k) →
      ∃ u, star u * u = r ∧ u * star u = r' := by
  rintro ⟨v, hv, hv'⟩
  obtain ⟨w, hw, hw', hwp, hqw⟩ := exists_supported_partialIsometry (h.isStarProjection_reflect hr)
    (h.isStarProjection_reflect hr') hv hv'
  have h1 : w * e k = w := by rw [← hwp, mul_assoc, mul_assoc, h.proj_mul_self]
  have h2 : e k * w = w := by
    rw [← hqw, ← h.commute, ← mul_assoc, ← mul_assoc, h.proj_mul_self]
  obtain ⟨z, hz⟩ := h.exists_eq_of_mem_corner w
  rw [h2, h1] at hz
  subst hz
  rw [h.star_map_map_mul_proj, h.map_map_mul_proj_mul] at hw hw'
  exact ⟨z, h.eq_of_map_map_mul_proj hw, h.eq_of_map_map_mul_proj hw'⟩

omit h [∀ k, FiniteDimensional ℂ (A k)] in
/-- The corners `p A q` and `q A p` have the same dimension. -/
theorem finrank_cornerSubspace_comm {k : ℕ} {p q : A k} (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    Module.finrank ℂ (cornerSubspace p q) = Module.finrank ℂ (cornerSubspace q p) := by
  have hmem : ∀ {a b : A k}, IsStarProjection a → IsStarProjection b →
      ∀ x ∈ cornerSubspace a b, star x ∈ cornerSubspace b a := fun ha hb x hx => by
    obtain ⟨y, rfl⟩ := mem_cornerSubspace_iff.1 hx
    refine mem_cornerSubspace_iff.2 ⟨star y, ?_⟩
    rw [star_mul, star_mul, ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq, mul_assoc]
  let g : cornerSubspace p q ≃+ cornerSubspace q p :=
    { toFun := fun x => ⟨star (x : A k), hmem hp hq x x.2⟩
      invFun := fun x => ⟨star (x : A k), hmem hq hp x x.2⟩
      left_inv := fun x => Subtype.ext (star_star _)
      right_inv := fun x => Subtype.ext (star_star _)
      map_add' := fun x y => Subtype.ext (star_add _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) g
    (starRingAut (R := ℂ)).bijective fun c x => Subtype.ext (star_smul c (x : A k)))

/-- A faithful trace of the row that scales by `τ` under reflection, at a new projection, spread
over the neighbours of the projection. -/
theorem trace_eq_sum_neighbours [∀ k, Fintype (Quotient (equivalenceSetoid e k))]
    (ψ : ∀ k, A k →ₗ[ℂ] ℂ) (hpos : ∀ k x, x ≠ 0 → 0 < ψ k (star x * x))
    (hcomm : ∀ k x y, ψ k (x * y) = ψ k (y * x)) (hmap : ∀ k x, ψ (k + 1) (ι k x) = ψ k x)
    (hrefl : ∀ k r, ψ (k + 2) (ι (k + 1) (ι k r) * e k) = (τ : ℂ) * ψ k r)
    (t : ∀ k, Quotient (equivalenceSetoid e k) → ℂ)
    (ht : ∀ k (p : NewProjection e k), t k (Quotient.mk _ p) = ψ k p.1) {k : ℕ}
    (p : Quotient (equivalenceSetoid e (k + 1))) :
    t (k + 1) p = ∑ q, (edgeCount e ι (k + 1) p q : ℂ) * t (k + 2) q +
      (τ : ℂ) * ∑ r, (edgeCount e ι k r p : ℂ) * t k r := by
  classical
  induction p using Quotient.ind with
  | _ p =>
    obtain ⟨R, hR, hR'⟩ := exists_minimalProjection_representatives (h.trace_pos k)
    obtain ⟨S, hS, hS'⟩ := exists_minimalProjection_representatives (h.trace_pos (k + 2))
    rw [ht, ← hmap (k + 1) p.1,
      trace_eq_sum_finrank_cornerSubspace (hpos _) (hcomm _) hS hS'
        (p.2.1.1.map (ι (k + 1))),
      ← Finset.sum_filter_not_add_sum_filter S (· ∈ basicIdeal e (k + 2))]
    congr 1
    · exact sum_filter_notMem hS hS'
        (fun s => (Module.finrank ℂ (cornerSubspace (ι (k + 1) p.1) s) : ℂ) * ψ (k + 2) s) _
        fun q => by rw [ht]; rfl
    · rw [Finset.mul_sum, ← sum_filter_notMem hR hR'
          (fun r => (τ : ℂ) * ((Module.finrank ℂ (cornerSubspace p.1 (ι k r)) : ℂ) * ψ k r)) _
          fun r => by
            rw [ht, ← finrank_cornerSubspace_comm (r.2.1.1.map (ι k)) p.2.1.1]
            rfl]
      rw [Finset.sum_filter_of_ne (p := (· ∉ basicIdeal e k)) fun r (_ : r ∈ R) hne hI =>
        hne (by rw [h.finrank_cornerSubspace_map_eq_zero hI p.2.1 p.2.2]; simp)]
      have hex : ∀ r ∈ R, ∃ s, (s ∈ S ∧ s ∈ basicIdeal e (k + 2)) ∧
          ∃ v, star v * v = ι (k + 1) (ι k r) * e k ∧ v * star v = s := fun r hr => by
        obtain ⟨s, ⟨hs, v, hv, hv'⟩, -⟩ := hS' _ (h.isMinimalProjection_reflect (hR r hr))
        exact ⟨s, ⟨hs, mem_basicIdeal_of_partialIsometry (hS s hs).1 hv hv'
          (reflect_mem_basicIdeal r)⟩, v, hv, hv'⟩
      refine (Finset.sum_bij (fun r hr => (hex r hr).choose)
        (fun r hr => Finset.mem_filter.2 (hex r hr).choose_spec.1) ?_ ?_ ?_).symm
      · intro r hr r' hr' heq
        obtain ⟨⟨hs, -⟩, hv⟩ := (hex r hr).choose_spec
        obtain ⟨-, hv'⟩ := (hex r' hr').choose_spec
        rw [← heq] at hv'
        exact (hR' r (hR r hr)).unique ⟨hr, exists_partialIsometry_refl (hR r hr).1⟩
          ⟨hr', h.exists_partialIsometry_of_reflect (hR r hr).1 (hR r' hr').1
            (exists_partialIsometry_trans (h.isStarProjection_reflect (hR r hr).1)
              (h.isStarProjection_reflect (hR r' hr').1) hv (exists_partialIsometry_symm hv'))⟩
      · intro s hs
        obtain ⟨hs₁, hsI⟩ := Finset.mem_filter.1 hs
        obtain ⟨r₁, hr₁, hw⟩ := h.exists_equivalent_reflect (hS s hs₁) hsI
        obtain ⟨r, ⟨hr, hu⟩, -⟩ := hR' r₁ hr₁
        obtain ⟨⟨hs₂, -⟩, hv⟩ := (hex r hr).choose_spec
        exact ⟨r, hr, ((hS' s (hS s hs₁)).unique ⟨hs₁, exists_partialIsometry_refl (hS s hs₁).1⟩
          ⟨hs₂, exists_partialIsometry_trans (hS s hs₁).1 (hS _ hs₂).1 hw
            (exists_partialIsometry_trans (h.isStarProjection_reflect hr₁.1) (hS _ hs₂).1
              (h.exists_partialIsometry_reflect hu) hv)⟩).symm⟩
      · intro r hr
        obtain ⟨⟨hs, -⟩, v, hv, hv'⟩ := (hex r hr).choose_spec
        rw [show ψ (k + 2) _ = ψ (k + 2) _ from (congrArg _ hv'.symm).trans
            ((hcomm _ v (star v)).trans (congrArg _ hv)), hrefl,
          ← finrank_cornerSubspace_eq (p.2.1.1.map (ι (k + 1))) (p.2.1.1.map (ι (k + 1)))
            (h.isStarProjection_reflect (hR r hr).1) (hS _ hs).1 (v := ι (k + 1) p.1)
            (by rw [(p.2.1.1.map (ι (k + 1))).isSelfAdjoint.star_eq,
              (p.2.1.1.map (ι (k + 1))).isIdempotentElem.eq])
            (by rw [(p.2.1.1.map (ι (k + 1))).isSelfAdjoint.star_eq,
              (p.2.1.1.map (ι (k + 1))).isIdempotentElem.eq]) hv hv',
          h.finrank_cornerSubspace_reflect]
        ring

/-- A faithful trace of the row at a projection of level zero, spread over the vertices of level
one. -/
theorem trace_eq_sum_neighbours_zero [∀ k, Fintype (Quotient (equivalenceSetoid e k))]
    (ψ : ∀ k, A k →ₗ[ℂ] ℂ) (hpos : ∀ k x, x ≠ 0 → 0 < ψ k (star x * x))
    (hcomm : ∀ k x y, ψ k (x * y) = ψ k (y * x)) (hmap : ∀ k x, ψ (k + 1) (ι k x) = ψ k x)
    (t : ∀ k, Quotient (equivalenceSetoid e k) → ℂ)
    (ht : ∀ k (p : NewProjection e k), t k (Quotient.mk _ p) = ψ k p.1)
    (p : Quotient (equivalenceSetoid e 0)) :
    t 0 p = ∑ q, (edgeCount e ι 0 p q : ℂ) * t 1 q := by
  classical
  induction p using Quotient.ind with
  | _ p =>
    obtain ⟨S, hS, hS'⟩ := exists_minimalProjection_representatives (h.trace_pos 1)
    rw [ht, ← hmap 0 p.1,
      trace_eq_sum_finrank_cornerSubspace (hpos _) (hcomm _) hS hS'
        (p.2.1.1.map (ι 0)),
      ← sum_filter_notMem hS hS'
        (fun s => (Module.finrank ℂ (cornerSubspace (ι 0 p.1) s) : ℂ) * ψ 1 s) _
        fun q => by rw [ht]; rfl,
      Finset.filter_true_of_mem (p := (· ∉ basicIdeal e 1)) fun s hs hI =>
        (hS s hs).2.1 ((Submodule.mem_bot ℂ).1 hI)]

/-- The scaled trace is a positive vector of the graph with eigenvalue `τ^{-1/2}` at every
vertex. -/
theorem exists_eigenvector :
    ∃ w : (Σ k, Quotient (equivalenceSetoid e k)) → ℝ, (∀ x, 0 < w x) ∧ ∀ x, ∃ T : Finset _,
      (∀ y, y ∉ T → upEdges e ι x y + upEdges e ι y x = 0) ∧
      ∑ y ∈ T, ((upEdges e ι x y + upEdges e ι y x : ℕ) : ℝ) * w y = (√τ)⁻¹ * w x := by
  classical
  have := h.finite_vertices
  let _ : ∀ k, Fintype (Quotient (equivalenceSetoid e k)) := fun k => Fintype.ofFinite _
  let t : ∀ k, Quotient (equivalenceSetoid e k) → ℂ := fun k =>
    Quotient.lift (fun p => φ k p.1) fun p q ⟨v, hv, hv'⟩ =>
      h.trace_eq_of_partialIsometry hv hv'
  have ht : ∀ k (p : NewProjection e k), t k (Quotient.mk _ p) = φ k p.1 := fun k p => rfl
  have hpos : ∀ k p, 0 < (t k p).re := fun k p => by
    induction p using Quotient.ind with
    | _ p =>
      have h1 := h.trace_pos k p.1 p.2.1.2.1
      rw [p.2.1.1.isSelfAdjoint.star_eq, p.2.1.1.isIdempotentElem.eq] at h1
      exact (Complex.pos_iff.1 h1).1
  set δ := (√τ)⁻¹
  have hδ : 0 < δ := inv_pos.2 (Real.sqrt_pos.2 h.pos)
  have hδ2 : δ * δ * τ = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt h.pos.le, inv_mul_cancel₀ h.pos.ne']
  refine ⟨fun x => δ ^ x.1 * (t x.1 x.2).re, fun x => mul_pos (pow_pos hδ _) (hpos _ _), ?_⟩
  have hup : ∀ k p q, upEdges e ι ⟨k, p⟩ ⟨k + 1, q⟩ + upEdges e ι ⟨k + 1, q⟩ ⟨k, p⟩ =
      edgeCount e ι k p q := fun k p q => by
    simp [upEdges, show ¬ k = k + 1 + 1 by omega]
  have hdown : ∀ k p q, upEdges e ι ⟨k + 1, q⟩ ⟨k, p⟩ + upEdges e ι ⟨k, p⟩ ⟨k + 1, q⟩ =
      edgeCount e ι k p q := fun k p q => (add_comm _ _).trans (hup k p q)
  have hzero : ∀ x y : Σ k, Quotient (equivalenceSetoid e k), y.1 ≠ x.1 + 1 → x.1 ≠ y.1 + 1 →
      upEdges e ι x y + upEdges e ι y x = 0 := fun x y h1 h2 => by
    simp [upEdges, h1, h2]
  intro x
  match x with
  | ⟨0, p⟩ =>
    refine ⟨({1} : Finset ℕ).sigma fun _ => Finset.univ, fun y hy => hzero _ y
      (fun h1 => hy (by simp [h1])) (by simp), ?_⟩
    have h1 := congrArg Complex.re (h.trace_eq_sum_neighbours_zero φ h.trace_pos h.trace_mul_comm
        h.trace_map t ht p)
    simp only [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h1
    rw [Finset.sum_sigma, Finset.sum_singleton]
    dsimp only
    rw [h1, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [hup]; ring
  | ⟨k + 1, p⟩ =>
    refine ⟨({k, k + 2} : Finset ℕ).sigma fun _ => Finset.univ, fun y hy => hzero _ y
      (fun h1 => hy (by simp [h1])) (fun h1 => hy (by simp [show y.1 = k by simpa using h1.symm])),
      ?_⟩
    have h1 := congrArg Complex.re (h.trace_eq_sum_neighbours φ h.trace_pos h.trace_mul_comm
      h.trace_map (fun k r => by rw [h.markov, h.trace_map]) t ht p)
    simp only [Complex.add_re, Complex.re_sum, ← Complex.ofReal_natCast,
      Complex.re_ofReal_mul] at h1
    rw [Finset.sum_sigma, Finset.sum_pair (by omega)]
    dsimp only
    rw [h1, mul_add, mul_add, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun q _ => ?_
    · rw [hup]; ring
    · rw [hdown]
      linear_combination (-(δ ^ k * (edgeCount e ι k q p : ℝ) * (t k q).re)) * hδ2

/-- The squared norm of the principal graph is at most `τ⁻¹`. -/
theorem graphNorm_sq_le (h₀ : IsMinimalProjection (1 : A 0)) :
    (principalPart e ι h₀).graphNorm ^ 2 ≤ ENNReal.ofReal τ⁻¹ := by
  classical
  obtain ⟨w, hw, hT⟩ := h.exists_eigenvector
  have hle := PointedGraph.graphNorm_le_of_superEigen (G := principalPart e ι h₀) w hw
    (inv_nonneg.2 (Real.sqrt_nonneg τ))
    fun x s => by
      obtain ⟨T, hT₀, hT₁⟩ := hT x
      show ∑ y ∈ s, ((upEdges e ι x y + upEdges e ι y x : ℕ) : ℝ) * w y ≤ _
      rw [← hT₁, ← Finset.sum_filter_of_ne (s := s) (p := (· ∈ T)) fun y _ hne => by
        by_contra hy
        simp [hT₀ y hy] at hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => (Finset.mem_filter.1 hy).2)
        fun y _ _ => mul_nonneg (Nat.cast_nonneg _) (hw y).le
  refine (pow_le_pow_left' hle 2).trans_eq ?_
  rw [← ENNReal.ofReal_pow (inv_nonneg.2 (Real.sqrt_nonneg τ)), inv_pow, Real.sq_sqrt h.pos.le]

/-- With finitely many vertices the squared norm of the principal graph is `τ⁻¹`. -/
theorem graphNorm_sq_eq (h₀ : IsMinimalProjection (1 : A 0))
    [Finite (principalPart e ι h₀).V] :
    (principalPart e ι h₀).graphNorm ^ 2 = ENNReal.ofReal τ⁻¹ := by
  classical
  let _ := Fintype.ofFinite (principalPart e ι h₀).V
  let _ : Fintype (Σ k, Quotient (equivalenceSetoid e k)) :=
    Fintype.ofFinite (principalPart e ι h₀).V
  obtain ⟨w, hw, hT⟩ := h.exists_eigenvector
  rw [PointedGraph.graphNorm_eq_of_pos_eigen w hw (inv_nonneg.2 (Real.sqrt_nonneg τ)) fun x => by
      obtain ⟨T, hT₀, hT₁⟩ := hT x
      show ∑ y, ((upEdges e ι x y + upEdges e ι y x : ℕ) : ℝ) * w y = _
      rw [← hT₁]
      exact (Finset.sum_subset T.subset_univ fun y _ hy => by simp [hT₀ y hy]).symm,
    ← ENNReal.ofReal_pow (inv_nonneg.2 (Real.sqrt_nonneg τ)), inv_pow, Real.sq_sqrt h.pos.le]

end IsRowData

end Canon.Subfactor

end
