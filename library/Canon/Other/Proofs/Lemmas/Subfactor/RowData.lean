import Canon.Other.Proofs.Subfactor.MarkovTower
import Canon.Other.Proofs.Subfactor.PrincipalGraph

/-!
# Rows of algebras with Jones projections and a Markov trace

The properties of a row of a standard invariant that make its Bratteli diagram reflect: for
`A k → A (k + 1) → A (k + 2) ∋ e k` the push-down `A (k + 2) e = A (k + 1) e`, the corner
`e A (k + 1) e = A k e`, the relation of Temperley and Lieb and the Markov property of a faithful
trace. They make `r ↦ r e` carry minimal projections to minimal projections of the basic ideal and
`A k` onto the corner of `e`.

## Main results

* `Canon.Subfactor.IsRowData`: the hypotheses, which every `IsTracialMarkovTower` satisfies.
* `Canon.Subfactor.IsRowData.isMinimalProjection_reflect`
* `Canon.Subfactor.IsRowData.map_mem_basicIdeal`
* `Canon.Subfactor.IsRowData.finrank_cornerSubspace_reflect`
-/

noncomputable section

open scoped ComplexOrder

namespace Canon.Subfactor

universe u

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]

/-- A row of algebras with Jones projections and a faithful Markov trace of parameter `τ`. -/
structure IsRowData (e : ∀ k, A (k + 2)) (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1))
    (φ : ∀ k, A k →ₗ[ℂ] ℂ) (τ : ℝ) : Prop where
  pos : 0 < τ
  trace_mul_comm : ∀ k x y, φ k (x * y) = φ k (y * x)
  trace_pos : ∀ k x, x ≠ 0 → 0 < φ k (star x * x)
  trace_map : ∀ k x, φ (k + 1) (ι k x) = φ k x
  isStarProjection : ∀ k, IsStarProjection (e k)
  commute : ∀ k r, e k * ι (k + 1) (ι k r) = ι (k + 1) (ι k r) * e k
  mul_succ_mul : ∀ k,
    ι (k + 2) (e k) * e (k + 1) * ι (k + 2) (e k) = (τ : ℂ) • ι (k + 2) (e k)
  pushdown : ∀ k (x : A (k + 2)), ∃ y, x * e k = ι (k + 1) y * e k
  corner : ∀ k y, ∃ z, e k * ι (k + 1) y * e k = ι (k + 1) (ι k z) * e k
  markov : ∀ k y, φ (k + 2) (ι (k + 1) y * e k) = (τ : ℂ) * φ (k + 1) y

/-- A tracial Markov tower is row data. -/
theorem IsTracialMarkovTower.isRowData [∀ k, StarModule ℂ (A k)] {e : ∀ k, A (k + 2)}
    {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}
    (h : IsTracialMarkovTower e ι φ τ) : IsRowData e ι φ τ :=
  { h with corner := fun k y => (h.proj_mul_mul_proj k y).imp fun _ hz => hz.2 }

omit [∀ k, StarRing (A k)] in
theorem mul_mem_basicIdeal_left (e : ∀ k, A (k + 2)) :
    ∀ {k : ℕ} (a : A k) {x : A k}, x ∈ basicIdeal e k → a * x ∈ basicIdeal e k
  | 0, a, x, hx => by simp [(Submodule.mem_bot ℂ).1 hx]
  | 1, a, x, hx => by simp [(Submodule.mem_bot ℂ).1 hx]
  | k + 2, a, x, hx => by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨b, c⟩, rfl⟩ := h
      exact Submodule.subset_span ⟨(a * b, c), by simp [mul_assoc]⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

omit [∀ k, StarRing (A k)] in
theorem mul_mem_basicIdeal_right (e : ∀ k, A (k + 2)) :
    ∀ {k : ℕ} (a : A k) {x : A k}, x ∈ basicIdeal e k → x * a ∈ basicIdeal e k
  | 0, a, x, hx => by simp [(Submodule.mem_bot ℂ).1 hx]
  | 1, a, x, hx => by simp [(Submodule.mem_bot ℂ).1 hx]
  | k + 2, a, x, hx => by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨b, c⟩, rfl⟩ := h
      exact Submodule.subset_span ⟨(b, c * a), by simp [mul_assoc]⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

variable {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}

namespace IsRowData

variable (h : IsRowData e ι φ τ)

include h

theorem eq_zero_of_trace_eq_zero {k : ℕ} {x : A k} (hx : φ k (star x * x) = 0) : x = 0 := by
  by_contra hne
  exact lt_irrefl _ ((h.trace_pos k x hne).trans_le hx.le)

theorem map_injective (k : ℕ) : Function.Injective (ι k) :=
  (injective_iff_map_eq_zero (ι k)).2 fun x hx => h.eq_zero_of_trace_eq_zero <| by
    rw [← h.trace_map, map_mul, map_star, hx, mul_zero, map_zero]

theorem proj_star (k : ℕ) : star (e k) = e k := (h.isStarProjection k).isSelfAdjoint.star_eq

theorem proj_mul_self (k : ℕ) : e k * e k = e k := (h.isStarProjection k).isIdempotentElem.eq

theorem eq_zero_of_map_mul_proj {k : ℕ} {y : A (k + 1)} (hy : ι (k + 1) y * e k = 0) : y = 0 := by
  refine h.eq_zero_of_trace_eq_zero
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne') ?_)
  rw [mul_zero, ← h.markov, map_mul (ι (k + 1)), mul_assoc, hy, mul_zero, map_zero]

theorem eq_of_map_map_mul_proj {k : ℕ} {r s : A k}
    (hrs : ι (k + 1) (ι k r) * e k = ι (k + 1) (ι k s) * e k) : r = s := by
  refine h.map_injective k (sub_eq_zero.1 (h.eq_zero_of_map_mul_proj ?_))
  rw [map_sub, sub_mul, hrs, sub_self]

/-- Elements of the corner of `e` come from `A k`. -/
theorem exists_eq_of_mem_corner {k : ℕ} (x : A (k + 2)) :
    ∃ z, e k * x * e k = ι (k + 1) (ι k z) * e k := by
  obtain ⟨y, hy⟩ := h.pushdown k x
  rw [mul_assoc, hy, ← mul_assoc]
  exact h.corner k y

/-- The element of a corner of `e` is the expectation preserving the trace. -/
theorem trace_mul_corner {k : ℕ} {y : A (k + 1)} {z : A k}
    (hz : e k * ι (k + 1) y * e k = ι (k + 1) (ι k z) * e k) (r : A k) :
    φ k (r * z) = φ (k + 1) (ι k r * y) := by
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne') ?_
  set a := ι (k + 1) (ι k r) with ha
  calc (τ : ℂ) * φ k (r * z)
      = φ (k + 2) (a * (e k * ι (k + 1) y * e k)) := by
        rw [hz, ← h.trace_map k, ← h.markov, map_mul (ι k), map_mul (ι (k + 1)), mul_assoc, ha]
    _ = φ (k + 2) (e k * a * e k * ι (k + 1) y) := by
        rw [← mul_assoc, h.trace_mul_comm]
        simp only [mul_assoc]
    _ = φ (k + 2) (a * ι (k + 1) y * e k) := by
        rw [ha, h.commute, mul_assoc _ (e k) (e k), h.proj_mul_self, ← h.commute, mul_assoc,
          h.trace_mul_comm]
    _ = (τ : ℂ) * φ (k + 1) (ι k r * y) := by rw [ha, ← map_mul, h.markov]

/-- The Jones projections implement the expectations preserving the trace. -/
theorem exists_expectation (k : ℕ) (y : A (k + 1)) :
    ∃ z, (∀ r, φ k (r * z) = φ (k + 1) (ι k r * y)) ∧
      e k * ι (k + 1) y * e k = ι (k + 1) (ι k z) * e k :=
  (h.corner k y).imp fun _ hz => ⟨h.trace_mul_corner hz, hz⟩

/-- The other Temperley–Lieb relation. -/
theorem proj_mul_map_proj_mul_proj (k : ℕ) :
    e (k + 1) * ι (k + 2) (e k) * e (k + 1) = (τ : ℂ) • e (k + 1) := by
  obtain ⟨z, hz⟩ := h.corner (k + 1) (e k)
  have hr : ∀ r, φ (k + 1) (r * z) = (τ : ℂ) * φ (k + 1) r := fun r => by
    have hτ : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
    refine mul_left_cancel₀ hτ ?_
    set a := ι (k + 2) (ι (k + 1) r) with ha
    have hc : e (k + 1) * a = a * e (k + 1) := h.commute (k + 1) r
    have h1 : φ (k + 3) (a * (e (k + 1) * ι (k + 2) (e k) * e (k + 1))) =
        (τ : ℂ) * φ (k + 1) (r * z) := by
      rw [hz, ← mul_assoc, ha, ← map_mul (ι (k + 2)), ← map_mul (ι (k + 1)), h.markov, h.trace_map]
    calc (τ : ℂ) * φ (k + 1) (r * z)
        = φ (k + 3) (e (k + 1) * (a * e (k + 1) * ι (k + 2) (e k))) := by
          rw [← h1, h.trace_mul_comm (k + 3) (e (k + 1))]
          simp only [mul_assoc]
      _ = φ (k + 3) (a * ι (k + 2) (e k) * e (k + 1)) := by
          rw [← mul_assoc, ← mul_assoc, hc, mul_assoc a (e (k + 1)) (e (k + 1)), h.proj_mul_self,
            ← hc, mul_assoc, h.trace_mul_comm]
      _ = _ := by rw [ha, ← map_mul, h.markov, h.markov]
  have hzτ : z = (τ : ℂ) • 1 := sub_eq_zero.1 (h.eq_zero_of_trace_eq_zero (by
    rw [mul_sub, map_sub, hr, mul_smul_comm, mul_one, map_smul, smul_eq_mul, sub_self]))
  rw [hz, hzτ, map_smul, map_one, map_smul, map_one, smul_mul_assoc, one_mul]

theorem trace_one : ∀ k, φ k 1 = φ 0 1
  | 0 => rfl
  | k + 1 => by rw [← trace_one k, ← h.trace_map k 1, map_one (ι k)]

theorem map_map_mul_proj_mul {k : ℕ} (r s : A k) :
    ι (k + 1) (ι k r) * e k * (ι (k + 1) (ι k s) * e k) = ι (k + 1) (ι k (r * s)) * e k := by
  rw [mul_assoc, ← mul_assoc (e k), h.commute, mul_assoc, h.proj_mul_self, ← mul_assoc, map_mul,
    map_mul]

theorem star_map_map_mul_proj {k : ℕ} (r : A k) :
    star (ι (k + 1) (ι k r) * e k) = ι (k + 1) (ι k (star r)) * e k := by
  rw [star_mul, h.proj_star, ← map_star, ← map_star, h.commute]

theorem isStarProjection_reflect {k : ℕ} {r : A k} (hr : IsStarProjection r) :
    IsStarProjection (ι (k + 1) (ι k r) * e k) :=
  ⟨by rw [IsIdempotentElem, h.map_map_mul_proj_mul, hr.isIdempotentElem.eq],
    by rw [isSelfAdjoint_iff, h.star_map_map_mul_proj, hr.isSelfAdjoint.star_eq]⟩

/-- A minimal projection of `A k` gives one of `A (k + 2)`. -/
theorem isMinimalProjection_reflect {k : ℕ} {r : A k} (hr : IsMinimalProjection r) :
    IsMinimalProjection (ι (k + 1) (ι k r) * e k) := by
  refine ⟨h.isStarProjection_reflect hr.1, fun h0 => hr.2.1 (h.map_injective k
    ((h.eq_zero_of_map_mul_proj h0).trans (map_zero _).symm)), fun q hq hle => ?_⟩
  have hqe : q * e k = q := by rw [← hle, mul_assoc, mul_assoc, h.proj_mul_self]
  have heq : e k * q = q := by
    simpa [h.proj_star, hq.isSelfAdjoint.star_eq] using congrArg star hqe
  obtain ⟨z, hz⟩ := h.exists_eq_of_mem_corner q
  rw [heq, hqe] at hz
  subst hz
  rw [h.map_map_mul_proj_mul] at hle
  have hz : IsStarProjection z := by
    refine ⟨h.eq_of_map_map_mul_proj ?_, h.eq_of_map_map_mul_proj ?_⟩
    · rw [← h.map_map_mul_proj_mul]; exact hq.isIdempotentElem.eq
    · rw [← h.star_map_map_mul_proj]; exact hq.isSelfAdjoint.star_eq
  exact (hr.2.2 z hz (h.eq_of_map_map_mul_proj hle)).imp (fun h0 => by simp [h0]) fun h1 => by
    rw [h1]

omit h in
theorem reflect_mem_basicIdeal {k : ℕ} (r : A k) :
    ι (k + 1) (ι k r) * e k ∈ basicIdeal e (k + 2) :=
  Submodule.subset_span ⟨(ι (k + 1) (ι k r), 1), by simp⟩

/-- The basic ideals increase along the row. -/
theorem map_mem_basicIdeal :
    ∀ {k : ℕ} {x : A k}, x ∈ basicIdeal e k → ι k x ∈ basicIdeal e (k + 1)
  | 0, x, hx => by simp [(Submodule.mem_bot ℂ).1 hx]
  | 1, x, hx => by simp [(Submodule.mem_bot ℂ).1 hx]
  | k + 2, x, hx => by
    have he : ι (k + 2) (e k) ∈ basicIdeal e (k + 3) := by
      rw [← inv_smul_smul₀ (Complex.ofReal_ne_zero.2 h.pos.ne') (ι (k + 2) (e k)),
        ← h.mul_succ_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, _), rfl⟩)
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      rw [map_mul, map_mul]
      exact mul_mem_basicIdeal_right e _ (mul_mem_basicIdeal_left e _ he)
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The edges into the reflected part copy the edges below. -/
theorem finrank_cornerSubspace_reflect {k : ℕ} (p : A (k + 1)) (r : A k) :
    Module.finrank ℂ (cornerSubspace (ι (k + 1) p) (ι (k + 1) (ι k r) * e k)) =
      Module.finrank ℂ (cornerSubspace p (ι k r)) := by
  let f : A (k + 1) →ₗ[ℂ] A (k + 2) :=
    (LinearMap.mulRight ℂ (e k)).comp (ι (k + 1)).toAlgHom.toLinearMap
  have hf : Function.Injective f :=
    (injective_iff_map_eq_zero f).2 fun y hy => h.eq_zero_of_map_mul_proj hy
  have hmap : cornerSubspace (ι (k + 1) p) (ι (k + 1) (ι k r) * e k) =
      (cornerSubspace p (ι k r)).map f := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨y, rfl⟩ := mem_cornerSubspace_iff.1 hx
      obtain ⟨z, hz⟩ := h.pushdown k y
      refine ⟨p * (z * ι k r), mem_cornerSubspace_iff.2 ⟨z, rfl⟩, ?_⟩
      show ι (k + 1) (p * (z * ι k r)) * e k = _
      rw [← h.commute, ← mul_assoc y, hz, map_mul, map_mul, mul_assoc (ι (k + 1) z), h.commute]
      simp only [mul_assoc]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := mem_cornerSubspace_iff.1 hx
      refine mem_cornerSubspace_iff.2 ⟨ι (k + 1) y, ?_⟩
      show _ = ι (k + 1) (p * (y * ι k r)) * e k
      rw [map_mul, map_mul]
      simp only [mul_assoc]
  rw [hmap]
  exact (Submodule.equivMapOfInjective f hf _).finrank_eq.symm

end IsRowData

end Canon.Subfactor
