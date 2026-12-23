import Canon.Other.Proofs.Lemmas.Subfactor.GraphSequence

/-!
# Walks on the principal graph

The Bratteli diagram of a row with Jones projections and a Markov trace is its principal graph
folded out: a minimal projection of `A k` is a vertex of depth at most `k` and of the parity of
`k`, and it occurs in the unit as often as there are walks of length `k` from the base point to
that vertex. So the dimension of `A k` is the number of closed walks of length `2 k` at the base
point.

## Main results

* `Canon.Subfactor.PointedGraph.walkCount`: the entries of the powers of the adjacency matrix.
* `Canon.Subfactor.IsRowData.finrank_eq_walkCount`
-/

noncomputable section

open scoped ComplexOrder ENNReal
open Module

namespace Canon.Subfactor

universe u

namespace PointedGraph

variable (G : PointedGraph.{u})

open scoped Classical in
/-- The number of walks of length `n` from one vertex to another, with multiplicities: the entries
of the `n`-th power of the adjacency matrix. -/
def walkCount : ℕ → G.V → G.V → ℝ≥0∞
  | 0, x, y => if x = y then 1 else 0
  | n + 1, x, y => ∑' z, walkCount n x z * G.mult z y

theorem walkCount_succ (n : ℕ) (x y : G.V) :
    G.walkCount (n + 1) x y = ∑' z, G.walkCount n x z * G.mult z y :=
  rfl

/-- A walk of length one is an edge. -/
theorem walkCount_one (x y : G.V) : G.walkCount 1 x y = G.mult x y := by
  classical
  rw [walkCount_succ, tsum_eq_single x fun z hz => by simp [walkCount, Ne.symm hz]]
  simp [walkCount]

/-- Walks compose. -/
theorem walkCount_add (m : ℕ) :
    ∀ (n : ℕ) (x y : G.V),
      G.walkCount (m + n) x y = ∑' z, G.walkCount m x z * G.walkCount n z y
  | 0, x, y => by
    classical
    rw [Nat.add_zero, tsum_eq_single y fun z hz => by simp [walkCount, hz]]
    simp [walkCount]
  | n + 1, x, y => by
    rw [← Nat.add_assoc, walkCount_succ]
    simp_rw [walkCount_add m n x, walkCount_succ G n, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_left, ← mul_assoc]
    exact ENNReal.tsum_comm

/-- A walk may be run backwards. -/
theorem walkCount_comm : ∀ (n : ℕ) (x y : G.V), G.walkCount n x y = G.walkCount n y x
  | 0, x, y => by
    by_cases hxy : x = y
    · rw [hxy]
    · simp [walkCount, hxy, Ne.symm hxy]
  | n + 1, x, y => by
    rw [walkCount_succ, Nat.add_comm n 1, walkCount_add]
    refine tsum_congr fun z => ?_
    rw [walkCount_comm n x z, walkCount_one, G.mult_comm z y, mul_comm]

end PointedGraph

section finiteDimensional

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [FiniteDimensional ℂ B] [StarModule ℂ B]
  {ψ : B →ₗ[ℂ] ℂ}

/-- A function of projections that is additive and invariant under equivalence is determined by
its values on representatives of the minimal projections. -/
theorem eq_sum_finrank_cornerSubspace_mul (hψ : ∀ x, x ≠ 0 → 0 < ψ (star x * x)) {S : Finset B}
    (hSmin : ∀ s ∈ S, IsMinimalProjection s)
    (hS : ∀ q, IsMinimalProjection q → ∃! s, s ∈ S ∧ ∃ v, star v * v = q ∧ v * star v = s)
    (F : B → ℕ) (hzero : F 0 = 0)
    (hadd : ∀ q q', IsStarProjection q → IsStarProjection q' → q * q' = 0 →
      F (q + q') = F q + F q')
    (hequiv : ∀ q s v, IsStarProjection q → IsStarProjection s → star v * v = q →
      v * star v = s → F q = F s)
    {p : B} (hp : IsStarProjection p) :
    F p = ∑ s ∈ S, finrank ℂ (cornerSubspace p s) * F s := by
  classical
  induction hn : finrank ℂ (cornerSubspace p p) using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases h0 : p = 0
    · subst h0
      have hz : ∀ s : B, cornerSubspace (0 : B) s = ⊥ := fun s => by simp [cornerSubspace]
      rw [hzero, Finset.sum_eq_zero fun s _ => by rw [hz, finrank_bot, zero_mul]]
    · obtain ⟨q, hq, hqp⟩ := exists_isMinimalProjection_le hp h0
      have hpq := (mul_eq_right_iff_mul_eq_left hp hq.1).2 hqp
      have hqq := hq.1.isIdempotentElem.eq
      have hp' : IsStarProjection (p - q) :=
        ⟨by simp [IsIdempotentElem, mul_sub, sub_mul, hpq, hqp, hqq, hp.isIdempotentElem.eq],
          hp.isSelfAdjoint.sub hq.1.isSelfAdjoint⟩
      have hlt := finrank_cornerSubspace_lt hp hp'
        (by rw [sub_mul, hp.isIdempotentElem.eq, hqp]) (fun h => hq.2.1 (sub_eq_self.1 h))
      have horth : q * (p - q) = 0 := by rw [mul_sub, hqp, hqq, sub_self]
      have hcorner : ∀ s ∈ S, finrank ℂ (cornerSubspace p s) =
          finrank ℂ (cornerSubspace q s) + finrank ℂ (cornerSubspace (p - q) s) := fun s hs => by
        have h := finrank_cornerSubspace_add hq.1 hp' horth (hSmin s hs).1
        rwa [add_sub_cancel] at h
      obtain ⟨t, ⟨ht, v, hv, hv'⟩, huniq⟩ := hS q hq
      have hqsum : ∑ s ∈ S, finrank ℂ (cornerSubspace q s) * F s = F q := by
        rw [Finset.sum_eq_single t (fun s hs hst => ?_) (fun h => absurd ht h),
          hq.finrank_cornerSubspace hψ (hSmin t ht), if_pos ⟨v, hv, hv'⟩, one_mul,
          hequiv q t v hq.1 (hSmin t ht).1 hv hv']
        rw [hq.finrank_cornerSubspace hψ (hSmin s hs),
          if_neg fun ⟨w, hw⟩ => hst (huniq s ⟨hs, w, hw⟩), zero_mul]
      rw [Finset.sum_congr rfl fun s hs => by rw [hcorner s hs, add_mul], Finset.sum_add_distrib,
        hqsum, ← ih _ (hn ▸ hlt) hp' rfl, ← hadd q (p - q) hq.1 hp' horth, add_sub_cancel]

/-- The algebra has dimension equal to the sum of the squares of the multiplicities of its minimal
projections in the unit. -/
theorem finrank_eq_sum_sq (hψ : ∀ x, x ≠ 0 → 0 < ψ (star x * x)) {S : Finset B}
    (hSmin : ∀ s ∈ S, IsMinimalProjection s)
    (hS : ∀ q, IsMinimalProjection q → ∃! s, s ∈ S ∧ ∃ v, star v * v = q ∧ v * star v = s)
    (hcomm : ∀ p q : B, IsStarProjection p → IsStarProjection q →
      finrank ℂ (cornerSubspace p q) = finrank ℂ (cornerSubspace q p)) :
    finrank ℂ B = ∑ s ∈ S, finrank ℂ (cornerSubspace 1 s) ^ 2 := by
  have htop : cornerSubspace (1 : B) 1 = ⊤ :=
    eq_top_iff.2 fun x _ => mem_cornerSubspace_iff.2 ⟨x, by simp⟩
  have h := eq_sum_finrank_cornerSubspace_mul hψ hSmin hS
    (fun q => finrank ℂ (cornerSubspace q (1 : B)))
    (by rw [show cornerSubspace (0 : B) 1 = ⊥ by simp [cornerSubspace], finrank_bot])
    (fun q q' hq hq' h => finrank_cornerSubspace_add hq hq' h (.one B))
    (fun q s v hq hs hv hv' => finrank_cornerSubspace_eq hq hs (.one B) (.one B) hv hv'
      (w := (1 : B)) (by simp) (by simp))
    (.one B)
  rw [htop, finrank_top] at h
  rw [h]
  exact Finset.sum_congr rfl fun s hs => by rw [hcomm s 1 (hSmin s hs).1 (.one B), sq]

end finiteDimensional

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}

namespace IsRowData

variable (h : IsRowData e ι φ τ) [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)]

open scoped Classical in
/-- The vertex of a minimal projection: its own class if it is new, otherwise the vertex of a
minimal projection that it reflects. -/
def foldVertex : ∀ k (q : A k), IsMinimalProjection q → Σ j, Quotient (equivalenceSetoid e j)
  | 0, q, hq => ⟨0, Quotient.mk _ ⟨q, hq, fun h0 => hq.2.1 ((Submodule.mem_bot ℂ).1 h0)⟩⟩
  | 1, q, hq => ⟨1, Quotient.mk _ ⟨q, hq, fun h0 => hq.2.1 ((Submodule.mem_bot ℂ).1 h0)⟩⟩
  | k + 2, q, hq =>
    if hI : q ∈ basicIdeal e (k + 2) then
      foldVertex k (h.exists_equivalent_reflect hq hI).choose
        (h.exists_equivalent_reflect hq hI).choose_spec.1
    else ⟨k + 2, Quotient.mk _ ⟨q, hq, hI⟩⟩

/-- A new projection is its own vertex. -/
theorem foldVertex_new :
    ∀ {k : ℕ} {q : A k} (hq : IsMinimalProjection q) (hI : q ∉ basicIdeal e k),
      h.foldVertex k q hq = ⟨k, Quotient.mk _ ⟨q, hq, hI⟩⟩
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | k + 2, q, hq, hI => by rw [foldVertex, dif_neg hI]

/-- The depth of the vertex is at most the level and has its parity. -/
theorem foldVertex_level : ∀ (k : ℕ) (q : A k) (hq : IsMinimalProjection q),
    (h.foldVertex k q hq).1 ≤ k ∧ (h.foldVertex k q hq).1 % 2 = k % 2
  | 0, _, _ => ⟨le_rfl, rfl⟩
  | 1, _, _ => ⟨le_rfl, rfl⟩
  | k + 2, q, hq => by
    unfold foldVertex
    split_ifs with hI
    · obtain ⟨h1, h2⟩ := foldVertex_level k (h.exists_equivalent_reflect hq hI).choose
        (h.exists_equivalent_reflect hq hI).choose_spec.1
      omega
    · exact ⟨le_rfl, rfl⟩

/-- Two minimal projections have the same vertex exactly when they are equivalent. -/
theorem foldVertex_eq_iff : ∀ (k : ℕ) (q q' : A k) (hq : IsMinimalProjection q)
    (hq' : IsMinimalProjection q'),
    h.foldVertex k q hq = h.foldVertex k q' hq' ↔ ∃ v, star v * v = q ∧ v * star v = q'
  | 0, q, q', hq, hq' => by
    simp only [foldVertex, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Quotient.eq
  | 1, q, q', hq, hq' => by
    simp only [foldVertex, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Quotient.eq
  | k + 2, q, q', hq, hq' => by
    by_cases hI : q ∈ basicIdeal e (k + 2) <;> by_cases hI' : q' ∈ basicIdeal e (k + 2)
    · rw [foldVertex, foldVertex, dif_pos hI, dif_pos hI']
      obtain ⟨hr, hrq⟩ := (h.exists_equivalent_reflect hq hI).choose_spec
      obtain ⟨hr', hrq'⟩ := (h.exists_equivalent_reflect hq' hI').choose_spec
      rw [foldVertex_eq_iff k _ _ hr hr']
      refine ⟨fun hrr => ?_, fun hqq => ?_⟩
      · exact exists_partialIsometry_trans hq.1 hq'.1 hrq
          (exists_partialIsometry_trans (h.isStarProjection_reflect hr.1) hq'.1
            (h.exists_partialIsometry_reflect hrr) (exists_partialIsometry_symm hrq'))
      · exact h.exists_partialIsometry_of_reflect hr.1 hr'.1
          (exists_partialIsometry_trans (h.isStarProjection_reflect hr.1)
            (h.isStarProjection_reflect hr'.1) (exists_partialIsometry_symm hrq)
            (exists_partialIsometry_trans hq.1 (h.isStarProjection_reflect hr'.1) hqq hrq'))
    · refine ⟨fun heq => ?_, fun ⟨v, hv, hv'⟩ =>
        absurd (mem_basicIdeal_of_partialIsometry hq'.1 hv hv' hI) hI'⟩
      have h1 := (h.foldVertex_level k _ (h.exists_equivalent_reflect hq hI).choose_spec.1).1
      rw [h.foldVertex_new hq' hI', foldVertex, dif_pos hI] at heq
      rw [heq] at h1
      exact absurd h1 (by show ¬ k + 2 ≤ k; omega)
    · refine ⟨fun heq => ?_, fun ⟨v, hv, hv'⟩ => absurd (mem_basicIdeal_of_partialIsometry hq.1
        (v := star v) (by rw [star_star, hv']) (by rw [star_star, hv]) hI') hI⟩
      have h1 := (h.foldVertex_level k _ (h.exists_equivalent_reflect hq' hI').choose_spec.1).1
      rw [h.foldVertex_new hq hI, foldVertex, dif_pos hI'] at heq
      rw [← heq] at h1
      exact absurd h1 (by show ¬ k + 2 ≤ k; omega)
    · rw [h.foldVertex_new hq hI, h.foldVertex_new hq' hI']
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      exact Quotient.eq

/-- Every vertex of depth at most `k` and of its parity is the vertex of a minimal projection of
`A k`. -/
theorem exists_foldVertex : ∀ (k : ℕ) (x : Σ j, Quotient (equivalenceSetoid e j)),
    x.1 ≤ k → x.1 % 2 = k % 2 → ∃ q, ∃ hq : IsMinimalProjection q, h.foldVertex k q hq = x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rintro ⟨j, a⟩ hle hpar
    dsimp only at hle hpar
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    by_cases hjk : j = k
    · subst hjk
      exact ⟨p.1, p.2.1, h.foldVertex_new p.2.1 p.2.2⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      obtain ⟨r, hr, hrx⟩ := ih m (by omega) ⟨j, Quotient.mk _ p⟩
        (by show j ≤ m; omega) (by show j % 2 = m % 2; omega)
      refine ⟨_, h.isMinimalProjection_reflect hr, ?_⟩
      rw [foldVertex, dif_pos (reflect_mem_basicIdeal r), ← hrx, h.foldVertex_eq_iff]
      obtain ⟨hr', hv⟩ := (h.exists_equivalent_reflect (h.isMinimalProjection_reflect hr)
        (reflect_mem_basicIdeal r)).choose_spec
      exact h.exists_partialIsometry_of_reflect hr'.1 hr.1 (exists_partialIsometry_symm hv)

/-- The number of edges between vertices is the inclusion matrix. -/
theorem finrank_cornerSubspace_foldVertex : ∀ (k : ℕ) (q : A k) (s : A (k + 1))
    (hq : IsMinimalProjection q) (hs : IsMinimalProjection s),
    finrank ℂ (cornerSubspace (ι k q) s) =
      upEdges e ι (h.foldVertex k q hq) (h.foldVertex (k + 1) s hs) +
        upEdges e ι (h.foldVertex (k + 1) s hs) (h.foldVertex k q hq)
  | 0, q, s, hq, hs => by
    simp [foldVertex, upEdges]
    rfl
  | k + 1, q, s, hq, hs => by
    by_cases hI : s ∈ basicIdeal e (k + 2)
    · obtain ⟨hr, w, hw, hw'⟩ := (h.exists_equivalent_reflect hs hI).choose_spec
      have hqi := hq.1.map (ι (k + 1))
      rw [finrank_cornerSubspace_eq hqi hqi hs.1 (h.isStarProjection_reflect hr.1)
          (v := ι (k + 1) q) (by rw [hqi.isSelfAdjoint.star_eq, hqi.isIdempotentElem.eq])
          (by rw [hqi.isSelfAdjoint.star_eq, hqi.isIdempotentElem.eq]) hw hw',
        h.finrank_cornerSubspace_reflect, finrank_cornerSubspace_comm hq.1 (hr.1.map (ι k)),
        finrank_cornerSubspace_foldVertex k _ q hr hq, add_comm]
      conv_rhs => rw [foldVertex, dif_pos hI]
    · rw [h.foldVertex_new hs hI]
      by_cases hIq : q ∈ basicIdeal e (k + 1)
      · rw [finrank_cornerSubspace_comm (hq.1.map (ι (k + 1))) hs.1,
          h.finrank_cornerSubspace_map_eq_zero hIq hs hI]
        have hlow : (h.foldVertex (k + 1) q hq).1 < k + 1 := by
          obtain ⟨h1, -⟩ := h.foldVertex_level (k + 1) q hq
          refine lt_of_le_of_ne h1 fun heq => ?_
          match k, q, hq, hIq, heq with
          | 0, q, hq, hIq, _ => exact hq.2.1 ((Submodule.mem_bot ℂ).1 hIq)
          | m + 1, q, hq, hIq, heq =>
            rw [foldVertex, dif_pos hIq] at heq
            have := (h.foldVertex_level m _ (h.exists_equivalent_reflect hq hIq).choose_spec.1).1
            omega
        unfold upEdges
        rw [dif_neg (by show ¬ k + 2 = _; omega), dif_neg (by show ¬ _ = k + 2 + 1; omega)]
      · rw [h.foldVertex_new hq hIq]
        simp [upEdges]
        rfl

omit [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)] in
/-- Levels are joined only to their neighbours. -/
theorem eq_succ_of_mult_ne_zero {x y : Σ j, Quotient (equivalenceSetoid e j)}
    (hxy : upEdges e ι x y + upEdges e ι y x ≠ 0) : y.1 = x.1 + 1 ∨ x.1 = y.1 + 1 := by
  by_contra hne
  push Not at hne
  refine hxy ?_
  unfold upEdges
  rw [dif_neg hne.1, dif_neg hne.2]

variable (h₀ : IsMinimalProjection (1 : A 0))

omit [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)] in
/-- A walk of length `k` from the base point ends at depth at most `k`, of the parity of `k`. -/
theorem level_of_walkCount_ne_zero :
    ∀ (k : ℕ) (x : (principalPart e ι h₀).V),
      (principalPart e ι h₀).walkCount k (principalPart e ι h₀).base x ≠ 0 →
        x.1 ≤ k ∧ x.1 % 2 = k % 2
  | 0, x, hx => by
    obtain rfl : (principalPart e ι h₀).base = x := by
      by_contra hne
      exact hx (by simp [PointedGraph.walkCount, hne])
    exact ⟨le_rfl, rfl⟩
  | k + 1, x, hx => by
    obtain ⟨z, hz⟩ : ∃ z, (principalPart e ι h₀).walkCount k (principalPart e ι h₀).base z *
        (principalPart e ι h₀).mult z x ≠ 0 := by
      by_contra! hall
      exact hx (ENNReal.tsum_eq_zero.2 hall)
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨h3, h4⟩ := level_of_walkCount_ne_zero k z h1
    rcases eq_succ_of_mult_ne_zero (x := z) (y := x)
      (fun h0 => h2 (Nat.cast_eq_zero.2 h0)) with h5 | h5 <;> omega

include h

/-- The multiplicity of a minimal projection in the unit is the number of walks to its vertex. -/
theorem finrank_cornerSubspace_one_eq_walkCount : ∀ (k : ℕ) (s : A k) (hs : IsMinimalProjection s),
    (finrank ℂ (cornerSubspace 1 s) : ℝ≥0∞) =
      (principalPart e ι h₀).walkCount k (principalPart e ι h₀).base (h.foldVertex k s hs)
  | 0, s, hs => by
    obtain rfl : s = 1 := (h₀.2.2 s hs.1 (mul_one s)).resolve_left hs.2.1
    rw [h₀.finrank_cornerSubspace (h.trace_pos 0) h₀, if_pos ⟨1, by simp, by simp⟩]
    simp [PointedGraph.walkCount, principalPart, foldVertex]
  | k + 1, s, hs => by
    classical
    obtain ⟨R, hR, hR'⟩ := exists_minimalProjection_representatives (h.trace_pos k)
    have hstep := eq_sum_finrank_cornerSubspace_mul (h.trace_pos k) hR hR'
      (fun q => finrank ℂ (cornerSubspace (ι k q) s))
      (by rw [map_zero, show cornerSubspace (0 : A (k + 1)) s = ⊥ by simp [cornerSubspace],
        finrank_bot])
      (fun q q' hq hq' hqq => by
        rw [map_add]
        exact finrank_cornerSubspace_add (hq.map (ι k)) (hq'.map (ι k))
          (by rw [← map_mul, hqq, map_zero]) hs.1)
      (fun q q' v hq hq' hv hv' => finrank_cornerSubspace_eq (hq.map (ι k)) (hq'.map (ι k)) hs.1
        hs.1 (v := ι k v) (by rw [← map_star, ← map_mul, hv]) (by rw [← map_star, ← map_mul, hv'])
        (w := s) (by rw [hs.1.isSelfAdjoint.star_eq, hs.1.isIdempotentElem.eq])
        (by rw [hs.1.isSelfAdjoint.star_eq, hs.1.isIdempotentElem.eq]))
      (.one (A k))
    beta_reduce at hstep
    rw [map_one] at hstep
    let f : {r // r ∈ R} → (principalPart e ι h₀).V := fun r => h.foldVertex k r.1 (hR _ r.2)
    have hf : Function.Injective f := fun r r' hrr => Subtype.ext <| by
      obtain ⟨v, hv⟩ := (h.foldVertex_eq_iff k r.1 r'.1 (hR _ r.2) (hR _ r'.2)).1 hrr
      exact (hR' r.1 (hR _ r.2)).unique ⟨r.2, exists_partialIsometry_refl (hR _ r.2).1⟩
        ⟨r'.2, v, hv⟩
    show _ = ∑' z, (principalPart e ι h₀).walkCount k (principalPart e ι h₀).base z *
      (((principalPart e ι h₀).mult z (h.foldVertex (k + 1) s hs) : ℕ) : ℝ≥0∞)
    rw [hstep, ← hf.tsum_eq fun x hx => ?_, tsum_fintype, ← Finset.sum_coe_sort R, Nat.cast_sum]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.cast_mul, finrank_cornerSubspace_one_eq_walkCount k r.1 (hR _ r.2),
        h.finrank_cornerSubspace_foldVertex k r.1 s (hR _ r.2) hs]
      rfl
    · obtain ⟨h1, h2⟩ := level_of_walkCount_ne_zero h₀ k x (mul_ne_zero_iff.1 hx).1
      obtain ⟨q, hq, rfl⟩ := h.exists_foldVertex k x h1 h2
      obtain ⟨r, ⟨hr, hv⟩, -⟩ := hR' q hq
      exact ⟨⟨r, hr⟩, ((h.foldVertex_eq_iff k q r hq (hR r hr)).2 hv).symm⟩

/-- The dimension of `A k` is the number of closed walks of length `2 k` at the base point of the
principal graph. -/
theorem finrank_eq_walkCount (k : ℕ) :
    (finrank ℂ (A k) : ℝ≥0∞) = (principalPart e ι h₀).walkCount (2 * k)
      (principalPart e ι h₀).base (principalPart e ι h₀).base := by
  classical
  obtain ⟨R, hR, hR'⟩ := exists_minimalProjection_representatives (h.trace_pos k)
  let f : {r // r ∈ R} → (principalPart e ι h₀).V := fun r => h.foldVertex k r.1 (hR _ r.2)
  have hf : Function.Injective f := fun r r' hrr => Subtype.ext <| by
    obtain ⟨v, hv⟩ := (h.foldVertex_eq_iff k r.1 r'.1 (hR _ r.2) (hR _ r'.2)).1 hrr
    exact (hR' r.1 (hR _ r.2)).unique ⟨r.2, exists_partialIsometry_refl (hR _ r.2).1⟩
      ⟨r'.2, v, hv⟩
  rw [two_mul, PointedGraph.walkCount_add, ← hf.tsum_eq fun x hx => ?_, tsum_fintype,
    finrank_eq_sum_sq (h.trace_pos k) hR hR' (fun p q => finrank_cornerSubspace_comm),
    ← Finset.sum_coe_sort R, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [PointedGraph.walkCount_comm _ k (f r), Nat.cast_pow,
      h.finrank_cornerSubspace_one_eq_walkCount h₀ k r.1 (hR _ r.2), sq]
  · obtain ⟨h1, h2⟩ := level_of_walkCount_ne_zero h₀ k x (mul_ne_zero_iff.1 hx).1
    obtain ⟨q, hq, rfl⟩ := h.exists_foldVertex k x h1 h2
    obtain ⟨r, ⟨hr, hv⟩, -⟩ := hR' q hq
    exact ⟨⟨r, hr⟩, ((h.foldVertex_eq_iff k q r hq (hR r hr)).2 hv).symm⟩

/-- The graph is connected: a vertex at level `k` is reached by a walk of length `k`, and by none
shorter, so its level is its distance from the base point. -/
theorem walkCount_level_ne_zero (x : (principalPart e ι h₀).V) :
    (principalPart e ι h₀).walkCount x.1 (principalPart e ι h₀).base x ≠ 0 ∧
      ∀ n, (principalPart e ι h₀).walkCount n (principalPart e ι h₀).base x ≠ 0 → x.1 ≤ n := by
  refine ⟨?_, fun n hn => (level_of_walkCount_ne_zero h₀ n x hn).1⟩
  obtain ⟨j, a⟩ := x
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  have hv := h.finrank_cornerSubspace_one_eq_walkCount h₀ j p.1 p.2.1
  rw [h.foldVertex_new p.2.1 p.2.2] at hv
  refine fun h0 => p.2.1.2.1 ?_
  have hbot := Submodule.finrank_eq_zero.1 (Nat.cast_eq_zero.1 (hv.trans h0))
  exact (Submodule.mem_bot ℂ).1 (hbot ▸ mem_cornerSubspace_iff.2
    ⟨1, by rw [one_mul, one_mul]⟩ : p.1 ∈ (⊥ : Submodule ℂ (A j)))

end IsRowData

end Canon.Subfactor

end
