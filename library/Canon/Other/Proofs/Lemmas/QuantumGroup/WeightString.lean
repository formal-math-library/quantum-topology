import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.RCoefficient
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Strings of weight spaces under divided powers

A finite-dimensional space with independent weight spaces, indexed by integers, and operators
`e r`, `f r` with the commutation rules of the divided powers of quantum `sl₂` has weight spaces
of equal dimensions at `m` and `-m`, at every parameter. A vector of extreme weight spans, with
its images under the `f r`, a string on which the rules are explicit; removing it or a part of it
lowers the dimension.

## Main definitions

* `Canon.StringSystem`: the operators and weight spaces.
* `Canon.StringSystem.finrank_neg`: the symmetry of the dimensions.
-/

noncomputable section

open Module

namespace Canon

variable {k : Type*} [Field k]

/-- Weight spaces indexed by integers with operators obeying the rules of the divided powers of
quantum `sl₂` at the parameter `q`. -/
structure StringSystem (q : kˣ) (V : Type*) [AddCommGroup V] [Module k V] where
  /-- The weight spaces. -/
  W : ℤ → Submodule k V
  /-- The raising operators. -/
  e : ℕ → Module.End k V
  /-- The lowering operators. -/
  f : ℕ → Module.End k V
  indep : iSupIndep W
  e_zero : ∀ m, ∀ v ∈ W m, e 0 v = v
  f_zero : ∀ m, ∀ v ∈ W m, f 0 v = v
  e_mem : ∀ (r : ℕ) m, ∀ v ∈ W m, e r v ∈ W (m + 2 * r)
  f_mem : ∀ (r : ℕ) m, ∀ v ∈ W m, f r v ∈ W (m - 2 * r)
  e_e : ∀ r s m, ∀ v ∈ W m, e r (e s v) = qBinom q (r + s) r • e (r + s) v
  f_f : ∀ r s m, ∀ v ∈ W m, f r (f s v) = qBinom q (r + s) r • f (r + s) v
  e_f : ∀ (r s : ℕ) m, ∀ v ∈ W m, e r (f s v) =
    ∑ j ∈ Finset.range (min r s + 1), qChoose q (m + r - s) j • f (s - j) (e (r - j) v)
  f_e : ∀ (r s : ℕ) m, ∀ v ∈ W m, f r (e s v) =
    ∑ j ∈ Finset.range (min r s + 1), qChoose q (-m + r - s) j • e (s - j) (f (r - j) v)

namespace StringSystem

variable {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V] (A : StringSystem q V)

/-- The system with raising and lowering exchanged. -/
def swap : StringSystem q V where
  W m := A.W (-m)
  e := A.f
  f := A.e
  indep := A.indep.comp neg_injective
  e_zero m := A.f_zero (-m)
  f_zero m := A.e_zero (-m)
  e_mem r m v hv := by
    have h := A.f_mem r (-m) v hv
    rwa [show -m - 2 * (r : ℤ) = -(m + 2 * r) by ring] at h
  f_mem r m v hv := by
    have h := A.e_mem r (-m) v hv
    rwa [show -m + 2 * (r : ℤ) = -(m - 2 * r) by ring] at h
  e_e r s m := A.f_f r s (-m)
  f_f r s m := A.e_e r s (-m)
  e_f r s m v hv := by simpa using A.f_e r s (-m) v hv
  f_e r s m v hv := A.e_f r s (-m) v hv

lemma swap_W (m : ℤ) : A.swap.W m = A.W (-m) := rfl

/-- A subspace stable under the operators. -/
def IsStable (S : Submodule k V) : Prop :=
  ∀ r, (∀ x ∈ S, A.e r x ∈ S) ∧ ∀ x ∈ S, A.f r x ∈ S

variable {S : Submodule k V}

/-- The system induced on a stable subspace. -/
def restrict (hS : A.IsStable S) : StringSystem q S where
  W m := (A.W m).comap S.subtype
  e r := (A.e r).restrict (hS r).1
  f r := (A.f r).restrict (hS r).2
  indep := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum m hm
    exact Subtype.ext ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 A.indep s
      (fun l => (v l : V)) hv (by simpa using congrArg S.subtype hsum) m hm)
  e_zero m v hv := Subtype.ext (A.e_zero m v hv)
  f_zero m v hv := Subtype.ext (A.f_zero m v hv)
  e_mem r m v hv := A.e_mem r m v hv
  f_mem r m v hv := A.f_mem r m v hv
  e_e r s m v hv := Subtype.ext (by simpa using A.e_e r s m v hv)
  f_f r s m v hv := Subtype.ext (by simpa using A.f_f r s m v hv)
  e_f r s m v hv := Subtype.ext (by simpa using A.e_f r s m v hv)
  f_e r s m v hv := Subtype.ext (by simpa using A.f_e r s m v hv)

/-- The system induced on the quotient by a stable graded subspace. -/
def quotient (hS : A.IsStable S) (hg : S ≤ ⨆ m, S ⊓ A.W m) : StringSystem q (V ⧸ S) where
  W m := (A.W m).map S.mkQ
  e r := S.mapQ S (A.e r) (hS r).1
  f r := S.mapQ S (A.f r) (hS r).2
  indep := by
    classical
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum m hm
    choose! g hgW hgv using hv
    have hmem : ∑ l ∈ s, g l ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum,
        Finset.sum_congr rfl hgv, hsum]
    obtain ⟨c, hc, hcsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hg hmem)
    have key := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 A.indep (s ∪ c.support)
      (fun l => (if l ∈ s then g l else 0) - c l)
      (fun l _ => sub_mem (by split_ifs with h; exacts [hgW l h, zero_mem _]) (hc l).2)
      (by rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
          ← Finset.sum_subset Finset.subset_union_right fun l _ hl =>
            Finsupp.notMem_support_iff.1 hl]
          exact sub_eq_zero.2 hcsum.symm)
      m (Finset.mem_union_left _ hm)
    rw [if_pos hm, sub_eq_zero] at key
    rw [← hgv m hm, key, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hc m).1
  e_zero m := by rintro _ ⟨v, hv, rfl⟩; simp [A.e_zero m v hv]
  f_zero m := by rintro _ ⟨v, hv, rfl⟩; simp [A.f_zero m v hv]
  e_mem r m := by rintro _ ⟨v, hv, rfl⟩; exact ⟨_, A.e_mem r m v hv, rfl⟩
  f_mem r m := by rintro _ ⟨v, hv, rfl⟩; exact ⟨_, A.f_mem r m v hv, rfl⟩
  e_e r s m := by
    rintro _ ⟨v, hv, rfl⟩
    simp [A.e_e r s m v hv, Submodule.Quotient.mk_smul]
  f_f r s m := by
    rintro _ ⟨v, hv, rfl⟩
    simp [A.f_f r s m v hv, Submodule.Quotient.mk_smul]
  e_f r s m := by
    rintro _ ⟨v, hv, rfl⟩
    simpa [map_sum] using congrArg S.mkQ (A.e_f r s m v hv)
  f_e r s m := by
    rintro _ ⟨v, hv, rfl⟩
    simpa [map_sum] using congrArg S.mkQ (A.f_e r s m v hv)

variable [FiniteDimensional k V]

/-- The dimension of a weight space splits along a stable subspace. -/
lemma finrank_restrict_add_quotient (hS : A.IsStable S) (hg : S ≤ ⨆ m, S ⊓ A.W m) (m : ℤ) :
    finrank k ((A.restrict hS).W m) + finrank k ((A.quotient hS hg).W m) = finrank k (A.W m) := by
  have h := (S.mkQ.domRestrict (A.W m)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rw [← h, add_comm]
  congr 1
  calc finrank k ((A.restrict hS).W m) = finrank k ↥(S ⊓ A.W m) := by
        rw [← Submodule.map_comap_subtype]
        exact (Submodule.equivMapOfInjective _ S.injective_subtype _).finrank_eq
    _ = finrank k ↥(S.comap (A.W m).subtype) := by
        rw [inf_comm, ← Submodule.map_comap_subtype]
        exact (Submodule.equivMapOfInjective _ (A.W m).injective_subtype _).finrank_eq.symm

variable {M : ℕ} {v : V}

omit [FiniteDimensional k V] in
/-- `e r` on the string of a vector of weight `m` killed by all `e r`, `r ≥ 1`. -/
lemma e_f_of_highest {m : ℤ} (hv : v ∈ A.W m) (he : ∀ r, r ≠ 0 → A.e r v = 0) (r j : ℕ) :
    A.e r (A.f j v) = if r ≤ j then qChoose q (m + r - j) r • A.f (j - r) v else 0 := by
  rw [A.e_f r j m v hv]
  split_ifs with h
  · rw [Finset.sum_eq_single r]
    · rw [Nat.sub_self, A.e_zero m v hv]
    · intro l hl hne
      rw [he (r - l) (by have := Finset.mem_range.1 hl; omega), map_zero, smul_zero]
    · exact fun hne => absurd (Finset.mem_range.2 (by omega)) hne
  · exact Finset.sum_eq_zero fun l hl => by
      rw [he (r - l) (by have := Finset.mem_range.1 hl; omega), map_zero, smul_zero]

omit [FiniteDimensional k V] in
/-- A part of the string of a vector of extreme weight that the operators do not leave spans a
stable graded subspace, which meets a weight space in at most the vector of that weight. -/
lemma span_string (hv : v ∈ A.W M) (he : ∀ r, r ≠ 0 → A.e r v = 0)
    (J : Set ℕ)
    (hE : ∀ j ∈ J, ∀ r ≤ j, A.f (j - r) v ≠ 0 → qChoose q ((M : ℤ) + r - j) r ≠ 0 → j - r ∈ J)
    (hF : ∀ j ∈ J, ∀ r, A.f (r + j) v ≠ 0 → qBinom q (r + j) r ≠ 0 → r + j ∈ J) :
    A.IsStable (Submodule.span k ((fun j => A.f j v) '' J)) ∧
      Submodule.span k ((fun j => A.f j v) '' J) ≤
        ⨆ m, Submodule.span k ((fun j => A.f j v) '' J) ⊓ A.W m ∧
      ∀ m, Submodule.span k ((fun j => A.f j v) '' J) ⊓ A.W m =
        Submodule.span k ((fun j => A.f j v) '' {j | j ∈ J ∧ (M : ℤ) - 2 * (j : ℕ) = m}) := by
  set S := Submodule.span k ((fun j => A.f j v) '' J) with hSdef
  have hmem : ∀ j ∈ J, A.f j v ∈ S := fun j hj => Submodule.subset_span ⟨j, hj, rfl⟩
  refine ⟨fun r => ⟨?_, ?_⟩, ?_, fun m => le_antisymm ?_ (le_inf ?_ ?_)⟩
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [A.e_f_of_highest hv he]
      split_ifs with h
      · by_cases h1 : A.f (j - r) v = 0
        · simp [h1]
        by_cases h2 : qChoose q ((M : ℤ) + r - j) r = 0
        · simp [h2]
        exact S.smul_mem _ (hmem _ (hE j hj r h h1 h2))
      · exact zero_mem _
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact S.smul_mem _ ha
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [A.f_f r j M v hv]
      by_cases h1 : A.f (r + j) v = 0
      · simp [h1]
      by_cases h2 : qBinom q (r + j) r = 0
      · simp [h2]
      exact S.smul_mem _ (hmem _ (hF j hj r h1 h2))
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact S.smul_mem _ ha
  · rw [hSdef, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_iSup_of_mem ((M : ℤ) - 2 * j) ⟨hmem j hj, A.f_mem j M v hv⟩
  · rintro x ⟨hxS, hxW⟩
    have hle : S ≤ Submodule.span k ((fun j => A.f j v) '' {j | j ∈ J ∧ (M : ℤ) - 2 *
      (j : ℕ) = m}) ⊔
        ⨆ l ≠ m, A.W l := by
      rw [hSdef, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      by_cases h : (M : ℤ) - 2 * j = m
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, ⟨hj, h⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _
          (Submodule.mem_iSup_of_mem h (A.f_mem j M v hv)))
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle hxS)
    have haW : a ∈ A.W m := by
      refine (Submodule.span_le.2 ?_) ha
      rintro _ ⟨j, ⟨-, h⟩, rfl⟩
      exact h ▸ A.f_mem j M v hv
    rw [Submodule.disjoint_def.1 (A.indep m) b (by simpa using sub_mem hxW haW) hb, add_zero]
    exact ha
  · exact Submodule.span_mono (Set.image_mono fun j hj => hj.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, ⟨-, h⟩, rfl⟩
    exact h ▸ A.f_mem j M v hv

/-- A vector killed by all `e r`, `r ≥ 1`, is killed by the `f j` above its weight. -/
theorem f_eq_zero_of_highest {m : ℤ} (hv : v ∈ A.W m) (he : ∀ r, r ≠ 0 → A.e r v = 0) {j : ℕ}
    (hj : m < j) : A.f j v = 0 := by
  obtain ⟨B, hB⟩ := ((Submodule.finite_ne_bot_of_iSupIndep A.indep).preimage
    (f := fun b : ℕ => m - 2 * (b : ℤ)) fun a _ b _ h => by dsimp only at h; omega).bddAbove
  have hzero : ∀ b, B < b → A.f b v = 0 := fun b hb => by
    by_contra h
    exact hb.not_ge (hB ((Submodule.ne_bot_iff _).2 ⟨_, A.f_mem b m v hv, h⟩))
  suffices ∀ d b, B < b + d → m < (b : ℕ) → A.f b v = 0 from this (B + 1) j (by omega) hj
  intro d
  induction d with
  | zero => exact fun b hb _ => hzero b hb
  | succ d ih =>
    intro b hb hm
    obtain ⟨p, hp⟩ : ∃ p : ℕ, 2 * (b : ℤ) - m = p := ⟨(2 * (b : ℤ) - m).toNat, by omega⟩
    have hu := A.f_mem b m v hv
    have hfu : ∀ r, r ≠ 0 → A.f r (A.f b v) = 0 := fun r hr => by
      rw [A.f_f r b m v hv, ih (r + b) (by omega) (by omega), smul_zero]
    have heu : A.e p (A.f b v) = 0 := by rw [A.e_f_of_highest hv he, if_neg (by omega)]
    have h := A.f_e p p (m - 2 * b) _ hu
    rw [heu, map_zero, Finset.sum_eq_single p
      (fun l hl hne => by
        rw [hfu (p - l) (by have := Finset.mem_range.1 hl; omega), map_zero, smul_zero])
      (fun hne => absurd (Finset.mem_range.2 (by omega)) hne), Nat.sub_self,
      A.f_zero _ _ hu, A.e_zero _ _ hu, show -(m - 2 * (b : ℤ)) + p - p = p by omega,
      qChoose_natCast, qBinom_self, one_smul] at h
    exact h.symm

/-- A non-zero vector killed by all `e r`, `r ≥ 1`, has a weight that is not negative. -/
theorem nonneg_of_highest {m : ℤ} (hv : v ∈ A.W m) (he : ∀ r, r ≠ 0 → A.e r v = 0)
    (hv0 : v ≠ 0) : 0 ≤ m := by
  by_contra h
  exact hv0 (by simpa [A.f_zero m v hv] using A.f_eq_zero_of_highest hv he (j := 0) (by omega))

variable [CharZero k]

/-- The weight spaces of `m` and `-m` have equal dimensions. -/
theorem finrank_neg (m : ℤ) : finrank k (A.W (-m)) = finrank k (A.W m) := by
  suffices ∀ (d : ℕ) (U : Type _) [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      (B : StringSystem q U), finrank k U = d → ∀ m, finrank k (B.W (-m)) = finrank k (B.W m) from
    this _ V A rfl m
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro U _ _ _ B hd
  -- It suffices to treat a system with an extreme weight that is not negative.
  suffices key : ∀ C : StringSystem q U, ∀ N : ℕ, C.W N ≠ ⊥ →
      (∀ m : ℤ, C.W m ≠ ⊥ → m.natAbs ≤ N) → ∀ m, finrank k (C.W (-m)) = finrank k (C.W m) by
    by_cases h : ∀ m, B.W m = ⊥
    · exact fun m => by rw [h, h]
    push Not at h
    obtain ⟨m₀, hm₀, hmax⟩ := (Submodule.finite_ne_bot_of_iSupIndep
      B.indep).toFinset.exists_max_image
      Int.natAbs (let ⟨l, hl⟩ := h; ⟨l, by simpa using hl⟩)
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm₀ hmax
    rcases Int.natAbs_eq m₀ with e | e
    · exact key B _ (e ▸ hm₀) hmax
    · intro m
      have h1 := key B.swap m₀.natAbs (by rwa [swap_W, ← e]) (fun l hl => by
        simpa using hmax (-l) hl) (-m)
      rw [swap_W, swap_W, neg_neg, neg_neg] at h1
      exact h1
  intro C N hN hmax m
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hN
  have he : ∀ r, r ≠ 0 → C.e r v = 0 := fun r hr => by
    by_contra h
    have := hmax _ ((Submodule.ne_bot_iff _).2 ⟨_, C.e_mem r N v hv, h⟩)
    omega
  have hf : ∀ j, N < j → C.f j v = 0 := fun j hj => by
    by_contra h
    have := hmax _ ((Submodule.ne_bot_iff _).2 ⟨_, C.f_mem j N v hv, h⟩)
    omega
  have hef : ∀ j ≤ N, C.e j (C.f j v) = qBinom q N j • v := fun j hj => by
    rw [C.e_f_of_highest hv he, if_pos le_rfl, Nat.sub_self, C.f_zero N v hv,
      show (N : ℤ) + j - j = N by ring, qChoose_natCast]
  have hle : ∀ j, C.f j v ≠ 0 → j ≤ N := fun j h => not_lt.1 fun hj => h (hf j hj)
  -- dimensions along a stable subspace whose two parts are known
  have split : ∀ (S : Submodule k U) (hS : C.IsStable S) (hg : S ≤ ⨆ m, S ⊓ C.W m), S ≠ ⊥ →
      finrank k ((C.restrict hS).W (-m)) = finrank k ((C.restrict hS).W m) →
      finrank k (C.W (-m)) = finrank k (C.W m) := fun S hS hg hne hres => by
    rw [← C.finrank_restrict_add_quotient hS hg, ← C.finrank_restrict_add_quotient hS hg, hres,
      ih _ (by
        have := S.finrank_quotient_add_finrank
        have := Submodule.one_le_finrank_iff.2 hne
        omega) _ (C.quotient hS hg) rfl]
  by_cases hA : ∃ j ≤ N, qBinom q N j = 0 ∧ C.f j v ≠ 0
  · -- the part of the string below the zeros of the binomials is a proper stable subspace
    obtain ⟨j₁, hj₁, hb₁, hx₁⟩ := hA
    obtain ⟨hS, hg, hWS⟩ := C.span_string hv he {j | j ≤ N ∧ qBinom q N j = 0}
      (fun j hj r hr hne hc => ⟨by have := hj.1; omega, by
        have h := qBinom_mul_qBinom_add q (M := N - (j - r)) (t := r) (j - r) (by
          have := hj.1; omega)
        rw [Nat.sub_add_cancel hr, Nat.sub_add_cancel (by have := hj.1; omega : j - r ≤ N), hj.2,
          mul_zero] at h
        rw [show (N : ℤ) + r - j = ((N - (j - r) : ℕ) : ℤ) by have := hj.1; omega,
          qChoose_natCast] at hc
        exact (mul_eq_zero.1 h.symm).resolve_right hc⟩)
      (fun j hj r hne hc => ⟨hle _ hne, by
        have h := qBinom_mul_qBinom_add q (M := N - j) (t := r) j (by
          have := hle _ hne; omega)
        rw [Nat.sub_add_cancel hj.1, hj.2, zero_mul, add_comm j r] at h
        exact (mul_eq_zero.1 h).resolve_left hc⟩)
    refine split _ hS hg ?_ (ih _ (hd ▸ Submodule.finrank_lt ?_) _ (C.restrict hS) rfl m)
    · exact (Submodule.ne_bot_iff _).2 ⟨_, Submodule.subset_span ⟨j₁, ⟨hj₁, hb₁⟩, rfl⟩, hx₁⟩
    · intro htop
      have hvS : v ∈ Submodule.span k ((fun j => C.f j v) '' {j | j ≤ N ∧ qBinom q N j = 0}) ⊓
          C.W N := ⟨htop ▸ Submodule.mem_top, hv⟩
      rw [hWS] at hvS
      refine hv0 ((Submodule.mem_bot k).1 ((Submodule.span_le.2 ?_) hvS))
      rintro _ ⟨j, ⟨⟨-, hb⟩, he'⟩, rfl⟩
      obtain rfl : j = 0 := by omega
      simp at hb
  · -- otherwise the whole string is symmetrical
    push Not at hA
    have hiff : ∀ j ≤ N, (C.f j v ≠ 0 ↔ qBinom q N j ≠ 0) := fun j hj =>
      ⟨fun h hb => h (hA j hj hb), fun hb h => by
        have := hef j hj
        rw [h, map_zero] at this
        exact hv0 ((smul_eq_zero.1 this.symm).resolve_left hb)⟩
    obtain ⟨hS, hg, hWS⟩ := C.span_string hv he Set.univ (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial)
    refine split _ hS hg ?_ ?_
    · exact (Submodule.ne_bot_iff _).2 ⟨_, Submodule.subset_span ⟨0, trivial, rfl⟩,
        by simpa [C.f_zero N v hv] using hv0⟩
    have hdim : ∀ l : ℤ, finrank k ((C.restrict hS).W l) =
        finrank k (Submodule.span k ((fun j => C.f j v) '' {j | (N : ℤ) - 2 * (j : ℕ) = l})) := by
      intro l
      rw [(Submodule.equivMapOfInjective _ (Submodule.injective_subtype _)
        ((C.restrict hS).W l)).finrank_eq]
      refine LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ ?_)
      show Submodule.map _ (Submodule.comap _ (C.W l)) = _
      rw [Submodule.map_comap_subtype, hWS]
      simp only [Set.mem_univ, true_and]
    rw [hdim, hdim]
    by_cases hex : ∃ j ≤ N, (N : ℤ) - 2 * (j : ℕ) = m
    · obtain ⟨j, hj, rfl⟩ := hex
      rw [show {l : ℕ | (N : ℤ) - 2 * (l : ℕ) = (N : ℤ) - 2 * j} = {j} by ext; simp,
        show {l : ℕ | (N : ℤ) - 2 * (l : ℕ) = -((N : ℤ) - 2 * j)} = {N - j} by
          ext; simp; omega]
      rw [Set.image_singleton, Set.image_singleton]
      by_cases hb : qBinom q N j = 0
      · rw [not_not.1 ((hiff j hj).not.2 (not_not.2 hb)),
          not_not.1 ((hiff (N - j) (by omega)).not.2 (not_not.2 (by rwa [qBinom_symm q hj])))]
      · rw [finrank_span_singleton ((hiff j hj).2 hb),
          finrank_span_singleton ((hiff (N - j) (by omega)).2 (by rwa [qBinom_symm q hj]))]
    · push Not at hex
      have hzero : ∀ l : ℤ, (l = m ∨ l = -m) →
          Submodule.span k ((fun j => C.f j v) '' {j | (N : ℤ) - 2 * (j : ℕ) = l}) = ⊥ := by
        intro l hl
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨j, hj, rfl⟩
        by_contra h
        have hjN := hle j h
        rcases hl with rfl | rfl
        · exact hex j hjN hj
        · exact hex (N - j) (by omega) (by simp at hj; omega)
      rw [hzero _ (Or.inl rfl), hzero _ (Or.inr rfl)]

end StringSystem

end Canon
