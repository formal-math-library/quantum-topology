import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Module

/-!
# String decompositions

Two forms of the decomposition of a vector space into strings of an operator `f`.

* For operators with `e f = 1 + a f e` and `e` locally nilpotent, every vector is uniquely
  `∑ n, f^(n) u_n` with `e u_n = 0`.
* For an `sl₂`-triple with a weight decomposition `W` in which `e` and `f` are locally nilpotent,
  every vector is uniquely `∑ n, f^(n) u_n` with `u_n` killed by `e` and of weights at least `n`.

Here `f^(n)` is `f ^ n` divided by any non-zero scalars.
-/

noncomputable section

namespace Canon.StringDecomposition

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
  (e f : Module.End K M) (fac : ℕ → K)

/-- The power `f ^ n` divided by the scalar `fac n`. -/
def dividedPow (n : ℕ) : Module.End K M := (fac n)⁻¹ • f ^ n

lemma pow_succ_apply (n : ℕ) (x : M) : (f ^ (n + 1)) x = f ((f ^ n) x) := by
  rw [pow_succ', Module.End.mul_apply]

section Boson

variable {e f} {a : K} (hrel : ∀ x, e (f x) = x + a • f (e x))
include hrel

lemma boson_e_pow_succ {u : M} (hu : e u = 0) (n : ℕ) :
    e ((f ^ (n + 1)) u) = (∑ s ∈ Finset.range (n + 1), a ^ s) • (f ^ n) u := by
  induction n with
  | zero => simp [hrel, hu]
  | succ n ih =>
    rw [pow_succ_apply f (n + 1), hrel, ih, map_smul, ← pow_succ_apply, geom_sum_succ (n := n + 1),
      smul_smul, add_comm, add_smul, one_smul]

lemma boson_e_pow_eq_zero {u : M} (hu : e u = 0) :
    ∀ n N : ℕ, n < N → (e ^ N) ((f ^ n) u) = 0
  | n, N + 1, h => by
    rw [pow_succ, Module.End.mul_apply]
    cases n with
    | zero => simp [hu]
    | succ m =>
      rw [boson_e_pow_succ hrel hu, map_smul, boson_e_pow_eq_zero hu m N (by omega), smul_zero]

lemma boson_e_pow_self {u : M} (hu : e u = 0) :
    ∀ n : ℕ, (e ^ n) ((f ^ n) u) =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), a ^ s) • u
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Module.End.mul_apply, boson_e_pow_succ hrel hu, map_smul,
      boson_e_pow_self hu n, smul_smul, Finset.prod_range_succ, mul_comm]

variable {fac} (hnil : ∀ x, ∃ m, (e ^ m) x = 0) (hfac : ∀ n, fac n ≠ 0)
  (hgeom : ∀ n : ℕ, ∑ s ∈ Finset.range (n + 1), a ^ s ≠ 0)
include hnil hfac hgeom

lemma boson_bijective : Function.Bijective
    (Finsupp.lsum K fun n => dividedPow f fac n ∘ₗ (LinearMap.ker e).subtype) := by
  set Φ := Finsupp.lsum K fun n => dividedPow f fac n ∘ₗ (LinearMap.ker e).subtype with hΦ
  have hmem : ∀ n (u : M), e u = 0 → (f ^ n) u ∈ LinearMap.range Φ := fun n u hu =>
    ⟨Finsupp.single n (fac n • ⟨u, LinearMap.mem_ker.2 hu⟩), by
      simp [Φ, dividedPow, smul_smul, inv_mul_cancel₀ (hfac n)]⟩
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    obtain ⟨N, hN, hmax⟩ := v.support.exists_max_image id (Finsupp.support_nonempty_iff.2 hne)
    have h := congrArg (e ^ N) hv
    simp only [Φ, map_zero, Finsupp.lsum_apply, Finsupp.sum, map_sum] at h
    rw [Finset.sum_eq_single_of_mem N hN] at h
    · simp only [dividedPow, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
        Submodule.subtype_apply] at h
      rw [boson_e_pow_self hrel (v N).2] at h
      simp only [smul_eq_zero, inv_eq_zero, hfac N, false_or, Finset.prod_eq_zero_iff] at h
      rcases h with ⟨j, -, hj⟩ | h
      · exact hgeom j hj
      · exact Finsupp.mem_support_iff.1 hN (Subtype.ext h)
    · intro n hn hnN
      simp [dividedPow, boson_e_pow_eq_zero hrel (v n).2 n N
        (lt_of_le_of_ne (hmax n hn) hnN)]
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro x -
    obtain ⟨m, hm⟩ := hnil x
    induction m generalizing x with
    | zero => rw [show x = 0 from hm]; exact zero_mem _
    | succ m ih =>
      rw [pow_succ, Module.End.mul_apply] at hm
      obtain ⟨v, hv⟩ := ih hm
      let y : M := v.sum fun n u =>
        ((fac n)⁻¹ * (∑ s ∈ Finset.range (n + 1), a ^ s)⁻¹) • (f ^ (n + 1)) (u : M)
      have hy : e y = e x := by
        rw [← hv]
        simp only [y, Φ, Finsupp.sum, map_sum, Finsupp.lsum_apply]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_smul, boson_e_pow_succ hrel (v n).2, smul_smul, mul_assoc,
          inv_mul_cancel₀ (hgeom n), mul_one]
        rfl
      rw [← sub_add_cancel x y]
      refine add_mem (hmem 0 (x - y) (by rw [map_sub, hy, sub_self])) ?_
      exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (hmem (n + 1) _ (v n).2)

end Boson

section Triple

variable (W : ℤ → Submodule K M)

/-- The vectors killed by `e` whose weights are at least `n`. -/
def stringTop (n : ℕ) : Submodule K M :=
  ⨆ (k : ℤ) (_ : (n : ℤ) ≤ k), LinearMap.ker e ⊓ W k

/-- The map that takes a family `(u_n)` of string tops to `∑ n, f^(n) u_n`. -/
def stringMap : (DirectSum ℕ fun n => stringTop e W n) →ₗ[K] M :=
  DirectSum.toModule K ℕ M fun n => dividedPow f fac n ∘ₗ (stringTop e W n).subtype

variable {e f W} {b : ℤ → K}
  (he : ∀ k, ∀ x ∈ W k, e x ∈ W (k + 2)) (hf : ∀ k, ∀ x ∈ W k, f x ∈ W (k - 2))
  (hrel : ∀ k, ∀ x ∈ W k, e (f x) = f (e x) + b k • x)

include hf in
lemma pow_mem {k : ℤ} {x : M} (hx : x ∈ W k) : ∀ n : ℕ, (f ^ n) x ∈ W (k - 2 * n)
  | 0 => by simpa using hx
  | n + 1 => by
    rw [pow_succ_apply, show k - 2 * ((n + 1 : ℕ) : ℤ) = k - 2 * n - 2 by push_cast; ring]
    exact hf _ _ (pow_mem hx n)

include hf hrel in
lemma triple_e_pow_succ {k : ℤ} {u : M} (hu : u ∈ W k) (heu : f (e u) = 0) :
    ∀ n : ℕ, e ((f ^ (n + 1)) u) =
      (∑ s ∈ Finset.range (n + 1), b (k - 2 * s)) • (f ^ n) u
  | 0 => by simp [hrel k u hu, heu]
  | n + 1 => by
    rw [pow_succ_apply f (n + 1), hrel _ _ (pow_mem hf hu (n + 1)), triple_e_pow_succ hu heu n,
      map_smul, ← pow_succ_apply, Finset.sum_range_succ _ (n + 1), add_smul]

variable (hγ : ∀ (k : ℤ) (n : ℕ), ∑ s ∈ Finset.range (n + 1), b (k - 2 * s) = 0 → (n : ℤ) = k)
  (hfnil : ∀ x, ∃ m, (f ^ m) x = 0)
include hf hrel hγ hfnil

lemma eq_zero_or_pow_eq_zero {k : ℤ} {u : M} (hu : u ∈ W k) (heu : f (e u) = 0) :
    u = 0 ∨ ∃ n : ℕ, (n : ℤ) = k ∧ (f ^ (n + 1)) u = 0 := by
  classical
  by_cases h0 : u = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have hm : ∃ m, (f ^ m) u = 0 := hfnil u
  obtain ⟨N, hN⟩ : ∃ N, Nat.find hm = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => h0 (by simpa [h] using Nat.find_spec hm)
  have hzero : (f ^ (N + 1)) u = 0 := hN ▸ Nat.find_spec hm
  have h := congrArg e hzero
  rw [map_zero, triple_e_pow_succ hf hrel hu heu, smul_eq_zero] at h
  rcases h with h | h
  · exact ⟨N, hγ _ _ h, hzero⟩
  · exact absurd h (Nat.find_min hm (by omega))

/-- The span of the members of strings that have weight `ν`. -/
lemma mem_span_strings (he : ∀ k, ∀ x ∈ W k, e x ∈ W (k + 2))
    (henil : ∀ x, ∃ m, (e ^ m) x = 0) {ν : ℤ} {x : M} (hx : x ∈ W ν) :
    x ∈ Submodule.span K {y | ∃ (k : ℤ) (n : ℕ) (u : M),
      u ∈ W k ∧ e u = 0 ∧ (n : ℤ) ≤ k ∧ k - 2 * n = ν ∧ (f ^ n) u = y} := by
  obtain ⟨m, hm⟩ := henil x
  induction m generalizing ν x with
  | zero => rw [show x = 0 from hm]; exact zero_mem _
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply] at hm
    have hex := ih (he ν x hx) hm
    suffices key : ∀ z ∈ Submodule.span K {y | ∃ (k : ℤ) (n : ℕ) (u : M),
        u ∈ W k ∧ e u = 0 ∧ (n : ℤ) ≤ k ∧ k - 2 * n = ν + 2 ∧ (f ^ n) u = y},
        ∃ y ∈ Submodule.span K {y | ∃ (k : ℤ) (n : ℕ) (u : M),
          u ∈ W k ∧ e u = 0 ∧ (n : ℤ) ≤ k ∧ k - 2 * n = ν ∧ (f ^ n) u = y},
          y ∈ W ν ∧ f (z - e y) = 0 ∧ (0 < ν + 2 → z = e y) by
      obtain ⟨y, hy, hyW, hfz, hpos⟩ := key _ hex
      have hxy : x - y ∈ W ν := sub_mem hx hyW
      have hfe : f (e (x - y)) = 0 := by rw [map_sub]; exact hfz
      rcases eq_zero_or_pow_eq_zero hf hrel hγ hfnil hxy hfe with h | ⟨n, hn, -⟩
      · rwa [sub_eq_zero.1 h]
      · have hz : e (x - y) = 0 := by rw [map_sub, hpos (by omega), sub_self]
        rw [← sub_add_cancel x y]
        refine add_mem (Submodule.subset_span ⟨ν, 0, x - y, hxy, hz, ?_, by simp, by simp⟩) hy
        omega
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, n, u, hu, heu, hnk, hν, rfl⟩ := hz
      have hfeu : f (e u) = 0 := by rw [heu, map_zero]
      rcases hnk.lt_or_eq with hlt | heq
      · have hc : ∑ s ∈ Finset.range (n + 1), b (k - 2 * s) ≠ 0 := fun h => hlt.ne (hγ k n h)
        refine ⟨(∑ s ∈ Finset.range (n + 1), b (k - 2 * s))⁻¹ • (f ^ (n + 1)) u,
          Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨k, n + 1, u, hu, heu, by omega, by push_cast; omega, rfl⟩), ?_, ?_, ?_⟩
        · exact Submodule.smul_mem _ _
            ((show k - 2 * ((n + 1 : ℕ) : ℤ) = ν by push_cast; omega) ▸ pow_mem hf hu (n + 1))
        all_goals rw [map_smul, triple_e_pow_succ hf hrel hu hfeu, inv_smul_smul₀ hc]
        · rw [sub_self, map_zero]
        · exact fun _ => rfl
      · refine ⟨0, zero_mem _, zero_mem _, ?_, fun h => absurd h (by omega)⟩
        rw [map_zero, sub_zero, ← pow_succ_apply]
        rcases eq_zero_or_pow_eq_zero hf hrel hγ hfnil hu hfeu with h | ⟨n', hn', h⟩
        · simp [h]
        · rwa [show n = n' by omega]
    | zero => exact ⟨0, zero_mem _, zero_mem _, by simp, fun _ => by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨y, hy, hyW, h1, h2⟩ := hz
      obtain ⟨y', hy', hyW', h1', h2'⟩ := hw
      refine ⟨y + y', add_mem hy hy', add_mem hyW hyW', ?_, fun h => ?_⟩
      · rw [map_add, add_sub_add_comm, map_add, h1, h1', add_zero]
      · rw [map_add, h2 h, h2' h]
    | smul c z _ hz =>
      obtain ⟨y, hy, hyW, h1, h2⟩ := hz
      refine ⟨c • y, Submodule.smul_mem _ c hy, Submodule.smul_mem _ c hyW, ?_, fun h => ?_⟩
      · rw [map_smul, ← smul_sub, map_smul, h1, smul_zero]
      · rw [map_smul, h2 h]

omit hγ hfnil in
lemma triple_e_pow_eq_zero {k : ℤ} {u : M} (hu : u ∈ W k) (heu : e u = 0) :
    ∀ n N : ℕ, n < N → (e ^ N) ((f ^ n) u) = 0
  | n, N + 1, h => by
    rw [pow_succ, Module.End.mul_apply]
    cases n with
    | zero => simp [heu]
    | succ m =>
      rw [triple_e_pow_succ hf hrel hu (by rw [heu, map_zero]), map_smul,
        triple_e_pow_eq_zero hu heu m N (by omega), smul_zero]

omit hγ hfnil in
lemma triple_e_pow_self {k : ℤ} {u : M} (hu : u ∈ W k) (heu : e u = 0) :
    ∀ n : ℕ, (e ^ n) ((f ^ n) u) =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), b (k - 2 * s)) • u
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Module.End.mul_apply,
      triple_e_pow_succ hf hrel hu (by rw [heu, map_zero]), map_smul,
      triple_e_pow_self hu heu n, smul_smul, Finset.prod_range_succ, mul_comm]

variable {fac} (hfac : ∀ n, fac n ≠ 0) (hindep : iSupIndep W) (htop : ⨆ k, W k = ⊤)
  (henil : ∀ x, ∃ m, (e ^ m) x = 0)
include he henil hfac hindep htop

lemma stringMap_bijective : Function.Bijective (stringMap e f fac W) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hsupp : (DFinsupp.support v).Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => hne (DFinsupp.support_eq_empty.1 h)
    obtain ⟨N, hN, hmax⟩ := (DFinsupp.support v).exists_max_image id hsupp
    have h := congrArg (e ^ N) hv
    conv_lhs at h => rw [← DirectSum.sum_support_of v]
    simp only [map_sum, map_zero, stringMap, ← DirectSum.lof_eq_of K,
      DirectSum.toModule_lof] at h
    rw [Finset.sum_eq_single_of_mem N hN] at h
    · obtain ⟨w, hw, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (v N).2
      have hw' : ∀ k, w k = 0 ∨ ((N : ℤ) ≤ k ∧ w k ∈ W k ∧ e (w k) = 0) := by
        intro k
        by_cases hk : (N : ℤ) ≤ k
        · have := hw k
          rw [iSup_pos hk] at this
          exact Or.inr ⟨hk, this.2, this.1⟩
        · have := hw k
          rw [iSup_neg hk, Submodule.mem_bot] at this
          exact Or.inl this
      let c : ℤ → K := fun k => ∏ j ∈ Finset.range N, ∑ s ∈ Finset.range (j + 1), b (k - 2 * s)
      have h' : ∑ k ∈ w.support, c k • w k = 0 := by
        simp only [dividedPow, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
          Submodule.subtype_apply, smul_eq_zero, inv_eq_zero, hfac N, false_or] at h
        rw [← hsum, Finsupp.sum, map_sum, map_sum] at h
        rw [← h]
        refine Finset.sum_congr rfl fun k hk => ?_
        rcases hw' k with hz | ⟨-, hkW, hke⟩
        · exact absurd hz (Finsupp.mem_support_iff.1 hk)
        · exact (triple_e_pow_self hf hrel hkW hke N).symm
      have hzero : ∀ k ∈ w.support, c k • w k = 0 :=
        iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero W |>.1 hindep w.support _
          (fun k hk => by
            rcases hw' k with hz | ⟨-, hkW, -⟩
            · rw [hz, smul_zero]; exact zero_mem _
            · exact Submodule.smul_mem _ _ hkW) h'
      refine DFinsupp.mem_support_iff.1 hN (Subtype.ext ?_)
      rw [← hsum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rcases hw' k with hz | ⟨hNk, -, -⟩
      · exact hz
      · rcases smul_eq_zero.1 (hzero k hk) with hc | hz
        · obtain ⟨j, hj, hjz⟩ := Finset.prod_eq_zero_iff.1 hc
          have := hγ k j hjz
          have := Finset.mem_range.1 hj
          omega
        · exact hz
    · intro n hn hnN
      have hlt : n < N := lt_of_le_of_ne (hmax n hn) hnN
      simp only [dividedPow, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
        Submodule.subtype_apply, smul_eq_zero]
      refine Or.inr (Submodule.iSup_induction (motive := fun y => (e ^ N) ((f ^ n) y) = 0) _
        (v n).2 (fun k y hy => ?_) (by simp) fun p r hp hr => by simp [hp, hr])
      by_cases hk : (n : ℤ) ≤ k
      · rw [iSup_pos hk] at hy
        exact triple_e_pow_eq_zero hf hrel hy.2 hy.1 n N hlt
      · rw [iSup_neg hk, Submodule.mem_bot] at hy
        simp [hy]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← htop]
    refine iSup_le fun ν x hx => ?_
    have := mem_span_strings hf hrel hγ hfnil he henil hx
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨k, n, u, hu, heu, hnk, -, rfl⟩
    refine ⟨DirectSum.lof K ℕ (fun n => stringTop e W n) n
      (fac n • ⟨u, Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hnk ⟨heu, hu⟩)⟩), ?_⟩
    simp [stringMap, dividedPow, DirectSum.toModule_lof, smul_smul, mul_inv_cancel₀ (hfac n)]

end Triple

end Canon.StringDecomposition
