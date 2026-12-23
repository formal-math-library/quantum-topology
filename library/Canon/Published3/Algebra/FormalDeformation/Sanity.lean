/-
Tests for formal deformations of an associative algebra.
-/
import Canon.Published3.Algebra.FormalDeformation
import Canon.Hadic.Basic.Sanity
import Canon.Hadic.QUEAlgebra
import Canon.Lemmas.Links3.Algebra.DiscreteDeformation
import Canon.Lemmas.FormalHom.SeriesOfComplete
import Canon.Lemmas.Hadic.FormalSeriesComplete
import Canon.Lemmas.Hadic.FreeQuotient
import Canon.Lemmas.Hadic.SeriesTopology
import Canon.Lemmas.Poisson.SmallQuantization
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for `Published3.IsFormalDeformation`

* `isFormalDeformation_iff`: for a discrete algebra, completeness and no torsion in place of a
  topological basis.
* `isFormalDeformation_iff_free_quotient`: for any topology, quotients by the powers of `h` that are
  free over the truncated power series in place of a topological basis.
* `existsUnique_coeff`, `existsUnique_sum`, `nonempty_linearEquiv`: a formal deformation of `B`
  consists of the series `∑ bᵢ hⁱ` with coefficients in `B`, with another multiplication.
* `isFormalDeformation_iff_deformationQuantization`: for a commutative algebra these are the
  deformation quantizations; quantized universal enveloping algebras are formal deformations.
* Examples: `B⟦h⟧` for every complete topological algebra `B`, for instance `k⟦x, h⟧`, a
  noncommutative deformation of a commutative algebra, and the only deformation of `k`.
* Non-examples: algebras that are not complete, not separated or have torsion, a reduction that is
  not linear and one that is not onto.
-/

namespace Published3.FormalDeformationSanity

open PowerSeries Finset

variable {k : Type*} [Field k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k B]
  {J : Ideal B} [J.IsTwoSided] {π : A →+* B}

/-- In place of a topological basis one can ask that `A` is separated and complete for the `h`-adic
topology and has no `h`-torsion. -/
theorem isFormalDeformation_iff [Nontrivial B] :
    IsFormalDeformation k (⊥ : Ideal B) π ↔
      (IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A ∧ ∀ a : A, (X : k⟦X⟧) • a = 0 → a = 0) ∧
        (∀ (c : k) (a : A), π ((C c : k⟦X⟧) • a) = c • π a) ∧ Function.Surjective π ∧
          ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b := by
  rw [← Hadic.isTopologicallyFree_iff_isAdicComplete_and_torsionFree, isFormalDeformation_bot_iff]

/-- A formal deformation has no `h`-torsion. -/
theorem eq_zero_of_X_smul (h : IsFormalDeformation k J π) {a : A} (ha : (X : k⟦X⟧) • a = 0) :
    a = 0 :=
  h.isTopologicallyFree.isAdicComplete_and_torsionFree.2 a ha

/-- The reduction of a power series is its constant coefficient. -/
theorem map_algebraMap (h : IsFormalDeformation k J π) (f : k⟦X⟧) :
    π (algebraMap k⟦X⟧ A f) = algebraMap k B (constantCoeff f) := by
  have h0 : π ((X : k⟦X⟧) • algebraMap k⟦X⟧ A (PowerSeries.mk fun p => PowerSeries.coeff (p + 1) f))
      = 0 := (h.map_eq_zero_iff _).2 ⟨_, rfl⟩
  have h1 : algebraMap k⟦X⟧ A f =
      (X : k⟦X⟧) • algebraMap k⟦X⟧ A (PowerSeries.mk fun p => PowerSeries.coeff (p + 1) f) +
        (C (constantCoeff f) : k⟦X⟧) • (1 : A) := by
    conv_lhs => rw [eq_X_mul_shift_add_const f]
    rw [map_add, map_mul, Algebra.smul_def, Algebra.smul_def, mul_one]
  rw [h1, map_add, h0, zero_add, h.map_C_smul, map_one, Algebra.algebraMap_eq_smul_one]

/-- Powers of `h` can be cancelled. -/
theorem eq_of_X_pow_smul (h : IsFormalDeformation k J π) {a b : A} (n : ℕ)
    (hab : (X ^ n : k⟦X⟧) • a = (X ^ n : k⟦X⟧) • b) : a = b := by
  induction n with
  | zero => simpa using hab
  | succ n ih =>
    refine ih (sub_eq_zero.1 (eq_zero_of_X_smul h ?_))
    rw [smul_sub, smul_smul, smul_smul, ← pow_succ', hab, sub_self]

/-- Once every element of `B` has a chosen lift `s b`, every element of a formal deformation has
exactly one expansion `∑ hⁱ s (bᵢ)`. -/
theorem existsUnique_coeff (h : IsFormalDeformation k J π) {s : B → A} (hs : ∀ b, π (s b) = b)
    (a : A) :
    ∃! b : ℕ → B, ∀ n, ∃ c, a - ∑ i ∈ range n, (X ^ i : k⟦X⟧) • s (b i) = (X ^ n : k⟦X⟧) • c := by
  have hstep : ∀ r : A, ∃ r', r - s (π r) = (X : k⟦X⟧) • r' := fun r =>
    (h.map_eq_zero_iff _).1 (by rw [map_sub, hs, sub_self])
  choose g hg using hstep
  have hb : ∀ n, ∃ c, a - ∑ i ∈ range n, (X ^ i : k⟦X⟧) • s (π (g^[i] a)) =
      (X ^ n : k⟦X⟧) • c := fun n => ⟨g^[n] a, by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← sub_sub, ih, ← smul_sub, hg, Function.iterate_succ_apply', smul_smul,
        pow_succ]⟩
  refine ⟨fun i => π (g^[i] a), hb, fun b' hb' => ?_⟩
  · have hsum : ∀ n, ∃ c, ∑ i ∈ range n, (X ^ i : k⟦X⟧) • s (b' i) -
        ∑ i ∈ range n, (X ^ i : k⟦X⟧) • s (π (g^[i] a)) = (X ^ n : k⟦X⟧) • c := fun n => by
      obtain ⟨c', hc'⟩ := hb' n
      obtain ⟨c, hc⟩ := hb n
      exact ⟨c - c', by rw [smul_sub, ← hc, ← hc']; abel⟩
    funext m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      obtain ⟨c, hc⟩ := hsum (m + 1)
      rw [sum_range_succ, sum_range_succ,
        sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi)], add_sub_add_left_eq_sub,
        ← smul_sub, pow_succ, mul_smul] at hc
      have h0 := congrArg π (eq_of_X_pow_smul h m hc)
      rw [map_sub, hs, hs, (h.map_eq_zero_iff _).2 ⟨c, rfl⟩] at h0
      exact sub_eq_zero.1 h0

/-- Every series `∑ hⁱ s (bᵢ)` has exactly one sum in a formal deformation. -/
theorem existsUnique_sum (h : IsFormalDeformation k J π) (s : B → A) (b : ℕ → B) :
    ∃! a : A, ∀ n, ∃ c, a - ∑ i ∈ range n, (X ^ i : k⟦X⟧) • s (b i) = (X ^ n : k⟦X⟧) • c := by
  have hA := h.isTopologicallyFree.isAdicComplete_and_torsionFree.1
  obtain ⟨a, ha⟩ := (Hadic.isPrecomplete_span_iff (X : k⟦X⟧)).1 hA.toIsPrecomplete fun i => s (b i)
  refine ⟨a, ha, fun a' ha' => sub_eq_zero.1 ?_⟩
  refine (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 hA.toIsHausdorff _ fun n => ?_
  obtain ⟨c, hc⟩ := ha n
  obtain ⟨c', hc'⟩ := ha' n
  exact ⟨c' - c, by rw [smul_sub, ← hc, ← hc', sub_sub_sub_cancel_right]⟩

/-- For every complete topological algebra `B` the algebra `B⟦h⟧` of formal power series, with the
constant coefficient as reduction, is a formal deformation of `B`. -/
theorem isFormalDeformation_formalSeries (k : Type*) {B : Type*} [Field k] [Ring B] [Algebra k B]
    (J : Ideal B) [J.IsTwoSided] (hJ : J ≠ ⊤)
    (hB : ∀ f : ℕ → B, (∀ n, f (n + 1) - f n ∈ J ^ n) → ∃! b, ∀ n, b - f n ∈ J ^ n) :
    IsFormalDeformation k J ((constantCoeff (R := B)).comp
      (Hadic.FormalSeries.toPowerSeries (S := B)).toRingHom) := by
  have hX : ∀ x : Hadic.FormalSeries B, Hadic.FormalSeries.toPowerSeries ((X : k⟦X⟧) • x) =
      X * Hadic.FormalSeries.toPowerSeries x := fun x => by
    simpa using Hadic.FormalSeries.toPowerSeries_X_pow_smul (k := k) 1 x
  refine ⟨(Hadic.isTopologicallyFree_iff_isAdicComplete_and_torsionFree k).2
    ⟨inferInstance, fun a ha => ?_⟩, hJ, fun f hf => ?_, fun c a => ?_, fun b => ?_,
    fun a => ⟨fun ha => ?_, ?_⟩⟩
  · have h1 := hX a
    rw [ha, map_zero] at h1
    exact (map_eq_zero_iff _ Hadic.FormalSeries.toPowerSeries.injective).1
      (X_mul_cancel (h1.symm.trans (mul_zero _).symm))
  · exact Hadic.existsUnique_limit_powerSeries hB (f := f) hf
  · change constantCoeff (PowerSeries.map (algebraMap k B) (C c) *
      Hadic.FormalSeries.toPowerSeries a) = c • constantCoeff (Hadic.FormalSeries.toPowerSeries a)
    rw [map_mul, map_C, constantCoeff_C, Algebra.smul_def]
  · exact ⟨Hadic.FormalSeries.toPowerSeries.symm (C b), constantCoeff_C b⟩
  · obtain ⟨b, hb⟩ := X_dvd_iff.2 ha
    exact ⟨Hadic.FormalSeries.toPowerSeries.symm b,
      Hadic.FormalSeries.toPowerSeries.injective (by rw [hX]; exact hb)⟩
  · rintro ⟨b, rfl⟩
    change constantCoeff (Hadic.FormalSeries.toPowerSeries ((X : k⟦X⟧) • b)) = 0
    rw [hX, map_mul, constantCoeff_X, zero_mul]

/-- In particular `B⟦h⟧` is a formal deformation of every discrete algebra `B ≠ 0`. -/
theorem isFormalDeformation_formalSeries_bot (k B : Type*) [Field k] [Ring B] [Algebra k B]
    [Nontrivial B] : IsFormalDeformation k (⊥ : Ideal B) ((constantCoeff (R := B)).comp
      (Hadic.FormalSeries.toPowerSeries (S := B)).toRingHom) :=
  isFormalDeformation_formalSeries k ⊥ bot_ne_top Hadic.existsUnique_limit_bot

/-- The algebra `k⟦x, h⟧` is a formal deformation of `k⟦x⟧` with the `x`-adic topology. -/
theorem isFormalDeformation_powerSeries (k : Type*) [Field k] :
    IsFormalDeformation k (Ideal.span {(X : k⟦X⟧)}) ((constantCoeff (R := k⟦X⟧)).comp
      (Hadic.FormalSeries.toPowerSeries (S := k⟦X⟧)).toRingHom) := by
  have h : Ideal.span {(X : k⟦X⟧)} = (⊥ : Ideal k).comap (constantCoeff (R := k)) := by
    ext f
    rw [Ideal.mem_span_singleton, X_dvd_iff, Ideal.mem_comap, Ideal.mem_bot]
  refine isFormalDeformation_formalSeries k _ (fun h1 => ?_) ?_
  · have h2 : (1 : k⟦X⟧) ∈ Ideal.span {(X : k⟦X⟧)} := h1 ▸ Submodule.mem_top
    simp [h] at h2
  · rw [h]
    exact fun f => Hadic.existsUnique_limit_powerSeries Hadic.existsUnique_limit_bot (f := f)

/-- If `A` is a formal deformation of `B`, then every Cauchy sequence in `B` has a limit. -/
theorem exists_limit (h : IsFormalDeformation k J π) (f : ℕ → B)
    (hf : ∀ n, f (n + 1) - f n ∈ J ^ n) : ∃ b, ∀ n, b - f n ∈ J ^ n := by
  have h1 (n : ℕ) : J.comap π ^ n ≤ (J ^ n).comap π := by
    induction n with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ, Ideal.IsTwoSided.pow_succ, Ideal.mul_le]
      intro r hr s hs
      rw [Ideal.mem_comap, map_mul]
      exact Ideal.mul_mem_mul hr (ih hs)
  have h2 (n : ℕ) : J ^ n ≤ (J.comap π ^ n).map π := by
    induction n with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top, Ideal.map_top]
    | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ, Ideal.IsTwoSided.pow_succ, Ideal.mul_le]
      intro r hr s hs
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective π h.surjective).1 (ih hs)
      obtain ⟨b, rfl⟩ := h.surjective r
      rw [← map_mul]
      exact Ideal.mem_map_of_mem π (Ideal.mul_mem_mul hr ha)
  choose a ha haf using fun n =>
    (Ideal.mem_map_iff_of_surjective π h.surjective).1 (h2 n (hf n))
  obtain ⟨a₀, ha₀⟩ := h.surjective (f 0)
  obtain ⟨L, hL, -⟩ := h.existsUnique_limit (fun n => a₀ + ∑ i ∈ range n, a i) fun n => by
    rw [sum_range_succ, ← add_assoc, add_sub_cancel_left]
    exact ha n
  refine ⟨π L, fun n => ?_⟩
  have h3 := h1 n (hL n)
  rwa [Ideal.mem_comap, map_sub, map_add, map_sum, ha₀, sum_congr rfl fun i _ => haf i,
    sum_range_sub, add_sub_cancel] at h3

/-- The polynomials with the `x`-adic topology are not complete, so they have no formal
deformation. -/
theorem not_isFormalDeformation_span_X {π : A →+* Polynomial k} :
    ¬ IsFormalDeformation k (Ideal.span {(Polynomial.X : Polynomial k)}) π := by
  intro h
  obtain ⟨p, hp⟩ := exists_limit h (fun n => ∑ i ∈ range n, Polynomial.X ^ i) fun n => by
    rw [sum_range_succ, add_sub_cancel_left, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  have h1 := hp (p.natDegree + 2)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h1
  have h2 := h1 (p.natDegree + 1) (by omega)
  simp [Polynomial.coeff_X_pow] at h2

/-- For a nontrivial idempotent ideal the topology is not separated. -/
theorem not_isFormalDeformation_prod (k : Type*) [Field k] :
    ¬ IsFormalDeformation k (Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k))
      (RingHom.prodMap (constantCoeff (R := k)) (constantCoeff (R := k))) := by
  intro h
  have h1 (n : ℕ) : ((1, 0) : k⟦X⟧ × k⟦X⟧) ∈ (Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k)).comap
      (RingHom.prodMap (constantCoeff (R := k)) (constantCoeff (R := k))) ^ n := by
    have h2 : ((1, 0) : k⟦X⟧ × k⟦X⟧) ^ (n + 1) = (1, 0) := by simp
    rw [← h2]
    exact Ideal.pow_le_pow_right n.le_succ (Ideal.pow_mem_pow (by simp [Ideal.mem_prod]) _)
  have h3 := (h.existsUnique_limit (fun _ => 0) fun n => by rw [sub_zero]; exact zero_mem _).unique
    (fun n => by simpa using h1 n) fun n => by rw [sub_zero]; exact zero_mem _
  simpa using congrArg Prod.fst h3

/-- The zero algebra has no formal deformation. -/
theorem one_ne_zero_of_isFormalDeformation (h : IsFormalDeformation k J π) : (1 : B) ≠ 0 :=
  fun h1 => h.ne_top ((Ideal.eq_top_iff_one J).2 (h1 ▸ zero_mem J))

/-- A module that is complete for a topology in which `h` tends to zero is complete for the `h`-adic
one. -/
theorem isAdicComplete_of_existsUnique_limit (hπ : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b)
    (h : ∀ f : ℕ → A, (∀ n, f (n + 1) - f n ∈ J.comap π ^ n) →
      ∃! a, ∀ n, a - f n ∈ J.comap π ^ n) :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A := by
  have hX {n : ℕ} {a : A} (ha : a ∈ J.comap π ^ n) : (X : k⟦X⟧) • a ∈ J.comap π ^ (n + 1) := by
    rw [Ideal.IsTwoSided.pow_succ, ← one_mul a, ← smul_mul_assoc]
    refine Ideal.mul_mem_mul ?_ ha
    rw [Ideal.mem_comap, (hπ _).2 ⟨1, rfl⟩]
    exact zero_mem _
  have hX' (n : ℕ) (a : A) : (X ^ n : k⟦X⟧) • a ∈ J.comap π ^ n := by
    induction n with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hX ih
  refine { (Hadic.isHausdorff_span_iff _).2 fun x hx => ?_,
    (Hadic.isPrecomplete_span_iff _).2 fun b => ?_ with }
  · refine (h (fun _ => 0) fun n => by rw [sub_zero]; exact zero_mem _).unique (fun n => ?_)
      fun n => by rw [sub_zero]; exact zero_mem _
    obtain ⟨y, rfl⟩ := hx n
    rw [sub_zero]
    exact hX' n y
  · let f (N n : ℕ) : A := ∑ i ∈ range n, (X ^ i : k⟦X⟧) • b (N + i)
    have hb (N n : ℕ) : f N (n + 1) - f N n ∈ J.comap π ^ n := by
      rw [show f N (n + 1) = f N n + _ from sum_range_succ _ _, add_sub_cancel_left]
      exact hX' n _
    choose L hL _ using fun N => h _ (hb N)
    have hstep (N : ℕ) : L N = b N + (X : k⟦X⟧) • L (N + 1) := by
      refine (h _ (hb N)).unique (hL N) fun n => ?_
      cases n with
      | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
      | succ n =>
        have h1 : f N (n + 1) = (X : k⟦X⟧) • f (N + 1) n + b N := by
          simp only [f, sum_range_succ' _ n, pow_zero, one_smul, add_zero, smul_sum, smul_smul,
            ← pow_succ', add_assoc, add_comm 1]
        rw [h1, add_comm (b N), add_sub_add_right_eq_sub, ← smul_sub]
        exact hX (hL (N + 1) n)
    refine ⟨L 0, fun n => ⟨L n, ?_⟩⟩
    induction n with
    | zero => rw [range_zero, sum_empty, sub_zero, pow_zero, one_smul]
    | succ n ih =>
      rw [sum_range_succ, ← sub_sub, ih, hstep n, smul_add, add_sub_cancel_left, smul_smul,
        ← pow_succ]

/-- For a complete topology one can ask that the quotients of `A` by the powers of `h` are free over
the truncated power series. -/
theorem isFormalDeformation_iff_free_quotient :
    IsFormalDeformation k J π ↔
      (∀ n, 1 ≤ n → Module.Free (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)} ^ n)
        (A ⧸ (Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ A))) ∧ J ≠ ⊤ ∧
      (∀ f : ℕ → A, (∀ n, f (n + 1) - f n ∈ J.comap π ^ n) → ∃! a, ∀ n, a - f n ∈ J.comap π ^ n) ∧
      (∀ (c : k) (a : A), π ((C c : k⟦X⟧) • a) = c • π a) ∧ Function.Surjective π ∧
        ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b := by
  constructor
  · intro h
    exact ⟨fun n _ => h.isTopologicallyFree.free_quotient n, h.ne_top, h.existsUnique_limit,
      h.map_C_smul, h.surjective, h.map_eq_zero_iff⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    have := isAdicComplete_of_existsUnique_limit h₆ h₃
    exact ⟨(Hadic.isTopologicallyFree_iff_isAdicComplete_and_torsionFree k).2
      ⟨this, fun _ => Hadic.eq_zero_of_free_quotient h₁⟩, h₂, h₃, h₄, h₅, h₆⟩

/-- As a module over `k⟦h⟧`, a formal deformation of `B` is the module of formal series of vectors
of `B`, given by a basis. -/
theorem nonempty_linearEquiv_series (h : IsFormalDeformation k J π) {ι : Type*}
    (b : Module.Basis ι k B) : Nonempty (FormalHom.Series (ι →₀ k) ≃ₗ[k⟦X⟧] A) := by
  have := h.isTopologicallyFree.isAdicComplete_and_torsionFree.1
  choose e he using fun i => h.surjective (b i)
  have hπ : ∀ c : ι →₀ k, π (Finsupp.linearCombination k⟦X⟧ e (Finsupp.mapRange C (map_zero C) c)) =
      Finsupp.linearCombination k b c := fun c => by
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (f := C) (h := fun i (a : k⟦X⟧) => a • e i)
        (fun i => zero_smul _ _),
      Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    exact sum_congr rfl fun i _ => by rw [h.map_C_smul, he]
  obtain ⟨f, -⟩ := FormalHom.Series.exists_linearEquiv_of_span_of_indep
    (fun v hv => eq_zero_of_X_smul h hv) e
    (fun x => by
      obtain ⟨y, hy⟩ := (h.map_eq_zero_iff (x - Finsupp.linearCombination k⟦X⟧ e
        (Finsupp.mapRange C (map_zero C) (b.repr (π x))))).1 (by
          rw [map_sub, hπ, b.linearCombination_repr, sub_self])
      exact ⟨_, y, sub_eq_iff_eq_add'.1 hy⟩)
    (fun c hc => by
      have h1 := (h.map_eq_zero_iff _).2 hc
      rw [hπ] at h1
      exact linearIndependent_iff.1 b.linearIndependent c h1)
  exact ⟨f⟩

/-- As modules over `k⟦h⟧`, all formal deformations of `B` are isomorphic to `B⟦h⟧`. -/
theorem nonempty_linearEquiv (h : IsFormalDeformation k J π) :
    Nonempty (A ≃ₗ[k⟦X⟧] Hadic.FormalSeries B) := by
  have : Nontrivial B := ⟨1, 0, one_ne_zero_of_isFormalDeformation h⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_series h (Module.Basis.ofVectorSpace k B)
  obtain ⟨e'⟩ := nonempty_linearEquiv_series (isFormalDeformation_formalSeries_bot k B)
    (Module.Basis.ofVectorSpace k B)
  exact ⟨e.symm.trans e'⟩

/-- The deformation quantizations of a commutative algebra `A₀` are its formal deformations. -/
theorem isFormalDeformation_iff_deformationQuantization {A₀ : Type*} [CommRing A₀] [Algebra k A₀]
    [Nontrivial A₀] (π : A →+* A₀) :
    IsFormalDeformation k (⊥ : Ideal A₀) π ↔
      ∃ Q : DeformationQuantization k A₀ A, Q.reduction = π := by
  have e₀ : Hadic.FormalSeries A₀ ≃ₗ[k⟦X⟧] A₀⟦X⟧ :=
    { Hadic.FormalSeries.toPowerSeries (S := A₀) with
      map_smul' := fun f x => (Algebra.smul_def (A := A₀⟦X⟧) f _).symm }
  constructor
  · intro h
    obtain ⟨e⟩ := nonempty_linearEquiv h
    exact ⟨⟨π, map_algebraMap h, h.surjective, h.map_eq_zero_iff, ⟨e.trans e₀⟩⟩, rfl⟩
  · rintro ⟨Q, rfl⟩
    obtain ⟨e⟩ := Q.topologicallyFree
    obtain ⟨s, hs⟩ := (isFormalDeformation_formalSeries_bot k A₀).isTopologicallyFree
    refine isFormalDeformation_bot_iff.2 ⟨Hadic.isTopologicallyFree_of_isTopologicalBasis k
      (hs.map_equiv k (e₀.trans e.symm)), fun c a => ?_, Q.reduction_surjective,
      Q.reduction_eq_zero_iff⟩
    rw [Algebra.smul_def, map_mul, Q.reduction_algebraMap, constantCoeff_C, ← Algebra.smul_def]

/-- A deformation of a commutative algebra that is not commutative: the algebra over `k⟦h⟧` with
basis `1, x, y` and products `x y = h x`, `y x = 0`, `x² = 0`, `y² = h y`. -/
theorem exists_not_commutative (k : Type*) [Field k] :
    IsFormalDeformation k ⊥ (SmallPoisson.reduction k) ∧
      ∃ a b : SmallPoisson.Quantum k, a * b ≠ b * a :=
  ⟨(isFormalDeformation_iff_deformationQuantization _).2 ⟨SmallPoisson.quantization k, rfl⟩,
    _, _, SmallPoisson.Quantum.mul_ne_mul⟩

/-- A quantized universal enveloping algebra is a formal deformation of the enveloping algebra of a
Lie algebra. -/
theorem exists_isFormalDeformation_of_isQUEAlgebra.{u} {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} (h : Hadic.IsQUEAlgebra k Δ ε S) :
    ∃ (𝔤 : Type u) (_ : LieRing 𝔤) (_ : LieAlgebra k 𝔤)
      (π : A →+* UniversalEnvelopingAlgebra k 𝔤), IsFormalDeformation k ⊥ π := by
  obtain ⟨𝔤, i₁, i₂, π, h₁, h₂, h₃, -⟩ := h.exists_classicalLimit
  have : Nontrivial (UniversalEnvelopingAlgebra k 𝔤) :=
    (UniversalEnvelopingAlgebra.lift k (A := k) 0).toRingHom.domain_nontrivial
  exact ⟨𝔤, i₁, i₂, π, isFormalDeformation_bot_iff.2 ⟨h.isTopologicallyFree, h₁, h₂, h₃⟩⟩

/-- The only formal deformation of the field `k` is `k⟦h⟧`. -/
theorem bijective_algebraMap {π : A →+* k} (h : IsFormalDeformation k ⊥ π) :
    Function.Bijective (algebraMap k⟦X⟧ A) := by
  have hs : ∀ c : k, π (algebraMap k⟦X⟧ A (C c)) = c := fun c => by
    rw [map_algebraMap h, constantCoeff_C, Algebra.algebraMap_self_apply]
  have hf : ∀ (f : k⟦X⟧) (n : ℕ), ∃ c, algebraMap k⟦X⟧ A f - ∑ i ∈ range n,
      (X ^ i : k⟦X⟧) • algebraMap k⟦X⟧ A (C (PowerSeries.coeff i f)) = (X ^ n : k⟦X⟧) • c := by
    intro f n
    obtain ⟨g, hg⟩ : (X : k⟦X⟧) ^ n ∣ f - ∑ i ∈ range n, X ^ i * C (PowerSeries.coeff i f) := by
      refine X_pow_dvd_iff.2 fun m hm => ?_
      rw [map_sub, map_sum, sum_eq_single_of_mem m (mem_range.2 hm) fun i _ hi => ?_, sub_eq_zero]
      · rw [coeff_mul_C, coeff_X_pow_self, one_mul]
      · rw [coeff_mul_C, coeff_X_pow, if_neg hi.symm, zero_mul]
    exact ⟨algebraMap k⟦X⟧ A g, by
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, ← map_sub, hg]⟩
  constructor
  · intro f g hfg
    ext n
    exact congrFun ((existsUnique_coeff h hs (algebraMap k⟦X⟧ A f)).unique (hf f)
      (by rw [hfg]; exact hf g)) n
  · intro a
    obtain ⟨b, hb, -⟩ := existsUnique_coeff h hs a
    refine ⟨PowerSeries.mk b, (existsUnique_sum h (fun c => algebraMap k⟦X⟧ A (C c)) b).unique
      (fun n => ?_) hb⟩
    simpa using hf (PowerSeries.mk b) n

/-- The polynomials over `k⟦h⟧` are not a formal deformation of the polynomials over `k`, as they
are not complete. -/
theorem not_isFormalDeformation_polynomial (k : Type*) [Field k] :
    ¬ IsFormalDeformation k ⊥ (Polynomial.mapRingHom (constantCoeff (R := k))) := by
  intro h
  obtain ⟨p, hp, -⟩ := existsUnique_sum h (fun q => q.map C) fun i => Polynomial.X ^ i
  obtain ⟨c, hc⟩ := hp (p.natDegree + 2)
  have h1 := congrArg (fun q => PowerSeries.coeff (p.natDegree + 1)
    (Polynomial.coeff q (p.natDegree + 1))) hc
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), Polynomial.map_pow,
    Polynomial.map_X, Polynomial.coeff_X_pow, smul_eq_mul, map_sub, map_sum, map_zero] at h1
  rw [sum_eq_single_of_mem (p.natDegree + 1) (by simp) fun i _ hi => by
      rw [if_neg hi.symm, mul_zero, map_zero],
    if_pos rfl, mul_one, coeff_X_pow_self, coeff_X_pow_mul', if_neg (by omega), zero_sub,
    neg_eq_zero] at h1
  exact one_ne_zero h1

/-- The algebra `k` itself, on which `h` acts as `0`, is not a formal deformation of an algebra. -/
theorem not_isFormalDeformation_quotient (π : k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)} →+* B) :
    ¬ IsFormalDeformation k J π := fun h =>
  Hadic.not_isTopologicallyFree_quotient k h.isTopologicallyFree

/-- The reduction is linear: the complex conjugate of the constant coefficient does not make `ℂ⟦h⟧`
a formal deformation of `ℂ`. -/
theorem not_isFormalDeformation_conj :
    ¬ IsFormalDeformation ℂ ⊥ ((starRingEnd ℂ).comp (constantCoeff (R := ℂ))) := by
  intro h
  have h1 := h.map_C_smul Complex.I 1
  have h2 : -Complex.I = Complex.I := by simpa using h1
  exact Complex.I_ne_zero (self_eq_neg.1 h2.symm)

/-- The reduction is onto: `k⟦h⟧` is not a formal deformation of the polynomials over `k`. -/
theorem not_isFormalDeformation_C (k : Type*) [Field k] :
    ¬ IsFormalDeformation k ⊥ ((Polynomial.C (R := k)).comp (constantCoeff (R := k))) := by
  intro h
  obtain ⟨f, hf⟩ := h.surjective Polynomial.X
  exact Polynomial.X_ne_C _ hf.symm

end Published3.FormalDeformationSanity
