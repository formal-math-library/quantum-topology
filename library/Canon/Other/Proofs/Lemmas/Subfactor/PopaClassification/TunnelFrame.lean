import Canon.Other.Proofs.Lemmas.Subfactor.ExtremalTower
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Basic
import Canon.Other.Proofs.Lemmas.Subfactor.TowerBasis

/-!
# Frames along a tunnel

The unit of a level `S j` of a tunnel is `∑ a e j a⋆` for finitely many `a` in `S (j + 1)`. These
are a frame of `S (j + 1)` over `S (j + 2)`, and `λ^(-1/2) a e j` is one of `S j` over `S (j + 1)`,
so each level has frames over the later ones and `λ⁻¹` is the index. If the first step is
extremal, the weight of such a frame on the relative commutant is a power of `λ⁻¹` times the trace.

## Main results

* `Canon.Subfactor.PopaClassification.IsTunnel.index_one_eq`
* `Canon.Subfactor.PopaClassification.IsTunnel.exists_frame`
-/

noncomputable section

universe u

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ}

/-- Expectations onto nested subfactors compose to the one onto the smaller. -/
theorem condExp_condExp {P Q : Subfactor M} (hPQ : (P : Set M) ⊆ Q) (x : M) :
    (P.condExp (Q.condExp x : M) : M) = P.condExp x := by
  refine congrArg Subtype.val (P.condExp_eq_of_trace_mul (a := P.condExp x) fun y => ?_)
  rw [P.trace_mul_condExp, Q.trace_mul_condExp ⟨y, hPQ y.2⟩]

/-- A finite family in `S i` expands every element of `S i` over `S n`. -/
def IsExpansion (S : ℕ → Subfactor M) (i n : ℕ) {ι : Type*} [Fintype ι] (b : ι → M) : Prop :=
  (∀ k, b k ∈ S i) ∧ ∀ y ∈ S i, y = ∑ k, b k * ((S n).condExp (star (b k) * y) : M)

namespace IsExpansion

variable {i n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ι → M} {c : κ → M}

/-- The expansion of a product from the other side. -/
theorem sum_condExp_mul (h : IsExpansion S i n b) {y : M} (hy : y ∈ S i) :
    ∑ k, ((S n).condExp (y * b k) : M) * star (b k) = y := by
  have := congrArg star (h.2 _ (star_mem hy))
  simp only [star_star, star_sum, star_mul, ← StarMemClass.coe_star, ← condExp_star] at this
  exact this.symm

/-- The weight `x ↦ ∑ tr (b x b⋆)` is the same for all expansions, on the commutant of `S n`. -/
theorem sum_tr_eq (hb : IsExpansion S i n b) (hc : IsExpansion S i n c) {x : M}
    (hx : ∀ y ∈ S n, y * x = x * y) :
    ∑ k, tr (b k * x * star (b k)) = ∑ l, tr (c l * x * star (c l)) := by
  have h : ∀ k, tr (b k * x * star (b k)) = ∑ l, tr (((S n).condExp (star (c l) * b k) : M) *
      star (b k) * (c l * x)) := fun k => by
    rw [tr_mul_comm, ← mul_assoc]
    nth_rewrite 2 [hc.2 _ (hb.1 k)]
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, mul_assoc, hx _ ((S n).condExp (star (c l) * b k)).2, ← mul_assoc, ← mul_assoc,
      tr_mul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (c l) x]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_sum, ← Finset.sum_mul, hb.sum_condExp_mul (star_mem (hc.1 l)), ← mul_assoc,
    ← tr_mul_comm, ← mul_assoc, tr_mul_comm, mul_assoc]

/-- Expansions compose. -/
theorem mul {m : ℕ} (hb : IsExpansion S i n b) (hc : IsExpansion S n m c)
    (hin : (S n : Set M) ⊆ S i) (hnm : (S m : Set M) ⊆ S n) :
    IsExpansion S i m fun p : ι × κ => b p.1 * c p.2 := by
  refine ⟨fun p => mul_mem (hb.1 p.1) (hin (hc.1 p.2)), fun y hy => ?_⟩
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [hb.2 y hy]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [hc.2 _ ((S n).condExp (star (b k) * y)).2]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := congrArg Subtype.val
    ((S n).condExp_mul_left ⟨star (c l), star_mem (hc.1 l)⟩ (star (b k) * y))
  simp only [MulMemClass.coe_mul] at h
  rw [← h, condExp_condExp hnm, ← mul_assoc, star_mul, ← mul_assoc (star (c l))]

end IsExpansion

theorem isExpansion_one (S : ℕ → Subfactor M) (i : ℕ) :
    IsExpansion S i i fun _ : Fin 1 => (1 : M) :=
  ⟨fun _ => one_mem _, fun y hy => by simpa using ((congrArg Subtype.val
    ((S i).condExp_coe ⟨y, hy⟩)).symm)⟩

namespace IsTunnel

variable (h : IsTunnel S e lam)

include h

theorem subset {i n : ℕ} (hin : i ≤ n) : (S n : Set M) ⊆ S i := by
  induction hin with
  | refl => exact subset_rfl
  | step _ ih => exact (h.antitone _).trans ih

theorem tr_mul_proj (j : ℕ) {s : M} (hs : s ∈ S (j + 1)) : tr (s * e j) = (lam : ℂ) * tr s := by
  rw [← (S (j + 1)).trace_mul_condExp ⟨s, hs⟩, h.condExp_proj, mul_smul_comm, mul_one, map_smul,
    smul_eq_mul]

theorem lam_ne_zero : (lam : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 h.lam_pos.ne'

theorem mul_proj_injective (j : ℕ) {s t : M} (hs : s ∈ S (j + 1)) (ht : t ∈ S (j + 1))
    (he : s * e j = t * e j) : s = t := by
  have key : ∀ u ∈ S (j + 1), ((S (j + 1)).condExp (u * e j) : M) = (lam : ℂ) • u := by
    intro u hu
    have := congrArg Subtype.val ((S (j + 1)).condExp_mul_left ⟨u, hu⟩ (e j))
    simp only [MulMemClass.coe_mul] at this
    rw [this, h.condExp_proj, mul_smul_comm, mul_one]
  refine smul_right_injective M h.lam_ne_zero ?_
  show (lam : ℂ) • s = (lam : ℂ) • t
  rw [← key s hs, ← key t ht, he]

/-- The push-down onto the next level. -/
theorem exists_mul_proj_eq (j : ℕ) {x : M} (hx : x ∈ S j) :
    ∃ s ∈ S (j + 1), x * e j = s * e j := by
  have hs := h.span j x hx
  clear hx
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    refine ⟨a * ((S (j + 2)).condExp b : M),
      mul_mem ha (h.antitone (j + 1) ((S (j + 2)).condExp b).2), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_assoc (e j), h.corner j b hb, mul_assoc]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, hy⟩ := hy
    obtain ⟨b, hb, hz⟩ := hz
    exact ⟨a + b, add_mem ha hb, by rw [add_mul, hy, hz, add_mul]⟩
  | smul c y _ hy =>
    obtain ⟨a, ha, hy⟩ := hy
    exact ⟨c • a, SMulMemClass.smul_mem c ha, by rw [smul_mul_assoc, hy, smul_mul_assoc]⟩

theorem proj_ne_zero (j : ℕ) : e j ≠ 0 := fun h0 => h.lam_ne_zero (by
  have := h.tr_mul_proj j (one_mem _)
  simpa [h0, tr_one] using this.symm)

/-- The unit is a sum of conjugates of `e j` by elements of the next level. -/
theorem exists_partition (j : ℕ) :
    ∃ (m : ℕ) (a : Fin m → M), (∀ k, a k ∈ S (j + 1)) ∧ ∑ k, a k * e j * star (a k) = 1 := by
  let p : S j := ⟨e j, h.mem j⟩
  obtain ⟨m, v, hv, hsum⟩ := exists_partition_one (e := p)
    ⟨Subtype.ext (h.isStarProjection j).isIdempotentElem.eq,
      Subtype.ext (h.isStarProjection j).isSelfAdjoint.star_eq⟩
    fun h0 => h.proj_ne_zero j (congrArg Subtype.val h0)
  choose a ha hav using fun k => h.exists_mul_proj_eq j (v k).2
  refine ⟨m, a, ha, ?_⟩
  have h1 := congrArg Subtype.val hsum
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, StarMemClass.coe_star,
    OneMemClass.coe_one] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : (v k : M) * e j = v k := congrArg Subtype.val (hv k)
  conv_rhs => rw [← h2, hav k, star_mul, (h.isStarProjection j).isSelfAdjoint.star_eq]
  rw [← mul_assoc _ (e j), mul_assoc (a k) (e j) (e j),
    (h.isStarProjection j).isIdempotentElem.eq]

theorem condExp_mul_proj (j : ℕ) {s : M} (hs : s ∈ S (j + 2)) {t : M} :
    s * (e j * t) = e j * (s * t) := by
  rw [← mul_assoc, h.commute j s hs, mul_assoc]

variable {j m : ℕ} {a : Fin m → M} (ha : ∀ k, a k ∈ S (j + 1))
  (hsum : ∑ k, a k * e j * star (a k) = 1)

include ha hsum

/-- A partition of the unit is an expansion one level further down. -/
theorem isExpansion_partition : IsExpansion S (j + 1) (j + 2) a := by
  refine ⟨ha, fun y hy => h.mul_proj_injective j hy (sum_mem fun k _ =>
    mul_mem (ha k) (h.antitone (j + 1) ((S (j + 2)).condExp (star (a k) * y)).2)) ?_⟩
  rw [Finset.sum_mul]
  conv_lhs => rw [← one_mul (y * e j), ← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc (a k) _ (e j), ← h.corner j _ (mul_mem (star_mem (ha k)) hy)]
  simp only [mul_assoc]

/-- The expansion of a level over the next one. -/
theorem isExpansion_proj {c : ℂ} (hc : c * star c = (lam⁻¹ : ℝ)) :
    IsExpansion S j (j + 1) fun k => c • (a k * e j) := by
  have hmem : ∀ k, a k * e j ∈ S j := fun k => mul_mem (h.antitone j (ha k)) (h.mem j)
  refine ⟨fun k => SMulMemClass.smul_mem c (hmem k), fun y hy => ?_⟩
  have hspan := h.span j y hy
  clear hy
  induction hspan using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hz
    have key : ∀ k, ((S (j + 1)).condExp (star (a k * e j) * (s * e j * t)) : M) =
        (lam : ℂ) • (((S (j + 2)).condExp (star (a k) * s) : M) * t) := fun k => by
      set E : M := ((S (j + 2)).condExp (star (a k) * s) : M) with hE
      have hE1 : E ∈ S (j + 1) := h.antitone (j + 1) ((S (j + 2)).condExp (star (a k) * s)).2
      rw [star_mul, (h.isStarProjection j).isSelfAdjoint.star_eq,
        show e j * star (a k) * (s * e j * t) = e j * (star (a k) * s) * e j * t by
          simp only [mul_assoc], h.corner j _ (mul_mem (star_mem (ha k)) hs)]
      have h1 := congrArg Subtype.val ((S (j + 1)).condExp_mul_left ⟨E, hE1⟩ (e j * t))
      have h2 := congrArg Subtype.val ((S (j + 1)).condExp_mul_right (e j) ⟨t, ht⟩)
      simp only [MulMemClass.coe_mul] at h1 h2
      rw [mul_assoc, h1, h2, h.condExp_proj, smul_one_mul, mul_smul_comm]
    conv_lhs => rw [show s * e j * t = 1 * (s * e j * t) by rw [one_mul], ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_smul, smul_mul_assoc (star c), show (((S (j + 1)).condExp (star c •
        (star (a k * e j) * (s * e j * t)))) : M) = star c •
          ((S (j + 1)).condExp (star (a k * e j) * (s * e j * t)) : M) by rw [map_smul]; rfl,
      key, smul_smul, mul_smul_comm, smul_mul_assoc, smul_smul,
      show star c * (lam : ℂ) * c = 1 by
        rw [mul_right_comm, mul_comm (star c), hc, ← Complex.ofReal_mul,
          inv_mul_cancel₀ h.lam_pos.ne', Complex.ofReal_one], one_smul,
      show a k * e j * star (a k) * (s * e j * t) =
        a k * (e j * (star (a k) * s) * e j) * t by simp only [mul_assoc],
      h.corner j _ (mul_mem (star_mem (ha k)) hs), mul_assoc (a k), mul_assoc (a k), mul_assoc,
      h.condExp_mul_proj j ((S (j + 2)).condExp _).2]
  | zero => simp
  | add y z _ _ hy hz =>
    conv_lhs => rw [hy, hz, ← Finset.sum_add_distrib]
    simp only [mul_add, map_add, AddMemClass.coe_add]
  | smul d y _ hy =>
    conv_lhs => rw [hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, map_smul, SetLike.val_smul, mul_smul_comm]

omit ha hsum

/-- Some scalar `c` has `c c⋆ = λ⁻¹`. -/
theorem exists_mul_star_eq : ∃ c : ℂ, c * star c = (lam⁻¹ : ℝ) :=
  ⟨(√lam⁻¹ : ℝ), by rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (inv_nonneg.2 h.lam_pos.le)]⟩

/-- Every level has a finite expansion over each later one. -/
theorem exists_expansion {i n : ℕ} (hin : i ≤ n) :
    ∃ (r : ℕ) (b : Fin r → M), IsExpansion S i n b := by
  induction hin with
  | refl => exact ⟨1, _, isExpansion_one S i⟩
  | @step n hin ih =>
    obtain ⟨r, b, hb⟩ := ih
    obtain ⟨m, a, ha, hsum⟩ := h.exists_partition n
    obtain ⟨c, hc⟩ := h.exists_mul_star_eq
    have hp := hb.mul (h.isExpansion_proj ha hsum hc) (h.subset hin) (h.antitone n)
    refine ⟨_, fun k => _, fun k => hp.1 (finProdFinEquiv.symm k), fun y hy => ?_⟩
    rw [finProdFinEquiv.symm.sum_comp fun p =>
      b p.1 * c • (a p.2 * e n) * ((S (n + 1)).condExp (star (b p.1 * c • (a p.2 * e n)) * y) : M)]
    exact hp.2 y hy

/-- The index of the first step is `λ⁻¹`. -/
theorem index_one_eq : (S 1).index = ENNReal.ofReal lam⁻¹ := by
  obtain ⟨m, a, ha, hsum⟩ := h.exists_partition 0
  obtain ⟨c, hc⟩ := h.exists_mul_star_eq
  have hb := h.isExpansion_proj ha hsum hc
  rw [index_eq_tsum_of_frame (S 1) (fun k : Fin m => star (c • (a k * e 0))) fun y => ?_,
    tsum_fintype]
  · simp only [star_star]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (Complex.nonneg_iff.1
      (by simpa using tr_star_mul_self_nonneg (star (c • (a k * e 0))))).1]
    congr 1
    rw [← Complex.re_sum, ← map_sum]
    have : ∑ k, c • (a k * e 0) * star (c • (a k * e 0)) = ((lam⁻¹ : ℝ) : ℂ) • (1 : M) := by
      rw [← hsum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_smul, smul_mul_smul_comm, hc, star_mul, (h.isStarProjection 0).isSelfAdjoint.star_eq,
        mul_assoc, ← mul_assoc (e 0), (h.isStarProjection 0).isIdempotentElem.eq, mul_assoc]
    rw [this, map_smul, tr_one, smul_eq_mul, mul_one, Complex.ofReal_re]
  · simp only [star_star]
    have h' := congrArg (toL2 (M := M)) (hb.sum_condExp_mul (h.top y))
    rw [map_sum] at h'
    exact h' ▸ hasSum_fintype _

theorem inv_index_toReal : (S 1).index.toReal⁻¹ = lam := by
  rw [h.index_one_eq, ENNReal.toReal_ofReal (inv_nonneg.2 h.lam_pos.le), inv_inv]

/-- For an extremal first step the weight of every step is `λ⁻¹` times the trace. -/
theorem sum_tr_step (hf : (S 1).HasFiniteIndex) (hext : (S 1).IsExtremal) (j : ℕ) :
    ∀ {ι : Type} [Fintype ι] (b : ι → M), IsExpansion S j (j + 1) b →
      ∀ x ∈ relComm S j (j + 1), ∑ k, tr (b k * x * star (b k)) = ((lam⁻¹ : ℝ) : ℂ) * tr x := by
  induction j with
  | zero =>
    intro ι _ b hb x hx
    obtain ⟨B, hB⟩ := (S 1).exists_isPimsnerPopaBasis hf
    have hx' := (mem_relComm_iff.1 hx).2
    have hB' : IsExpansion S 0 1 fun k => ((B.equivFin.symm k : B) : M) := ⟨fun _ => h.top _,
      fun y _ => by
        rw [B.equivFin.symm.sum_comp fun p : B => (p : M) * ((S 1).condExp (star (p : M) * y) : M),
          Finset.sum_coe_sort B fun p => p * ((S 1).condExp (star p * y) : M)]
        exact (((S 1).isPimsnerPopaBasis_iff B).1 hB y).symm⟩
    rw [hb.sum_tr_eq hB' hx', B.equivFin.symm.sum_comp fun p : B => tr ((p : M) * x * star (p : M)),
      Finset.sum_coe_sort B fun p => tr (p * x * star p),
      sum_tr_eq_of_isExtremal hB hext ((StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg =>
        ⟨hx' g hg, hx' _ (star_mem hg)⟩), h.index_one_eq,
      ENNReal.toReal_ofReal (inv_nonneg.2 h.lam_pos.le)]
  | succ j ih =>
    intro ι _ b hb y hy
    obtain ⟨hy1, hy2⟩ := mem_relComm_iff.1 hy
    obtain ⟨m, a, ha, hsum⟩ := h.exists_partition j
    obtain ⟨c, hc⟩ := h.exists_mul_star_eq
    have hA := h.isExpansion_partition ha hsum
    rw [hb.sum_tr_eq hA hy2]
    set x := ∑ k, a k * (y * e j) * star (a k) with hxdef
    have hye : ∀ s ∈ S (j + 2), s * (y * e j) = y * e j * s := fun s hs => by
      rw [← mul_assoc, hy2 s hs, mul_assoc, h.commute j s hs, ← mul_assoc]
    have hxmem : x ∈ relComm S j (j + 1) := by
      refine mem_relComm_iff.2 ⟨sum_mem fun k _ => mul_mem (mul_mem (h.antitone j (ha k))
        (mul_mem (h.antitone j hy1) (h.mem j))) (star_mem (h.antitone j (ha k))), fun s hs => ?_⟩
      rw [hxdef, Finset.mul_sum, Finset.sum_mul]
      calc ∑ k, s * (a k * (y * e j) * star (a k))
          = ∑ k, ∑ l, a l * (y * e j) *
              (((S (j + 2)).condExp (star (a l) * s * a k) : M) * star (a k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            conv_lhs => rw [← mul_assoc, ← mul_assoc, hA.2 _ (mul_mem hs (ha k)), Finset.sum_mul,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← mul_assoc (star (a l)), mul_assoc (a l) _ (y * e j),
              hye _ ((S (j + 2)).condExp _).2, ← mul_assoc (a l), mul_assoc (a l * (y * e j))]
        _ = ∑ l, a l * (y * e j) * star (a l) * s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum, hA.sum_condExp_mul (mul_mem (star_mem (ha l)) hs), mul_assoc _
              (star (a l))]
    have hxe : x * e j = y * e j := by
      rw [hxdef, Finset.sum_mul]
      calc ∑ k, a k * (y * e j) * star (a k) * e j
          = ∑ k, a k * ((S (j + 2)).condExp (star (a k) * 1) : M) * (y * e j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_one, mul_assoc (a k) _ (y * e j),
              hye _ ((S (j + 2)).condExp (star (a k))).2]
            simp only [mul_assoc]
            rw [← mul_assoc (e j) (star (a k)), h.corner j _ (star_mem (ha k)),
              ← h.commute j _ ((S (j + 2)).condExp (star (a k))).2]
        _ = y * e j := by rw [← Finset.sum_mul, ← hA.2 1 (one_mem _), one_mul]
    have hexe : e j * x * e j = tr y • e j := by
      rw [mul_assoc, hxe, ← mul_assoc, h.corner j y hy1,
        condExp_eq_trace_of_commute fun a => hy2 a a.2, smul_one_mul]
    have h1 := ih _ (h.isExpansion_proj ha hsum hc) x hxmem
    have hterm : ∀ k, tr (c • (a k * e j) * x * star (c • (a k * e j))) =
        ((lam⁻¹ : ℝ) : ℂ) * (tr y * tr (a k * e j * star (a k))) := fun k => by
      rw [star_smul, smul_mul_assoc, smul_mul_smul_comm, hc, map_smul, smul_eq_mul, star_mul,
        (h.isStarProjection j).isSelfAdjoint.star_eq,
        show a k * e j * x * (e j * star (a k)) = a k * (e j * x * e j) * star (a k) by
          simp only [mul_assoc], hexe, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
    simp only [hterm] at h1
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, hsum, tr_one, mul_one] at h1
    have hI : ((lam⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero h.lam_pos.ne')
    have hxy : tr x = tr y := (mul_left_cancel₀ hI h1).symm
    rw [hxdef, map_sum] at hxy
    have hl : ∀ k, tr (a k * (y * e j) * star (a k)) = (lam : ℂ) * tr (a k * y * star (a k)) :=
      fun k => by
        rw [tr_mul_comm, ← mul_assoc, ← mul_assoc,
          h.tr_mul_proj j (mul_mem (mul_mem (star_mem (ha k)) (ha k)) hy1), tr_mul_comm (a k * y),
          ← mul_assoc]
    simp only [hl, ← Finset.mul_sum] at hxy
    rw [← hxy, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h.lam_pos.ne',
      Complex.ofReal_one, one_mul]

/-- For an extremal first step each level has an expansion over each later one whose weight is a
power of `λ⁻¹` times the trace. -/
theorem exists_expansion_weight (hf : (S 1).HasFiniteIndex) (hext : (S 1).IsExtremal) {i n : ℕ}
    (hin : i ≤ n) : ∃ (r : ℕ) (b : Fin r → M), IsExpansion S i n b ∧ ∀ x ∈ relComm S i n,
      ∑ k, tr (b k * x * star (b k)) = ((lam⁻¹ : ℝ) : ℂ) ^ (n - i) * tr x := by
  induction hin with
  | refl => exact ⟨1, _, isExpansion_one S i, fun x _ => by simp⟩
  | @step n hin ih =>
    obtain ⟨r, b, hb, hbw⟩ := ih
    obtain ⟨s, c, hc⟩ := h.exists_expansion n.le_succ
    have hp := hb.mul hc (h.subset hin) (h.antitone n)
    refine ⟨_, fun k => b (finProdFinEquiv.symm k).1 * c (finProdFinEquiv.symm k).2,
      ⟨fun k => hp.1 _, fun y hy => ?_⟩, fun x hx => ?_⟩
    · rw [finProdFinEquiv.symm.sum_comp fun p =>
        b p.1 * c p.2 * ((S (n + 1)).condExp (star (b p.1 * c p.2) * y) : M)]
      exact hp.2 y hy
    obtain ⟨hx1, hx2⟩ := mem_relComm_iff.1 hx
    rw [finProdFinEquiv.symm.sum_comp fun p => tr (b p.1 * c p.2 * x * star (b p.1 * c p.2)),
      Fintype.sum_prod_type]
    have hz : ∑ l, c l * x * star (c l) ∈ relComm S i n := by
      refine mem_relComm_iff.2 ⟨sum_mem fun l _ => mul_mem (mul_mem (h.subset hin (hc.1 l)) hx1)
        (star_mem (h.subset hin (hc.1 l))), fun t ht => ?_⟩
      rw [Finset.mul_sum, Finset.sum_mul]
      calc ∑ l, t * (c l * x * star (c l))
          = ∑ l, ∑ p, c p * x *
              (((S (n + 1)).condExp (star (c p) * t * c l) : M) * star (c l)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            conv_lhs => rw [← mul_assoc, ← mul_assoc, hc.2 _ (mul_mem ht (hc.1 l)), Finset.sum_mul,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← mul_assoc (star (c p)), mul_assoc (c p) _ x, hx2 _ ((S (n + 1)).condExp _).2,
              ← mul_assoc (c p), mul_assoc (c p * x)]
        _ = ∑ p, c p * x * star (c p) * t := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.mul_sum, hc.sum_condExp_mul (mul_mem (star_mem (hc.1 p)) ht), mul_assoc _
              (star (c p))]
    have hEx : ((S n).condExp x : M) ∈ relComm S n (n + 1) := by
      refine mem_relComm_iff.2 ⟨((S n).condExp x).2, fun t ht => ?_⟩
      have h1 := congrArg Subtype.val ((S n).condExp_mul_left ⟨t, h.antitone n ht⟩ x)
      have h2 := congrArg Subtype.val ((S n).condExp_mul_right x ⟨t, h.antitone n ht⟩)
      simp only [MulMemClass.coe_mul] at h1 h2
      rw [← h1, hx2 t ht, h2]
    calc ∑ k, ∑ l, tr (b k * c l * x * star (b k * c l))
        = ∑ k, tr (b k * (∑ l, c l * x * star (c l)) * star (b k)) := by
          simp only [Finset.mul_sum, Finset.sum_mul, map_sum, star_mul, mul_assoc]
      _ = ((lam⁻¹ : ℝ) : ℂ) ^ (n - i) * ∑ l, tr (c l * x * star (c l)) := by
          rw [hbw _ hz, map_sum]
      _ = ((lam⁻¹ : ℝ) : ℂ) ^ (n - i) *
            ∑ l, tr (c l * ((S n).condExp x : M) * star (c l)) := by
          refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
          rw [tr_mul_comm, ← mul_assoc, tr_mul_comm _ (star (c l)), ← mul_assoc]
          exact ((S n).trace_mul_condExp ⟨_, mul_mem (star_mem (hc.1 l)) (hc.1 l)⟩ x).symm
      _ = _ := by
          rw [h.sum_tr_step hf hext n c hc _ hEx, (S n).trace_condExp, ← mul_assoc, ← pow_succ,
            Nat.succ_eq_add_one, Nat.sub_add_comm hin]

/-- Each level of the tunnel of an extremal subfactor has a finite frame over the later ones whose
average multiplies the trace of the relative commutant by a positive scalar. -/
theorem exists_frame (hf : (S 1).HasFiniteIndex) (hext : (S 1).IsExtremal) :
    ∀ i n, i ≤ n → ∃ (r : ℕ) (b : Fin r → M), (∀ k, b k ∈ S i) ∧
      (∀ y ∈ S i, y = ∑ k, b k * ((S n).condExp (star (b k) * y) : M)) ∧
        ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ relComm S i n, ∑ k, tr (b k * x * star (b k)) = (κ : ℂ) * tr x := by
  intro i n hin
  obtain ⟨r, b, hb, hw⟩ := h.exists_expansion_weight hf hext hin
  exact ⟨r, b, hb.1, hb.2, lam⁻¹ ^ (n - i), pow_pos (inv_pos.2 h.lam_pos) _, fun x hx => by
    rw [Complex.ofReal_pow, hw x hx]⟩

end IsTunnel

end Canon.Subfactor.PopaClassification

end
