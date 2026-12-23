import Canon.RingTheory.WittVector.StrictPRing

namespace IsAdicComplete

variable (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R] (I : Ideal R) [CharP (R ⧸ I) p]
  [PerfectRing (R ⧸ I) p] [IsAdicComplete I R]

/-- Characterisation: the Teichmüller representative is a section of the reduction map,
`[a] mod I = a`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Remark A.21.
Catalogue: nt-def-teichm-ller-representative. -/
theorem mk_teichmuller (a : R ⧸ I) : Ideal.Quotient.mk I (teichmuller p I a) = a :=
  Perfection.mk_teichmuller₀ ((PerfectionMap.id p (R ⧸ I)).equiv a)

/-- Characterisation: if `y` lifts `a ^ p ^ (-n)`, then `[a] ≡ y ^ p ^ n` modulo `I ^ (n + 1)`
(the limit formula `[a] = lim y_n ^ p ^ n`).

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Remark A.21.
Catalogue: nt-def-teichm-ller-representative. -/
theorem teichmuller_mk_pow_sModEq (y : R) (n : ℕ) :
    teichmuller p I (Ideal.Quotient.mk I y ^ p ^ n) ≡ y ^ p ^ n [SMOD I ^ (n + 1)] := by
  have key : ∀ (m : ℕ) (x : R ⧸ I),
      ((frobeniusEquiv (R ⧸ I) p).symm : R ⧸ I →+* R ⧸ I)^[m] (x ^ p ^ m) = x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply, pow_succ, pow_mul]
      have h : ((frobeniusEquiv (R ⧸ I) p).symm : R ⧸ I →+* R ⧸ I) ((x ^ p ^ m) ^ p) =
          x ^ p ^ m :=
        (frobeniusEquiv (R ⧸ I) p).symm_apply_apply (x ^ p ^ m)
      rw [h, ih]
  change Perfection.teichmuller₀ p I
      ((PerfectionMap.id p (R ⧸ I)).equiv (Ideal.Quotient.mk I y ^ p ^ n)) ≡ _ [SMOD _]
  refine Perfection.teichmuller₀_sModEq ?_
  change Ideal.Quotient.mk I y = ((frobeniusEquiv (R ⧸ I) p).symm : R ⧸ I →+* R ⧸ I)^[n]
    (Ideal.Quotient.mk I y ^ p ^ n)
  exact (key n _).symm

variable {A : Type*} [CommRing A] [CharP (A ⧸ Ideal.span {(p : A)}) p]
  [PerfectRing (A ⧸ Ideal.span {(p : A)}) p] [IsAdicComplete (Ideal.span {(p : A)}) A]
  (hreg : IsSMulRegular A (p : A))

include hreg in
/-- Characterisation: the coordinates of a Teichmüller representative `f(α)` are
`(α, 0, 0, …)`, i.e. the Witt vector Teichmüller representative `[α]`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 181, prose.
Catalogue: nt-def-coordinates-of-an-element-of-a-strict-p-ring. -/
theorem strictPRingCoordinates_teichmuller (α : A ⧸ Ideal.span {(p : A)}) :
    strictPRingCoordinates p hreg (teichmuller p _ α) = WittVector.teichmuller p α := by
  have spec : ∀ (a : A) (m : ℕ), teichmullerRemainder p a (m + 1) * p =
      teichmullerRemainder p a m - teichmuller p (Ideal.span {(p : A)})
        (Ideal.Quotient.mk _ (teichmullerRemainder p a m)) := by
    intro a m
    rw [teichmullerRemainder]
    exact (Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp
      (mk_teichmuller p (Ideal.span {(p : A)})
        (Ideal.Quotient.mk _ (teichmullerRemainder p a m))).symm)).choose_spec
  have cancel : ∀ c d : A, c * p = d * p → c = d := fun c d h =>
    hreg (show (p : A) • c = (p : A) • d by rw [smul_eq_mul, smul_eq_mul, mul_comm, h, mul_comm])
  have hzero :
      ∀ m, teichmullerRemainder p (teichmuller p (Ideal.span {(p : A)}) α) (m + 1) = 0 := by
    intro m
    induction m with
    | zero =>
      apply cancel
      rw [spec, zero_mul]
      show teichmuller p _ α - teichmuller p _ (Ideal.Quotient.mk _ (teichmuller p _ α)) = 0
      rw [mk_teichmuller, sub_self]
    | succ m ih =>
      apply cancel
      rw [spec, ih, zero_mul, map_zero, map_zero, sub_zero]
  ext n
  simp only [strictPRingCoordinates, WittVector.coeff_mk]
  cases n with
  | zero =>
    simp only [teichmullerRemainder, mk_teichmuller, pow_zero, pow_one,
      WittVector.teichmuller_coeff_zero]
  | succ n =>
    rw [hzero, map_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero),
      WittVector.teichmuller_coeff_pos p α (n + 1) n.succ_pos]

include hreg in
/-- Characterisation: the coordinate `β_1` of `p · f(α)` is `α ^ p` (its digits are
`α_0 = 0`, `α_1 = α`, and `β_1 = α_1 ^ p`), as for `p · [α] = (0, α ^ p, 0, …)` in `W(k)`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 181, prose.
Catalogue: nt-def-coordinates-of-an-element-of-a-strict-p-ring. -/
theorem strictPRingCoordinates_p_mul_teichmuller_coeff_one (α : A ⧸ Ideal.span {(p : A)}) :
    (strictPRingCoordinates p hreg ((p : A) * teichmuller p _ α)).coeff 1 = α ^ p := by
  have cancel : ∀ c d : A, c * p = d * p → c = d := fun c d h =>
    hreg (show (p : A) • c = (p : A) • d by rw [smul_eq_mul, smul_eq_mul, mul_comm, h, mul_comm])
  have hmk : Ideal.Quotient.mk (Ideal.span {(p : A)})
      ((p : A) * teichmuller p (Ideal.span {(p : A)}) α) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have h1 : teichmullerRemainder p ((p : A) * teichmuller p (Ideal.span {(p : A)}) α) 1 =
      teichmuller p _ α := by
    have h : teichmullerRemainder p ((p : A) * teichmuller p (Ideal.span {(p : A)}) α) (0 + 1) *
        p = teichmullerRemainder p ((p : A) * teichmuller p (Ideal.span {(p : A)}) α) 0 -
          teichmuller p (Ideal.span {(p : A)}) (Ideal.Quotient.mk _
            (teichmullerRemainder p ((p : A) * teichmuller p (Ideal.span {(p : A)}) α) 0)) := by
      rw [teichmullerRemainder]
      exact Exists.choose_spec (Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp
        (mk_teichmuller p (Ideal.span {(p : A)}) (Ideal.Quotient.mk _
          (teichmullerRemainder p ((p : A) * teichmuller p (Ideal.span {(p : A)}) α) 0))).symm))
    rw [Nat.zero_add] at h
    apply cancel
    rw [h]
    show (p : A) * teichmuller p _ α -
      teichmuller p _ (Ideal.Quotient.mk _ ((p : A) * teichmuller p _ α)) = teichmuller p _ α * p
    rw [hmk, map_zero, sub_zero, mul_comm]
  simp only [strictPRingCoordinates, WittVector.coeff_mk, h1, mk_teichmuller, pow_one]

end IsAdicComplete

namespace TruncatedWittVector

variable (p : ℕ) [hp : Fact p.Prime] {k : Type*} [CommRing k]

/-- `[0] = 0` and `[1] = 1` in `W_n(k)`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Remark A.21.
Catalogue: nt-def-teichm-ller-representative. -/
theorem teichmuller_zero_and_one (n : ℕ) :
    teichmuller p n (0 : k) = 0 ∧ teichmuller p n (1 : k) = 1 := by
  refine ⟨?_, map_one _⟩
  change WittVector.truncate n (WittVector.teichmuller p (0 : k)) = 0
  rw [WittVector.teichmuller_zero, map_zero]

/-- Characterisation: `[x] = (x, 0, …, 0)` in `W_n(k)`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Remark A.21.
Catalogue: nt-def-teichm-ller-representative. -/
theorem coeff_teichmuller (n : ℕ) (x : k) (i : Fin n) :
    (teichmuller p n x).coeff i = if (i : ℕ) = 0 then x else 0 := by
  change (WittVector.truncate n (WittVector.teichmuller p x)).coeff i = _
  rw [WittVector.coeff_truncate]
  split_ifs with h
  · rw [h, WittVector.teichmuller_coeff_zero]
  · exact WittVector.teichmuller_coeff_pos p x _ (Nat.pos_of_ne_zero h)

variable [CharP k p]

/-- Degenerate case: `C_1(k) = W_1(k)` for every `B` (as `k^{p^0} = k`).

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.2, unnumbered, p. 185-186
prose.
Catalogue: nt-con-the-ring-cn-1-k. -/
theorem cohenSubring_zero (B : Set k) : cohenSubring p B 0 = ⊤ := by
  refine eq_top_iff.mpr fun x _ => Subring.subset_closure (Set.mem_union_left _
    ⟨WittVector.mk p fun _ => ⟨x.coeff 0, RingHom.mem_range.mpr
      ⟨x.coeff 0, by rw [iterateFrobenius_def, pow_zero, pow_one]⟩⟩, ?_⟩)
  refine TruncatedWittVector.ext fun i => ?_
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
  simp only [Nat.reduceAdd, Fin.isValue, RingHom.coe_comp, Function.comp_apply,
    WittVector.coeff_truncate, Fin.val_eq_zero, WittVector.map_coeff, WittVector.coeff_mk,
    Subring.subtype_apply]

/-- Characterisation: the Teichmüller representatives `[b]`, `b ∈ B`, lie in `C_{n+1}(k)`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.2, unnumbered, p. 185-186
prose.
Catalogue: nt-con-the-ring-cn-1-k. -/
theorem teichmuller_mem_cohenSubring {B : Set k} {b : k} (hb : b ∈ B) (n : ℕ) :
    teichmuller p (n + 1) b ∈ cohenSubring p B n :=
  Subring.subset_closure (Set.mem_union_right _ ⟨b, hb, rfl⟩)

/-- Non-instance: if `B ⊆ k^{p^n}` then every element of `C_{n+1}(k)` has its `0`-th coordinate
in `k^{p^n}`; in particular `C_{n+1}(k) ≠ W_{n+1}(k)` when `B = ∅` and `k ≠ k^{p^n}`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.2, unnumbered, p. 185-186
prose.
Catalogue: nt-con-the-ring-cn-1-k. -/
theorem coeff_zero_mem_of_mem_cohenSubring {B : Set k} {n : ℕ}
    (hB : B ⊆ (iterateFrobenius k p n).range) {x : TruncatedWittVector p (n + 1) k}
    (hx : x ∈ cohenSubring p B n) : x.coeff 0 ∈ (iterateFrobenius k p n).range := by
  let S : Subring (TruncatedWittVector p (n + 1) k) :=
    ((iterateFrobenius k p n).range.comap WittVector.constantCoeff).map
      (WittVector.truncate (n + 1))
  have hle : cohenSubring p B n ≤ S := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨w, rfl⟩
      exact ⟨WittVector.map (iterateFrobenius k p n).range.subtype w, (w.coeff 0).2, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      refine ⟨WittVector.teichmuller p b, ?_, rfl⟩
      show (WittVector.teichmuller p b).coeff 0 ∈ (iterateFrobenius k p n).range
      rw [WittVector.teichmuller_coeff_zero]
      exact hB hb
  obtain ⟨y, hy, rfl⟩ := hle hx
  rw [WittVector.coeff_truncate, Fin.val_zero]
  exact hy

/-- Characterisation: `x ∈ U_r` iff the first `r` coordinates of `x ∈ C_{n+1}(k)` vanish.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 186, unnumbered prose.
Catalogue: nt-def-the-ideals-u-r-of-c-n-1-k. -/
theorem mem_cohenSubringIdeal_iff {B : Set k} {n r : ℕ} (hr : r ≤ n + 1)
    (x : cohenSubring p B n) :
    x ∈ cohenSubringIdeal p B n r hr ↔
      ∀ i : Fin (n + 1), (i : ℕ) < r → (x : TruncatedWittVector p (n + 1) k).coeff i = 0 := by
  rw [cohenSubringIdeal, Ideal.mem_comap, RingHom.mem_ker]
  constructor
  · intro h i hi
    have h' := congrArg (coeff ⟨i, hi⟩) h
    rw [coeff_truncate, coeff_zero] at h'
    exact h'
  · intro h
    refine TruncatedWittVector.ext fun j => ?_
    rw [coeff_truncate, coeff_zero]
    exact h (Fin.castLE hr j) j.2

/-- Degenerate case: `U_0 = C_{n+1}(k)`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 186, unnumbered prose.
Catalogue: nt-def-the-ideals-u-r-of-c-n-1-k. -/
theorem cohenSubringIdeal_zero (B : Set k) (n : ℕ) :
    cohenSubringIdeal p B n 0 (Nat.zero_le _) = ⊤ :=
  eq_top_iff.mpr fun _ _ =>
    Ideal.mem_comap.mpr (RingHom.mem_ker.mpr (TruncatedWittVector.ext fun i => i.elim0))

/-- Degenerate case: `U_{n+1} = 0` in `C_{n+1}(k)`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 186, unnumbered prose.
Catalogue: nt-def-the-ideals-u-r-of-c-n-1-k. -/
theorem cohenSubringIdeal_succ (B : Set k) (n : ℕ) :
    cohenSubringIdeal p B n (n + 1) le_rfl = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Ideal.mem_bot]
  refine Subtype.ext (TruncatedWittVector.ext fun i => ?_)
  have h := (mem_cohenSubringIdeal_iff p le_rfl x).mp hx i i.2
  rw [h]
  simp only [ZeroMemClass.coe_zero, coeff_zero]

/-- Agreement with the shift: an element `V(y)` of `C_{n+1}(k)` lies in `U_1`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 186, unnumbered prose.
Catalogue: nt-def-the-ideals-u-r-of-c-n-1-k. -/
theorem verschiebung_mem_cohenSubringIdeal_one {B : Set k} {n : ℕ}
    (y : TruncatedWittVector p n k) (hy : verschiebung p y ∈ cohenSubring p B n) :
    (⟨verschiebung p y, hy⟩ : cohenSubring p B n) ∈
      cohenSubringIdeal p B n 1 (Nat.succ_le_succ (Nat.zero_le n)) := by
  refine (mem_cohenSubringIdeal_iff p _ _).mpr fun i hi => ?_
  obtain rfl : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
  exact coeff_verschiebung_zero p y

end TruncatedWittVector
