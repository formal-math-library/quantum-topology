import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Commutation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenCartanSpan
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.PBWSpans
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Adjoint
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Lattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData

/-!
# The even integral lattices of `U_ℏ` are algebras stable under the adjoint action

For a matrix with integral rows the products of the integral even negative half, the lattice of
the even binomials of the rows and the integral positive half form a subalgebra of `U_ℏ`, stable
under the adjoint action of the integral form. For the diagonal of the symmetrisers it is the
span of the monomials `F^(m) K_m Q^ev E^(n)`, for the inverse Gram matrix that of the dual family.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Proposition 5.2 and Sections 5.5 and 5.8.

## Main definitions

* `Canon.FormalQuantumGroup.evenLattice`: the product of the three lattices.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.mul_mem_evenLattice`, `adjoint_mem_evenLattice`.
* `Canon.FormalQuantumGroup.IsStandardData.integralSpan_evenMonomial_eq`,
  `integralSpan_evenDualMonomial_eq`: the two families span the two lattices.
-/

noncomputable section

open PowerSeries
open Finsupp (single)
open scoped Pointwise

namespace Canon

/-- When each generator moves a submodule past itself into an algebra, the whole algebra does. -/
theorem mul_adjoin_le {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {s : Set A}
    {M : Submodule R A}
    (h : ∀ m ∈ M, ∀ x ∈ s, m * x ∈ Subalgebra.toSubmodule (Algebra.adjoin R s) * M) :
    M * Subalgebra.toSubmodule (Algebra.adjoin R s) ≤
      Subalgebra.toSubmodule (Algebra.adjoin R s) * M := by
  refine Submodule.mul_le.2 fun m hm a ha => ?_
  induction ha using Algebra.adjoin_induction generalizing m with
  | mem x hx => exact h m hm x hx
  | algebraMap r =>
    rw [← Algebra.commutes]
    exact Submodule.mul_mem_mul (Subalgebra.algebraMap_mem _ r) hm
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem (ha m hm) (hb m hm)
  | mul a b _ _ ha hb =>
    rw [← mul_assoc]
    refine Submodule.mul_induction_on (ha m hm) (fun u hu v hv => ?_) fun u v hu hv => ?_
    · rw [mul_assoc]
      refine Submodule.mul_induction_on (hb v hv) (fun u' hu' v' hv' => ?_) fun u' v' hu' hv' => ?_
      · rw [← mul_assoc]
        exact Submodule.mul_mem_mul (Subalgebra.mul_mem (Algebra.adjoin R s) hu hu') hv'
      · rw [mul_add]; exact add_mem hu' hv'
    · rw [add_mul]; exact add_mem hu hv

/-- When each generator moves to the right past a submodule, the whole algebra does. -/
theorem adjoin_mul_le {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {s : Set A}
    {M : Submodule R A}
    (h : ∀ x ∈ s, ∀ m ∈ M, x * m ∈ M * Subalgebra.toSubmodule (Algebra.adjoin R s)) :
    Subalgebra.toSubmodule (Algebra.adjoin R s) * M ≤
      M * Subalgebra.toSubmodule (Algebra.adjoin R s) := by
  refine Submodule.mul_le.2 fun a ha m hm => ?_
  induction ha using Algebra.adjoin_induction generalizing m with
  | mem x hx => exact h x hx m hm
  | algebraMap r =>
    rw [Algebra.commutes]
    exact Submodule.mul_mem_mul hm (Subalgebra.algebraMap_mem _ r)
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem (ha m hm) (hb m hm)
  | mul a b _ _ ha hb =>
    rw [mul_assoc]
    refine Submodule.mul_induction_on (hb m hm) (fun u hu v hv => ?_) fun u v hu hv => ?_
    · rw [← mul_assoc]
      refine Submodule.mul_induction_on (ha u hu) (fun u' hu' v' hv' => ?_) fun u' v' hu' hv' => ?_
      · rw [mul_assoc]
        exact Submodule.mul_mem_mul hu' (Subalgebra.mul_mem (Algebra.adjoin R s) hv' hv)
      · rw [add_mul]; exact add_mem hu' hv'
    · rw [mul_add]; exact add_mem hu hv

namespace FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The products of the even negative half, the lattice of the rows and the positive half. -/
def evenLattice (D : CartanDatum I) (d : I → ℂˣ) (M : Matrix I I ℂ) :
    Submodule ↥formalParameterHom.range (FormalQuantumGroup D.a d) :=
  Subalgebra.toSubmodule (integralEvenNegative D d) *
    (evenCartanSpan D.a d M * Subalgebra.toSubmodule (integralPositive D d))

/-- The powers of `v` lie in `ℤ[v, v⁻¹]`. -/
theorem vParam_zpow_mem (z : ℤ) :
    ((vParam ℂ ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ∈ formalParameterHom.range :=
  ⟨LaurentPolynomial.T z, by rw [formalParameterHom, LaurentPolynomial.eval₂_T]; rfl⟩

/-- A span over `ℤ[v, v⁻¹]` is stable under the powers of `v`. -/
theorem vParam_zpow_smul_mem {M : Type*} [AddCommGroup M] [Module (PowerSeries ℂ) M]
    {p : Submodule ↥formalParameterHom.range M} (z : ℤ) {x : M} (hx : x ∈ p) :
    ((vParam ℂ ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) • x ∈ p :=
  p.smul_mem (⟨_, vParam_zpow_mem z⟩ : ↥formalParameterHom.range) hx

variable {D : CartanDatum I} {d : I → ℂˣ} {M : Matrix I I ℂ}

omit [DecidableEq I] in
/-- The `K γ` commute with the lattice of the rows. -/
theorem commute_K_evenCartanSpan (γ : I →₀ ℤ) {x : FormalQuantumGroup D.a d}
    (hd : ∀ i, (d i : ℂ) = D.d i) (hx : x ∈ evenCartanSpan D.a d M) :
    Commute (K D.a d γ) x := by
  obtain ⟨f, -, rfl⟩ := (mem_evenCartanSpan_iff hd).1 hx
  obtain ⟨y, hy, hy'⟩ : ∃ y, seriesInRows D.a d M f = mk D.a d y ∧
      mapAlgHom (constClass D.a d) y = mapAlgHom (rowHom D.a d M) f :=
    ⟨_, rfl, PowerSeries.ext fun m ↦ by
      simpa [mapAlgHom_apply, Subtype.ext_iff, rowHomRange] using
        congrArg (coeff m) (mapAlgHom_symbolLift (mapAlgHom (rowHomRange D.a d M) f))⟩
  rw [hy, K_eq_mk]
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  refine mk_congr ?_
  rw [map_mul, map_mul, hy', mapAlgHom_expSeries_apply]
  refine (HAdic.commute_of_coeff fun i j ↦ ?_).eq
  simp only [expSeries, coeff_mk, mapAlgHom_apply, coeff_map, RingHom.coe_coe]
  refine Commute.smul_left (Commute.pow_left ?_ i) _
  induction (coeff j f) using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | mul_X p l hp =>
    rw [map_mul, rowHom_X]
    refine hp.mul_right ?_
    simp only [cartanSymbol, cartanRow, map_sum, map_smul]
    exact Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      ((commute_constClass_H a b).smul_left _).smul_right _

variable {w : List I} (h : IsStandardData D d w)
include h

omit h [DecidableEq I] in
/-- The products `F_i^(s) K_{s α_i}`. -/
theorem dividedF_mul_K_mem_integralEvenNegative (i : I) (s : ℕ) :
    dividedF D.a d i s * K D.a d ((s : ℤ) • single i (1 : ℤ)) ∈ integralEvenNegative D d :=
  Algebra.subset_adjoin ⟨(i, s), rfl⟩

variable (hM : IsIntegralRows D M)
include hM

/-- The lattice of the rows moves past the even negative half. -/
theorem IsStandardData.evenCartanSpan_mul_le :
    evenCartanSpan D.a d M * Subalgebra.toSubmodule (integralEvenNegative D d) ≤
      Subalgebra.toSubmodule (integralEvenNegative D d) * evenCartanSpan D.a d M := by
  refine mul_adjoin_le ?_
  rintro c hc _ ⟨⟨i, s⟩, rfl⟩
  obtain ⟨c', hc', e⟩ := exists_mul_dividedF h.coe_scaling hM i s hc
  rw [← mul_assoc, e, mul_assoc,
    ← (commute_K_evenCartanSpan _ h.coe_scaling hc').eq, ← mul_assoc]
  exact Submodule.mul_mem_mul (dividedF_mul_K_mem_integralEvenNegative i s) hc'

/-- The positive half moves past the lattice of the rows. -/
theorem IsStandardData.integralPositive_mul_le :
    Subalgebra.toSubmodule (integralPositive D d) * evenCartanSpan D.a d M ≤
      evenCartanSpan D.a d M * Subalgebra.toSubmodule (integralPositive D d) := by
  refine adjoin_mul_le ?_
  rintro _ ⟨⟨i, r⟩, rfl⟩ c hc
  obtain ⟨c', hc', e⟩ := exists_dividedE_mul h.coe_scaling hM i r hc
  rw [e]
  exact Submodule.mul_mem_mul hc' (Algebra.subset_adjoin ⟨(i, r), rfl⟩)

/-- The positive half moves past the even negative half into the lattice. -/
theorem IsStandardData.integralPositive_mul_integralEvenNegative_le :
    Subalgebra.toSubmodule (integralPositive D d) *
      Subalgebra.toSubmodule (integralEvenNegative D d) ≤ evenLattice D d M := by
  set N := Subalgebra.toSubmodule (integralEvenNegative D d) with hN
  set P := Subalgebra.toSubmodule (integralPositive D d) with hP
  set C := evenCartanSpan D.a d M
  have hN1 : (1 : FormalQuantumGroup D.a d) ∈ N := one_mem (integralEvenNegative D d)
  have hE : ∀ i r, dividedE D.a d i r ∈ P := fun i r => Algebra.subset_adjoin ⟨(i, r), rfl⟩
  set G := Submodule.span ↥formalParameterHom.range (insert 1 (Set.range fun p : I × ℕ =>
    dividedF D.a d p.1 p.2 * K D.a d ((p.2 : ℤ) • single p.1 (1 : ℤ)))) with hG
  have hd := h.coe_scaling
  have hC1 : (1 : FormalQuantumGroup D.a d) ∈ C := one_mem_evenCartanSpan hd
  have hCC : C * C ≤ C := Submodule.mul_le.2 fun a ha b hb => mul_mem_evenCartanSpan hd ha hb
  have hPP : P * P ≤ P := (Subalgebra.isIdempotentElem_toSubmodule _).eq.le
  have hNN : N * N ≤ N := (Subalgebra.isIdempotentElem_toSubmodule _).eq.le
  have hGN : G ≤ N := Submodule.span_le.2 (Set.insert_subset hN1 (by
    rintro _ ⟨⟨i, s⟩, rfl⟩; exact dividedF_mul_K_mem_integralEvenNegative i s))
  have hCN := h.evenCartanSpan_mul_le hM
  have hPC := h.integralPositive_mul_le hM
  -- one generator on the right
  have key : P * G ≤ G * (C * P) := by
    refine Submodule.mul_le.2 fun a ha => ?_
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨i, r⟩, rfl⟩ := hx
      intro g hg
      induction hg using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
      | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
      | mem g hg =>
        rcases hg with rfl | ⟨⟨j, s⟩, rfl⟩
        · have := Submodule.mul_mem_mul (M := G) (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.mul_mem_mul hC1 (hE i r))
          simpa using this
        · rcases eq_or_ne i j with rfl | hij
          · obtain ⟨z, u, e⟩ := h.exists_dividedE_mul_dividedF_K i r s
            rw [e]
            refine sum_mem fun t _ => vParam_zpow_smul_mem _ ?_
            rw [mul_assoc (_ * K D.a d _)]
            refine Submodule.mul_mem_mul (Submodule.subset_span (Or.inr ⟨(i, s - t), rfl⟩))
              (Submodule.mul_mem_mul ?_ (hE i (r - t)))
            have := cartanBinomial_mem_evenCartanSpan hd hM i (t / 2 : ℕ) (u t) t
            rw [Nat.cast_mul]
            exact this
          · obtain ⟨z, e⟩ := h.dividedE_mul_dividedF_K_of_ne hij r s
            rw [e]
            refine vParam_zpow_smul_mem _ (Submodule.mul_mem_mul
              (Submodule.subset_span (Or.inr ⟨(j, s), rfl⟩)) ?_)
            have := Submodule.mul_mem_mul hC1 (hE i r)
            simpa using this
    | algebraMap c =>
      intro g hg
      have hc : algebraMap _ (FormalQuantumGroup D.a d) c ∈ P :=
        Subalgebra.algebraMap_mem (integralPositive D d) c
      have := Submodule.mul_mem_mul hg (Submodule.mul_mem_mul hC1 hc)
      simpa [Algebra.commutes] using this
    | add a b _ _ ha hb => intro g hg; rw [add_mul]; exact add_mem (ha g hg) (hb g hg)
    | mul a b ha' hb' ha hb =>
      intro g hg
      rw [mul_assoc]
      refine Submodule.mul_induction_on (hb g hg) (fun g' hg' cp hcp => ?_)
        fun u v hu hv => by rw [mul_add]; exact add_mem hu hv
      rw [← mul_assoc a g' cp]
      have h1 : a * g' * cp ∈ G * (C * P) * (C * P) := Submodule.mul_mem_mul (ha g' hg') hcp
      refine (show G * (C * P) * (C * P) ≤ G * (C * P) from ?_) h1
      calc G * (C * P) * (C * P) = G * (C * (P * C) * P) := by simp only [mul_assoc]
        _ ≤ G * (C * (C * P) * P) := by gcongr
        _ = G * (C * C * (P * P)) := by simp only [mul_assoc]
        _ ≤ G * (C * P) := by gcongr
  refine Submodule.mul_le.2 fun p hp n hn => ?_
  induction hn using Algebra.adjoin_induction generalizing p with
  | mem x hx =>
    exact (show G * (C * P) ≤ N * (C * P) by gcongr)
      (key (Submodule.mul_mem_mul hp (Submodule.subset_span (Or.inr hx))))
  | algebraMap c =>
    have hc : algebraMap _ (FormalQuantumGroup D.a d) c ∈ N :=
      Subalgebra.algebraMap_mem (integralEvenNegative D d) c
    have := Submodule.mul_mem_mul hc (Submodule.mul_mem_mul hC1 hp)
    simpa [evenLattice, Algebra.commutes] using this
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem (ha p hp) (hb p hp)
  | mul a b _ _ ha hb =>
    rw [← mul_assoc]
    refine Submodule.mul_induction_on (ha p hp) (fun n' hn' cp hcp => ?_)
      fun u v hu hv => by rw [add_mul]; exact add_mem hu hv
    rw [mul_assoc]
    have hcpb : cp * b ∈ C * evenLattice D d M := by
      refine Submodule.mul_induction_on hcp (fun c hc p' hp' => ?_)
        fun u v hu hv => by rw [add_mul]; exact add_mem hu hv
      rw [mul_assoc]
      exact Submodule.mul_mem_mul hc (hb p' hp')
    have h1 : n' * (cp * b) ∈ N * (C * evenLattice D d M) := Submodule.mul_mem_mul hn' hcpb
    refine (show N * (C * evenLattice D d M) ≤ evenLattice D d M from ?_) h1
    calc N * (C * evenLattice D d M) = N * ((C * N) * (C * P)) := by
          simp only [evenLattice, mul_assoc]; rfl
      _ ≤ N * ((N * C) * (C * P)) := by gcongr
      _ = N * N * (C * C * P) := by simp only [mul_assoc]
      _ ≤ evenLattice D d M := by unfold evenLattice; gcongr

/-- The lattice is closed under products. -/
theorem IsStandardData.evenLattice_mul_le :
    evenLattice D d M * evenLattice D d M ≤ evenLattice D d M := by
  set N := Subalgebra.toSubmodule (integralEvenNegative D d)
  set P := Subalgebra.toSubmodule (integralPositive D d)
  set C := evenCartanSpan D.a d M
  have hCC : C * C ≤ C := Submodule.mul_le.2 fun a ha b hb =>
    mul_mem_evenCartanSpan h.coe_scaling ha hb
  have hPP : P * P ≤ P := (Subalgebra.isIdempotentElem_toSubmodule _).eq.le
  have hNN : N * N ≤ N := (Subalgebra.isIdempotentElem_toSubmodule _).eq.le
  have hPN : P * N ≤ N * (C * P) := h.integralPositive_mul_integralEvenNegative_le hM
  calc evenLattice D d M * evenLattice D d M = N * (C * (P * N) * (C * P)) := by
        simp only [evenLattice, mul_assoc]; rfl
    _ ≤ N * (C * (N * (C * P)) * (C * P)) := by gcongr
    _ = N * (C * N * (C * (P * C) * P)) := by simp only [mul_assoc]
    _ ≤ N * (N * C * (C * (C * P) * P)) :=
        mul_le_mul' le_rfl (mul_le_mul' (h.evenCartanSpan_mul_le hM)
          (mul_le_mul' (mul_le_mul' le_rfl (h.integralPositive_mul_le hM)) le_rfl))
    _ = N * N * (C * (C * C) * (P * P)) := by simp only [mul_assoc]
    _ ≤ N * (C * (C) * P) := by gcongr
    _ ≤ evenLattice D d M := by unfold evenLattice; rw [mul_assoc C C P, ← mul_assoc C C P]; gcongr

/-- The lattice is closed under products. -/
theorem IsStandardData.mul_mem_evenLattice {x y : FormalQuantumGroup D.a d}
    (hx : x ∈ evenLattice D d M) (hy : y ∈ evenLattice D d M) : x * y ∈ evenLattice D d M :=
  h.evenLattice_mul_le hM (Submodule.mul_mem_mul hx hy)

omit hM [DecidableEq I] in
/-- The divided powers of the `E i` are in the lattice. -/
theorem IsStandardData.dividedE_mem_evenLattice (i : I) (r : ℕ) :
    dividedE D.a d i r ∈ evenLattice D d M := by
  have hE : dividedE D.a d i r ∈ integralPositive D d := Algebra.subset_adjoin ⟨(i, r), rfl⟩
  have := Submodule.mul_mem_mul (M := Subalgebra.toSubmodule (integralEvenNegative D d))
    (one_mem (integralEvenNegative D d))
    (Submodule.mul_mem_mul (N := Subalgebra.toSubmodule (integralPositive D d))
      (one_mem_evenCartanSpan (M := M) h.coe_scaling) hE)
  simpa [evenLattice] using this

omit hM [DecidableEq I] in
/-- The `F_i^(s) K_{s α_i}` are in the lattice. -/
theorem IsStandardData.dividedF_mul_K_mem_evenLattice (i : I) (s : ℕ) :
    dividedF D.a d i s * K D.a d ((s : ℤ) • single i (1 : ℤ)) ∈ evenLattice D d M := by
  have := Submodule.mul_mem_mul (M := Subalgebra.toSubmodule (integralEvenNegative D d))
    (dividedF_mul_K_mem_integralEvenNegative i s)
    (Submodule.mul_mem_mul (N := Subalgebra.toSubmodule (integralPositive D d))
      (one_mem_evenCartanSpan (M := M) h.coe_scaling) (one_mem (integralPositive D d)))
  simpa [evenLattice] using this

omit hM in
/-- Conjugation by the `K γ` preserves the lattice. -/
theorem IsStandardData.K_mul_mul_K_mem_evenLattice (γ : I →₀ ℤ) {x : FormalQuantumGroup D.a d}
    (hx : x ∈ evenLattice D d M) : K D.a d γ * x * K D.a d (-γ) ∈ evenLattice D d M := by
  have hd := h.coe_scaling
  have hKK : K D.a d (-γ) * K D.a d γ = 1 := by rw [K_mul_K, neg_add_cancel, K_zero_eq_one]
  have hKK' : K D.a d γ * K D.a d (-γ) = 1 := by rw [K_mul_K, add_neg_cancel, K_zero_eq_one]
  have hmul : ∀ a b : FormalQuantumGroup D.a d, K D.a d γ * (a * b) * K D.a d (-γ) =
      (K D.a d γ * a * K D.a d (-γ)) * (K D.a d γ * b * K D.a d (-γ)) := fun a b => by
    rw [mul_assoc _ _ (K D.a d γ * b * _), ← mul_assoc (K D.a d (-γ)),
      ← mul_assoc (K D.a d (-γ)), hKK, one_mul]
    simp only [mul_assoc]
  have hadj : ∀ (s : Set (FormalQuantumGroup D.a d)),
      (∀ y ∈ s, K D.a d γ * y * K D.a d (-γ) ∈ Algebra.adjoin ↥formalParameterHom.range s) →
      ∀ y ∈ Algebra.adjoin ↥formalParameterHom.range s,
        K D.a d γ * y * K D.a d (-γ) ∈ Algebra.adjoin ↥formalParameterHom.range s := by
    intro s hs y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact hs y hy
    | algebraMap r =>
      rw [← Algebra.commutes, mul_assoc, hKK', mul_one]
      exact Subalgebra.algebraMap_mem _ r
    | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [hmul]; exact mul_mem ha hb
  refine Submodule.mul_induction_on hx (fun n hn cp hcp => ?_) fun u v hu hv => by
    rw [mul_add, add_mul]; exact add_mem hu hv
  rw [hmul]
  refine Submodule.mul_mem_mul (hadj _ ?_ n hn) (Submodule.mul_induction_on hcp
    (fun c hc p hp => ?_) fun u v hu hv => by rw [mul_add, add_mul]; exact add_mem hu hv)
  · rintro _ ⟨⟨i, s⟩, rfl⟩
    have hF : K D.a d γ * dividedF D.a d i s = ((vParam ℂ ^ ((s : ℤ) *
        -D.form γ (single i 1)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
          (dividedF D.a d i s * K D.a d γ) := by
      have h' : ∀ n : ℕ, K D.a d γ * F D.a d i ^ n = ((vParam ℂ ^ ((n : ℤ) *
          -D.form γ (single i 1)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
            (F D.a d i ^ n * K D.a d γ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_mul_F hd, ← vParam,
            mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add, ← mul_assoc]
          push_cast
          congr 3
          ring
      rw [dividedF, mul_smul_comm, h', smul_mul_assoc, smul_comm]
    rw [← mul_assoc, hF, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_K, K_mul_K,
      show γ + ((s : ℤ) • single i (1 : ℤ) + -γ) = (s : ℤ) • single i (1 : ℤ) by abel]
    exact Subalgebra.smul_mem _ (dividedF_mul_K_mem_integralEvenNegative i s)
      (⟨_, vParam_zpow_mem _⟩ : ↥formalParameterHom.range)
  · rw [hmul, (commute_K_evenCartanSpan γ hd hc).eq, mul_assoc c, hKK', mul_one]
    refine Submodule.mul_mem_mul hc (hadj _ ?_ p hp)
    rintro _ ⟨⟨i, r⟩, rfl⟩
    have := dividedE_mul_K hd i r (-γ)
    rw [mul_assoc, this, mul_smul_comm, ← mul_assoc, hKK', one_mul]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin
      (s := Set.range fun p : I × ℕ => dividedE D.a d p.1 p.2) ⟨(i, r), rfl⟩)
      (⟨_, vParam_zpow_mem _⟩ : ↥formalParameterHom.range)

/-- The adjoint action of the integral form preserves the lattice. -/
theorem IsStandardData.adjoint_mem_evenLattice {a x : FormalQuantumGroup D.a d}
    (ha : a ∈ integralForm D.a d) (hx : x ∈ evenLattice D d M) :
    h.adjoint a x ∈ evenLattice D d M := by
  let S : Subring (Module.End (PowerSeries ℂ) (FormalQuantumGroup D.a d)) :=
    { carrier := {f | ∀ y ∈ evenLattice D d M, f y ∈ evenLattice D d M}
      mul_mem' := fun hf hg y hy => hf _ (hg y hy)
      one_mem' := fun y hy => hy
      add_mem' := fun hf hg y hy => add_mem (hf y hy) (hg y hy)
      zero_mem' := fun y _ => zero_mem _
      neg_mem' := fun hf y hy => neg_mem (hf y hy) }
  have hd := h.coe_scaling
  have hsign : ∀ (i : I) (e : ℕ) (z : ℤ) {y : FormalQuantumGroup D.a d},
      y ∈ evenLattice D d M →
      ((-1 : PowerSeries ℂ) ^ e * ((q d i ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) • y ∈
        evenLattice D d M := fun i e z y hy => by
    rw [q_eq_vParam_pow (hd i), ← zpow_natCast, ← zpow_mul]
    exact Submodule.smul_mem _ (⟨_, mul_mem (pow_mem (neg_mem (one_mem _)) e)
      (vParam_zpow_mem _)⟩ : ↥formalParameterHom.range) hy
  have hq : ∀ (i : I) (z : ℤ) {y : FormalQuantumGroup D.a d}, y ∈ evenLattice D d M →
      ((q d i ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) • y ∈ evenLattice D d M :=
    fun i z y hy => by simpa using hsign i 0 z hy
  refine map_mem_of_mem_integralForm h.adjoint.toRingHom S (fun i n y hy => ?_)
    (fun i n y hy => ?_) (fun γ y hy => ?_) (fun z y hy => ?_) ha x hx
  · change h.adjoint (dividedE D.a d i n) y ∈ _
    rw [h.adjoint_dividedE]
    refine sum_mem fun j _ => hq _ _ ?_
    rw [IsStandardData.antipode, antipodeHom_E, ← K_single_neg_one,
      ← neg_one_smul (PowerSeries ℂ) (_ * E D.a d i), smul_pow, smul_comm,
      invFactorial_smul_K_mul_E_pow hd, smul_smul, mul_smul_comm, K_pow, ← mul_assoc]
    refine hsign i _ _ (h.mul_mem_evenLattice hM ?_ (h.dividedE_mem_evenLattice i _))
    rw [show (j : ℤ) • single i (-1 : ℤ) = -((j : ℤ) • single i (1 : ℤ)) by
      rw [← smul_neg, Finsupp.single_neg]]
    exact h.K_mul_mul_K_mem_evenLattice _
      (h.mul_mem_evenLattice hM (h.dividedE_mem_evenLattice i _) hy)
  · change h.adjoint (dividedF D.a d i n) y ∈ _
    rw [h.adjoint_dividedF]
    refine sum_mem fun j _ => hq _ _ ?_
    rw [IsStandardData.antipode, antipodeHom_F, ← K_single_one,
      ← neg_one_smul (PowerSeries ℂ) (F D.a d i * _), smul_pow, smul_comm,
      invFactorial_smul_F_mul_K_pow hd, smul_smul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      K_pow]
    refine hsign i _ _ ?_
    have hy' := h.mul_mem_evenLattice hM hy (h.dividedF_mul_K_mem_evenLattice i (n - j))
    have := h.mul_mem_evenLattice hM (h.dividedF_mul_K_mem_evenLattice i j)
      (h.K_mul_mul_K_mem_evenLattice (-((j : ℤ) • single i (1 : ℤ))) hy')
    simp only [neg_neg, ← mul_assoc] at this ⊢
    rwa [mul_assoc (dividedF _ _ _ _), K_mul_K, add_neg_cancel, K_zero_eq_one, mul_one] at this
  · change h.adjoint (K D.a d γ) y ∈ _
    rw [h.adjoint_K]
    exact h.K_mul_mul_K_mem_evenLattice γ hy
  · change h.adjoint (_ • (1 : FormalQuantumGroup D.a d)) y ∈ _
    rw [map_smul, map_one]
    exact vParam_zpow_smul_mem z hy

omit hM in
/-- The lattice is spanned by the products of monomials. -/
theorem IsStandardData.evenLattice_eq_span :
    evenLattice D d M = Submodule.span ↥formalParameterHom.range (Set.range fun J : PBWIndex w =>
      pbwMonomial D d w J.1 0 0 * evenCartanMonomial D.a d M J.2.1 *
        pbwMonomial D d w 0 0 J.2.2) := by
  rw [evenLattice, h.integralEvenNegative_eq, h.integralPositive_eq, evenCartanSpan,
    Submodule.span_mul_span, Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, _, ⟨_, ⟨κ, rfl⟩, _, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(m, κ, n), mul_assoc _ _ _⟩
  · rintro ⟨⟨m, κ, n⟩, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, _, ⟨_, ⟨κ, rfl⟩, _, ⟨n, rfl⟩, rfl⟩, (mul_assoc _ _ _).symm⟩

omit hM in
/-- The span of the even monomials. -/
theorem IsStandardData.integralSpan_evenMonomial_eq :
    integralSpan D d (evenMonomial D d w) =
      evenLattice D d (Matrix.diagonal fun i ↦ (d i : ℂ)) :=
  (h.evenLattice_eq_span).symm

omit hM in
/-- The span of the dual family. -/
theorem IsStandardData.integralSpan_evenDualMonomial_eq :
    integralSpan D d (evenDualMonomial D d w) = evenLattice D d (gramMatrix D.a d)⁻¹ := by
  let σ : PBWIndex w ≃ PBWIndex w :=
    ⟨fun J => (J.2.2, J.2.1, J.1), fun J => (J.2.2, J.2.1, J.1), fun _ => rfl, fun _ => rfl⟩
  rw [h.evenLattice_eq_span, integralSpan, ← σ.surjective.range_comp]
  rfl

omit hM in
/-- The span of the even monomials is closed under products. -/
theorem IsStandardData.mul_mem_integralSpan_evenMonomial {x y : FormalQuantumGroup D.a d}
    (hx : x ∈ integralSpan D d (evenMonomial D d w))
    (hy : y ∈ integralSpan D d (evenMonomial D d w)) :
    x * y ∈ integralSpan D d (evenMonomial D d w) := by
  rw [h.integralSpan_evenMonomial_eq] at hx hy ⊢
  exact h.mul_mem_evenLattice (isIntegralRows_diagonal h.coe_scaling) hx hy

omit hM in
/-- The integral form preserves the span of the even monomials. -/
theorem IsStandardData.adjoint_mem_integralSpan_evenMonomial {a x : FormalQuantumGroup D.a d}
    (ha : a ∈ integralForm D.a d) (hx : x ∈ integralSpan D d (evenMonomial D d w)) :
    h.adjoint a x ∈ integralSpan D d (evenMonomial D d w) := by
  rw [h.integralSpan_evenMonomial_eq] at hx ⊢
  exact h.adjoint_mem_evenLattice (isIntegralRows_diagonal h.coe_scaling) ha hx

omit hM in
/-- The integral form preserves the span of the dual family. -/
theorem IsStandardData.adjoint_mem_integralSpan_evenDualMonomial
    {a x : FormalQuantumGroup D.a d}
    (ha : a ∈ integralForm D.a d) (hx : x ∈ integralSpan D d (evenDualMonomial D d w)) :
    h.adjoint a x ∈ integralSpan D d (evenDualMonomial D d w) := by
  rw [h.integralSpan_evenDualMonomial_eq] at hx ⊢
  exact h.adjoint_mem_evenLattice (isIntegralRows_gramMatrix_inv h.coe_scaling h.isUnit_det) ha hx

end FormalQuantumGroup

end Canon

end
