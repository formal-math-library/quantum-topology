import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.Halves
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Adjoint
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Braid
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.HalfCoproduct

/-!
# Passing the half of the dual lattice over an element

For standard data `x v = ∑ (x₍₁₎ ▷ v) x₍₂₎` in `U_ℏ`. On the half `V⁺` the left factors of the
coproduct are integral and the right ones lie in `V⁺`, so `x v` is a combination over `ℤ[v, v⁻¹]`
of products of a translate of `v` by the integral form and an element of `V⁺` (Habiro–Lê,
Section 5).

## Main definitions

* `Canon.FormalQuantumGroup.IsStandardData.adjointLaurent`: the adjoint action over the Laurent
  series.
* `Canon.FormalQuantumGroup.IsStandardData.exchange`: `a ⊗ b ↦ (a ▷ v) b`.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.exchange_barEmbedding`: `x v = ∑ (x₍₁₎ ▷ v) x₍₂₎`.
* `Canon.FormalQuantumGroup.IsStandardData.mul_mem_span_adjoint_mul`.
-/

noncomputable section

open scoped TensorProduct LaurentPolynomial
open Finsupp (single)

namespace Canon.FormalQuantumGroup

open NegativeHalf (halfScale barEmbedding)

variable {I : Type*} [Fintype I] [DecidableEq I]

section Field

variable {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- The PBW monomials without Cartan part are integral. -/
theorem pbwMonomial_zero_mem_integralForm (hD : D.IsFiniteType) (hd : ∀ i, (d i : k) = D.d i)
    (m n : Fin w.length → ℕ) : pbwMonomial D d w m 0 n ∈ integralForm D.a d := by
  rw [pbwMonomial, cartanMonomial_zero, mul_one]
  refine mul_mem (mul_mem (list_prod_mem fun x hx => ?_) (K_mem_integralForm _))
    (list_prod_mem fun x hx => ?_) <;>
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx) <;>
    rw [← Algebra.smul_def]
  exacts [(invFactorial_smul_rootVector_pow_mem hD hd w r (m r)).2,
    (invFactorial_smul_rootVector_pow_mem hD hd w r (n r)).1]

variable [CharZero k] (h : IsStandardData D d w)

/-- The adjoint action on the extension to Laurent series. -/
def IsStandardData.adjointLaurent : LaurentExtension D.a d →ₐ[LaurentSeries k]
    Module.End (LaurentSeries k) (LaurentExtension D.a d) :=
  Algebra.TensorProduct.lift (Algebra.ofId (LaurentSeries k) _)
    ((Module.End.baseChangeHom (PowerSeries k) (LaurentSeries k)
      (FormalQuantumGroup D.a d)).comp h.adjoint) fun r _ => Algebra.commutes r _

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- On `U_ℏ` it is the adjoint action. -/
lemma IsStandardData.adjointLaurent_toLaurent (a v : FormalQuantumGroup D.a d) :
    h.adjointLaurent (toLaurent D.a d a) (toLaurent D.a d v) =
      toLaurent D.a d (h.adjoint a v) := by
  simp [adjointLaurent, toLaurent, Module.End.baseChangeHom, LinearMap.baseChangeHom]

/-- The map `a ⊗ b ↦ (a ▷ v) b`. -/
def IsStandardData.exchange (v : LaurentExtension D.a d) :
    QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar →+
      LaurentExtension D.a d :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
      (fun b => h.adjointLaurent (genericHom h.coe_scaling a) v * genericHom h.coe_scaling b)
      fun b b' => by rw [map_add, mul_add])
      fun a a' => by
        ext b
        simp [add_mul])
    fun c a b => by
      simp only [AddMonoidHom.mk'_apply, genericHom_smul, map_smul, LinearMap.smul_apply]
      exact (smul_mul_assoc _ _ _).trans (mul_smul_comm _ _ _).symm

/-- The value of `exchange` on a pure tensor. -/
lemma IsStandardData.exchange_tmul (v : LaurentExtension D.a d)
    (a b : QuantumGroup D.rootLattice qVar) : h.exchange v (a ⊗ₜ b) =
      h.adjointLaurent (genericHom h.coe_scaling a) v * genericHom h.coe_scaling b :=
  rfl

/-- `exchange` is semilinear along `q ↦ v`. -/
lemma IsStandardData.exchange_smul (v : LaurentExtension D.a d) (c : RatFunc ℚ)
    (t : QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar) :
    h.exchange v (c • t) = genericScalar k c • h.exchange v t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.smul_tmul', exchange_tmul, genericHom_smul, map_smul,
      LinearMap.smul_apply]
    exact smul_mul_assoc _ _ _
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, smul_add]

/-- Exchanging twice is exchanging by the product. -/
lemma IsStandardData.exchange_mul_tmul (v : LaurentExtension D.a d)
    (c e : QuantumGroup D.rootLattice qVar)
    (s : QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar) :
    h.exchange v (s * c ⊗ₜ e) =
      h.exchange (h.adjointLaurent (genericHom h.coe_scaling c) v) s *
        genericHom h.coe_scaling e := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, exchange_tmul, exchange_tmul, map_mul, map_mul,
      map_mul, Module.End.mul_apply, mul_assoc]
  | add s t hs ht => rw [add_mul, map_add, hs, ht, map_add, add_mul]

/-- `E i v = (E i ▷ v) + (K i ▷ v) E i`. -/
lemma IsStandardData.exchange_E (i : I) (v : LaurentExtension D.a d) :
    genericHom h.coe_scaling (QuantumGroup.E i) * v =
      h.exchange v (QuantumGroup.comulFlip D (QuantumGroup.E i)) := by
  rw [QuantumGroup.comulFlip_E, map_add, exchange_tmul, exchange_tmul, genericHom_E, genericHom_K,
    map_one, mul_one]
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul r u =>
    have hr : r ⊗ₜ[PowerSeries k] u = r • toLaurent D.a d u := by
      simp [toLaurent, TensorProduct.smul_tmul']
    have hu : h.adjoint (E D.a d i) u + h.adjoint (K D.a d (single i (1 : ℤ))) u * E D.a d i =
        E D.a d i * u := by
      rw [h.adjoint_E, h.adjoint_K, IsStandardData.antipode, antipodeHom_E, ← Finsupp.single_neg,
        K_single_one, K_single_neg_one, mul_neg]
      simp only [← mul_assoc]
      abel
    rw [hr, map_smul, map_smul, h.adjointLaurent_toLaurent, h.adjointLaurent_toLaurent]
    refine (mul_smul_comm r _ _).trans (.trans ?_
      (congrArg _ (smul_mul_assoc r _ _)).symm)
    rw [← smul_add, ← map_mul, ← map_mul, ← map_add, hu]
  | add a b ha hb =>
    rw [mul_add, ha, hb, map_add, map_add, add_mul]
    abel

/-- `x v = ∑ (x₍₁₎ ▷ v) x₍₂₎` on the positive half. -/
theorem IsStandardData.exchange_barEmbedding (y : NegativeHalf D) (v : LaurentExtension D.a d) :
    genericHom h.coe_scaling (barEmbedding D y) * v =
      h.exchange v (QuantumGroup.comulFlip D (barEmbedding D y)) := by
  induction y using NegativeHalf.induction generalizing v with
  | algebraMap c =>
    have h1 : h.exchange v 1 = v := by
      rw [Algebra.TensorProduct.one_def, h.exchange_tmul, map_one, map_one, Module.End.one_apply,
        mul_one]
    rw [NegativeHalf.barEmbedding_algebraMap, Algebra.algebraMap_eq_smul_one, genericHom_smul,
      map_smul, map_one, map_one, h.exchange_smul, h1]
    exact (smul_mul_assoc _ _ _).trans (congrArg _ (one_mul v))
  | theta i => rw [NegativeHalf.barEmbedding_theta, h.exchange_E]
  | mul a b ha hb =>
    have key : ∀ t, genericHom h.coe_scaling (barEmbedding D a) * h.exchange v t =
        h.exchange v (QuantumGroup.comulFlip D (barEmbedding D a) * t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul c e => rw [h.exchange_mul_tmul, ← ha, h.exchange_tmul, mul_assoc]
      | add s t hs ht => rw [map_add, mul_add, hs, ht, mul_add, map_add]
    rw [map_mul, map_mul, map_mul, mul_assoc, hb, key]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, add_mul, ha, hb]

end Field

variable {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

omit [DecidableEq I] in
/-- The integral form is stable under `ℤ[v, v⁻¹]`. -/
theorem formalParameterHom_smul_mem_integralForm (r : ℤ[T;T⁻¹]) {x : FormalQuantumGroup D.a d}
    (hx : x ∈ integralForm D.a d) : formalParameterHom r • x ∈ integralForm D.a d := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_smul]; exact add_mem hp hq
  | C_mul_T n z =>
    rw [formalParameterHom, map_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C,
      eq_intCast, mul_smul, Int.cast_smul_eq_zsmul]
    exact zsmul_mem (vParam_zpow_smul_mem_integralForm n hx) z

/-- For `x` in `V⁺`, `x v` is a combination over `ℤ[v, v⁻¹]` of products `(a ▷ v) b` with `a`
integral and `b` in `V⁺`. -/
theorem IsStandardData.mul_mem_span_adjoint_mul (h : IsStandardData D d w)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ positiveHalf D d w) (v : FormalQuantumGroup D.a d) :
    x * v ∈ Submodule.span ↥formalParameterHom.range
      {u | ∃ a ∈ integralForm D.a d, ∃ b ∈ positiveHalf D d w, u = h.adjoint a v * b} := by
  set S := Submodule.span ↥formalParameterHom.range
    {u | ∃ a ∈ integralForm D.a d, ∃ b ∈ positiveHalf D d w, u = h.adjoint a v * b}
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [Subring.smul_def, smul_mul_assoc]; exact Submodule.smul_mem S r ha
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    obtain ⟨c, hc, he⟩ :=
      QuantumGroup.exists_comulFlip_pbwScaledE h.isFiniteType h.isLongestWord n
    obtain ⟨y, hy⟩ : ∃ y, barEmbedding D y = QuantumGroup.pbwScaledE D n :=
      ⟨barQ (integralLaurentHom (halfScale D n)) • NegativeHalf.pbwHalf D w n, by
        rw [NegativeHalf.barEmbedding_smul, barQ_barQ,
          NegativeHalf.barEmbedding_pbwHalf h.isFiniteType h.isLongestWord.1]
        rfl⟩
    suffices hs : ∃ z ∈ S, genericHom h.coe_scaling (QuantumGroup.pbwScaledE D n) *
        toLaurent D.a d v = toLaurent D.a d z by
      obtain ⟨z, hz, ez⟩ := hs
      rw [genericHom_pbwScaledE, ← map_mul] at ez
      rwa [h.toLaurent_injective ez]
    rw [← hy, h.exchange_barEmbedding, hy, he, Finsupp.sum, map_sum]
    refine Finset.sum_induction _ (fun u => ∃ z ∈ S, u = toLaurent D.a d z) ?_
      ⟨0, zero_mem _, (map_zero _).symm⟩ fun p _ => ?_
    · rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
      exact ⟨y + z, add_mem hy hz, (map_add _ _ _).symm⟩
    · obtain ⟨r, hr⟩ := exists_genericScalar_eq (hc p)
      refine ⟨r • (h.adjoint (formalParameterHom (halfScale D p.1) • pbwMonomial D d w 0 0 p.1 *
          K D.a d (∑ l, p.2 l • D.wordRoot w l)) v *
            formalParameterHom (halfScale D p.2) • pbwMonomial D d w 0 0 p.2),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
          mul_mem (formalParameterHom_smul_mem_integralForm _
            (pbwMonomial_zero_mem_integralForm h.isFiniteType h.coe_scaling _ _))
            (K_mem_integralForm _), _, Submodule.subset_span ⟨p.2, rfl⟩, rfl⟩), ?_⟩
      rw [h.exchange_smul, h.exchange_tmul, map_mul (genericHom h.coe_scaling), genericHom_K,
        genericHom_pbwScaledE, genericHom_pbwScaledE, ← map_mul, h.adjointLaurent_toLaurent,
        ← map_mul, hr, Subring.smul_def, toLaurent_smul]

end Canon.FormalQuantumGroup

end
