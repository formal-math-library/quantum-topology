import Canon.Other.Proofs.Lemmas.QuantumGroup.Triangular.Bijective
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Basic

/-!
# Separation of the components `F_i ^ p K_γ U⁺`

In the quantum group of any root datum the spaces `F_i ^ p K_γ U⁺`, for one index `i`, form a direct
sum, and `U⁺` is a faithful image of the algebra presented by the quantum Serre relations.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)
  {k : Type*} [Field k] (q : kˣ)

/-- The Serre vectors have no component at a word in one letter. -/
lemma apply_eq_zero_of_mem_serreSpan {t : List I × X} (ht : ∀ a ∈ t.1, ∀ b ∈ t.1, a = b)
    {z : Carrier R q} (hz : z ∈ serreSpan R q) : z t = 0 := by
  classical
  let M : Finset I → Submodule k (Carrier R q) := fun S =>
    Submodule.span k {x | ∃ u y, (∀ a ∈ S, a ∈ u.1) ∧ single u y = x}
  have htop : ∀ x : Carrier R q, x ∈ M ∅ := fun x => by
    rw [← x.sum_single]
    exact sum_mem fun u _ => Submodule.subset_span ⟨u, _, by simp, rfl⟩
  have hF : ∀ (l : I) (S : Finset I), ∀ x ∈ M S, opF R q l x ∈ M (insert l S) := by
    intro l S x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨w, γ⟩, y, hu, rfl⟩ := hx
      rw [opF_single]
      exact Submodule.subset_span ⟨_, _, by simpa using fun a ha => Or.inr (hu a ha), rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hmono : ∀ S S', S ⊆ S' → M S' ≤ M S := fun S S' h => Submodule.span_mono
    fun x ⟨u, y, hu, e⟩ => ⟨u, y, fun a ha => hu a (h ha), e⟩
  have hpow : ∀ (l : I) (n : ℕ) (S : Finset I), ∀ x ∈ M S,
      (opF R q l ^ n) x ∈ M S ∧ (n ≠ 0 → (opF R q l ^ n) x ∈ M (insert l S)) := by
    intro l n S
    induction n with
    | zero => intro x hx; exact ⟨by simpa using hx, fun h => absurd rfl h⟩
    | succ n ih =>
      intro x hx
      rw [pow_succ', Module.End.mul_apply]
      have := hF l S _ (ih x hx).1
      exact ⟨hmono S _ (Finset.subset_insert l S) this, fun _ => this⟩
  refine (Submodule.span_le.2 ?_ : serreSpan R q ≤ LinearMap.ker (lapply t)) hz
  rintro _ ⟨w, l, j, x, hlj, rfl⟩
  suffices h : opFWord R q w (D.quantumSerre q (opF R q) l j x) ∈ M {l, j} by
    refine (Submodule.span_le.2 ?_ : M {l, j} ≤ LinearMap.ker (lapply t)) h
    rintro _ ⟨u, y, hu, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, lapply_apply]
    refine single_eq_of_ne fun e => hlj (ht l ?_ j ?_) <;> rw [e] <;> exact hu _ (by simp)
  induction w with
  | nil =>
    simp only [opFWord_nil, CartanDatum.quantumSerre, LinearMap.sum_apply]
    refine sum_mem fun n _ => ?_
    simp only [LinearMap.smul_apply, Module.End.mul_apply]
    refine Submodule.smul_mem _ _ ?_
    have hr : (1 - D.a l j).toNat ≠ 0 := by have := D.a_nonpos hlj; omega
    rcases eq_or_ne ((1 - D.a l j).toNat - n) 0 with h0 | h0
    · have h1 := (hpow l n ∅ x (htop x)).2 (by omega)
      rw [h0]
      refine hmono _ _ (fun a => ?_) (by simpa using hF j _ _ h1)
      simp +contextual [or_comm]
    · have h1 := hF j ∅ _ (htop ((opF R q l ^ n) x))
      exact (hpow l _ _ _ (by simpa using h1)).2 h0
  | cons l' w ih =>
    rw [opFWord_cons]
    exact hmono _ _ (Finset.subset_insert l' _) (hF l' _ _ ih)

lemma repr_posToPart (y z : Pos D q) :
    repr R q (posToPart R q y : QuantumGroup R q) (Submodule.Quotient.mk (single ([], 0) z)) =
      Submodule.Quotient.mk (single ([], 0) (y * z)) := by
  induction y using Pos.induction generalizing z with
  | algebraMap r =>
    rw [AlgHom.commutes, Subalgebra.coe_algebraMap, AlgHom.commutes, Module.algebraMap_end_apply,
      ← Submodule.Quotient.mk_smul, smul_single, ← Algebra.smul_def]
  | theta i => simp [posToPart_theta, posGen]
  | mul a b ha hb => rw [map_mul, Subalgebra.coe_mul, map_mul, Module.End.mul_apply, hb, ha,
      mul_assoc]
  | add a b ha hb => rw [map_add, Subalgebra.coe_add, map_add, LinearMap.add_apply, ha, hb,
      ← Submodule.Quotient.mk_add, ← single_add, add_mul]

lemma repr_F_pow_K_posToPart (i : I) (p : ℕ) (γ : X) (y : Pos D q) :
    repr R q (F i ^ p * K γ * (posToPart R q y : QuantumGroup R q))
        (Submodule.Quotient.mk (single ([], 0) 1)) =
      Submodule.Quotient.mk (single (List.replicate p i, γ) y) := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, repr_posToPart, mul_one,
    repr_K_mk, opK_single]
  simp only [wordExp, List.map_nil, List.sum_nil, neg_zero, zpow_zero, Units.val_one, one_smul,
    add_zero]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, repr_F_mk, opF_single, List.replicate_succ]

/-- The elements `F_i ^ p K_γ y` are independent in `(p, γ)`. -/
theorem eq_zero_of_sum_F_pow_K_posToPart (i : I) (s : Finset (ℕ × X)) (a : ℕ × X → Pos D q)
    (h : ∑ p ∈ s, F i ^ p.1 * K p.2 * (posToPart R q (a p) : QuantumGroup R q) = 0) :
    ∀ p ∈ s, a p = 0 := by
  classical
  intro p hp
  have h' := congrArg (fun u => repr R q u (Submodule.Quotient.mk (single ([], 0) 1))) h
  simp only [map_sum, LinearMap.sum_apply, repr_F_pow_K_posToPart, map_zero,
    LinearMap.zero_apply] at h'
  have hmem : ∑ r ∈ s, single (List.replicate r.1 i, r.2) (a r) ∈ serreSpan R q :=
    (Submodule.Quotient.mk_eq_zero _).1 (by simpa [← Submodule.mkQ_apply, map_sum] using h')
  have h'' := apply_eq_zero_of_mem_serreSpan R q (t := (List.replicate p.1 i, p.2))
    (fun x hx y hy => (List.eq_of_mem_replicate hx).trans (List.eq_of_mem_replicate hy).symm) hmem
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p (fun r _ hr => single_eq_of_ne fun e => hr ?_)
    (fun hc => absurd hp hc)] at h''
  · simpa using h''
  · simp only [Prod.mk.injEq] at e
    exact Prod.ext (by simpa using (congrArg List.length e.1).symm) e.2.symm

/-- `U⁺` is a faithful image of the half. -/
theorem posToPart_injective : Function.Injective (posToPart R q) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have e := repr_posToPart R q y 1
  rw [hy, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, mul_one, eq_comm,
    Submodule.Quotient.mk_eq_zero] at e
  simpa using apply_eq_zero_of_mem_serreSpan R q (t := ([], 0)) (by simp) e

end Canon.QuantumGroup

end
