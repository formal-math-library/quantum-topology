import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdjointAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.HalfReversal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedFormProducts
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Relations

/-!
# The antipode on the mixed integral form

On `V⁺` the antipode is `K` times a map into `V⁺`, and on the divided powers of the `F i` it is a
sign, a power of `v` and a `K`. So the antipode preserves the mixed lattice, as that is closed
under products (Habiro–Lê, Section 8.7).

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.antipode_mem_mixedLattice`: the stability.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open MulOpposite (unop)

namespace Canon.FormalQuantumGroup

open NegativeHalf (halfScale)

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- The antipode takes `V⁺` into the mixed lattice. -/
theorem IsStandardData.antipode_mem_mixedLattice_of_mem_positiveHalf (h : IsStandardData D d w)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ positiveHalf D d w) :
    unop (h.antipode x) ∈ mixedLattice D d w := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    have hy := h.twistedAntipode_pbwE_mem (halfScale D) NegativeHalf.exists_barQ_halfScale
      (NegativeHalf.halfScale_smul_rev_pbwHalf_mem_span h.isFiniteType h.isLongestWord) n
    have hz := h.K_mul_mem_mixedLattice (-∑ r, n r • D.wordRoot w r)
      (positiveHalf_le_mixedLattice hy)
    rwa [twistedAntipode_apply, K_zero_eq_one, mul_one, ← mul_assoc, K_mul_K, neg_add_cancel,
      K_zero_eq_one, one_mul] at hz
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, MulOpposite.unop_add]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [Subring.smul_def, map_smul, MulOpposite.unop_smul]
    exact Submodule.smul_mem _ r ha

/-- The antipode preserves the mixed lattice. -/
theorem IsStandardData.antipode_mem_mixedLattice (h : IsStandardData D d w)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ mixedLattice D d w) :
    unop (h.antipode x) ∈ mixedLattice D d w := by
  have hmul : ∀ x ∈ mixedLattice D d w, ∀ y ∈ mixedLattice D d w, x * y ∈ mixedLattice D d w :=
    fun x hx y hy => h.mul_mem_mixedLattice hx hy
  let S : Subring (FormalQuantumGroup D.a d) :=
    { carrier := {a | a ∈ mixedLattice D d w ∧ unop (h.antipode a) ∈ mixedLattice D d w}
      mul_mem' := fun ha hb => ⟨hmul _ ha.1 _ hb.1, by
        rw [map_mul, MulOpposite.unop_mul]; exact hmul _ hb.2 _ ha.2⟩
      one_mem' := ⟨one_mem_mixedLattice, by simp [one_mem_mixedLattice]⟩
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by
        rw [map_add, MulOpposite.unop_add]; exact add_mem ha.2 hb.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun ha => ⟨neg_mem ha.1, by
        rw [map_neg, MulOpposite.unop_neg]; exact neg_mem ha.2⟩ }
  have hSK : ∀ γ : I →₀ ℤ, unop (h.antipode (K D.a d γ)) = K D.a d (-γ) := fun γ => by
    rw [IsStandardData.antipode, antipodeHom_K]
  have hF : ∀ i s, dividedF D.a d i s ∈ S := fun i s => by
    have hdiv : dividedF D.a d i s ∈ mixedLattice D d w := by
      simpa using h.dividedF_mul_mem_mixedLattice i s one_mem_mixedLattice
    refine ⟨hdiv, ?_⟩
    rw [IsStandardData.antipode, dividedF, map_smul, map_pow, MulOpposite.unop_smul,
      MulOpposite.unop_pow, antipodeHom_F, ← K_single_one,
      ← neg_one_smul (PowerSeries ℂ) (F D.a d i * _), smul_pow, smul_comm,
      invFactorial_smul_F_mul_K_pow h.coe_scaling, smul_smul,
      show (-1 : PowerSeries ℂ) ^ s *
          ((q d i ^ (-2 * (s.choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
        formalParameterHom ((-1) ^ s * T ((D.d i : ℤ) * (-2 * (s.choose 2 : ℤ)))) by
        rw [map_mul, map_pow, map_neg, map_one, formalParameterHom, LaurentPolynomial.eval₂_T,
          q_eq_vParam_pow (h.coe_scaling i), ← zpow_natCast, ← zpow_mul]
        rfl]
    exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥formalParameterHom.range)
      (hmul _ hdiv _ (K_mem_mixedLattice _))
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨m, γ, n⟩, rfl⟩ := hy
    have hm := h.pbwMonomial_mem_of_generators S hF
      (fun δ => ⟨K_mem_mixedLattice δ, by rw [hSK]; exact K_mem_mixedLattice _⟩)
      (fun c a ha => ⟨Submodule.smul_mem _ (⟨_, c, rfl⟩ : ↥formalParameterHom.range) ha.1, by
        rw [map_smul, MulOpposite.unop_smul]
        exact Submodule.smul_mem _ (⟨_, c, rfl⟩ : ↥formalParameterHom.range) ha.2⟩) m
    rw [mixedMonomial, map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, hSK]
    exact hmul _ (h.antipode_mem_mixedLattice_of_mem_positiveHalf
      (Submodule.subset_span ⟨n, rfl⟩)) _ (hmul _ (K_mem_mixedLattice _) _ hm.2)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, MulOpposite.unop_add]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [Subring.smul_def, map_smul, MulOpposite.unop_smul]
    exact Submodule.smul_mem _ r ha

end Canon.FormalQuantumGroup

end
