/-
Tests for the parts of the series of configuration space integrals of a knot.
-/
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Jacobi.NamingOrbits
import Canon.Published3.Jacobi.KnotPart

/-!
# Tests for `Canon.Published3.Jacobi.KnotPart`

* in every degree the series is the sum of its parts;
* the part without vertices is the empty diagram, that of two legs is half the Gauss integral
  times the chord, and a part without legs and with trivalent vertices is zero;
* there is no part with an odd number of vertices;
* every part is the sum over one diagram of each isomorphism class, divided by the number of its
  automorphisms.
-/

noncomputable section

namespace Published3.KnotPartSanity

open Jacobi Jacobi.Diagram

variable (k : Type*) [Field k] [CharZero k] [Algebra ℝ k] (γ : ℝ → EuclideanSpace ℝ (Fin 3))

/-- Property: the term of degree `n` of the series of a knot is the sum of the parts with `2 n`
vertices. -/
theorem knotConfigurationTerm_eq_sum (n : ℕ) : knotConfigurationTerm k γ n =
    ∑ s ∈ Finset.range (2 * n + 1), knotConfigurationPart k γ (2 * n - s) s := rfl

/-- Value: the part without vertices is the empty diagram. -/
theorem knotConfigurationPart_zero_zero : knotConfigurationPart ℝ γ 0 0 = 1 := by
  rw [← knotConfigurationTerm_zero ℝ γ, knotConfigurationTerm_eq_sum]
  exact (Finset.sum_singleton _ _).symm

/-- Value: the part with two legs alone is half the Gauss integral times the chord. -/
theorem knotConfigurationPart_zero_two : knotConfigurationPart ℝ γ 0 2 =
    (singleChord.knotConfigurationIntegral γ / 2) • singleChord.closedClass ℝ := by
  have h : {D : Diagram (Fin 0) (Fin 2) | D.IsLoopFree} = {singleChord} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨isLoopFree_singleChord, fun D _ => D.eq_singleChord⟩
  rw [knotConfigurationPart, h, finsum_mem_singleton, smul_smul, div_eq_inv_mul]
  rfl

/-- Degenerate case: trivalent vertices without a leg make no diagram on the circle. -/
theorem knotConfigurationPart_no_leg (t : ℕ) : knotConfigurationPart k γ (t + 1) 0 = 0 := by
  rw [knotConfigurationPart, finsum_mem_of_eqOn_zero fun D _ => by
    simp [closedClass, D.not_isLegLinked_of_no_leg], smul_zero]

/-- Property: every part is a sum over isomorphism classes of diagrams, each diagram divided by
the number of its automorphisms. -/
theorem knotConfigurationPart_eq_sum_classes (t s : ℕ) :
    ∃ C : Finset (Diagram (Fin t) (Fin s)),
      (∀ D : Diagram (Fin t) (Fin s), D.IsLoopFree →
        ∃! E, E ∈ C ∧ ∃ e ∈ NamingOrbits.renamings t (NamingOrbits.rotations s), E.map e = D) ∧
      (∀ E ∈ C, E.IsLoopFree) ∧
      knotConfigurationPart ℝ γ t s = ∑ E ∈ C,
        (Nat.card (NamingOrbits.automorphisms
          (NamingOrbits.renamings t (NamingOrbits.rotations s)) E) : ℝ)⁻¹ •
          (E.knotConfigurationIntegral γ • E.closedClass ℝ) := by
  obtain ⟨C, h₁, h₂, h₃⟩ := NamingOrbits.inv_card_smul_sum_eq
    (NamingOrbits.renamings t (NamingOrbits.rotations s)) (Invariance.loopFree t s)
    (fun D hD e he => Invariance.mem_loopFree.2
      (NamingOrbits.isLoopFree_map he (Invariance.mem_loopFree.1 hD)))
    (fun D => D.knotConfigurationIntegral γ • D.closedClass ℝ)
    fun D e he => NamingOrbits.integral_smul_class_map γ D he
  refine ⟨C, fun D hD => h₂ D (Invariance.mem_loopFree.2 hD),
    fun E hE => Invariance.mem_loopFree.1 (h₁ hE), ?_⟩
  rw [← h₃, NamingOrbits.card_circleRenamings]
  simp only [knotConfigurationPart, Algebra.algebraMap_self, RingHom.id_apply,
    Invariance.finsum_mem_isLoopFree]

/-- Degenerate case: a graph has an even number of vertices, so there is no part with an odd
one. -/
theorem knotConfigurationPart_odd {t s : ℕ} (h : Odd (t + s)) :
    knotConfigurationPart k γ t s = 0 := by
  have hD : ∀ D : Diagram (Fin t) (Fin s), False := fun D => by
    have h1 := Equiv.Perm.two_dvd_card_support (σ := D.pair)
      (Equiv.ext fun x => by rw [pow_two]; exact D.pair_pair x)
    rw [Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.2 (D.pair_ne x),
      Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at h1
    obtain ⟨m, hm⟩ := h
    omega
  rw [knotConfigurationPart, finsum_mem_of_eqOn_zero fun D _ => (hD D).elim, smul_zero]

end Published3.KnotPartSanity

end
