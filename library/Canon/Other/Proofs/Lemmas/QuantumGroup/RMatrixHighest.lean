import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.RootVectors
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule
import Canon.Other.Proofs.QuantumGroup.RMatrixAction

/-!
# The monomials of the R-matrix on highest weight vectors

The monomials `E₁^(m₁) ⋯ Eₙ^(mₙ)` with `m ≠ 0` kill highest weight vectors, and in finite type
the highest weight space of a Weyl module is a line.
-/

noncomputable section

open Finsupp

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace QuantumGroup

open RootDatum.TriangularModel

variable {n : I → ℕ}

/-- A root vector in the `E i` of a reduced word kills the highest weight vector. -/
lemma rootVectorE_smul_highestWeightVector (hD : D.IsFiniteType) {w : List I}
    (hw : D.IsReducedWord w) (r : Fin w.length) :
    (rootVectorE D.rootLattice qVar w r : GenericQuantumGroup D) • highestWeightVector D n = 0 := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := RatFunc ℚ) (q := qVar)
    (fun m hm e => hm.ne' (Int.ofNat_inj.1 (qVar_zpow_injective (a₁ := (m : ℤ)) (a₂ := 0)
      (by simpa using e)))) hD hw
  rw [← B.posHom_vec]
  have hy := B.mem_degree r
  generalize B.vec r = y at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rcases List.eq_nil_or_concat u with rfl | ⟨u, l, rfl⟩
    · exact absurd hu.symm (by simpa using CartanDatum.wordRoot_ne_zero (D := D) w r)
    · simp [mul_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_smul, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, smul_assoc, ha, smul_zero]

/-- A product kills `v` if each factor fixes or kills `v` and one kills it. -/
lemma prod_smul_eq_zero {A M : Type*} [Monoid A] [Zero M] [MulAction A M]
    (h0 : ∀ a : A, a • (0 : M) = 0) {v : M} :
    ∀ {l : List A}, (∀ a ∈ l, a • v = v ∨ a • v = 0) →
      l.prod • v = v ∧ (∀ a ∈ l, a • v = v) ∨ l.prod • v = 0
  | [], _ => Or.inl ⟨by simp, by simp⟩
  | a :: l, h => by
    rcases prod_smul_eq_zero h0 (fun b hb => h b (List.mem_cons_of_mem a hb)) with ⟨e, hl⟩ | e
    · rcases h a List.mem_cons_self with ha | ha
      · exact Or.inl ⟨by rw [List.prod_cons, mul_smul, e, ha], List.forall_mem_cons.2 ⟨ha, hl⟩⟩
      · exact Or.inr (by rw [List.prod_cons, mul_smul, e, ha])
    · exact Or.inr (by rw [List.prod_cons, mul_smul, e, h0])

/-- A monomial with a positive exponent kills the highest weight vector. -/
lemma rMatrixMonomialE_smul_highestWeightVector (hD : D.IsFiniteType) {w : List I}
    (hw : D.IsReducedWord w) {m : Fin w.length → ℕ} (hm : m ≠ 0) :
    (rMatrixMonomialE D.rootLattice qVar w m : GenericQuantumGroup D) •
      highestWeightVector D n = 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
  have key : ∀ t, m t ≠ 0 → ((qFactorial (qVar ^ D.d (w.get t)) (m t))⁻¹ •
      rootVectorE D.rootLattice qVar w t ^ m t : GenericQuantumGroup D) •
        highestWeightVector D n = 0 := fun t ht => by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [he, pow_succ, smul_assoc, mul_smul, rootVectorE_smul_highestWeightVector hD hw,
      smul_zero, smul_zero]
  have h := prod_smul_eq_zero (A := GenericQuantumGroup D) (fun a => smul_zero a)
    (v := highestWeightVector D n) (l := List.ofFn fun t =>
      (qFactorial (qVar ^ D.d (w.get t)) (m t))⁻¹ • rootVectorE D.rootLattice qVar w t ^ m t)
    fun a ha => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ha
      rcases eq_or_ne (m t) 0 with ht | ht
      · exact Or.inl (by simp [ht, qFactorial_zero])
      · exact Or.inr (key t ht)
  rcases h with ⟨-, h⟩ | h
  · exact absurd ((key r hr).symm.trans (h _ (List.mem_ofFn.2 ⟨r, rfl⟩)))
      (Ne.symm highestWeightVector_ne_zero)
  · exact h

end QuantumGroup

namespace LusztigSpecialisation

open lusztigForm QuantumGroup

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ} {n : I → ℕ}

/-- Lifts of the monomials with a positive exponent kill the highest weight vector. -/
lemma rMatrixMonomialE_smul_weylVector (hD : D.IsFiniteType) {w : List I}
    (hw : D.IsReducedWord w) {m : Fin w.length → ℕ} (hm : m ≠ 0) {x : lusztigForm D}
    (hx : (x : GenericQuantumGroup D) = rMatrixMonomialE D.rootLattice qVar w m) :
    ofForm D ζ x • weylVector D ζ n = 0 := by
  rw [ofForm_smul_weylVector_eq (c := 0) (by
    rw [hx, rMatrixMonomialE_smul_highestWeightVector hD hw hm, map_zero, zero_smul]),
    map_zero, zero_smul]

/-- A word of degree zero is one. -/
lemma fMonomial_of_fDegree_eq_zero :
    ∀ {w : List (I × ℕ)}, fDegree w = 0 → fMonomial D w = 1
  | [], _ => by simp [fMonomial]
  | x :: w, h => by
    rw [fDegree_cons] at h
    obtain ⟨hx, hw⟩ := (add_eq_zero_iff_of_nonneg
      (single_nonneg.2 (Int.natCast_nonneg _)) (fDegree_nonneg w)).1 h
    have hx0 : x.2 = 0 := by simpa using hx
    rw [fMonomial, List.map_cons, List.prod_cons, hx0]
    change dividedF D x.1 0 * fMonomial D w = 1
    rw [fMonomial_of_fDegree_eq_zero hw, mul_one]
    exact Subtype.ext (by simp [lusztigForm.dividedF, QuantumGroup.dividedF, qFactorial_zero])

/-- In finite type the highest weight space of a Weyl module is spanned by its vector. -/
lemma exists_eq_smul_weylVector (hD : D.IsFiniteType) {x : WeylModule D ζ n}
    (hx : x ∈ weightSpace D ζ (WeylModule D ζ n) fun i => (n i : ℤ)) :
    ∃ c : k, x = c • weylVector D ζ n := by
  let rest : Submodule k (WeylModule D ζ n) :=
    ⨆ ν, ⨆ (_ : ν ≠ fun i => (n i : ℤ)), weightSpace D ζ (WeylModule D ζ n) ν
  have hsp : x ∈ Submodule.span k {weylVector D ζ n} ⊔ rest := by
    refine (?_ : (⊤ : Submodule k (WeylModule D ζ n)) ≤ _) trivial
    rw [← span_fMonomial_smul_weylVector, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    by_cases hw : fDegree w = 0
    · refine Submodule.mem_sup_left (Submodule.subset_span ?_)
      simp [fMonomial_of_fDegree_eq_zero hw]
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (fWeight D n w)
        (Submodule.mem_iSup_of_mem (fun e => hw (hD.eq_zero_of_rootHom_eq_zero ?_))
          (fMonomial_smul_weylVector_mem_weightSpace D ζ n w)))
      simpa [fWeight, sub_eq_self] using e
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hsp
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hz' : z ∈ weightSpace D ζ (WeylModule D ζ n) fun i => (n i : ℤ) := by
    simpa using sub_mem hx (Submodule.smul_mem _ c weylVector_mem_weightSpace)
  refine ⟨c, ?_⟩
  rw [Submodule.disjoint_def.1 (iSupIndep_weightSpace _) z hz' hz, add_zero]

end LusztigSpecialisation

end Canon

end
