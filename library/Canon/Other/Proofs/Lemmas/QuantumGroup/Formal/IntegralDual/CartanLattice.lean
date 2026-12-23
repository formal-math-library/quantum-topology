import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanExpansion

/-!
# The Cartan part of the even dual lattice

The even binomials times their factors `(q; q)_κ` are Laurent polynomials in the squares of the
Cartan elements over `ℤ[v, v⁻¹]` with unit extreme coefficients, so they span all of them: the
Cartan part of the even dual lattice is `ℤ[v, v⁻¹][K_i^{±2}]`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 5.5.

## Main definitions

* `Canon.FormalQuantumGroup.evenCartanLattice`: the span of the `K (2 γ)`.

## Main results

* `Canon.FormalQuantumGroup.span_scaled_evenCartanMonomial`: the span of the scaled binomials.
* `Canon.FormalQuantumGroup.evenCartanLattice_mul_le`: it is closed under products.
-/

open PowerSeries
open scoped LaurentPolynomial Pointwise
open LaurentPolynomial (T)

noncomputable section

namespace Canon.FormalQuantumGroup

/-- A submodule that contains the binomial combinations of a sequence contains all its terms. -/
theorem mem_of_forall_binomial_sum_mem {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (d : ℕ)
    (g : ℤ → M) (S : Submodule ℤ[T;T⁻¹] M)
    (hS : ∀ n, ∑ b ∈ Finset.range (n + 1),
      (binomialPoly d n).coeff b • g ((b : ℤ) - (n / 2 : ℕ)) ∈ S) (z : ℤ) : g z ∈ S := by
  have h0 : ∀ n, (binomialPoly d n).coeff 0 = 1 := fun n ↦ by
    simp [binomialPoly, Polynomial.coeff_zero_prod]
  have htop : ∀ n, IsUnit ((binomialPoly d n).coeff n) := fun n ↦ by
    have := Polynomial.coeff_prod_of_natDegree_le (Finset.range n)
      (fun j : ℕ ↦ (1 : Polynomial ℤ[T;T⁻¹]) -
        Polynomial.C (T (2 * d * ((j : ℤ) - ((n - 1) / 2 : ℕ)))) * Polynomial.X) 1 fun j _ ↦
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    rw [Finset.card_range, mul_one] at this
    rw [binomialPoly, this, IsUnit.prod_iff]
    intro j _
    simpa [Polynomial.coeff_one] using LaurentPolynomial.isUnit_T _
  suffices h : ∀ N : ℕ, ∀ z : ℤ, -((N / 2 : ℕ) : ℤ) ≤ z → z ≤ (N : ℤ) - (N / 2 : ℕ) → g z ∈ S from
    h (2 * z.natAbs) z (by omega) (by omega)
  intro N
  induction N with
  | zero =>
    intro z h1 h2
    obtain rfl : z = 0 := by omega
    simpa [h0] using hS 0
  | succ N ih =>
    intro z h1 h2
    by_cases hz : -((N / 2 : ℕ) : ℤ) ≤ z ∧ z ≤ (N : ℤ) - (N / 2 : ℕ)
    · exact ih z hz.1 hz.2
    obtain ⟨b₀, hb₀, hzb⟩ : ∃ b₀ : ℕ, (b₀ = 0 ∨ b₀ = N + 1) ∧
        z = (b₀ : ℤ) - ((N + 1) / 2 : ℕ) := by
      rcases Nat.even_or_odd N with he | ho
      · exact ⟨N + 1, Or.inr rfl, by obtain ⟨m, rfl⟩ := he; omega⟩
      · exact ⟨0, Or.inl rfl, by obtain ⟨m, rfl⟩ := ho; omega⟩
    have hu : IsUnit ((binomialPoly d (N + 1)).coeff b₀) := by
      rcases hb₀ with rfl | rfl
      · rw [h0]; exact isUnit_one
      · exact htop _
    have hmem := hS (N + 1)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : b₀ < N + 1 + 1))] at hmem
    rw [hzb, ← inv_smul_smul hu.unit (g _)]
    refine S.smul_mem _ ((S.add_mem_iff_left ?_).1 hmem)
    refine S.sum_mem fun b hb ↦ S.smul_mem _ (ih _ ?_ ?_) <;>
      (obtain ⟨hb1, hb2⟩ := Finset.mem_erase.1 hb
       rw [Finset.mem_range] at hb2
       omega)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The product over `i` of the scaled binomials in the group algebra of the exponents. -/
def laurentBinomial (n κ : I → ℕ) : AddMonoidAlgebra ℤ[T;T⁻¹] (I → ℤ) :=
  ∏ i, ∑ b ∈ Finset.range (κ i + 1),
    AddMonoidAlgebra.single (Pi.single i ((b : ℤ) - (κ i / 2 : ℕ)))
      ((binomialPoly (n i) (κ i)).coeff b)

/-- The products of the scaled binomials span the group algebra. -/
theorem span_range_laurentBinomial (n : I → ℕ) :
    Submodule.span ℤ[T;T⁻¹] (Set.range (laurentBinomial n)) = ⊤ := by
  set S := Submodule.span ℤ[T;T⁻¹] (Set.range (laurentBinomial n))
  set v := fun (i : I) (k : ℕ) ↦ ∑ b ∈ Finset.range (k + 1),
    AddMonoidAlgebra.single (Pi.single i ((b : ℤ) - (k / 2 : ℕ)) : I → ℤ)
      ((binomialPoly (n i) k).coeff b)
  suffices h : ∀ s : Finset I, ∀ (z : I → ℤ) (κ : I → ℕ),
      (∏ i ∈ s, AddMonoidAlgebra.single (Pi.single i (z i)) 1) * ∏ i ∈ sᶜ, v i (κ i) ∈ S by
    refine eq_top_iff.2 fun x _ ↦ ?_
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact S.zero_mem
    | add x y hx hy => exact S.add_mem (hx trivial) (hy trivial)
    | single g r =>
      have := h Finset.univ g 0
      rw [Finset.compl_univ, Finset.prod_empty, mul_one, AddMonoidAlgebra.prod_single,
        Finset.univ_sum_single, Finset.prod_const_one] at this
      simpa using S.smul_mem r this
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z κ
    rw [Finset.prod_empty, one_mul, Finset.compl_empty]
    exact Submodule.subset_span ⟨κ, rfl⟩
  | insert i s hi ih =>
    intro z κ
    rw [Finset.prod_insert hi, mul_assoc, Finset.compl_insert]
    refine mem_of_forall_binomial_sum_mem (n i) (fun u ↦
      AddMonoidAlgebra.single (Pi.single i u) 1 *
        ((∏ j ∈ s, AddMonoidAlgebra.single (Pi.single j (z j)) 1) *
          ∏ j ∈ sᶜ.erase i, v j (κ j))) S (fun m ↦ ?_) (z i)
    have := ih z (Function.update κ i m)
    rw [← Finset.mul_prod_erase sᶜ _ (Finset.mem_compl.2 hi), Function.update_self,
      show ∏ j ∈ sᶜ.erase i, v j (Function.update κ i m j) = ∏ j ∈ sᶜ.erase i, v j (κ j) from
        Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
      mul_left_comm, show v i m = _ from rfl, Finset.sum_mul] at this
    convert this using 2 with b
    rw [← smul_mul_assoc, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The span over `ℤ[v, v⁻¹]` of the `K (2 γ)`. -/
def evenCartanLattice (a : I → I → ℤ) (d : I → ℂˣ) :
    Submodule ↥formalParameterHom.range (FormalQuantumGroup a d) :=
  Submodule.span _ (Set.range fun γ : I →₀ ℤ ↦ K a d (2 • γ))

variable {a : I → I → ℤ} {d : I → ℂˣ}

/-- The unit lies in the lattice. -/
theorem one_mem_evenCartanLattice : (1 : FormalQuantumGroup a d) ∈ evenCartanLattice a d :=
  Submodule.subset_span ⟨0, by simp [K_zero_eq_one]⟩

omit [DecidableEq I] in
/-- The lattice is closed under products. -/
theorem evenCartanLattice_mul_le :
    evenCartanLattice a d * evenCartanLattice a d ≤ evenCartanLattice a d := by
  rw [evenCartanLattice, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨γ + δ, by simp only [smul_add, K_mul_K]⟩

/-- For the diagonal matrix of `d` the exponentials are the `K (2 γ)`. -/
theorem mk_expSeries_diagonal_cartanRow (g : I → ℤ) :
    mk a d (expSeries (k := ℂ)
      (∑ i, (g i : ℂ) • cartanRow (Matrix.diagonal fun i ↦ (d i : ℂ)) i)) =
      K a d (2 • Finsupp.equivFunOnFinite.symm g) := by
  rw [K_eq_mk, cartanSymbol]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cartanRow, Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), zero_smul]) (by simp),
    Matrix.diagonal_apply_eq, smul_smul]
  congr 1
  simp [half]
  ring

/-- The scaled even binomials span the lattice. -/
theorem span_scaled_evenCartanMonomial {n : I → ℕ} (hn : ∀ i, (d i : ℂ) = n i)
    (hn0 : ∀ i, n i ≠ 0) :
    Submodule.span ↥formalParameterHom.range (Set.range fun κ : I → ℕ ↦
      (∏ i, formalParameterHom (qPochhammer (T (2 * n i : ℤ)) (κ i))) •
        evenCartanMonomial a d (Matrix.diagonal fun i ↦ (d i : ℂ)) κ) =
      evenCartanLattice a d := by
  set φ := (cartanExponential a d (Matrix.diagonal fun i ↦ (d i : ℂ))).toRingHom.comp
    (AddMonoidAlgebra.mapRingHom (I → ℤ) formalParameterHom) with hφ
  have hsingle : ∀ g r, φ (AddMonoidAlgebra.single g r) =
      formalParameterHom r • K a d (2 • Finsupp.equivFunOnFinite.symm g) := fun g r ↦ by
    simp [hφ, cartanExponential_single, mk_expSeries_diagonal_cartanRow]
  have hu : ∀ κ, φ (laurentBinomial n κ) =
      (∏ i, formalParameterHom (qPochhammer (T (2 * n i : ℤ)) (κ i))) •
        evenCartanMonomial a d (Matrix.diagonal fun i ↦ (d i : ℂ)) κ := fun κ ↦ by
    rw [prod_pochhammer_smul_evenCartanMonomial hn hn0, laurentBinomial, Finset.prod_univ_sum,
      map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [AddMonoidAlgebra.prod_single, hsingle, mk_expSeries_diagonal_cartanRow, evenCoefficient,
      Finset.univ_sum_single]
    rfl
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨κ, rfl⟩
    simp only [SetLike.mem_coe]
    rw [prod_pochhammer_smul_evenCartanMonomial hn hn0]
    refine Submodule.sum_mem _ fun f _ ↦ ?_
    rw [mk_expSeries_diagonal_cartanRow]
    exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥formalParameterHom.range)
      (Submodule.subset_span ⟨_, rfl⟩)
  · rintro _ ⟨γ, rfl⟩
    have hK : φ (AddMonoidAlgebra.single (γ : I → ℤ) 1) = K a d (2 • γ) := by
      rw [hsingle, map_one, one_smul]; simp
    simp only [SetLike.mem_coe]
    rw [← hK]
    have : AddMonoidAlgebra.single (γ : I → ℤ) (1 : ℤ[T;T⁻¹]) ∈
        Submodule.span ℤ[T;T⁻¹] (Set.range (laurentBinomial n)) := by
      rw [span_range_laurentBinomial]; trivial
    generalize AddMonoidAlgebra.single (γ : I → ℤ) (1 : ℤ[T;T⁻¹]) = x at this ⊢
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨κ, rfl⟩ := hx
      exact Submodule.subset_span ⟨κ, (hu κ).symm⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have : φ (r • x) = formalParameterHom r • φ x := by
        rw [Algebra.smul_def, map_mul,
          show algebraMap ℤ[T;T⁻¹] (AddMonoidAlgebra ℤ[T;T⁻¹] (I → ℤ)) r =
            AddMonoidAlgebra.single 0 r by simp, hsingle,
          show Finsupp.equivFunOnFinite.symm (0 : I → ℤ) = 0 by ext; rfl]
        simp
      rw [this]
      exact Submodule.smul_mem _ (⟨_, r, rfl⟩ : ↥formalParameterHom.range) hx

end Canon.FormalQuantumGroup

end
