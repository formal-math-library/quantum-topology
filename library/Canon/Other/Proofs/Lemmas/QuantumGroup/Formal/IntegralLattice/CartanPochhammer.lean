import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenAntipode

/-!
# Symbols in an even power of `K`

For an integral `s` and a multiple `γ` of a simple root `α_i` the product
`∏ (1 - q_i ^ (2 (s + j)) K (2 γ))` over `j < n` lies in the lattice of the even `K`, and it is
`(q_i²; q_i²)_n` times an element of the lattice of the even binomials.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.4 and 7.11.3.

## Main definitions

* `Canon.FormalQuantumGroup.cartanPochhammer`: the product.

## Main results

* `Canon.FormalQuantumGroup.cartanPochhammer_mem_evenCartanLattice`,
  `exists_pochhammer_smul_eq_cartanPochhammer`: the two lattices.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open Finsupp (single)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (D : CartanDatum I) (d : I → ℂˣ)

/-- The product `∏ (1 - q_i ^ (2 (s + j)) K (2 σ α_i))` over `j < n`. -/
def cartanPochhammer (i : I) (σ s : ℤ) (n : ℕ) : FormalQuantumGroup D.a d :=
  ((List.range n).map fun j : ℕ ↦ 1 - formalParameterHom (T (2 * D.d i * (s + j) : ℤ)) •
    K D.a d (2 • (σ • single i (1 : ℤ)))).prod

variable {D d}

omit [DecidableEq I] in
/-- The empty product. -/
theorem cartanPochhammer_zero (i : I) (σ s : ℤ) : cartanPochhammer D d i σ s 0 = 1 := by
  simp [cartanPochhammer]

omit [DecidableEq I] in
/-- One more factor. -/
theorem cartanPochhammer_succ (i : I) (σ s : ℤ) (n : ℕ) :
    cartanPochhammer D d i σ s (n + 1) = cartanPochhammer D d i σ s n *
      (1 - formalParameterHom (T (2 * D.d i * (s + n) : ℤ)) •
        K D.a d (2 • (σ • single i (1 : ℤ)))) := by
  simp [cartanPochhammer, List.range_succ]

omit [DecidableEq I] in
/-- The first factor. -/
theorem cartanPochhammer_succ' (i : I) (σ s : ℤ) (n : ℕ) :
    cartanPochhammer D d i σ s (n + 1) =
      cartanPochhammer D d i σ (s + 1) n *
        (1 - formalParameterHom (T (2 * D.d i * s : ℤ)) •
          K D.a d (2 • (σ • single i (1 : ℤ)))) := by
  induction n with
  | zero => simp [cartanPochhammer_succ, cartanPochhammer_zero]
  | succ n ih =>
    have hc : ∀ a b : PowerSeries ℂ,
        Commute (1 - a • K D.a d (2 • (σ • single i (1 : ℤ))))
          (1 - b • K D.a d (2 • (σ • single i (1 : ℤ)))) := fun a b ↦
      (Commute.one_right _).sub_right
        (((Commute.one_left _).sub_left ((Commute.refl _).smul_left a)).smul_right b)
    rw [cartanPochhammer_succ, ih, cartanPochhammer_succ (n := n), mul_assoc, (hc _ _).eq,
      ← mul_assoc, show s + 1 + (n : ℤ) = s + ((n + 1 : ℕ) : ℤ) by push_cast; ring]

/-- The product lies in the lattice of the even `K`. -/
theorem cartanPochhammer_mem_evenCartanLattice (i : I) (σ s : ℤ) (n : ℕ) :
    cartanPochhammer D d i σ s n ∈ evenCartanLattice D.a d := by
  induction n with
  | zero => rw [cartanPochhammer_zero]; exact one_mem_evenCartanLattice
  | succ n ih =>
    rw [cartanPochhammer_succ]
    exact evenCartanLattice_mul_le (Submodule.mul_mem_mul ih
      (sub_mem one_mem_evenCartanLattice ((evenCartanLattice D.a d).smul_mem
        (⟨_, _, rfl⟩ : ↥formalParameterHom.range) (Submodule.subset_span ⟨_, rfl⟩))))

/-- The product is `(q; q)_n` times an element of the lattice of the even binomials. -/
theorem exists_pochhammer_smul_eq_cartanPochhammer (hd : ∀ i, (d i : ℂ) = D.d i) (i : I)
    (σ s : ℤ) (n : ℕ) :
    ∃ Y ∈ evenCartanSpan D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)),
      formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) n) • Y =
        cartanPochhammer D d i σ s n := by
  classical
  set e : ℕ := D.d i
  have he : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos i).ne'
  set u : ℤ := s + ((n - 1) / 2 : ℕ)
  set z : I → ℤ := Pi.single i (((n / 2 : ℕ) : ℤ) * σ)
  set y : MvPolynomial I ℂ := (σ : ℂ) • MvPolynomial.X i
  set g : VariableSeries I := scalarSeries (A := MvPolynomial I ℂ)
      (QuantumGroup.formalExp ((((n / 2 : ℕ) : ℤ) * u * e : ℤ) : ℂ) : PowerSeries ℂ) *
    (variableExp z * evenCartanSeries (e : ℂ) (y + ((u : ℂ) * e) • (1 : MvPolynomial I ℂ)) n)
  have hg : g ∈ binomialSpan D.d := by
    refine scalarSeries_mul_mem (formalExp_intCast_mem _) ?_
    have := binomial_combination_mem (e := D.d) (fun j ↦ (D.d_pos j).ne') i (Pi.single i σ)
      (Pi.single i σ) z (fun j ↦ by rcases eq_or_ne j i with rfl | hj <;> simp [*, mul_comm]) u n
    convert this using 4
    simp [y, Pi.single_apply]
  refine ⟨_, (mem_evenCartanSpan_iff hd).2 ⟨g, hg, rfl⟩, ?_⟩
  set a : ℕ → VariableSeries I := fun j ↦
    1 - scalarSeries (formalParameterHom (T (2 * e * (s + j) : ℤ))) *
      variableExp (Pi.single i σ)
  have hexp : ∀ x : ℂ, expSeries (k := ℂ) (x • (1 : MvPolynomial I ℂ)) =
      scalarSeries (A := MvPolynomial I ℂ) (QuantumGroup.formalExp x : PowerSeries ℂ) := fun x ↦
    expSeries_smul_one x
  have key : scalarSeries (formalParameterHom (qPochhammer (T (2 * e : ℤ)) n)) * g =
      ∏ j ∈ Finset.range n, a j := by
    have hp : formalParameterHom (qPochhammer (T (2 * e : ℤ)) n) =
        (-1) ^ n * pochhammerSeries (e : ℂ) n := by
      rw [pochhammerSeries_eq, formalParameterHom_qPochhammer, neg_pow]
      ring
    have hfac : ∀ j : ℕ, a j = -(expSeries (k := ℂ) ((y + ((u : ℂ) * e) • (1 : MvPolynomial I ℂ)) +
        ((e : ℂ) * ((j : ℂ) - ((n - 1) / 2 : ℕ))) • (1 : MvPolynomial I ℂ)) - 1) := fun j ↦ by
      simp only [a]
      rw [add_assoc, ← add_smul, expSeries_add_of_commute (Commute.all _ _), hexp,
        show y = ∑ l, (((Pi.single i σ : I → ℤ) l : ℂ)) • (MvPolynomial.X l : MvPolynomial I ℂ) by
          simp [y, Pi.single_apply],
        ← variableExp, neg_sub, mul_comm, formalParameterHom_T]
      congr 4
      simp only [u]
      generalize (n - 1) / 2 = l
      push_cast
      simp [map_ofNat]
      ring_nf
    have hzy : variableExp z = expSeries (k := ℂ) (((n / 2 : ℕ) : ℂ) • y) := by
      rw [variableExp]
      congr 1
      simp only [z]
      generalize n / 2 = l
      simp [y, Pi.single_apply, smul_smul]
    simp only [g]
    rw [hp, map_mul, map_pow, map_neg, map_one, hzy, ← hexp]
    calc (-1 : VariableSeries I) ^ n * scalarSeries (pochhammerSeries (e : ℂ) n) *
          (expSeries (k := ℂ) (((((n / 2 : ℕ) : ℤ) * u * e : ℤ) : ℂ) • (1 : MvPolynomial I ℂ)) *
            (expSeries (k := ℂ) (((n / 2 : ℕ) : ℂ) • y) *
              evenCartanSeries (e : ℂ) (y + ((u : ℂ) * e) • (1 : MvPolynomial I ℂ)) n))
        = (-1) ^ n * (expSeries (k := ℂ) (((((n / 2 : ℕ) : ℤ) * u * e : ℤ) : ℂ) •
            (1 : MvPolynomial I ℂ)) * expSeries (k := ℂ) (((n / 2 : ℕ) : ℂ) • y) *
          expSeries (k := ℂ) (-((n / 2 : ℕ) : ℂ) •
            (y + ((u : ℂ) * e) • (1 : MvPolynomial I ℂ)))) *
          ∏ j ∈ Finset.range n, (expSeries (k := ℂ) (y + ((u : ℂ) * e) • (1 : MvPolynomial I ℂ) +
            ((e : ℂ) * ((j : ℂ) - ((n - 1) / 2 : ℕ))) • (1 : MvPolynomial I ℂ)) - 1) := by
          rw [mul_assoc _ _ (∏ j ∈ _, _), mul_assoc _ _ (∏ j ∈ _, _),
            ← scalarSeries_mul_evenCartanSeries he]
          ring
      _ = _ := by
          rw [← expSeries_add_of_commute (Commute.all _ _),
            ← expSeries_add_of_commute (Commute.all _ _),
            Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_neg, Finset.card_range]
          have e0 : ((((n / 2 : ℕ) : ℤ) * u * e : ℤ) : ℂ) • (1 : MvPolynomial I ℂ) +
              ((n / 2 : ℕ) : ℂ) • y +
                -((n / 2 : ℕ) : ℂ) • (y + ((u : ℂ) * e) • (1 : MvPolynomial I ℂ)) = 0 := by
            generalize n / 2 = l
            push_cast
            module
          rw [e0, expSeries_zero_eq_one, mul_one]
  rw [← seriesInRows_scalarSeries_mul, key]
  clear key hg g
  induction n with
  | zero => simp [cartanPochhammer_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, map_mul, ih, cartanPochhammer_succ, map_sub, map_one,
      seriesInRows_scalarSeries_mul, seriesInRows_variableExp]
    congr 5
    ext j
    simp [Finsupp.single_apply]

end Canon.FormalQuantumGroup

end
