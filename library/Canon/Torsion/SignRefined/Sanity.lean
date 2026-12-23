/-
Tests of the sign-refined torsion of a based chain complex.
-/
import Canon.Torsion.SignRefined
import Canon.Lemmas.Torsion.Multiplicative
import Canon.Lemmas.Torsion.SignChange

/-!
# Tests for `Torsion.signRefinedTorsion`

* the residue `N(C)`: values, the recurrence in the length, and `N(C) = 0` for an acyclic complex,
  so that the sign-refined torsion of an acyclic complex is its torsion;
* for a complex of length `m` the value is `(-1)^{N(C)} τ(C)`, which is not zero; the value is
  zero exactly if the complex has a non-zero chain space above degree `m`;
* the sign-refined torsion differs from the torsion by a sign, and changes with the bases of
  the homology and of the chain spaces as the torsion does;
* multiplicativity in short exact sequences of acyclic complexes, with the sign `(-1)^ν`;
* for a complex of even total dimension the length `m` may be taken larger;
* example: every based complex `ℚ --3--> ℚ³ --2--> ℚ` with homology based by the class of the
  middle vector has the torsion `3 / 2` and the sign-refined torsion `-3 / 2`; regarded as a
  complex `0 → ℚ → ℚ³ → ℚ` of length `3` it has the sign-refined torsion `3 / 2`: the length is
  part of the data; it is not a complex of length `1`, and the value for the length `1` is `0`.
-/

namespace Torsion

namespace Sanity

open CategoryTheory

universe u v

/-- `N(C) = α_0 β_0` for a complex of length `0`. -/
theorem exponent_zero (n k : ℕ → ℕ) : signRefinedTorsion.exponent 0 n k = n 0 * k 0 := by
  simp [signRefinedTorsion.exponent]

/-- `N(C)` for the length `m + 1`: the term `α_{m+1} β_{m+1}` is added. -/
theorem exponent_succ (m : ℕ) (n k : ℕ → ℕ) :
    signRefinedTorsion.exponent (m + 1) n k = signRefinedTorsion.exponent m n k +
      (∑ j ∈ Finset.range (m + 2), n j) * ∑ j ∈ Finset.range (m + 2), k j := by
  unfold signRefinedTorsion.exponent
  rw [Finset.sum_range_succ]

/-- `N(C) = 0` for an acyclic complex. -/
theorem exponent_acyclic (m : ℕ) (n : ℕ → ℕ) :
    signRefinedTorsion.exponent m n (fun _ => 0) = 0 := by
  simp [signRefinedTorsion.exponent]

/-- `N(C) = 1 · 1 = 1` for a complex of length `0` whose chain space and homology are lines. -/
theorem exponent_line :
    signRefinedTorsion.exponent 0 (fun i => if i = 0 then 1 else 0)
      (fun i => if i = 0 then 1 else 0) = 1 := by
  decide

/-- `N(C) = 1 · 0 + 4 · 1 + 5 · 1 = 9` for a complex of length `2` whose chain spaces have the
dimensions `1, 3, 1` and whose homology has the dimensions `0, 1, 0`. -/
theorem exponent_example :
    signRefinedTorsion.exponent 2
      (fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0)
      (fun i => if i = 1 then 1 else 0) = 9 := by
  decide

/-- For a complex of length `m`, that is, without chain spaces above degree `m`, the
sign-refined torsion is `(-1)^{N(C)} τ(C)`. -/
theorem signRefinedTorsion_eq_formula {F : Type u} [Field F] (m : ℕ)
    (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (hm : ∀ i, m < i → n i = 0) :
    signRefinedTorsion m C c h = (-1) ^ signRefinedTorsion.exponent m n k * torsion C c h :=
  signRefinedTorsion_eq_neg_one_pow_mul m C c h hm

/-- The sign-refined torsion is not zero exactly for the complexes of length `m`: the value `0`
is taken only outside the source's domain. -/
theorem signRefinedTorsion_ne_zero_iff {F : Type u} [Field F] (m : ℕ)
    (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) :
    signRefinedTorsion m C c h ≠ 0 ↔ ∀ i, m < i → n i = 0 := by
  refine ⟨fun hne i hi => ?_, fun hm => ?_⟩
  · by_contra hni
    exact hne (signRefinedTorsion_eq_zero m C c h hi hni)
  · rw [signRefinedTorsion_eq_neg_one_pow_mul m C c h hm]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (torsion_ne_zero C c h m hm)

/-- The sign-refined torsion of an acyclic complex of length `m` is its torsion. -/
theorem signRefinedTorsion_acyclic {F : Type u} [Field F] (m : ℕ)
    (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i)) (hm : ∀ i, m < i → n i = 0) :
    signRefinedTorsion m C c h = torsion C c h := by
  rw [signRefinedTorsion_eq_neg_one_pow_mul m C c h hm, exponent_acyclic, pow_zero, one_mul]

/-- The sign-refined torsion of a complex of length `m` differs from the torsion by the sign
`(-1)^{N(C)}`: its square is the square of the torsion. -/
theorem signRefinedTorsion_sq {F : Type u} [Field F] (m : ℕ)
    (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (hm : ∀ i, m < i → n i = 0) :
    signRefinedTorsion m C c h ^ 2 = torsion C c h ^ 2 := by
  rw [signRefinedTorsion_eq_neg_one_pow_mul m C c h hm, mul_pow, ← pow_mul,
    mul_comm (signRefinedTorsion.exponent m n k) 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Changing the homology bases multiplies the sign-refined torsion by
`∏_i [h'_i / h_i]^{(-1)^{i+1}}`: a change of positive determinant in every degree keeps its
sign. -/
theorem signRefinedTorsion_homology_basis_change {F : Type u} [Field F] (m : ℕ)
    (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h h' : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (hm : ∀ i, m < i → n i = 0) :
    signRefinedTorsion m C c h' =
      (∏ i ∈ Finset.range (m + 1), (h i).det (h' i) ^ ((-1 : ℤ) ^ (i + 1))) *
        signRefinedTorsion m C c h := by
  rw [signRefinedTorsion_eq_neg_one_pow_mul m C c h' hm,
    signRefinedTorsion_eq_neg_one_pow_mul m C c h hm, torsion_homology_basis_change C c h h' m hm]
  ring

/-- Changing the bases of the chain spaces multiplies the sign-refined torsion by
`∏_i [c_i / c'_i]^{(-1)^{i+1}}`: it only depends on the equivalence classes of the bases. -/
theorem signRefinedTorsion_chain_basis_change {F : Type u} [Field F] (m : ℕ)
    (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k : ℕ → ℕ}
    (c c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (hm : ∀ i, m < i → n i = 0) :
    signRefinedTorsion m C c' h =
      (∏ i ∈ Finset.range (m + 1), (c' i).det (c i) ^ ((-1 : ℤ) ^ (i + 1))) *
        signRefinedTorsion m C c h := by
  rw [signRefinedTorsion_eq_neg_one_pow_mul m C c' h hm,
    signRefinedTorsion_eq_neg_one_pow_mul m C c h hm, torsion_chain_basis_change C c c' h m hm]
  ring

/-- **Multiplicativity** (formula (2.2.c) of the source). Let `0 → C' → C → C'' → 0` be a short
exact sequence of acyclic based complexes of length `m` with compatible bases: `c_i` is
equivalent to `c'_i` followed by a lift `e_i` of `c''_i`. Then
`τ̌(C) = (-1)^ν τ̌(C') τ̌(C'')` with `ν = ∑_{i=0}^{m} α_i(C'') α_{i-1}(C')`. -/
theorem signRefinedTorsion_mul_of_exact {F : Type u} [Field F]
    {C' C C'' : ChainComplex (ModuleCat.{v} F) ℕ} (f : C' ⟶ C) (g : C ⟶ C'')
    (hf : ∀ i, Function.Injective (f.f i).hom) (hg : ∀ i, Function.Surjective (g.f i).hom)
    (hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom) {n' n'' : ℕ → ℕ}
    (c' : ∀ i, Module.Basis (Fin (n' i)) F (C'.X i))
    (c'' : ∀ i, Module.Basis (Fin (n'' i)) F (C''.X i))
    (c : ∀ i, Module.Basis (Fin (n' i + n'' i)) F (C.X i)) (e : ∀ i, Fin (n'' i) → C.X i)
    (he : ∀ i j, (g.f i).hom (e i j) = c'' i j)
    (hc : ∀ i, (c i).det (Fin.append (fun j => (f.f i).hom (c' i j)) (e i)) = 1)
    (h' : ∀ i, Module.Basis (Fin 0) F (C'.homology i))
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i))
    (h'' : ∀ i, Module.Basis (Fin 0) F (C''.homology i)) (m : ℕ)
    (hm : ∀ i, m < i → n' i + n'' i = 0) :
    signRefinedTorsion m C c h =
      (-1) ^ (∑ i ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range (i + 1), n'' j) * ∑ j ∈ Finset.range i, n' j) *
        (signRefinedTorsion m C' c' h' * signRefinedTorsion m C'' c'' h'') := by
  rw [signRefinedTorsion_acyclic m C c h hm,
    signRefinedTorsion_acyclic m C' c' h' fun i hi => Nat.eq_zero_of_add_eq_zero_right (hm i hi),
    signRefinedTorsion_acyclic m C'' c'' h'' fun i hi =>
      Nat.eq_zero_of_add_eq_zero_left (hm i hi)]
  refine torsion_eq_mul_of_exact f g hf hg hex c' c'' c e he (fun i => ?_) _ _ _ m hm
  unfold bracket
  rw [dif_pos rfl]
  exact hc i

/-- For a complex that vanishes above degree `m` and whose total dimension is even, the
sign-refined torsion is the same for every length `m' ≥ m`. -/
theorem signRefinedTorsion_eq_of_even {F : Type u} [Field F]
    (C : ChainComplex (ModuleCat.{v} F) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m m' : ℕ) (hmm : m ≤ m')
    (hn : ∀ i, m < i → n i = 0) (he : Even (∑ i ∈ Finset.range (m + 1), n i)) :
    signRefinedTorsion m' C c h = signRefinedTorsion m C c h :=
  signRefinedTorsion_eq_of_le_of_even C c h m m' hmm hn he

/-- **The complex `ℚ --3--> ℚ³ --2--> ℚ`.** Let `C_2`, `C_1`, `C_0` have the bases `(u)`,
`(w₀, w₁, w₂)`, `(v)`, with `∂ u = 3 w₀` and `∂ w₂ = 2 v`, and let the homology be based by the
class of the cycle `w₁`. Its torsion is `3 / 2` and `N(C) = 9` is odd: the sign-refined torsion
for the length `2` is `-3 / 2`. -/
theorem signRefinedTorsion_example (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) ℚ (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) ℚ (C.homology i))
    (hn : ∀ i, n i = if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0)
    (hk : ∀ i, k i = if i = 1 then 1 else 0)
    (v : Fin (n 0)) (w₀ w₁ w₂ : Fin (n 1)) (u : Fin (n 2)) (hw : w₀ < w₁ ∧ w₁ < w₂)
    (hu : (C.d 2 1).hom (c 2 u) = (3 : ℚ) • c 1 w₀)
    (hw₂ : (C.d 1 0).hom (c 1 w₂) = (2 : ℚ) • c 0 v)
    (y : C.cycles 1) (hy : (C.iCycles 1).hom y = c 1 w₁)
    (hh : ∀ j, h 1 j = (C.homologyπ 1).hom y) :
    signRefinedTorsion 2 C c h = -(3 / 2) := by
  have ht := torsion_eq_three_halves C c h hn hk v w₀ w₁ w₂ u hw hu hw₂ y hy hh
  obtain rfl : n = fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0 :=
    funext hn
  obtain rfl : k = fun i => if i = 1 then 1 else 0 := funext hk
  rw [signRefinedTorsion_eq_neg_one_pow_mul 2 C c h fun i hi => by
    simp only [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
      if_neg (show i ≠ 2 by omega)], exponent_example, ht]
  norm_num

/-- `N(C) = 1 · 0 + 4 · 1 + 5 · 1 + 5 · 1 = 14` for the same dimensions and the length `3`. -/
theorem exponent_example_three :
    signRefinedTorsion.exponent 3
      (fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0)
      (fun i => if i = 1 then 1 else 0) = 14 := by
  decide

/-- **The length is part of the data.** The complex `ℚ --3--> ℚ³ --2--> ℚ` of
`signRefinedTorsion_example`, regarded as a complex `0 → ℚ → ℚ³ → ℚ` of length `3`, has
`N(C) = 14`, which is even: its sign-refined torsion for the length `3` is `3 / 2`. -/
theorem signRefinedTorsion_example_three (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) ℚ (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) ℚ (C.homology i))
    (hn : ∀ i, n i = if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0)
    (hk : ∀ i, k i = if i = 1 then 1 else 0)
    (v : Fin (n 0)) (w₀ w₁ w₂ : Fin (n 1)) (u : Fin (n 2)) (hw : w₀ < w₁ ∧ w₁ < w₂)
    (hu : (C.d 2 1).hom (c 2 u) = (3 : ℚ) • c 1 w₀)
    (hw₂ : (C.d 1 0).hom (c 1 w₂) = (2 : ℚ) • c 0 v)
    (y : C.cycles 1) (hy : (C.iCycles 1).hom y = c 1 w₁)
    (hh : ∀ j, h 1 j = (C.homologyπ 1).hom y) :
    signRefinedTorsion 3 C c h = 3 / 2 := by
  have ht := torsion_eq_three_halves C c h hn hk v w₀ w₁ w₂ u hw hu hw₂ y hy hh
  obtain rfl : n = fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0 :=
    funext hn
  obtain rfl : k = fun i => if i = 1 then 1 else 0 := funext hk
  rw [signRefinedTorsion_eq_neg_one_pow_mul 3 C c h fun i hi => by
    simp only [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
      if_neg (show i ≠ 2 by omega)], exponent_example_three, ht]
  norm_num

/-- **The default.** A based complex with chain spaces of the dimensions `1, 3, 1` in the
degrees `0, 1, 2` is not a complex of length `1`: the value for the length `1` is `0`. -/
theorem signRefinedTorsion_example_one (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) ℚ (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) ℚ (C.homology i))
    (hn : ∀ i, n i = if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0) :
    signRefinedTorsion 1 C c h = 0 :=
  signRefinedTorsion_eq_zero 1 C c h (i := 2) (by norm_num) (by rw [hn]; norm_num)

/-- There is a based complex `ℚ --3--> ℚ³ --2--> ℚ` as in `signRefinedTorsion_example`. -/
theorem exists_signRefinedTorsion_example :
    ∃ (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n k : ℕ → ℕ)
      (c : ∀ i, Module.Basis (Fin (n i)) ℚ (C.X i))
      (h : ∀ i, Module.Basis (Fin (k i)) ℚ (C.homology i))
      (v : Fin (n 0)) (w₀ w₁ w₂ : Fin (n 1)) (u : Fin (n 2)) (y : C.cycles 1),
      (∀ i, n i = if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0) ∧
      (∀ i, k i = if i = 1 then 1 else 0) ∧ (w₀ < w₁ ∧ w₁ < w₂) ∧
      (C.d 2 1).hom (c 2 u) = (3 : ℚ) • c 1 w₀ ∧ (C.d 1 0).hom (c 1 w₂) = (2 : ℚ) • c 0 v ∧
      (C.iCycles 1).hom y = c 1 w₁ ∧ (∀ j, h 1 j = (C.homologyπ 1).hom y) ∧
      signRefinedTorsion 2 C c h = -(3 / 2) := by
  obtain ⟨v, w₀, w₁, w₂, u, y, hw, hu, hw₂, hy, hh⟩ := Split.ex_spec
  exact ⟨_, _, _, Split.chainBasis Split.exRank Split.exBetti Split.exScalar,
    Split.homologyBasis Split.exRank Split.exBetti Split.exScalar Split.exRank_zero
      Split.exScalar_ne_zero, v, w₀, w₁, w₂, u, y, Split.ex_card, Split.exBetti_eq, hw, hu, hw₂,
    hy, hh,
    signRefinedTorsion_example _ _ _ Split.ex_card Split.exBetti_eq v w₀ w₁ w₂ u hw hu hw₂ y hy
      hh⟩

end Sanity

end Torsion
