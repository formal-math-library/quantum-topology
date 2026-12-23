/-
Tests of the torsion of a based chain complex.
-/
import Canon.Torsion.Basic
import Canon.Lemmas.Torsion.Multiplicative
import Canon.Lemmas.Torsion.TwoTerm

/-!
# Tests for `Torsion.torsion`

* for a complex of finite length the torsion is given by auxiliary choices, and every choice
  gives it: the sequences `∂(b_{i+1}) h_i b_i` are bases of the chain spaces and the torsion is
  the alternating product of their determinants;
* it is not zero for a complex of finite length, and `0` exactly for the complexes with
  infinitely many non-zero chain spaces;
* it changes with the bases by the alternating products of the determinants of the changes, and
  depends only on the equivalence classes of the bases;
* it is multiplicative in short exact sequences `0 → C' → C → C'' → 0` of acyclic complexes with
  compatible bases: `τ(C) = (-1)^ν τ(C') τ(C'')` with `ν = ∑_i α_i(C'') α_{i-1}(C')`;
* examples: complexes in normal form, of every shape; acyclic complexes concentrated in degrees
  `0` and `1`, with torsion the inverse of the determinant of `∂`; every based complex
  `ℚ --3--> ℚ³ --2--> ℚ` with homology based by the class of the middle vector, with torsion
  `3 / 2`; a complex with infinitely many non-zero chain spaces.
-/

namespace Torsion

namespace Sanity

open CategoryTheory

universe u v

section General

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {n k : ℕ → ℕ}
  {c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)}
  {h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)}

/-- For a complex that vanishes above degree `m`, there are auxiliary choices, and the torsion is
their alternating product. -/
theorem torsion_isTorsionValue (C : ChainComplex (ModuleCat.{v} F) ℕ)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    ∃ (r : ℕ → ℕ) (b : ∀ i, Fin (r i) → C.X i) (z : ∀ i, Fin (k i) → C.cycles i),
      IsSplitting C h b z ∧ torsion C c h = torsionOf C c b z m := by
  have hfin : ∀ i, Module.Finite F (C.X i) := fun i => Module.Finite.of_basis (c i)
  obtain ⟨r, b, z, hs⟩ := exists_isSplitting C h
  exact ⟨r, b, z, hs, torsion_eq_torsionOf hs c m hm⟩

/-- The torsion does not depend on the auxiliary choices: for a complex that vanishes above
degree `m` it is the alternating product of the determinants `[∂(b_{i+1}) h_i b_i / c_i]` over
the degrees `0, …, m`, for any auxiliary choices. -/
theorem torsion_eq_prod_of_splitting {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    torsion C c h = ∏ i ∈ Finset.range (m + 1),
      bracket (c i) (juxtaposed C b z (i + 1) i) ^ ((-1 : ℤ) ^ (i + 1)) :=
  torsion_eq_prod hs c m hm

/-- Every alternating product of auxiliary choices, taken up to any degree above which the complex
vanishes, is the torsion. -/
theorem eq_torsion_of_isTorsionValue {t : F} (ht : IsTorsionValue C c h t) :
    t = torsion C c h :=
  ht.eq_torsion

/-- For auxiliary choices, the sequences `∂(b_{i+1}) h_i b_i` are bases `B_i` of the chain
spaces, and the torsion is the alternating product of the determinants `[B_i / c_i]`. -/
theorem torsion_eq_prod_det_basis {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    ∃ B : ∀ i, Module.Basis (Fin (r (i + 1) + k i + r i)) F (C.X i),
      (∀ i, ⇑(B i) = juxtaposed C b z (i + 1) i) ∧
        torsion C c h = ∏ i ∈ Finset.range (m + 1), bracket (c i) (B i) ^ ((-1 : ℤ) ^ (i + 1)) := by
  refine ⟨hs.basis, hs.coe_basis, ?_⟩
  rw [torsion_eq_prod hs c m hm]
  exact Finset.prod_congr rfl fun i _ => by rw [hs.coe_basis]

/-- For auxiliary choices the lengths are forced: `b_{i+1}` has as many vectors as the rank of
`∂ : C_{i+1} → C_i`, and `dim C_i = r_{i+1} + k_i + r_i`; in particular the determinants in the
torsion are those of square matrices. -/
theorem splitting_length {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) (i : ℕ) :
    r (i + 1) = Module.finrank F (LinearMap.range (C.d (i + 1) i).hom) ∧
      n i = r (i + 1) + k i + r i ∧ torsion C c h = torsionOf C c b z m :=
  ⟨hs.r_succ i, hs.card_eq c i, torsion_eq_torsionOf hs c m hm⟩

/-- The torsion of a complex of finite length is not zero. -/
theorem torsion_ne_zero_of_bounded (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    torsion C c h ≠ 0 :=
  torsion_ne_zero C c h m hm

/-- The torsion is `0` exactly for the complexes with infinitely many non-zero chain spaces. -/
theorem torsion_eq_zero_iff_unbounded :
    torsion C c h = 0 ↔ ¬ ∃ m, ∀ i, m < i → n i = 0 :=
  torsion_eq_zero_iff C c h

/-- Changing the homology bases multiplies the torsion by `∏_i [h'_i / h_i]^{(-1)^{i+1}}`. -/
theorem torsion_homology_basis_change' (m : ℕ) (hm : ∀ i, m < i → n i = 0)
    (h' : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) :
    torsion C c h' =
      (∏ i ∈ Finset.range (m + 1), (h i).det (h' i) ^ ((-1 : ℤ) ^ (i + 1))) * torsion C c h :=
  torsion_homology_basis_change C c h h' m hm

/-- Changing the chain bases multiplies the torsion by `∏_i [c_i / c'_i]^{(-1)^{i+1}}`. -/
theorem torsion_chain_basis_change' (m : ℕ) (hm : ∀ i, m < i → n i = 0)
    (c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) :
    torsion C c' h =
      (∏ i ∈ Finset.range (m + 1), (c' i).det (c i) ^ ((-1 : ℤ) ^ (i + 1))) * torsion C c h :=
  torsion_chain_basis_change C c c' h m hm

/-- The torsion depends only on the equivalence classes of the bases. -/
theorem torsion_eq_of_equivalent_bases (m : ℕ) (hm : ∀ i, m < i → n i = 0)
    (c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h' : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (hc : ∀ i, (c' i).det (c i) = 1)
    (hh : ∀ i, (h i).det (h' i) = 1) : torsion C c' h' = torsion C c h := by
  rw [torsion_chain_basis_change' m hm (c := c) (h := h') c',
    torsion_homology_basis_change' m hm (c := c) (h := h) h']
  simp [hc, hh]

/-- **Multiplicativity.** Let `0 → C' → C → C'' → 0` be a short exact sequence of acyclic based
complexes that vanish above degree `m`, with compatible bases: `c_i` is equivalent to `c'_i`
followed by a lift `e_i` of `c''_i`. Then `τ(C) = (-1)^ν τ(C') τ(C'')` with
`ν = ∑_{i=0}^{m} α_i(C'') α_{i-1}(C')`, where `α_i` is the sum of the dimensions of the chain
spaces of degrees `≤ i`. -/
theorem torsion_mul_of_exact {C' C C'' : ChainComplex (ModuleCat.{v} F) ℕ} (f : C' ⟶ C)
    (g : C ⟶ C'') (hf : ∀ i, Function.Injective (f.f i).hom)
    (hg : ∀ i, Function.Surjective (g.f i).hom)
    (hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom) {n' n'' : ℕ → ℕ}
    (c' : ∀ i, Module.Basis (Fin (n' i)) F (C'.X i))
    (c'' : ∀ i, Module.Basis (Fin (n'' i)) F (C''.X i))
    (c : ∀ i, Module.Basis (Fin (n' i + n'' i)) F (C.X i)) (e : ∀ i, Fin (n'' i) → C.X i)
    (he : ∀ i j, (g.f i).hom (e i j) = c'' i j)
    (hc : ∀ i, (c i).det (Fin.append (fun j => (f.f i).hom (c' i j)) (e i)) = 1)
    (h' : ∀ i, Module.Basis (Fin 0) F (C'.homology i))
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i))
    (h'' : ∀ i, Module.Basis (Fin 0) F (C''.homology i))
    (m : ℕ) (hm : ∀ i, m < i → n' i + n'' i = 0) :
    torsion C c h =
      (-1) ^ (∑ i ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range (i + 1), n'' j) * ∑ j ∈ Finset.range i, n' j) *
        (torsion C' c' h' * torsion C'' c'' h'') := by
  refine torsion_eq_mul_of_exact f g hf hg hex c' c'' c e he (fun i => ?_) h' h h'' m hm
  unfold bracket
  rw [dif_pos rfl]
  exact hc i

end General

section Examples

variable {F : Type u} [Field F]

/-- **Complexes in normal form.** Let each chain basis `c_i` consist of three blocks of
`r_{i+1}`, `k_i` and `r_i` vectors, let `∂` send the `j`-th vector of the third block of
`c_{i+1}` to `lam i j ≠ 0` times the `j`-th vector of the first block of `c_i`, and let the
vectors of the middle block of `c_i` be cycles whose classes are the vectors of `h_i`. Then the
torsion is `∏_i (∏_j lam i j)^{(-1)^{i+1}}`. -/
theorem torsion_normalForm {C : ChainComplex (ModuleCat.{v} F) ℕ} {r k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (r (i + 1) + k i + r i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (lam : ∀ i, Fin (r (i + 1)) → F)
    (hr : r 0 = 0) (hlam : ∀ i j, lam i j ≠ 0)
    (hd : ∀ i j, (C.d (i + 1) i).hom (c (i + 1) (Fin.natAdd _ j)) =
      lam i j • c i (Fin.castAdd _ (Fin.castAdd _ j)))
    (hz : ∀ i j, ∃ y : C.cycles i, (C.iCycles i).hom y = c i (Fin.castAdd _ (Fin.natAdd _ j)) ∧
      (C.homologyπ i).hom y = h i j)
    (m : ℕ) (hm : ∀ i, m ≤ i → r i = 0 ∧ k i = 0) :
    torsion C c h = ∏ i ∈ Finset.range m, (∏ j, lam i j) ^ ((-1 : ℤ) ^ (i + 1)) :=
  torsion_eq_prod_of_adapted hr hlam hd hz m hm

/-- There are complexes in normal form of every shape: for all block sizes `r`, `k` with
`r 0 = 0` and all non-zero scalars `lam` there is a based complex with based homology as in
`torsion_normalForm`. -/
theorem exists_normalForm (r k : ℕ → ℕ) (lam : ∀ i, Fin (r (i + 1)) → F) (hr : r 0 = 0)
    (hlam : ∀ i j, lam i j ≠ 0) (m : ℕ) (hm : ∀ i, m ≤ i → r i = 0 ∧ k i = 0) :
    ∃ (C : ChainComplex (ModuleCat.{u} F) ℕ)
      (c : ∀ i, Module.Basis (Fin (r (i + 1) + k i + r i)) F (C.X i))
      (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)),
      (∀ i j, (C.d (i + 1) i).hom (c (i + 1) (Fin.natAdd _ j)) =
        lam i j • c i (Fin.castAdd _ (Fin.castAdd _ j))) ∧
      (∀ i j, ∃ y : C.cycles i, (C.iCycles i).hom y = c i (Fin.castAdd _ (Fin.natAdd _ j)) ∧
        (C.homologyπ i).hom y = h i j) ∧
      torsion C c h = ∏ i ∈ Finset.range m, (∏ j, lam i j) ^ ((-1 : ℤ) ^ (i + 1)) :=
  ⟨Split.complex r k lam, Split.chainBasis r k lam, Split.homologyBasis r k lam hr hlam,
    Split.d_b r k lam,
    fun i j => ⟨Split.z r k lam i j, Split.iCycles_z r k lam i j,
      Split.homologyπ_z r k lam hr hlam i j⟩,
    Split.torsion_eq r k lam hr hlam m hm⟩

/-- **Acyclic complexes concentrated in degrees `0` and `1`.** The torsion is the inverse of the
determinant of the matrix of `∂ : C_1 → C_0` in the given bases. -/
theorem torsion_twoTerm (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i)) (hn : ∀ i, 2 ≤ i → n i = 0) :
    torsion C c h = (bracket (c 0) (fun j => (C.d 1 0).hom (c 1 j)))⁻¹ := by
  rw [← acyclicTorsion_eq_torsion c h]
  exact acyclicTorsion_twoTerm C c hn

/-- **The complex `ℚ --3--> ℚ³ --2--> ℚ`.** Let `C_2`, `C_1`, `C_0` have the bases `(u)`,
`(w₀, w₁, w₂)`, `(v)`, with `∂ u = 3 w₀` and `∂ w₂ = 2 v`, and let the homology be based by the
class of the cycle `w₁`. Then the torsion is `3 / 2`, and every choice of auxiliary sequences
gives the value `3 / 2`. -/
theorem torsion_example (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) ℚ (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) ℚ (C.homology i))
    (hn : ∀ i, n i = if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0)
    (hk : ∀ i, k i = if i = 1 then 1 else 0)
    (v : Fin (n 0)) (w₀ w₁ w₂ : Fin (n 1)) (u : Fin (n 2)) (hw : w₀ < w₁ ∧ w₁ < w₂)
    (hu : (C.d 2 1).hom (c 2 u) = (3 : ℚ) • c 1 w₀)
    (hw₂ : (C.d 1 0).hom (c 1 w₂) = (2 : ℚ) • c 0 v)
    (y : C.cycles 1) (hy : (C.iCycles 1).hom y = c 1 w₁)
    (hh : ∀ j, h 1 j = (C.homologyπ 1).hom y) :
    torsion C c h = 3 / 2 ∧ ∀ t : ℚ, IsTorsionValue C c h t → t = 3 / 2 := by
  have ht := torsion_eq_three_halves C c h hn hk v w₀ w₁ w₂ u hw hu hw₂ y hy hh
  exact ⟨ht, fun _ h' => h'.eq_torsion.trans ht⟩

/-- There is a based complex `ℚ --3--> ℚ³ --2--> ℚ` as in `torsion_example`. -/
theorem exists_torsion_example :
    ∃ (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n k : ℕ → ℕ)
      (c : ∀ i, Module.Basis (Fin (n i)) ℚ (C.X i))
      (h : ∀ i, Module.Basis (Fin (k i)) ℚ (C.homology i))
      (v : Fin (n 0)) (w₀ w₁ w₂ : Fin (n 1)) (u : Fin (n 2)) (y : C.cycles 1),
      (∀ i, n i = if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0) ∧
      (∀ i, k i = if i = 1 then 1 else 0) ∧ (w₀ < w₁ ∧ w₁ < w₂) ∧
      (C.d 2 1).hom (c 2 u) = (3 : ℚ) • c 1 w₀ ∧ (C.d 1 0).hom (c 1 w₂) = (2 : ℚ) • c 0 v ∧
      (C.iCycles 1).hom y = c 1 w₁ ∧ (∀ j, h 1 j = (C.homologyπ 1).hom y) ∧
      torsion C c h = 3 / 2 := by
  obtain ⟨v, w₀, w₁, w₂, u, y, hw, hu, hw₂, hy, hh⟩ := Split.ex_spec
  exact ⟨_, _, _, Split.chainBasis Split.exRank Split.exBetti Split.exScalar,
    Split.homologyBasis Split.exRank Split.exBetti Split.exScalar Split.exRank_zero
      Split.exScalar_ne_zero, v, w₀, w₁, w₂, u, y, Split.ex_card, Split.exBetti_eq, hw, hu, hw₂,
    hy, hh, Split.torsion_ex⟩

/-- There is a based complex with based homology all of whose chain spaces are lines; its
torsion is set to `0`. -/
theorem exists_torsion_eq_zero :
    ∃ (C : ChainComplex (ModuleCat.{u} F) ℕ) (n k : ℕ → ℕ)
      (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
      (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)),
      (∀ i, n i = 1) ∧ torsion C c h = 0 := by
  refine ⟨_, _, _, Split.chainBasis (fun _ => 0) (fun _ => 1) (fun _ j => (j.elim0 : F)),
    Split.homologyBasis (fun _ => 0) (fun _ => 1) (fun _ j => (j.elim0 : F)) rfl
      (fun _ j => j.elim0), fun _ => rfl, ?_⟩
  rw [torsion_eq_zero_iff]
  rintro ⟨m, hm⟩
  exact absurd (hm (m + 1) (Nat.lt_succ_self m)) (by norm_num)

end Examples

end Sanity

end Torsion
