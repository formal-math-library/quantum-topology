/-
Tests of the torsion of an acyclic based chain complex.
-/
import Canon.Torsion.Acyclic
import Canon.Lemmas.SharedLemmasB.FieldTorsion
import Canon.Lemmas.Torsion.Multiplicative
import Canon.Lemmas.Torsion.SignChange
import Canon.Lemmas.Torsion.TwoTerm

/-!
# Tests for `Torsion.acyclicTorsion`

* it is the torsion `Torsion.torsion` for any empty bases of the homology, and `0` for a complex
  that is not acyclic; for a bounded complex it is not zero when the complex is acyclic;
* every auxiliary choice of the sequences `b_i` gives it;
* the change of the chain bases;
* the sign-refined torsion `Torsion.signRefinedTorsion` of an acyclic complex is its torsion;
* the Reidemeister torsion `BasedChainComplex.IsReidemeisterTorsion` of a based complex over a ring,
  for a homomorphism to a field, is its inverse up to sign;
* the multiplicativity in short exact sequences `0 → C' → C → C'' → 0` with `C'` and `C` acyclic
  and compatible bases: `τ(C) = (-1)^ν τ(C') τ(C'')` with `ν = ∑_i α_i(C'') α_{i-1}(C')`;
* a complex concentrated in degrees `0` and `1`: the inverse of the determinant of the
  differential;
* examples: every based complex `F --a--> F` has the torsion `a⁻¹` (which is `0` for `a = 0`,
  when the complex is not acyclic); `ℚ --2--> ℚ` has the torsion `1 / 2`.
-/

namespace Torsion

namespace Sanity

open CategoryTheory

universe u v w

section General

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {n : ℕ → ℕ}

/-- For empty bases `h` of the homology, the torsion of an acyclic complex is `τ(C)`. -/
theorem acyclicTorsion_eq_torsion_of_basis (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i)) : acyclicTorsion C c = torsion C c h :=
  acyclicTorsion_eq_torsion c h

/-- The torsion of an acyclic complex does not depend on the auxiliary choices: if the complex
vanishes above degree `m`, then for any sequences `b_i` of vectors of `C_i` such that the vectors
`∂(b_{i+1})` form a basis of the image of `∂ : C_{i+1} → C_i` (the homology bases being empty,
there are no cycles to choose), it is the alternating product of the determinants
`[∂(b_{i+1}) b_i / c_i]` over the degrees `0, …, m`. -/
theorem acyclicTorsion_eq_prod_of_splitting {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin 0 → C.cycles i} {h : ∀ i, Module.Basis (Fin 0) F (C.homology i)}
    (hs : IsSplitting C h b z) (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ)
    (hm : ∀ i, m < i → n i = 0) :
    acyclicTorsion C c = ∏ i ∈ Finset.range (m + 1),
      bracket (c i) (juxtaposed C b z (i + 1) i) ^ ((-1 : ℤ) ^ (i + 1)) := by
  rw [acyclicTorsion_eq_torsion c h]
  exact torsion_eq_prod hs c m hm

/-- The value for a complex that is not acyclic is `0`. -/
theorem acyclicTorsion_eq_zero_of_not_acyclic (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (hC : ¬ C.Acyclic) : acyclicTorsion C c = 0 :=
  acyclicTorsion_of_not_acyclic c hC

/-- For a complex that vanishes above degree `m`, the value is `0` only if the complex is not
acyclic. -/
theorem acyclicTorsion_eq_zero_iff_not_acyclic (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (m : ℕ) (hm : ∀ i, m < i → n i = 0) : acyclicTorsion C c = 0 ↔ ¬ C.Acyclic :=
  acyclicTorsion_eq_zero_iff c m hm

/-- Changing the chain bases multiplies the torsion by `∏_i [c_i / c'_i]^{(-1)^{i+1}}`. -/
theorem acyclicTorsion_basis_change (c c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ)
    (hm : ∀ i, m < i → n i = 0) :
    acyclicTorsion C c' =
      (∏ i ∈ Finset.range (m + 1), (c' i).det (c i) ^ ((-1 : ℤ) ^ (i + 1))) *
        acyclicTorsion C c :=
  acyclicTorsion_chain_basis_change c c' m hm

/-- The sign-refined torsion `τ̌(C) = (-1)^{N(C)} τ(C)` of an acyclic complex `C` of length `m`
is its torsion `τ(C)`: the homology vanishes, so that `N(C) = ∑_i α_i(C) β_i(C) = 0`. -/
theorem signRefinedTorsion_eq_acyclicTorsion (m : ℕ)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i)) (hm : ∀ i, m < i → n i = 0) :
    signRefinedTorsion m C c h = acyclicTorsion C c := by
  rw [signRefinedTorsion_eq_neg_one_pow_mul m C c h hm, acyclicTorsion_eq_torsion c h]
  simp [signRefinedTorsion.exponent]

/-- **The torsion over rings.**  For a based complex `B` over a ring `S`, in the degrees `0, …, m`,
and a ring homomorphism `f : S → F`, let `C` be `B ⊗_S F` with its bases `c`. The Reidemeister
torsion of `B` with respect to `f`, the determinant of a class in the reduced `K₁` of `F`, exists
exactly when `C` is acyclic, and is then the inverse of `τ(C)` up to sign. -/
theorem isReidemeisterTorsion_iff {S : Type w} [Ring S] {f : S →+* F} {B : BasedChainComplex S}
    {c : ∀ i : ℕ, Module.Basis (Fin (B.rank i)) F (C.X i)}
    (hd : ∀ (i : ℕ) x y, (c i).repr ((C.d (i + 1) i).hom (c (i + 1) x)) y = f ((B.basis i).repr
      ((B.complex.d ((i + 1 : ℕ) : ℤ) i).hom (B.basis ((i + 1 : ℕ) : ℤ) x)) y).unop)
    (hneg : ∀ i : ℤ, i < 0 → B.rank i = 0) {m : ℕ} (hm : ∀ i : ℕ, m < i → B.rank i = 0)
    (Δ : Fˣ ⧸ Subgroup.zpowers (-1 : Fˣ)) :
    B.IsReidemeisterTorsion f Δ ↔
      ∃ u : Fˣ, (u : F) = acyclicTorsion C c ∧ Δ = QuotientGroup.mk u⁻¹ := by
  refine (SharedLemmasB.FieldTorsion.isReidemeisterTorsion_iff hd hneg hm Δ).trans ⟨?_, ?_⟩
  · rintro ⟨h, u, hu, hΔ⟩
    exact ⟨u, hu.trans (signRefinedTorsion_eq_acyclicTorsion m c h hm), hΔ⟩
  · rintro ⟨u, hu, hΔ⟩
    have hC : C.Acyclic := by
      by_contra hC
      exact u.ne_zero (hu.trans (acyclicTorsion_eq_zero_of_not_acyclic c hC))
    exact ⟨emptyHomologyBasis C hC, u, hu.trans
      (signRefinedTorsion_eq_acyclicTorsion m c _ hm).symm, hΔ⟩

/-- A complex concentrated in degrees `0` and `1` with chain spaces of the same dimension: the
torsion is the inverse of the determinant of the matrix of `∂ : C_1 → C_0` in the given bases
(`0` if the matrix is not invertible, when the complex is not acyclic). -/
theorem acyclicTorsion_of_twoTerm (C : ChainComplex (ModuleCat.{v} F) ℕ)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (hn : ∀ i, 2 ≤ i → n i = 0) (e : n 0 = n 1) :
    acyclicTorsion C c = ((c 0).det (fun j => (C.d 1 0).hom (c 1 (Fin.cast e j))))⁻¹ :=
  acyclicTorsion_eq_inv_det C c hn e

/-- **Multiplicativity.** Let `0 → C' → C → C'' → 0` be a short exact sequence of based complexes
that vanish above degree `m`, with compatible bases: `c_i` is equivalent to `c'_i` followed by a
lift `e_i` of `c''_i`. If `C'` and `C` are acyclic, then `τ(C) = (-1)^ν τ(C') τ(C'')` with
`ν = ∑_{i=0}^{m} α_i(C'') α_{i-1}(C')`, where `α_i` is the sum of the dimensions of the chain
spaces of degrees `≤ i`. -/
theorem acyclicTorsion_mul_of_exact {C' C C'' : ChainComplex (ModuleCat.{v} F) ℕ} (f : C' ⟶ C)
    (g : C ⟶ C'') (hf : ∀ i, Function.Injective (f.f i).hom)
    (hg : ∀ i, Function.Surjective (g.f i).hom)
    (hex : ∀ i, LinearMap.range (f.f i).hom = LinearMap.ker (g.f i).hom) {n' n'' : ℕ → ℕ}
    (c' : ∀ i, Module.Basis (Fin (n' i)) F (C'.X i))
    (c'' : ∀ i, Module.Basis (Fin (n'' i)) F (C''.X i))
    (c : ∀ i, Module.Basis (Fin (n' i + n'' i)) F (C.X i)) (e : ∀ i, Fin (n'' i) → C.X i)
    (he : ∀ i j, (g.f i).hom (e i j) = c'' i j)
    (hc : ∀ i, (c i).det (Fin.append (fun j => (f.f i).hom (c' i j)) (e i)) = 1)
    (m : ℕ) (hm : ∀ i, m < i → n' i + n'' i = 0) (hC' : C'.Acyclic) (hC : C.Acyclic) :
    acyclicTorsion C c =
      (-1) ^ (∑ i ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range (i + 1), n'' j) * ∑ j ∈ Finset.range i, n' j) *
        (acyclicTorsion C' c' * acyclicTorsion C'' c'') := by
  have hC'' := acyclic_of_exact f g hf hg hex hC' hC
  rw [acyclicTorsion_eq_torsion c (emptyHomologyBasis C hC),
    acyclicTorsion_eq_torsion c' (emptyHomologyBasis C' hC'),
    acyclicTorsion_eq_torsion c'' (emptyHomologyBasis C'' hC'')]
  refine torsion_eq_mul_of_exact f g hf hg hex c' c'' c e he (fun i => ?_) _ _ _ m hm
  unfold bracket
  rw [dif_pos rfl]
  exact hc i

end General

section Examples

variable {F : Type u} [Field F]

/-- **The complex `F --a--> F`.** If the chain spaces of degrees `0` and `1` are lines, the
other ones vanish, and `∂` sends the basis vector of degree `1` to `a` times the basis vector of
degree `0`, the torsion is `a⁻¹`; for `a = 0` the complex is not acyclic and the value is `0`. -/
theorem acyclicTorsion_rankOne (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (hn : ∀ i, n i = if i < 2 then 1 else 0)
    (a : F) (hd : ∀ (j : Fin (n 1)) (j' : Fin (n 0)), (C.d 1 0).hom (c 1 j) = a • c 0 j') :
    acyclicTorsion C c = a⁻¹ := by
  have h0 : n 0 = 1 := by rw [hn]; rfl
  have h1 : n 1 = 1 := by rw [hn]; rfl
  rw [acyclicTorsion_eq_inv_det C c (fun i hi => by rw [hn, if_neg (by omega)])
    (h0.trans h1.symm)]
  congr 1
  have h2 : (fun j : Fin (n 0) => (C.d 1 0).hom (c 1 (Fin.cast (h0.trans h1.symm) j))) =
      fun j' : Fin (n 0) => a • c 0 j' := funext fun j' => hd _ j'
  rw [h2, (c 0).det.map_smul_univ (fun _ => a) (c 0), Module.Basis.det_self, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, h0, pow_one, smul_eq_mul, mul_one]

/-- For every `a` there is a based complex `F --a--> F` as in `acyclicTorsion_rankOne`, if
`a ≠ 0`. -/
theorem exists_acyclicTorsion_rankOne (a : F) (ha : a ≠ 0) :
    ∃ (C : ChainComplex (ModuleCat.{u} F) ℕ) (n : ℕ → ℕ)
      (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)),
      (∀ i, n i = if i < 2 then 1 else 0) ∧
      (∀ (j : Fin (n 1)) (j' : Fin (n 0)), (C.d 1 0).hom (c 1 j) = a • c 0 j') ∧ C.Acyclic ∧
      acyclicTorsion C c = a⁻¹ :=
  ⟨_, _, Split.chainBasis Split.twoTermRank (fun _ => 0) (fun _ _ => a), Split.twoTerm_card,
    Split.twoTerm_d a,
    Split.acyclic Split.twoTermRank (fun _ _ => a) Split.twoTermRank_zero (fun _ _ => ha),
    acyclicTorsion_rankOne _ _ Split.twoTerm_card a (Split.twoTerm_d a)⟩

/-- **The complex `ℚ --2--> ℚ`** has the torsion `1 / 2`. -/
theorem acyclicTorsion_two (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) ℚ (C.X i)) (hn : ∀ i, n i = if i < 2 then 1 else 0)
    (hd : ∀ (j : Fin (n 1)) (j' : Fin (n 0)), (C.d 1 0).hom (c 1 j) = (2 : ℚ) • c 0 j') :
    acyclicTorsion C c = 1 / 2 := by
  rw [acyclicTorsion_rankOne C c hn 2 hd]
  norm_num

end Examples

end Sanity

end Torsion
