/-
Tests for the Clebsch–Gordan rule.
-/
import Canon.CategoryTheory.Monoidal.Fusion.RankFive
import Canon.Lemmas.Links.CompactQuantumGroup.ClebschGordan
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.ConverseCorep
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.FusionCorep
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.MonoidalEquivalence
import Canon.Published.CompactQuantumGroup.ClebschGordan
import Canon.QuantumGroup.FreeOrthogonal
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing
import Mathlib

/-!
# Tests for the Clebsch–Gordan rule

* The multiplicity `clebschGordanMultiplicity k l j`: its description by triangle inequalities and
  parity, small values, and comparison with the structure constants of the representation ring of
  quantum `sl₂`, with the products of Chebyshev polynomials and with the truncated fusion rules of
  `SU(2)` at a high level.
* The predicate `IsClebschGordanSequence`: the irreducible corepresentations of the free orthogonal
  quantum groups satisfy it. The multiplicities in the tensor products are those of `SU(2)`, the
  first corepresentation is trivial, the dimensions increase, and the labelling is unique. The
  multiples of the trivial corepresentation multiply by the rule, but are not irreducible; after an
  exchange of two labels the irreducible corepresentations no longer multiply by the rule.
-/

namespace Published.CompactQuantumGroup

namespace ClebschGordanSanity

open CategoryTheory Finset Matrix
open CompactMatrixQuantumGroup (freeOrthogonal)

/-- Property. The multiplicity is one if `j`, `k` and `l` have an even sum and satisfy the triangle
inequalities, and zero otherwise. -/
theorem clebschGordanMultiplicity_eq_ite (k l j : ℕ) : clebschGordanMultiplicity k l j =
    if j ≤ k + l ∧ k ≤ l + j ∧ l ≤ j + k ∧ Even (k + l + j) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨h1, h2, h3, m, hm⟩ := h
    rw [clebschGordanMultiplicity, card_eq_one]
    refine ⟨m - j, ?_⟩
    ext i
    simp only [mem_filter, mem_range, mem_singleton]
    omega
  · rw [clebschGordanMultiplicity, card_eq_zero, filter_eq_empty_iff]
    intro i hi hij
    refine h ⟨by omega, ?_, ?_, ⟨j + i, by omega⟩⟩ <;>
    · have := mem_range.1 hi
      omega

/-- Value. `V_1 ⊗ V_1 = V_2 ⊕ V_0`. -/
theorem clebschGordanMultiplicity_one_one :
    (List.range 5).map (clebschGordanMultiplicity 1 1) = [1, 0, 1, 0, 0] := by
  decide

/-- Value. `V_2 ⊗ V_3 = V_5 ⊕ V_3 ⊕ V_1`. -/
theorem clebschGordanMultiplicity_two_three :
    (List.range 8).map (clebschGordanMultiplicity 2 3) = [0, 1, 0, 1, 0, 1, 0, 0] := by
  decide

/-- A sum with the multiplicities as coefficients. -/
theorem sum_clebschGordanMultiplicity_smul {A : Type*} [AddCommMonoid A] (V : ℕ → A) (k l : ℕ) :
    ∑ j ∈ range (k + l + 1), clebschGordanMultiplicity k l j • V j =
      ∑ i ∈ range (min k l + 1), V (k + l - 2 * i) := by
  simp only [clebschGordanMultiplicity, ← sum_const, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [sum_eq_single (k + l - 2 * i) (fun j _ hj => if_neg (by omega))
    fun h => absurd (mem_range.2 (by omega)) h, if_pos (by omega)]

/-- Property. The multiplicities are the structure constants of the representation ring. -/
theorem isRepresentationRing_mul {A R : Type*} [CommRing A] [Ring R] [Algebra A R] {V : ℕ → R}
    (h : QuantumSl2.IsRepresentationRing A V) (k l : ℕ) :
    V k * V l = ∑ j ∈ range (k + l + 1), clebschGordanMultiplicity k l j • V j := by
  rw [sum_clebschGordanMultiplicity_smul, h.mul, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => congrArg V ?_
  have := mem_range.1 hi
  rw [Nat.dist]
  omega

/-- The product of two Chebyshev polynomials of the second kind. -/
theorem chebyshev_mul_aux (k : ℤ) (l : ℕ) :
    Polynomial.Chebyshev.U ℤ k * Polynomial.Chebyshev.U ℤ l =
      ∑ i ∈ range (l + 1), Polynomial.Chebyshev.U ℤ (k + l - 2 * i) := by
  have h (m : ℤ) : 2 * Polynomial.X * Polynomial.Chebyshev.U ℤ m =
      Polynomial.Chebyshev.U ℤ (m + 1) + Polynomial.Chebyshev.U ℤ (m - 1) := by
    rw [Polynomial.Chebyshev.U_sub_one]
    ring
  induction l using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [sum_range_succ, sum_range_one, Nat.cast_one, Polynomial.Chebyshev.U_one, mul_comm, h]
    congr 2 <;> push_cast <;> ring
  | more l h0 h1 =>
    have e (i : ℕ) : 2 * Polynomial.X * Polynomial.Chebyshev.U ℤ (k + (l + 1 : ℕ) - 2 * i) =
        Polynomial.Chebyshev.U ℤ (k + (l + 2 : ℕ) - 2 * i) +
          Polynomial.Chebyshev.U ℤ (k + l - 2 * i) := by
      rw [h]
      congr 2 <;> push_cast <;> ring
    have e' : k + (l + 2 : ℕ) - 2 * (l + 2 : ℕ) = k + l - 2 * (l + 1 : ℕ) := by
      push_cast
      ring
    have hl : Polynomial.Chebyshev.U ℤ (l + 2 : ℕ) =
        2 * Polynomial.X * Polynomial.Chebyshev.U ℤ (l + 1 : ℕ) - Polynomial.Chebyshev.U ℤ l := by
      push_cast
      exact Polynomial.Chebyshev.U_add_two ℤ l
    rw [hl, mul_sub, h0, mul_left_comm, h1, mul_sum, sum_congr rfl fun i _ => e i,
      sum_add_distrib, sum_range_succ _ (l + 2), e', sum_range_succ (fun i : ℕ =>
        Polynomial.Chebyshev.U ℤ (k + l - 2 * i)) (l + 1)]
    ring

/-- Property. The multiplicities are the structure constants of the characters of `SU(2)`, which are
the Chebyshev polynomials of the second kind in half the trace. -/
theorem chebyshev_mul (k l : ℕ) : Polynomial.Chebyshev.U ℤ k * Polynomial.Chebyshev.U ℤ l =
    ∑ j ∈ range (k + l + 1), clebschGordanMultiplicity k l j • Polynomial.Chebyshev.U ℤ j := by
  rw [sum_clebschGordanMultiplicity_smul (fun j => Polynomial.Chebyshev.U ℤ j)]
  wlog h : l ≤ k generalizing k l
  · rw [mul_comm, this l k (by omega), min_comm, add_comm l k]
  rw [chebyshev_mul_aux, min_eq_right h]
  refine sum_congr rfl fun i hi => congrArg _ ?_
  have := mem_range.1 hi
  omega

/-- Value. The dimensions of `V_k ⊗ V_l` and of its decomposition agree. -/
theorem sum_clebschGordanMultiplicity_mul (k l : ℕ) :
    ∑ j ∈ range (k + l + 1), (clebschGordanMultiplicity k l j : ℤ) * (j + 1) =
      (k + 1) * (l + 1) := by
  have := congrArg (Polynomial.eval 1) (chebyshev_mul k l)
  simpa [Polynomial.eval_finsetSum] using this.symm

/-- Comparison. At a level that is large enough, the fusion rules of `SU(2)` are not truncated. -/
theorem su2_eq {K k l : ℕ} (h : k + l ≤ K) (j : ℕ) :
    FusionTable.su2 K k l j = clebschGordanMultiplicity k l j := by
  rw [FusionTable.su2, clebschGordanMultiplicity_eq_ite]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h3, h1, by omega, h5⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, by omega, h1, by omega, h4⟩

/-- Example. The irreducible corepresentations of a free orthogonal quantum group are labelled by the
natural numbers with the fusion rules of `SU(2)`, and the fundamental one has the label `1`. -/
theorem exists_isClebschGordanSequence {m : ℕ} (hm : 2 ≤ m) {F : GL (Fin m) ℂ} {c : ℝ}
    (hF : IsAdmissibleParameter F c) : ∃ u : ℕ → UnitaryCorep (freeOrthogonal F),
      IsClebschGordanSequence u ∧ u 1 = UnitaryCorep.fundamental (freeOrthogonal F) := by
  have : NeZero m := ⟨by omega⟩
  have hc := FreeOrth.ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).mp F.isUnit) hF
  obtain ⟨z, hz, hD⟩ := FreeOrth.CupData.exists_ofAdmissible_mat
    (F : Matrix (Fin m) (Fin m) ℂ) c hc hF
  obtain ⟨u, h1, h2, h3, -, h4, h5⟩ :=
    FreeOrth.exists_fusion_rules hm (FreeOrth.isTLModel_freeOrthogonal hc hz hF hD)
      fun v => FreeOrth.isGenerated_wordPow_freeOrthogonal hc hz hF hD v.mat_mem_unitary v.comul_mat
  exact ⟨u, ⟨isRepresentativeSystem_mat_iff.2 ⟨h1, fun k l => h2 k l, h3⟩, h5⟩, h4⟩

/-- Example. For the identity matrix of size two, this is the orthogonal quantum group whose
fundamental corepresentation has dimension two. -/
theorem exists_isClebschGordanSequence_one :
    ∃ u : ℕ → UnitaryCorep (freeOrthogonal (1 : GL (Fin 2) ℂ)), IsClebschGordanSequence u := by
  have hF : IsAdmissibleParameter (1 : GL (Fin 2) ℂ) 1 := by
    simp [IsAdmissibleParameter]
  obtain ⟨u, h, -⟩ := exists_isClebschGordanSequence le_rfl hF
  exact ⟨u, h⟩

universe u

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {u v : ℕ → UnitaryCorep G}

/-- Comparison. The members are irreducible, no two of them are isomorphic, and every irreducible
corepresentation is isomorphic to one of them. -/
theorem isIrreducible_and (h : IsClebschGordanSequence u) :
    (∀ k, (u k).IsIrreducible) ∧ (Pairwise fun k l => IsEmpty (u k ≅ u l)) ∧
      ∀ V : UnitaryCorep G, V.IsIrreducible → ∃ k, Nonempty (V ≅ u k) :=
  isRepresentativeSystem_mat_iff.1 h.isRepresentativeSystem

/-- Property. The first corepresentation is trivial. -/
theorem nonempty_iso_trivial (h : IsClebschGordanSequence u) :
    Nonempty (u 0 ≅ UnitaryCorep.trivial G) :=
  h.nonempty_iso_trivial

/-- Property. The multiplicity of `u j` in `u k ⊗ u l` is the one for `SU(2)`. -/
theorem finrank_hom_tensor (h : IsClebschGordanSequence u) (k l j : ℕ) :
    Module.finrank ℂ (u j ⟶ (u k).tensor (u l)) = clebschGordanMultiplicity k l j := by
  obtain ⟨h1, h2, -⟩ := isIrreducible_and h
  obtain ⟨e⟩ := h.nonempty_iso_directSum k l
  have hu := FreeOrth.isIrreducibleFamily_mat h1 fun k l hkl => h2 hkl
  refine (Linear.homCongr ℂ (Iso.refl (u j)) e).finrank_eq.trans ?_
  refine (FreeOrth.homEquivIntertwiners _ _).finrank_eq.trans ?_
  change Module.finrank ℂ (FreeOrth.intertwiners (u j).mat
    ((blockDiagonal' fun i : Fin (min k l + 1) => (u (k + l - 2 * (i : ℕ))).mat).submatrix
      finSigmaFinEquiv.symm finSigmaFinEquiv.symm)) = _
  rw [FreeOrth.finrank_intertwiners_submatrix finSigmaFinEquiv.symm,
    FreeOrth.finrank_intertwiners_blockDiagonal' (fun i => (u _).mat_mem_unitary)
      (FreeOrth.blockDiagonal'_mem_unitary fun i => (u _).mat_mem_unitary)]
  simp only [hu.finrank_member]
  rw [Fin.sum_univ_eq_sum_range fun i => if j = k + l - 2 * i then 1 else 0,
    clebschGordanMultiplicity, card_filter]
  refine sum_congr rfl fun i hi => if_congr ?_ rfl rfl
  have := mem_range.1 hi
  omega

/-- Value. The intertwiners from the trivial corepresentation to `u 1 ⊗ u 1` form a line. -/
theorem finrank_hom_trivial (h : IsClebschGordanSequence u) :
    Module.finrank ℂ (UnitaryCorep.trivial G ⟶ (u 1).tensor (u 1)) = 1 := by
  obtain ⟨e⟩ := nonempty_iso_trivial h
  rw [← (Linear.homCongr ℂ e (Iso.refl ((u 1).tensor (u 1)))).finrank_eq, finrank_hom_tensor h]
  decide

/-- Isomorphic corepresentations have the same dimension. -/
theorem dim_eq_of_iso {V W : UnitaryCorep G} (f : V ≅ W) : V.dim = W.dim := by
  have h1 := congrArg UnitaryCorep.Hom.matrix f.hom_inv_id
  have h2 := congrArg UnitaryCorep.Hom.matrix f.inv_hom_id
  rw [UnitaryCorep.matrix_comp, UnitaryCorep.matrix_id] at h1 h2
  have h := congrArg Matrix.trace h1
  rw [Matrix.trace_mul_comm, h2] at h
  simpa using h.symm

/-- Property. The dimensions multiply with the multiplicities as structure constants. -/
theorem dim_mul_dim (h : IsClebschGordanSequence u) (k l : ℕ) : (u k).dim * (u l).dim =
    ∑ j ∈ range (k + l + 1), clebschGordanMultiplicity k l j * (u j).dim := by
  obtain ⟨f⟩ := h.nonempty_iso_directSum k l
  refine (dim_eq_of_iso f).trans (Eq.trans ?_
    (sum_clebschGordanMultiplicity_smul (fun j => (u j).dim) k l).symm)
  exact Fin.sum_univ_eq_sum_range (fun i => (u (k + l - 2 * i)).dim) _

/-- Property. The product with the fundamental corepresentation `u 1`. -/
theorem nonempty_iso_step (h : IsClebschGordanSequence u) (k : ℕ) :
    Nonempty ((u (k + 1)).tensor (u 1) ≅ UnitaryCorep.directSum ![u (k + 2), u k]) := by
  have h1 := h.nonempty_iso_directSum (k + 1) 1
  generalize hN : min (k + 1) 1 = N at h1
  obtain rfl : N = 1 := by omega
  convert h1 using 3
  ext i
  fin_cases i <;> rfl

/-- The dimensions satisfy a linear recurrence. -/
theorem dim_step (h : IsClebschGordanSequence u) (k : ℕ) :
    (u (k + 1)).dim * (u 1).dim = (u (k + 2)).dim + (u k).dim := by
  obtain ⟨f⟩ := nonempty_iso_step h k
  simpa [UnitaryCorep.tensor, UnitaryCorep.directSum] using dim_eq_of_iso f

/-- Value. If `u 1` has dimension two, as for `SU(2)`, then `u k` has dimension `k + 1`. -/
theorem dim_eq_add_one (h : IsClebschGordanSequence u) (h1 : (u 1).dim = 2) (k : ℕ) :
    (u k).dim = k + 1 := by
  induction k using Nat.twoStepInduction with
  | zero =>
    obtain ⟨f⟩ := nonempty_iso_trivial h
    exact dim_eq_of_iso f
  | one => exact h1
  | more k h2 h3 =>
    have h4 := dim_step h k
    rw [h1, h2, h3] at h4
    omega

/-- Property. The dimensions increase strictly. -/
theorem strictMono_dim (h : IsClebschGordanSequence u) : StrictMono fun k => (u k).dim := by
  obtain ⟨f⟩ := nonempty_iso_trivial h
  have h0 : (u 0).dim = 1 := dim_eq_of_iso f
  have hpos (k : ℕ) : 0 < (u k).dim := Nat.pos_of_ne_zero ((isIrreducible_and h).1 k).1
  have h1 : 2 ≤ (u 1).dim := by
    have h2 := dim_step h 0
    have h3 := hpos 2
    by_contra! h4
    have h5 : (u 1).dim = 1 := by have := hpos 1; omega
    simp only [zero_add, h0, h5] at h2
    omega
  have key (k : ℕ) : (u k).dim < (u (k + 1)).dim := by
    induction k with
    | zero =>
      rw [h0, zero_add]
      omega
    | succ k ih =>
      have h2 := dim_step h k
      have h3 : (u (k + 1)).dim * 2 ≤ (u (k + 1)).dim * (u 1).dim := Nat.mul_le_mul_left _ h1
      rw [show k + 1 + 1 = k + 2 from rfl]
      omega
  exact strictMono_nat_of_lt_succ key

/-- Property. The labelling is unique up to isomorphism. -/
theorem nonempty_iso (h : IsClebschGordanSequence u) (h' : IsClebschGordanSequence v) (k : ℕ) :
    Nonempty (u k ≅ v k) := by
  obtain ⟨h1, -, h2⟩ := isIrreducible_and h
  obtain ⟨h1', -, h2'⟩ := isIrreducible_and h'
  choose f hf using fun k => h2' (u k) (h1 k)
  choose g hg using fun k => h2 (v k) (h1' k)
  have hfm : StrictMono f := fun k l hkl => (strictMono_dim h').lt_iff_lt.1 (by
    rw [← dim_eq_of_iso (hf k).some, ← dim_eq_of_iso (hf l).some]
    exact strictMono_dim h hkl)
  have hgm : StrictMono g := fun k l hkl => (strictMono_dim h).lt_iff_lt.1 (by
    rw [← dim_eq_of_iso (hg k).some, ← dim_eq_of_iso (hg l).some]
    exact strictMono_dim h' hkl)
  have hgf : g (f k) = k := (strictMono_dim h).injective
    ((dim_eq_of_iso (hg (f k)).some).symm.trans (dim_eq_of_iso (hf k).some).symm)
  have hfk : f k = k := le_antisymm ((hgm.le_apply).trans_eq hgf) hfm.le_apply
  simpa only [hfk] using hf k

/-- Non-example. The multiples of the trivial corepresentation, with `k + 1` copies in the place `k`,
multiply by the rule, but they are not irreducible. -/
theorem not_isClebschGordanSequence_multiple {n : ℕ} (G : CompactMatrixQuantumGroup.{0} n) :
    ¬ IsClebschGordanSequence fun k : ℕ =>
      UnitaryCorep.directSum fun _ : Fin (k + 1) => UnitaryCorep.trivial G := fun h => by
  let V : UnitaryCorep G := UnitaryCorep.directSum fun _ : Fin 2 => UnitaryCorep.trivial G
  have hV : V.mat = 1 := (congrArg (fun M => Matrix.submatrix M _ _) blockDiagonal'_one).trans
    (submatrix_one_equiv (finSigmaFinEquiv (n := fun _ : Fin 2 => 1)).symm)
  have hd : V.dim = 2 := by simp [V, UnitaryCorep.directSum, UnitaryCorep.trivial]
  let i : Fin V.dim := ⟨0, by omega⟩
  let j : Fin V.dim := ⟨1, by omega⟩
  obtain ⟨c, hc⟩ := ((isIrreducible_and h).1 1).2 (UnitaryCorep.homMk (single i j 1) (by
    rw [UnitaryCorep.mem_intertwiners]
    change _ * V.mat = V.mat * _
    rw [hV, Matrix.mul_one, Matrix.one_mul]))
  have h1 := congrFun (congrFun (congrArg UnitaryCorep.Hom.matrix hc) i) j
  rw [UnitaryCorep.matrix_homMk, UnitaryCorep.matrix_smul, UnitaryCorep.matrix_id] at h1
  simp [i, j] at h1

/-- Non-example. After an exchange of two labels the members still represent the irreducible
corepresentations, but they do not multiply by the rule. -/
theorem not_isClebschGordanSequence_swap {n : ℕ} {G : CompactMatrixQuantumGroup.{0} n}
    {u : ℕ → UnitaryCorep G} (h : IsClebschGordanSequence u) :
    ¬ IsClebschGordanSequence (u ∘ Equiv.swap 1 2) := fun h' => by
  have h1 := strictMono_dim h (show 1 < 2 by omega)
  have h2 := strictMono_dim h' (show 1 < 2 by omega)
  simp at h1 h2
  omega

end ClebschGordanSanity

end Published.CompactQuantumGroup
