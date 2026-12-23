import Canon.Lemmas.SmallIndexSubfactors.IndexValues
import Canon.Lemmas.SmallIndexSubfactors.Reducible
import Canon.Lemmas.SmallIndexSubfactors.Foundations.Reduction
import Canon.Lemmas.Subfactor.ComplexConjugation
import Canon.Lemmas.Subfactor.PrincipalGraphUnique
import Canon.Lemmas.Subfactor.Transport.Normality
import Canon.Lemmas.Subfactor.Transport.PrincipalGraph
import Canon.Subfactor.DualPrincipalGraph
import Canon.Subfactor.SmallIndex.Proofs.DualRealisation
import Canon.Subfactor.SmallIndex.Proofs.TemperleyLiebJones
import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.AsaedaHaagerup
import Canon.PrincipalGraph.IndexBelowFive

/-!
# The ten classes of index between four and five, from their parts

In the interval `(4, 5)` an extremal inclusion is irreducible, and it is Temperley–Lieb–Jones
exactly when its principal graph is `A∞`; so a finite principal graph excludes that case, also for
the dual and for a complex conjugate. Classes of different index differ, and the two classes of
one index differ when the first is not self-dual.

The statement about the ten classes then follows from three parts: models of the five indices
with their two graphs, non-self-duality of the first four and a complex conjugate of the fifth
with another standard invariant, and the bound of ten on the classes of standard tracial lattices.

The bound is only asked of realised lattices, those that are the standard invariant of an extremal
inclusion of index the squared modulus.

## Main results

* `SmallIndexSubfactors.IsRealised`: the lattices of which the bound is asked.
* `SmallIndexSubfactors.isIrreducible_of_lt_five`
* `SmallIndexSubfactors.not_isTemperleyLiebJones_of_finite_principalGraph`
* `SmallIndexSubfactors.isExtremal_of_isComplexConjugateVia`
* `SmallIndexSubfactors.exists_isomorphic_of_atMost_ten`
* `SmallIndexSubfactors.ten_of_parts`
-/

open scoped ENNReal
open VonNeumannAlgebra (jonesIndex)

namespace SmallIndexSubfactors

open Subfactor

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- An extremal inclusion of index in `(4, 5)` is irreducible. -/
theorem isIrreducible_of_lt_five (h : IsExtremal N M) (h4 : 4 < jonesIndex N M)
    (h5 : jonesIndex N M < 5) : IsIrreducible N M := by
  refine isIrreducible_of_isExtremal h (h5.trans_le ?_) h4.ne'
  rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num]
  exact ENNReal.ofReal_le_ofReal
    (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2])

/-- A Temperley–Lieb–Jones inclusion of index above `4` has principal graph `A∞`. -/
theorem isPrincipalGraph_dynkinAInfty_of_isTemperleyLiebJones (h : IsExtremal N M)
    (h4 : 4 < jonesIndex N M) (hT : IsTemperleyLiebJones N M) :
    N.IsPrincipalGraph M PointedGraph.dynkinAInfty :=
  (isTemperleyLiebJones_iff_isPrincipalGraph h.1 h.2.1 h.2.2.1 h.2.2.2.1 h4.le).1 hT

/-- An inclusion of index at least `4` with a finite principal graph is not
Temperley–Lieb–Jones. -/
theorem not_isTemperleyLiebJones_of_finite_principalGraph {V : Type v} [Finite V]
    {Γ : PointedGraph V} (hΓ : N.IsPrincipalGraph M Γ) (h4 : 4 ≤ jonesIndex N M) :
    ¬ IsTemperleyLiebJones N M := fun hT => by
  have hA := (isTemperleyLiebJones_iff_isPrincipalGraph hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1 h4).1 hT
  obtain ⟨-, X, hX, -⟩ := hΓ.2.2.2.2
  obtain ⟨-, Y, hY, -⟩ := hA.2.2.2.2
  obtain ⟨e, -⟩ := hY.exists_equiv hX
  exact not_finite_iff_infinite.2 (Infinite.of_injective e e.injective) ‹Finite V›

/-- An extremal inclusion of index in `(4, 5)` with a finite principal graph has, on the same
space, an extremal inclusion of the same index with the dual standard invariant, and that one is
not Temperley–Lieb–Jones either. -/
theorem exists_dual_model {V : Type v} [Finite V] {Γ : PointedGraph V} (h : IsExtremal N M)
    (hΓ : N.IsPrincipalGraph M Γ) (h4 : 4 < jonesIndex N M) (h5 : jonesIndex N M < 5) :
    ∃ P Q : VonNeumannAlgebra H, IsExtremal P Q ∧ jonesIndex P Q = jonesIndex N M ∧
      ¬ IsTemperleyLiebJones P Q ∧ HaveDualStandardInvariants N M P Q := by
  obtain ⟨P, Q, -, -, -, hidx, hd⟩ := exists_haveDualStandardInvariants h.1 h.2.1
    (isIrreducible_of_lt_five h h4 h5) h.2.2.2.1
  exact ⟨P, Q, isExtremal_of_haveDual hd h, hidx, fun hT =>
    not_isTemperleyLiebJones_of_finite_principalGraph hΓ h4.le
      (isTemperleyLiebJones_of_haveDual (haveDual_symm hd h) hT), hd⟩

/-- A complex conjugate of an irreducible inclusion with a finite index is extremal, of the same
index and with the same principal graphs. -/
theorem isExtremal_of_isComplexConjugateVia {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P Q : VonNeumannAlgebra K}
    {θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra} (hθ : IsComplexConjugateVia N M P Q θ)
    (hirr : IsIrreducible N M) {V : Type v} {Γ : PointedGraph V}
    (hΓ : N.IsPrincipalGraph M Γ) :
    IsExtremal P Q ∧ jonesIndex P Q = jonesIndex N M ∧ P.IsPrincipalGraph Q Γ := by
  obtain ⟨φ, hφ⟩ := areConjugate_complexConjugate_of_via hθ
  obtain ⟨hNM, hPQ, hstar, hsmul, hmem⟩ := hθ
  have hM : M.complexConjugate.IsIIOneFactor := hΓ.2.1.complexConjugate
  have hQ : Q.IsIIOneFactor := hM.of_starAlgEquiv φ
  have hidx : jonesIndex P Q = jonesIndex N M :=
    (VonNeumannAlgebra.jonesIndex_eq_of_starAlgEquiv hM hQ φ
      (VonNeumannAlgebra.complexConjugate_le hNM) hPQ hφ hΓ.1.complexConjugate).trans
      (VonNeumannAlgebra.jonesIndex_complexConjugate N M)
  have hg : P.IsPrincipalGraph Q Γ := hΓ.complexConjugate.of_areConjugate ⟨φ, hφ⟩ hQ hPQ
  have hirr' : IsIrreducible P Q := by
    refine ⟨hPQ, fun y hy hyc => ?_⟩
    obtain ⟨x, hx⟩ := θ.surjective ⟨y, hy⟩
    obtain ⟨c, hc⟩ := hirr.2 x x.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun n hn => by
      have h1 : (θ ⟨n, hNM hn⟩ : K →L[ℂ] K) ∈ P := (hmem _).2 hn
      have h2 : θ ⟨n, hNM hn⟩ * θ x = θ x * θ ⟨n, hNM hn⟩ := Subtype.ext (by
        rw [hx]; exact VonNeumannAlgebra.mem_commutant_iff.1 hyc _ h1)
      rw [← map_mul, ← map_mul] at h2
      exact congrArg Subtype.val (θ.injective h2))
    have hx' : x = c • (1 : M.toStarSubalgebra) := Subtype.ext hc
    rw [hx', hsmul, map_one] at hx
    exact ⟨starRingEnd ℂ c, (congrArg Subtype.val hx).symm⟩
  exact ⟨isExtremal_of_isIrreducible hirr' hg.1 hQ hg.2.2.2.1, hidx, hg⟩

/-- A λ-lattice is realised if it is the standard invariant of an extremal inclusion whose index
is the square of its modulus. -/
def IsRealised {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) : Prop :=
  ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (P Q : VonNeumannAlgebra K), IsExtremal P Q ∧
      jonesIndex P Q = ENNReal.ofReal (L.modulus ^ 2) ∧
      IsStandardInvariant P Q L.toCommutingSquareLattice

/-- If among eleven realised standard lattices of the kind two are always isomorphic, then ten
extremal inclusions of index in `(4, 5)`, none Temperley–Lieb–Jones and no two isomorphic, exhaust
the standard invariants of that kind. -/
theorem exists_isomorphic_of_atMost_ten
    (hclass : ∀ (𝔄 : Fin 11 → Type) [∀ k, Ring (𝔄 k)] [∀ k, StarRing (𝔄 k)]
      [∀ k, Algebra ℂ (𝔄 k)] [∀ k, StarModule ℂ (𝔄 k)] (L : ∀ k, LambdaLattice (𝔄 k)),
      (∀ k, (L k).IsStandard ∧ IsRealised.{u} (L k) ∧ (L k).alg 0 1 = ⊥ ∧
        4 < (L k).modulus ^ 2 ∧ (L k).modulus ^ 2 < 5 ∧
        ¬ (L k).toCommutingSquareLattice.IsTemperleyLiebJones) →
      ∃ k l, k ≠ l ∧ (L k).Isomorphic (L l))
    (G : Fin 10 → Type u) [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)]
    [∀ k, CompleteSpace (G k)] (A B : ∀ k, VonNeumannAlgebra (G k))
    (hAB : ∀ k, IsExtremal (A k) (B k) ∧ 4 < jonesIndex (A k) (B k) ∧
      jonesIndex (A k) (B k) < 5 ∧ ¬ IsTemperleyLiebJones (A k) (B k))
    (hne : ∀ k l, HaveIsomorphicStandardInvariants (A k) (B k) (A l) (B l) → k = l)
    (hext : IsExtremal N M) (h4 : 4 < jonesIndex N M) (h5 : jonesIndex N M < 5)
    (hT : ¬ IsTemperleyLiebJones N M) :
    ∃ k, HaveIsomorphicStandardInvariants N M (A k) (B k) := by
  have key : ∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      {P Q : VonNeumannAlgebra K}, IsExtremal P Q → 4 < jonesIndex P Q → jonesIndex P Q < 5 →
      ¬ IsTemperleyLiebJones P Q →
      ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
        (L : LambdaLattice 𝔄), (L.IsStandard ∧ IsRealised.{u} L ∧ L.alg 0 1 = ⊥ ∧
          4 < L.modulus ^ 2 ∧ L.modulus ^ 2 < 5 ∧
          ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones) ∧
          IsStandardInvariant P Q L.toCommutingSquareLattice := by
    intro K _ _ _ P Q h h4 h5 hT
    obtain ⟨𝔄, i₁, i₂, i₃, i₄, L, hst, hL, heq⟩ := exists_lambdaLattice_of_isExtremal h
    refine ⟨𝔄, i₁, i₂, i₃, i₄, L, ⟨hst, ⟨_, _, _, _, P, Q, h, heq, hL⟩, ?_, ?_, ?_, ?_⟩, hL⟩
    · rw [← L.toCommutingSquareLattice_alg]
      exact (isIrreducible_iff hL).1 (isIrreducible_of_lt_five h h4 h5)
    · rw [heq, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num] at h4
      exact (ENNReal.ofReal_lt_ofReal_iff' (q := L.modulus ^ 2)).1 h4 |>.1
    · rw [heq, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num] at h5
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 h5
    · exact fun hL' => hT ((isTemperleyLiebJones_iff hL).2 hL')
  obtain ⟨𝔄₀, i₁, i₂, i₃, i₄, L₀, hP₀, hL₀⟩ := key hext h4 h5 hT
  choose 𝔄 j₁ j₂ j₃ j₄ L hP hL using fun k =>
    key (hAB k).1 (hAB k).2.1 (hAB k).2.2.1 (hAB k).2.2.2
  have hS : ∀ k : Fin 11, ∃ (ℭ : Type) (_ : Ring ℭ) (_ : StarRing ℭ) (_ : Algebra ℂ ℭ)
      (_ : StarModule ℂ ℭ) (S : LambdaLattice ℭ), (S.IsStandard ∧ IsRealised.{u} S ∧
        S.alg 0 1 = ⊥ ∧ 4 < S.modulus ^ 2 ∧ S.modulus ^ 2 < 5 ∧
        ¬ S.toCommutingSquareLattice.IsTemperleyLiebJones) ∧
      (k = 0 → IsStandardInvariant N M S.toCommutingSquareLattice) ∧
      ∀ i, k = Fin.succ i → IsStandardInvariant (A i) (B i) S.toCommutingSquareLattice := by
    intro k
    induction k using Fin.cases with
    | zero =>
      exact ⟨𝔄₀, i₁, i₂, i₃, i₄, L₀, hP₀, fun _ => hL₀,
        fun i hi => absurd hi.symm (Fin.succ_ne_zero i)⟩
    | succ j =>
      exact ⟨𝔄 j, j₁ j, j₂ j, j₃ j, j₄ j, L j, hP j, fun h => absurd h (Fin.succ_ne_zero j),
        fun i hi => Fin.succ_injective _ hi ▸ hL j⟩
  choose ℭ k₁ k₂ k₃ k₄ S hS₁ hS₀ hS' using hS
  obtain ⟨k, l, hkl, hiso⟩ := hclass ℭ S hS₁
  induction k using Fin.cases with
  | zero =>
    induction l using Fin.cases with
    | zero => exact absurd rfl hkl
    | succ j => exact ⟨j, (haveIsomorphic_iff (hS₀ 0 rfl) (hS' _ j rfl)).2 hiso⟩
  | succ i =>
    induction l using Fin.cases with
    | zero => exact ⟨i, haveIsomorphic_symm ((haveIsomorphic_iff (hS' _ i rfl) (hS₀ 0 rfl)).2 hiso)⟩
    | succ j => exact absurd (congrArg Fin.succ
        (hne i j ((haveIsomorphic_iff (hS' _ i rfl) (hS' _ j rfl)).2 hiso))) hkl

/-- Ten inclusions, two of each of five indices, are pairwise not isomorphic when the two of each
index are not. -/
theorem eq_of_haveIsomorphic_of_pairs {G : Fin 10 → Type u} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, InnerProductSpace ℂ (G k)] [∀ k, CompleteSpace (G k)]
    {A B : ∀ k, VonNeumannAlgebra (G k)} {r : Fin 5 → ℝ≥0∞} (hr : Function.Injective r)
    (hidx : ∀ k : Fin 10, jonesIndex (A k) (B k) = r ⟨k / 2, by omega⟩)
    (hpair : ∀ i : Fin 5, ¬ HaveIsomorphicStandardInvariants (A ⟨2 * i, by omega⟩)
      (B ⟨2 * i, by omega⟩) (A ⟨2 * i + 1, by omega⟩) (B ⟨2 * i + 1, by omega⟩))
    {k l : Fin 10} (h : HaveIsomorphicStandardInvariants (A k) (B k) (A l) (B l)) : k = l := by
  wlog hle : k ≤ l generalizing k l
  · exact (this (haveIsomorphic_symm h) (le_of_not_ge hle)).symm
  have hdiv : (k : ℕ) / 2 = l / 2 := congrArg Fin.val
    (hr ((hidx k).symm.trans ((jonesIndex_congr h).trans (hidx l))))
  by_contra hne
  have hlt : (k : ℕ) < l := lt_of_le_of_ne hle fun h => hne (Fin.ext h)
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, (k : ℕ) = 2 * i ∧ (l : ℕ) = 2 * i + 1 :=
    ⟨⟨(k : ℕ) / 2, by omega⟩, by simp only; omega⟩
  obtain ⟨k, _⟩ := k
  obtain ⟨l, _⟩ := l
  obtain ⟨rfl, rfl⟩ : k = 2 * i ∧ l = 2 * i + 1 := hi
  exact hpair i h

/-- An inclusion that is not self-dual does not have the standard invariant of its dual. -/
theorem not_haveIsomorphic_of_haveDual {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {P Q : VonNeumannAlgebra K} (hd : HaveDualStandardInvariants N M P Q)
    (hns : ¬ HaveDualStandardInvariants N M N M) :
    ¬ HaveIsomorphicStandardInvariants N M P Q := fun h =>
  hns (haveDual_congr hd (haveIsomorphic_trans h (haveIsomorphic_symm h)) (haveIsomorphic_symm h))

/-- **The ten classes of index in `(4, 5)` from their parts**: five models with their indices and
graphs, the first four not self-dual and the fifth self-dual with a complex conjugate of another
standard invariant, and the bound of ten classes of irreducible standard tracial lattices of
squared modulus in `(4, 5)` that are not Temperley–Lieb–Jones. -/
theorem ten_of_parts
    (hH : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        jonesIndex N M = ENNReal.ofReal ((5 + √13) / 2) ∧
        N.IsPrincipalGraph M PointedGraph.haagerup ∧
        N.IsDualPrincipalGraph M PointedGraph.haagerupDual ∧
        ¬ HaveDualStandardInvariants N M N M)
    (hE : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        jonesIndex N M = ENNReal.ofReal (8 / 3 + 2 / 3 *
          (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) ∧
        N.IsPrincipalGraph M PointedGraph.extendedHaagerup ∧
        N.IsDualPrincipalGraph M PointedGraph.extendedHaagerupDual ∧
        ¬ HaveDualStandardInvariants N M N M)
    (hA : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        jonesIndex N M = ENNReal.ofReal ((5 + √17) / 2) ∧
        N.IsPrincipalGraph M PointedGraph.asaedaHaagerup ∧
        N.IsDualPrincipalGraph M PointedGraph.asaedaHaagerupDual ∧
        ¬ HaveDualStandardInvariants N M N M)
    (hG : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        jonesIndex N M = ENNReal.ofReal (3 + √3) ∧
        N.IsPrincipalGraph M PointedGraph.ghj3311 ∧
        N.IsDualPrincipalGraph M PointedGraph.ghj3311 ∧
        ¬ HaveDualStandardInvariants N M N M)
    (hI : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), IsExtremal N M ∧
        jonesIndex N M = ENNReal.ofReal ((5 + √21) / 2) ∧
        N.IsPrincipalGraph M PointedGraph.izumi2221 ∧
        N.IsDualPrincipalGraph M PointedGraph.izumi2221 ∧
        HaveDualStandardInvariants N M N M ∧
        ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
          (_ : CompleteSpace K) (P Q : VonNeumannAlgebra K)
          (θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra),
          IsComplexConjugateVia N M P Q θ ∧ ¬ HaveIsomorphicStandardInvariants N M P Q)
    (hclass : ∀ (𝔄 : Fin 11 → Type) [∀ k, Ring (𝔄 k)] [∀ k, StarRing (𝔄 k)]
      [∀ k, Algebra ℂ (𝔄 k)] [∀ k, StarModule ℂ (𝔄 k)] (L : ∀ k, LambdaLattice (𝔄 k)),
      (∀ k, (L k).IsStandard ∧ IsRealised.{u} (L k) ∧ (L k).alg 0 1 = ⊥ ∧
        4 < (L k).modulus ^ 2 ∧ (L k).modulus ^ 2 < 5 ∧
        ¬ (L k).toCommutingSquareLattice.IsTemperleyLiebJones) →
      ∃ k l, k ≠ l ∧ (L k).Isomorphic (L l)) :
    ∃ (H : Fin 10 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, IsExtremal (N k) (M k) ∧ 4 < VonNeumannAlgebra.jonesIndex (N k) (M k) ∧
        VonNeumannAlgebra.jonesIndex (N k) (M k) < 5 ∧ ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      (∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), IsExtremal P Q → 4 < VonNeumannAlgebra.jonesIndex P Q →
        VonNeumannAlgebra.jonesIndex P Q < 5 →
        (IsTemperleyLiebJones P Q ∧
            VonNeumannAlgebra.IsPrincipalGraph P Q PointedGraph.dynkinAInfty) ∨
          ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k)) ∧
      (VonNeumannAlgebra.jonesIndex (N 0) (M 0) = ENNReal.ofReal ((5 + √13) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 0) (M 0) PointedGraph.haagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 0) (M 0) PointedGraph.haagerupDual ∧
        HaveDualStandardInvariants (N 0) (M 0) (N 1) (M 1)) ∧
      (VonNeumannAlgebra.jonesIndex (N 2) (M 2) = ENNReal.ofReal (8 / 3 + 2 / 3 *
          (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 2) (M 2) PointedGraph.extendedHaagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 2) (M 2) PointedGraph.extendedHaagerupDual ∧
        HaveDualStandardInvariants (N 2) (M 2) (N 3) (M 3)) ∧
      (VonNeumannAlgebra.jonesIndex (N 4) (M 4) = ENNReal.ofReal ((5 + √17) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 4) (M 4) PointedGraph.asaedaHaagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 4) (M 4) PointedGraph.asaedaHaagerupDual ∧
        HaveDualStandardInvariants (N 4) (M 4) (N 5) (M 5)) ∧
      (VonNeumannAlgebra.jonesIndex (N 6) (M 6) = ENNReal.ofReal (3 + √3) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 6) (M 6) PointedGraph.ghj3311 ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 6) (M 6) PointedGraph.ghj3311 ∧
        HaveDualStandardInvariants (N 6) (M 6) (N 7) (M 7)) ∧
      VonNeumannAlgebra.jonesIndex (N 8) (M 8) = ENNReal.ofReal ((5 + √21) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 8) (M 8) PointedGraph.izumi2221 ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 8) (M 8) PointedGraph.izumi2221 ∧
        HaveDualStandardInvariants (N 8) (M 8) (N 8) (M 8) ∧
        ∃ θ : (M 8).toStarSubalgebra ≃+* (M 9).toStarSubalgebra,
          IsComplexConjugateVia (N 8) (M 8) (N 9) (M 9) θ := by
  obtain ⟨H₀, a₀, b₀, c₀, N₀, M₀, x₀, r₀, g₀, d₀, s₀⟩ := hH
  obtain ⟨H₁, a₁, b₁, c₁, N₁, M₁, x₁, r₁, g₁, d₁, s₁⟩ := hE
  obtain ⟨H₂, a₂, b₂, c₂, N₂, M₂, x₂, r₂, g₂, d₂, s₂⟩ := hA
  obtain ⟨H₃, a₃, b₃, c₃, N₃, M₃, x₃, r₃, g₃, d₃, s₃⟩ := hG
  obtain ⟨H₄, a₄, b₄, c₄, N₄, M₄, x₄, r₄, g₄, d₄, s₄, K, a₅, b₅, c₅, P₄, Q₄, θ, hθ, n₄⟩ := hI
  have v := indexValues_mem_Ioo
  obtain ⟨v₀, v₀'⟩ := r₀ ▸ v 0
  obtain ⟨v₁, v₁'⟩ := r₁ ▸ v 1
  obtain ⟨v₂, v₂'⟩ := r₂ ▸ v 2
  obtain ⟨v₃, v₃'⟩ := r₃ ▸ v 3
  obtain ⟨v₄, v₄'⟩ := r₄ ▸ v 4
  obtain ⟨P₀, Q₀, y₀, i₀, t₀, e₀⟩ := exists_dual_model x₀ g₀ v₀ v₀'
  obtain ⟨P₁, Q₁, y₁, i₁, t₁, e₁⟩ := exists_dual_model x₁ g₁ v₁ v₁'
  obtain ⟨P₂, Q₂, y₂, i₂, t₂, e₂⟩ := exists_dual_model x₂ g₂ v₂ v₂'
  obtain ⟨P₃, Q₃, y₃, i₃, t₃, e₃⟩ := exists_dual_model x₃ g₃ v₃ v₃'
  obtain ⟨y₄, i₄, g₅⟩ :=
    isExtremal_of_isComplexConjugateVia hθ (isIrreducible_of_lt_five x₄ v₄ v₄') g₄
  let X := Σ' (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H), VonNeumannAlgebra H × VonNeumannAlgebra H
  let m : Fin 10 → X := ![⟨H₀, a₀, b₀, c₀, N₀, M₀⟩, ⟨H₀, a₀, b₀, c₀, P₀, Q₀⟩,
    ⟨H₁, a₁, b₁, c₁, N₁, M₁⟩, ⟨H₁, a₁, b₁, c₁, P₁, Q₁⟩,
    ⟨H₂, a₂, b₂, c₂, N₂, M₂⟩, ⟨H₂, a₂, b₂, c₂, P₂, Q₂⟩,
    ⟨H₃, a₃, b₃, c₃, N₃, M₃⟩, ⟨H₃, a₃, b₃, c₃, P₃, Q₃⟩,
    ⟨H₄, a₄, b₄, c₄, N₄, M₄⟩, ⟨K, a₅, b₅, c₅, P₄, Q₄⟩]
  let G : Fin 10 → Type u := fun k => (m k).1
  let j₁ : ∀ k, NormedAddCommGroup (G k) := fun k => (m k).2.1
  let j₂ : ∀ k, InnerProductSpace ℂ (G k) := fun k => (m k).2.2.1
  let j₃ : ∀ k, CompleteSpace (G k) := fun k => (m k).2.2.2.1
  let A : ∀ k, VonNeumannAlgebra (G k) := fun k => (m k).2.2.2.2.1
  let B : ∀ k, VonNeumannAlgebra (G k) := fun k => (m k).2.2.2.2.2
  let r : Fin 5 → ℝ≥0∞ := fun i => ENNReal.ofReal ((![(5 + √13) / 2, 8 / 3 + 2 / 3 *
      (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re,
    (5 + √17) / 2, 3 + √3, (5 + √21) / 2] : Fin 5 → ℝ) i)
  have hidx : ∀ k : Fin 10, jonesIndex (A k) (B k) = r ⟨k / 2, by omega⟩ := by
    intro k
    fin_cases k
    exacts [r₀, i₀.trans r₀, r₁, i₁.trans r₁, r₂, i₂.trans r₂, r₃, i₃.trans r₃, r₄,
      i₄.trans r₄]
  have hAB : ∀ k, IsExtremal (A k) (B k) ∧ 4 < jonesIndex (A k) (B k) ∧
      jonesIndex (A k) (B k) < 5 ∧ ¬ IsTemperleyLiebJones (A k) (B k) := by
    intro k
    refine ⟨?_, hidx k ▸ (v _).1, hidx k ▸ (v _).2, ?_⟩
    · fin_cases k
      exacts [x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃, x₄, y₄]
    · fin_cases k
      exacts [not_isTemperleyLiebJones_of_finite_principalGraph g₀ v₀.le, t₀,
        not_isTemperleyLiebJones_of_finite_principalGraph g₁ v₁.le, t₁,
        not_isTemperleyLiebJones_of_finite_principalGraph g₂ v₂.le, t₂,
        not_isTemperleyLiebJones_of_finite_principalGraph g₃ v₃.le, t₃,
        not_isTemperleyLiebJones_of_finite_principalGraph g₄ v₄.le,
        not_isTemperleyLiebJones_of_finite_principalGraph g₅ (v₄.le.trans_eq i₄.symm)]
  have hne : ∀ k l, HaveIsomorphicStandardInvariants (A k) (B k) (A l) (B l) → k = l :=
    fun k l => eq_of_haveIsomorphic_of_pairs ofReal_indexValues_injective hidx (fun i => by
      fin_cases i
      exacts [not_haveIsomorphic_of_haveDual e₀ s₀, not_haveIsomorphic_of_haveDual e₁ s₁,
        not_haveIsomorphic_of_haveDual e₂ s₂, not_haveIsomorphic_of_haveDual e₃ s₃, n₄])
  refine ⟨G, j₁, j₂, j₃, A, B, hAB, hne, fun K' _ _ _ P Q hext h4 h5 => ?_,
    ⟨r₀, g₀, d₀, e₀⟩, ⟨r₁, g₁, d₁, e₁⟩, ⟨r₂, g₂, d₂, e₂⟩, ⟨r₃, g₃, d₃, e₃⟩,
    r₄, g₄, d₄, s₄, θ, hθ⟩
  by_cases hT : IsTemperleyLiebJones P Q
  · exact .inl ⟨hT, isPrincipalGraph_dynkinAInfty_of_isTemperleyLiebJones hext h4 hT⟩
  · exact .inr (exists_isomorphic_of_atMost_ten hclass G A B hAB hne hext h4 h5 hT)

end SmallIndexSubfactors
