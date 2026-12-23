import Canon.Soergel.HochschildHomology
import Canon.Soergel.Hochschild
import Canon.Soergel.Homotopy
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.KoszulQuotient
import Canon.Lemmas.Soergel.MinimalEquiv
import Canon.Lemmas.Soergel.TwoStrandTower
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Hochschild homology and triply graded homology

The Koszul differential is checked on small sets of indices and shown to square to zero.  The
Hochschild homology of degree zero is identified with the coinvariants and that of top degree
with the invariants; both are computed for the regular bimodule in one variable and for a free
bimodule.  In three variables, a cycle of degree one with a class that is not zero is given for
the polynomial ring whose right action exchanges two variables.  The triply graded homology is
computed for the regular bimodule in one variable and shown to vanish for a complex with a
contracting homotopy, such as the cone of an identity map.
A homomorphism of bimodules induces a map on Hochschild homology, and homotopy equivalent
complexes have isomorphic triply graded homology.  Finally the Hochschild homology of degree
`i` is identified with the Hochschild cohomology of degree `n - i`, and the triply graded
homology with the one computed from Hochschild cohomology.  With this the triply graded homology
of the Rouquier complexes of the braids `σ_1` and `σ_1⁻¹` on two strands is computed in all
degrees: these complexes have a differential that is not zero, and their homology is not the
Hochschild homology of their cohomology.  The ranks are also computed for the braids
`σ_1^(2r+1)` on two strands, whose closures are the torus knots of type `(2, 2r + 1)`.
-/

namespace Soergel.HochschildHomologySanity

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Koszul

/-! ### The Koszul differential -/

/-- Removing the larger element of a pair carries the minus sign. -/
theorem koszulDiff_pair_zero :
    koszulDiff (fun _ : Fin 2 => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      (fun I => if I = {0, 1} then 1 else 0) {0} = -1 := by
  decide

/-- Removing the smaller element of a pair carries the plus sign. -/
theorem koszulDiff_pair_one :
    koszulDiff (fun _ : Fin 2 => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      (fun I => if I = {0, 1} then 1 else 0) {1} = 1 := by
  decide

/-- The element that is removed from the set decides which endomorphism is applied. -/
theorem koszulDiff_singleton :
    koszulDiff (fun i : Fin 3 => ((i : ℕ) + 1 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      (fun I => if I = {1} then 1 else 0) ∅ = 2 := by
  decide

/-- Removing the middle element of a set of three carries the minus sign. -/
theorem koszulDiff_triple :
    koszulDiff (fun _ : Fin 3 => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      (fun I => if I = {0, 1, 2} then 1 else 0) {0, 2} = -1 := by
  decide

variable {V : Type} [AddCommGroup V] [Module k V]

/-- The sign of the term of the Koszul differential that removes `i` from `I`. -/
def removalSign (I : Finset (Fin n)) (i : Fin n) : ℤ :=
  (-1) ^ (I.filter (fun j => j < i)).card

theorem koszulDiff_apply (θ : Fin n → V →ₗ[k] V) (f : Finset (Fin n) → V) (J : Finset (Fin n)) :
    koszulDiff θ f J = ∑ i ∈ Jᶜ, removalSign (insert i J) i • θ i (f (insert i J)) :=
  rfl

theorem koszulDiff_single (θ : Fin n → V →ₗ[k] V) (J : Finset (Fin n)) (i : Fin n) (hi : i ∉ J)
    (v : V) :
    koszulDiff θ (Pi.single (insert i J) v) J = removalSign (insert i J) i • θ i v := by
  rw [koszulDiff_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j hj hji
    rw [Pi.single_eq_of_ne, map_zero, smul_zero]
    intro h
    have hmem : j ∈ insert i J := h ▸ Finset.mem_insert_self j J
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact hji h1
    · exact (Finset.mem_compl.mp hj) h1
  · intro h
    exact absurd (Finset.mem_compl.mpr hi) h

theorem removalSign_insert_self (J : Finset (Fin n)) (i : Fin n) :
    removalSign (insert i J) i = removalSign J i := by
  unfold removalSign
  rw [Finset.filter_insert, if_neg (lt_irrefl i)]

theorem removalSign_mul_self (J : Finset (Fin n)) (i : Fin n) :
    removalSign J i * removalSign J i = 1 := by
  unfold removalSign
  rw [← mul_pow]
  simp

/-- The Koszul differential of commuting endomorphisms squares to zero. -/
theorem koszulDiff_koszulDiff (θ : Fin n → V →ₗ[k] V) (hθ : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i)
    (f : Finset (Fin n) → V) : koszulDiff θ (koszulDiff θ f) = 0 :=
  Soergel.koszulDiff_koszulDiff θ hθ f

end Koszul

/-! ### Hochschild homology in degree zero: the coinvariants -/

theorem single_empty_mem_hochschildCycles (M : BimoduleComplex k n) (p b : ℤ) (m : M.carrier)
    (hm : m ∈ M.piece p b) :
    (Pi.single ∅ m : Finset (Fin n) → M.carrier) ∈ M.hochschildCycles 0 p b := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [mem_koszulChains]
    intro I
    constructor
    · intro hI
      have hI' : I = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hI)
      rw [hI', Pi.single_eq_same]
      exact hm
    · intro hI
      rw [Pi.single_eq_of_ne]
      exact fun h => hI (by simp [h])
  · rw [LinearMap.mem_ker]
    funext J
    rw [hochschildDiff, koszulDiff_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.single_eq_of_ne (Finset.insert_ne_empty i J), map_zero, smul_zero]

/-- The class in Hochschild homology of degree zero of an element of the bimodule. -/
noncomputable def zeroClass (M : BimoduleComplex k n) (p b : ℤ) :
    M.piece p b →ₗ[k] hochschildHomology M 0 p b :=
  hochschildHomology.mk M 0 p b ∘ₗ
    LinearMap.codRestrict (M.hochschildCycles 0 p b)
      (LinearMap.single k (fun _ : Finset (Fin n) => M.carrier) ∅ ∘ₗ (M.piece p b).subtype)
      (fun m => single_empty_mem_hochschildCycles M p b m.1 m.2)

theorem zeroClass_surjective (M : BimoduleComplex k n) (p b : ℤ) :
    Function.Surjective (zeroClass M p b) := by
  intro x
  obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective M 0 p b x
  have hf1 := (mem_koszulChains M).mp (Submodule.mem_inf.mp hf).1
  refine ⟨⟨f ∅, (hf1 ∅).1 (by simp)⟩, ?_⟩
  have : (Pi.single ∅ (f ∅) : Finset (Fin n) → M.carrier) = f := by
    funext I
    by_cases hI : I = ∅
    · rw [hI, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hI,
        (hf1 I).2 (fun h => hI (Finset.card_eq_zero.mp (by exact_mod_cast h)))]
  show hochschildHomology.mk M 0 p b ⟨Pi.single ∅ (f ∅), _⟩ = hochschildHomology.mk M 0 p b ⟨f, hf⟩
  congr 1
  exact Subtype.ext this

theorem zeroClass_eq_zero_iff (M : BimoduleComplex k n) (p b : ℤ) (m : M.piece p b) :
    zeroClass M p b m = 0 ↔
      (m : M.carrier) ∈ ⨆ i, (M.piece (p - 2) b).map (M.xl i - M.xr i) := by
  have key : zeroClass M p b m = 0 ↔
      (Pi.single ∅ (m : M.carrier) : Finset (Fin n) → M.carrier) ∈
        M.hochschildBoundaries 0 p b :=
    hochschildHomology.mk_eq_zero_iff M 0 p b _
  rw [key]
  constructor
  · rintro ⟨g, hg, hgm⟩
    have hg1 := (mem_koszulChains M).mp hg
    have h0 := congrFun hgm ∅
    rw [Pi.single_eq_same, hochschildDiff, koszulDiff_apply] at h0
    rw [← h0]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem i ⟨g (insert i ∅), (hg1 _).1 (by simp), rfl⟩
  · intro hm
    have hle : (⨆ i, (M.piece (p - 2) b).map (M.xl i - M.xr i)) ≤
        (M.hochschildBoundaries 0 p b).comap
          (LinearMap.single k (fun _ : Finset (Fin n) => M.carrier) ∅) := by
      refine iSup_le fun i => ?_
      rw [Submodule.map_le_iff_le_comap]
      intro m' hm'
      refine ⟨Pi.single (insert i ∅) m', ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_koszulChains]
        intro I
        constructor
        · intro hI
          by_cases h : I = insert i ∅
          · rw [h, Pi.single_eq_same]
            exact hm'
          · rw [Pi.single_eq_of_ne h]
            exact zero_mem _
        · intro hI
          rw [Pi.single_eq_of_ne]
          rintro rfl
          exact hI (by simp)
      · funext J
        by_cases hJ : J = ∅
        · subst hJ
          rw [hochschildDiff, koszulDiff_single _ _ _ (Finset.notMem_empty i),
            removalSign_insert_self]
          simp [removalSign]
        · rw [hochschildDiff, koszulDiff_apply]
          simp only [LinearMap.coe_single, Pi.single_eq_of_ne hJ]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Pi.single_eq_of_ne, map_zero, smul_zero]
          intro h
          have hJi : J ⊆ insert i ∅ := h ▸ Finset.subset_insert j J
          have hji : j ∈ insert i (∅ : Finset (Fin n)) := h ▸ Finset.mem_insert_self j J
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
          have hxi : x = i := by simpa using hJi hx
          have hji' : j = i := by simpa using hji
          exact (Finset.mem_compl.mp hj) (hji' ▸ hxi ▸ hx)
    exact hle hm

/-! ### Hochschild homology in top degree: the invariants -/

theorem single_univ_mem_hochschildCycles (M : BimoduleComplex k n) (p b : ℤ) (m : M.carrier)
    (hm : m ∈ M.piece p b) (hinv : ∀ i, M.xl i m = M.xr i m) :
    (Pi.single Finset.univ m : Finset (Fin n) → M.carrier) ∈ M.hochschildCycles n p b := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [mem_koszulChains]
    intro I
    constructor
    · intro hI
      rw [(Finset.card_eq_iff_eq_univ I).mp (by rw [Fintype.card_fin]; exact_mod_cast hI),
        Pi.single_eq_same]
      exact hm
    · intro hI
      rw [Pi.single_eq_of_ne]
      rintro rfl
      exact hI (by simp)
  · rw [LinearMap.mem_ker]
    funext J
    rw [hochschildDiff, koszulDiff_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : insert i J = Finset.univ
    · rw [h, Pi.single_eq_same, LinearMap.sub_apply, hinv i, sub_self, smul_zero]
    · rw [Pi.single_eq_of_ne h, map_zero, smul_zero]

/-- The class in Hochschild homology of top degree of an element of the bimodule on which the
left and the right multiplication by every variable agree. -/
noncomputable def topClass (M : BimoduleComplex k n) (p b : ℤ) :
    ↥(M.piece p b ⊓ ⨅ i, LinearMap.ker (M.xl i - M.xr i)) →ₗ[k] hochschildHomology M n p b :=
  hochschildHomology.mk M n p b ∘ₗ
    LinearMap.codRestrict (M.hochschildCycles n p b)
      (LinearMap.single k (fun _ : Finset (Fin n) => M.carrier) Finset.univ ∘ₗ
        Submodule.subtype _)
      (fun m => single_univ_mem_hochschildCycles M p b m.1 (Submodule.mem_inf.mp m.2).1
        (fun i => sub_eq_zero.mp
          (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (Submodule.mem_inf.mp m.2).2 i))))

theorem koszulChains_eq_bot_of_lt (M : BimoduleComplex k n) (i : ℤ) (hi : (n : ℤ) < i) (p b : ℤ) :
    M.koszulChains i p b = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext I
  refine ((mem_koszulChains M).mp hf I).2 (fun h => ?_)
  have := Finset.card_le_univ I
  rw [Fintype.card_fin] at this
  omega

theorem topClass_injective (M : BimoduleComplex k n) (p b : ℤ) :
    Function.Injective (topClass M p b) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  have key : (Pi.single Finset.univ (m : M.carrier) : Finset (Fin n) → M.carrier) ∈
      M.hochschildBoundaries n p b :=
    (hochschildHomology.mk_eq_zero_iff M n p b _).mp hm
  obtain ⟨g, hg, hgm⟩ := key
  rw [SetLike.mem_coe, koszulChains_eq_bot_of_lt M (n + 1) (by omega), Submodule.mem_bot] at hg
  rw [hg, map_zero] at hgm
  have := congrFun hgm Finset.univ
  rw [Pi.single_eq_same] at this
  exact Subtype.ext this.symm

theorem topClass_surjective (M : BimoduleComplex k n) (p b : ℤ) :
    Function.Surjective (topClass M p b) := by
  intro x
  obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective M n p b x
  have hf1 := (mem_koszulChains M).mp (Submodule.mem_inf.mp hf).1
  have hf2 : M.hochschildDiff f = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hf).2
  have hinv : ∀ i, f Finset.univ ∈ LinearMap.ker (M.xl i - M.xr i) := by
    intro i
    have h := congrFun hf2 (Finset.univ.erase i)
    rw [hochschildDiff, koszulDiff_apply, Finset.compl_erase, Finset.compl_univ,
      Finset.sum_insert (Finset.notMem_empty i), Finset.sum_empty, add_zero,
      Finset.insert_erase (Finset.mem_univ i)] at h
    have h2 := congrArg (fun y => removalSign (Finset.univ : Finset (Fin n)) i • y) h
    simp only [smul_smul, removalSign_mul_self, one_smul, Pi.zero_apply, smul_zero] at h2
    exact LinearMap.mem_ker.mpr h2
  refine ⟨⟨f Finset.univ, Submodule.mem_inf.mpr
    ⟨(hf1 _).1 (by simp), (Submodule.mem_iInf _).mpr hinv⟩⟩, ?_⟩
  have : (Pi.single Finset.univ (f Finset.univ) : Finset (Fin n) → M.carrier) = f := by
    funext I
    by_cases hI : I = Finset.univ
    · rw [hI, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hI, (hf1 I).2 (fun h => hI
        ((Finset.card_eq_iff_eq_univ I).mp (by rw [Fintype.card_fin]; exact_mod_cast h)))]
  show hochschildHomology.mk M n p b ⟨Pi.single Finset.univ (f Finset.univ), _⟩ =
    hochschildHomology.mk M n p b ⟨f, hf⟩
  congr 1
  exact Subtype.ext this

theorem koszulChains_eq_bot_of_neg (M : BimoduleComplex k n) (i : ℤ) (hi : i < 0) (p b : ℤ) :
    M.koszulChains i p b = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext I
  exact ((mem_koszulChains M).mp hf I).2 (fun h => by omega)

/-- There is no Hochschild homology in degrees above the number of variables. -/
theorem subsingleton_hochschildHomology_of_lt (M : BimoduleComplex k n) (i : ℤ) (hi : (n : ℤ) < i)
    (p b : ℤ) : Subsingleton (hochschildHomology M i p b) := by
  have h : M.hochschildCycles i p b = ⊥ := by
    rw [hochschildCycles, koszulChains_eq_bot_of_lt M i hi, bot_inf_eq]
  have : Subsingleton ↥(M.hochschildCycles i p b) := by
    rw [h]
    infer_instance
  exact (hochschildHomology.mk_surjective M i p b).subsingleton

/-- There is no Hochschild homology in negative degrees. -/
theorem subsingleton_hochschildHomology_of_neg (M : BimoduleComplex k n) (i : ℤ) (hi : i < 0)
    (p b : ℤ) : Subsingleton (hochschildHomology M i p b) := by
  have h : M.hochschildCycles i p b = ⊥ := by
    rw [hochschildCycles, koszulChains_eq_bot_of_neg M i hi, bot_inf_eq]
  have : Subsingleton ↥(M.hochschildCycles i p b) := by
    rw [h]
    infer_instance
  exact (hochschildHomology.mk_surjective M i p b).subsingleton

/-! ### The regular bimodule in one variable -/

theorem weight_fin_one (d : Fin 1 →₀ ℕ) :
    Finsupp.weight (fun _ : Fin 1 => (2 : ℤ)) d = 2 * (d 0 : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun _ c => c • (2 : ℤ)) (fun _ => zero_smul _ _)]
  simp [mul_comm]

theorem finrank_polyPiece_one (p : ℤ) :
    Module.finrank ℚ (polyPiece ℚ 1 p) = if 0 ≤ p ∧ Even p then 1 else 0 := by
  by_cases hp : 0 ≤ p ∧ Even p
  · rw [if_pos hp]
    obtain ⟨hp0, c, hc⟩ := hp
    obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ c)
    have hspan : polyPiece ℚ 1 p =
        Submodule.span ℚ {MvPolynomial.monomial (Finsupp.single (0 : Fin 1) e) (1 : ℚ)} := by
      ext φ
      rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule, Submodule.mem_span_singleton]
      constructor
      · intro h
        have huniq : ∀ d : Fin 1 →₀ ℕ, Finsupp.weight (fun _ : Fin 1 => (2 : ℤ)) d = p →
            d = Finsupp.single 0 e := by
          intro d hd
          rw [weight_fin_one] at hd
          refine Finsupp.ext fun i => ?_
          rw [Fin.fin_one_eq_zero i, Finsupp.single_eq_same]
          omega
        refine ⟨MvPolynomial.coeff (Finsupp.single 0 e) φ, ?_⟩
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        exact (h.eq_monomial_of_unique_weight huniq).symm
      · rintro ⟨c', rfl⟩
        rw [MvPolynomial.smul_monomial]
        refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
        rw [weight_fin_one, Finsupp.single_eq_same]
        omega
    rw [hspan]
    refine finrank_span_singleton ?_
    rw [Ne, MvPolynomial.monomial_eq_zero]
    exact one_ne_zero
  · rw [if_neg hp]
    have hbot : polyPiece ℚ 1 p = ⊥ := by
      rw [eq_bot_iff]
      intro φ hφ
      rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hφ
      rw [Submodule.mem_bot]
      refine hφ.eq_zero_of_no_monomials fun d hd => hp ?_
      rw [weight_fin_one] at hd
      exact ⟨by omega, ⟨d 0, by omega⟩⟩
    rw [hbot]
    exact finrank_bot ℚ _

theorem regular_xl_eq_xr (m : ℕ) (i : Fin m) : (regular ℚ m).xl i = (regular ℚ m).xr i :=
  rfl

theorem subsingleton_hochschildHomology_of_piece_eq_bot (M : BimoduleComplex k n) (i p b : ℤ)
    (h : M.piece p b = ⊥) : Subsingleton (hochschildHomology M i p b) := by
  have h0 : M.hochschildCycles i p b = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    funext I
    have hf1 := (mem_koszulChains M).mp (Submodule.mem_inf.mp hf).1 I
    by_cases hI : (I.card : ℤ) = i
    · have := hf1.1 hI
      rwa [h, Submodule.mem_bot] at this
    · exact hf1.2 hI
  have : Subsingleton ↥(M.hochschildCycles i p b) := by
    rw [h0]
    infer_instance
  exact (hochschildHomology.mk_surjective M i p b).subsingleton

/-- The Hochschild homology of the regular bimodule in one variable has rank one in the
Hochschild degrees zero and one and in every even polynomial degree that is not negative, and
vanishes otherwise. -/
theorem finrank_hochschildHomology_regular_one (i p b : ℤ) :
    Module.finrank ℚ (hochschildHomology (regular ℚ 1) i p b) =
      if b = 0 ∧ (i = 0 ∨ i = 1) ∧ 0 ≤ p ∧ Even p then 1 else 0 := by
  by_cases hb : b = 0
  · subst hb
    by_cases hi : i = 0 ∨ i = 1
    · have key : Module.finrank ℚ (hochschildHomology (regular ℚ 1) i p 0) =
          Module.finrank ℚ (polyPiece ℚ 1 p) := by
        rcases hi with rfl | rfl
        · have hinj : Function.Injective (zeroClass (regular ℚ 1) p 0) := by
            rw [injective_iff_map_eq_zero]
            intro m hm
            rw [zeroClass_eq_zero_iff] at hm
            have h1 : ∀ j, ((regular ℚ 1).piece (p - 2) 0).map
                ((regular ℚ 1).xl j - (regular ℚ 1).xr j) = ⊥ := by
              intro j
              rw [regular_xl_eq_xr, sub_self, Submodule.map_zero]
            simp only [h1, iSup_bot, Submodule.mem_bot] at hm
            exact Subtype.ext hm
          have e := LinearEquiv.ofBijective (zeroClass (regular ℚ 1) p 0)
            ⟨hinj, zeroClass_surjective _ _ _⟩
          rw [← e.finrank_eq, regular_piece_zero]
          rfl
        · have e : _ ≃ₗ[ℚ] hochschildHomology (regular ℚ 1) 1 p 0 :=
            LinearEquiv.ofBijective (topClass (regular ℚ 1) p 0)
              ⟨topClass_injective _ _ _, topClass_surjective _ _ _⟩
          rw [← e.finrank_eq]
          have h : (regular ℚ 1).piece p 0 ⊓
              ⨅ j, LinearMap.ker ((regular ℚ 1).xl j - (regular ℚ 1).xr j) = polyPiece ℚ 1 p := by
            have h1 : ∀ j, LinearMap.ker ((regular ℚ 1).xl j - (regular ℚ 1).xr j) = ⊤ := by
              intro j
              rw [regular_xl_eq_xr, sub_self, LinearMap.ker_zero]
            simp only [h1, iInf_top, inf_top_eq]
            exact regular_piece_zero ℚ 1 p
          rw [h]
          rfl
      rw [key, finrank_polyPiece_one]
      simp [hi]
    · have : Subsingleton (hochschildHomology (regular ℚ 1) i p 0) := by
        by_cases h0 : i < 0
        · exact subsingleton_hochschildHomology_of_neg _ i h0 p 0
        · exact subsingleton_hochschildHomology_of_lt _ i (by push_cast; omega) p 0
      rw [Module.finrank_zero_of_subsingleton]
      simp [hi]
  · have : Subsingleton (hochschildHomology (regular ℚ 1) i p b) :=
      subsingleton_hochschildHomology_of_piece_eq_bot _ i p b (regular_piece_of_ne ℚ 1 p hb)
    rw [Module.finrank_zero_of_subsingleton]
    simp [hb]

/-! ### A bimodule with different left and right actions -/

/-- The free bimodule of rank one over the polynomial ring in one variable: the polynomials in
two variables, the first of which acts on the left and the second on the right. -/
noncomputable abbrev free : BimoduleComplex ℚ 1 where
  carrier := MvPolynomial (Fin 2) ℚ
  xl _ := LinearMap.mulLeft ℚ (MvPolynomial.X 0)
  xr _ := LinearMap.mulLeft ℚ (MvPolynomial.X 1)
  xl_comm _ _ := rfl
  xr_comm _ _ := rfl
  xl_xr_comm _ _ := by ext f; simp [mul_left_comm]
  piece a b := if b = 0 then polyPiece ℚ 2 a else ⊥
  isInternal := Internal.isInternal_slice (polyPiece ℚ 2) (isInternal_polyPiece ℚ 2) 0
  xl_mem _ a b m hm := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at hm ⊢
      exact X_mul_mem_polyPiece ℚ 2 0 a m hm
    · simp only [hb, if_false, Submodule.mem_bot] at hm ⊢
      simp [hm]
  xr_mem _ a b m hm := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at hm ⊢
      exact X_mul_mem_polyPiece ℚ 2 1 a m hm
    · simp only [hb, if_false, Submodule.mem_bot] at hm ⊢
      simp [hm]
  d := 0
  d_xl _ := by simp
  d_xr _ := by simp
  d_mem _ _ _ _ := by simp
  d_comp_d := by simp

theorem free_sub_apply (i : Fin 1) (f : MvPolynomial (Fin 2) ℚ) :
    (free.xl i - free.xr i) f = (MvPolynomial.X 0 - MvPolynomial.X 1) * f := by
  show MvPolynomial.X 0 * f - MvPolynomial.X 1 * f = _
  ring

theorem X_zero_sub_X_one_ne_zero :
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) h
  simp at this

/-- The free bimodule has no Hochschild homology of degree one, unlike the regular bimodule. -/
theorem subsingleton_hochschildHomology_free (p b : ℤ) :
    Subsingleton (hochschildHomology free 1 p b) := by
  have : Subsingleton ↥(free.piece p b ⊓ ⨅ i, LinearMap.ker (free.xl i - free.xr i)) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hz : ∀ z : ↥(free.piece p b ⊓ ⨅ i, LinearMap.ker (free.xl i - free.xr i)),
        (z : MvPolynomial (Fin 2) ℚ) = 0 := by
      intro z
      have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (Submodule.mem_inf.mp z.2).2 0)
      rw [free_sub_apply] at h
      exact (mul_eq_zero.mp h).resolve_left X_zero_sub_X_one_ne_zero
    exact (hz x).trans (hz y).symm
  exact (topClass_surjective free p b).subsingleton

theorem X_mem_free_piece (j : Fin 2) :
    (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) ∈ free.piece 2 0 := by
  show MvPolynomial.X j ∈ (if (0 : ℤ) = 0 then polyPiece ℚ 2 2 else ⊥)
  rw [if_pos rfl, polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 2 => (2 : ℤ)) j

theorem one_mem_free_piece : (1 : MvPolynomial (Fin 2) ℚ) ∈ free.piece (2 - 2) 0 := by
  show (1 : MvPolynomial (Fin 2) ℚ) ∈ (if (0 : ℤ) = 0 then polyPiece ℚ 2 (2 - 2) else ⊥)
  rw [if_pos rfl, polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_one ℚ (fun _ : Fin 2 => (2 : ℤ))

/-- In the coinvariants of the free bimodule the two variables have the same class. -/
theorem zeroClass_free_X_eq :
    zeroClass free 2 0 ⟨MvPolynomial.X 0, X_mem_free_piece 0⟩ =
      zeroClass free 2 0 ⟨MvPolynomial.X 1, X_mem_free_piece 1⟩ := by
  rw [← sub_eq_zero, ← map_sub, zeroClass_eq_zero_iff]
  refine Submodule.mem_iSup_of_mem 0 ⟨1, one_mem_free_piece, ?_⟩
  rw [free_sub_apply, mul_one]
  rfl

/-- The class of a variable in the coinvariants of the free bimodule is not zero. -/
theorem zeroClass_free_X_ne_zero :
    zeroClass free 2 0 ⟨MvPolynomial.X 0, X_mem_free_piece 0⟩ ≠ 0 := by
  rw [Ne, zeroClass_eq_zero_iff, iSup_unique]
  rintro ⟨g, -, hg⟩
  rw [free_sub_apply] at hg
  have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))) hg
  simp at this

/-! ### A bimodule in three variables -/

/-- The polynomial ring in three variables as a bimodule whose right action is twisted by the
exchange of the first two variables: `x_1` acts on the right as `x_2`, `x_2` as `x_1`, and `x_3`
as itself. -/
noncomputable abbrev twisted : BimoduleComplex ℚ 3 where
  carrier := MvPolynomial (Fin 3) ℚ
  xl i := LinearMap.mulLeft ℚ (MvPolynomial.X i)
  xr i := LinearMap.mulLeft ℚ (MvPolynomial.X (Equiv.swap 0 1 i))
  xl_comm _ _ := by ext f; simp [mul_left_comm]
  xr_comm _ _ := by ext f; simp [mul_left_comm]
  xl_xr_comm _ _ := by ext f; simp [mul_left_comm]
  piece a b := if b = 0 then polyPiece ℚ 3 a else ⊥
  isInternal := Internal.isInternal_slice (polyPiece ℚ 3) (isInternal_polyPiece ℚ 3) 0
  xl_mem i a b m hm := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at hm ⊢
      exact X_mul_mem_polyPiece ℚ 3 i a m hm
    · simp only [hb, if_false, Submodule.mem_bot] at hm ⊢
      simp [hm]
  xr_mem i a b m hm := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at hm ⊢
      exact X_mul_mem_polyPiece ℚ 3 (Equiv.swap 0 1 i) a m hm
    · simp only [hb, if_false, Submodule.mem_bot] at hm ⊢
      simp [hm]
  d := 0
  d_xl _ := by simp
  d_xr _ := by simp
  d_mem _ _ _ _ := by simp
  d_comp_d := by simp

/-- In the twisted bimodule the third variable acts alike on both sides, so the chain
`1 ⊗ ⌊{x_3}⌋` is a cycle.  Its class in the Hochschild homology of degree one is not zero: a
chain that bounds it would have coefficients of polynomial degree `-2`. -/
theorem mk_single_twisted_ne_zero :
    ∃ h : (Pi.single {2} 1 : Finset (Fin 3) → twisted.carrier) ∈ twisted.hochschildCycles 1 0 0,
      hochschildHomology.mk twisted 1 0 0 ⟨_, h⟩ ≠ 0 := by
  have hmem : (Pi.single {2} 1 : Finset (Fin 3) → twisted.carrier) ∈
      twisted.hochschildCycles 1 0 0 := by
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [mem_koszulChains]
      intro I
      constructor
      · intro _
        by_cases hI : I = {2}
        · rw [hI, Pi.single_eq_same]
          show (1 : MvPolynomial (Fin 3) ℚ) ∈ (if (0 : ℤ) = 0 then polyPiece ℚ 3 0 else ⊥)
          rw [if_pos rfl]
          exact one_mem_polyPiece ℚ 3
        · rw [Pi.single_eq_of_ne hI]
          exact zero_mem _
      · intro hI
        rw [Pi.single_eq_of_ne]
        rintro rfl
        exact hI (by simp)
    · rw [LinearMap.mem_ker]
      funext J
      simp only [hochschildDiff, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      by_cases hI : insert i J = {2}
      · have hi2 : i = 2 := by
          have : i ∈ ({2} : Finset (Fin 3)) := hI ▸ Finset.mem_insert_self i J
          simpa using this
        subst hi2
        rw [hI, Pi.single_eq_same]
        have : (twisted.xl 2 - twisted.xr 2) (1 : MvPolynomial (Fin 3) ℚ) = 0 := by
          show MvPolynomial.X 2 * (1 : MvPolynomial (Fin 3) ℚ) -
            MvPolynomial.X (Equiv.swap (0 : Fin 3) 1 2) * 1 = 0
          rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), sub_self]
        rw [this, smul_zero]
      · rw [Pi.single_eq_of_ne hI, map_zero, smul_zero]
  refine ⟨hmem, ?_⟩
  rw [Ne, hochschildHomology.mk_eq_zero_iff]
  rintro ⟨g, hg, hgm⟩
  have hg0 : g = 0 := by
    funext I
    have hI := (mem_koszulChains _).mp hg I
    by_cases hc : (I.card : ℤ) = 1 + 1
    · have h2 : g I ∈ (if (0 : ℤ) = 0 then polyPiece ℚ 3 (0 - 2) else ⊥) := hI.1 hc
      rw [if_pos rfl, polyPiece_eq_bot_of_neg ℚ 3 (by norm_num), Submodule.mem_bot] at h2
      exact h2
    · exact hI.2 hc
  rw [hg0, map_zero] at hgm
  have h0 : (0 : MvPolynomial (Fin 3) ℚ) =
      (Pi.single {2} 1 : Finset (Fin 3) → twisted.carrier) {2} := congrFun hgm {2}
  rw [Pi.single_eq_same] at h0
  exact one_ne_zero h0.symm

/-! ### Triply graded homology -/

/-- The class in triply graded homology of a class of Hochschild homology that the map induced
by the differential sends to zero. -/
noncomputable def tripleClass (M : BimoduleComplex k n) (i p b : ℤ) :
    ↥(LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl)) →ₗ[k] tripleHomology M i p b :=
  Submodule.mkQ
    ((LinearMap.range (hochschildHomologyMap M i p (b - 1) b (sub_add_cancel b 1))).submoduleOf
      (LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl)))

theorem tripleClass_surjective (M : BimoduleComplex k n) (i p b : ℤ) :
    Function.Surjective (tripleClass M i p b) :=
  Submodule.mkQ_surjective _

/-- A class of the triply graded homology vanishes exactly when it comes from the image of the
map induced by the differential. -/
theorem tripleClass_eq_zero_iff (M : BimoduleComplex k n) (i p b : ℤ)
    (x : ↥(LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl))) :
    tripleClass M i p b x = 0 ↔
      (x : hochschildHomology M i p b) ∈
        LinearMap.range (hochschildHomologyMap M i p (b - 1) b (sub_add_cancel b 1)) :=
  Submodule.Quotient.mk_eq_zero _

theorem hochschildHomologyMap_eq_zero_of_d_eq_zero (M : BimoduleComplex k n) (hd : M.d = 0)
    (i p b b' : ℤ) (hb : b + 1 = b') : hochschildHomologyMap M i p b b' hb = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective M i p b x
  rw [hochschildHomologyMap_mk, LinearMap.zero_apply, hochschildHomology.mk_eq_zero_iff]
  have h0 : M.d.compLeft (Finset (Fin n)) f = 0 := by
    funext I
    simp [hd]
  show M.d.compLeft (Finset (Fin n)) f ∈ M.hochschildBoundaries i p b'
  rw [h0]
  exact zero_mem _

/-- For a complex of bimodules with zero differential the triply graded homology is the
Hochschild homology of its terms. -/
theorem tripleHomology_equiv_of_d_eq_zero (M : BimoduleComplex k n) (hd : M.d = 0)
    (i p b : ℤ) : Nonempty (tripleHomology M i p b ≃ₗ[k] hochschildHomology M i p b) := by
  have h1 : LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl) = ⊤ := by
    rw [hochschildHomologyMap_eq_zero_of_d_eq_zero M hd, LinearMap.ker_zero]
  have h2 : (LinearMap.range
      (hochschildHomologyMap M i p (b - 1) b (sub_add_cancel b 1))).submoduleOf
      (LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl)) = ⊥ := by
    rw [hochschildHomologyMap_eq_zero_of_d_eq_zero M hd i p (b - 1) b, LinearMap.range_zero]
    exact Submodule.comap_bot _ |>.trans (Submodule.ker_subtype _)
  exact ⟨(Submodule.quotEquivOfEqBot _ h2).trans (LinearEquiv.ofTop _ h1)⟩

/-- The triply graded homology of the regular bimodule in one variable, that is, of the unknot
presented as the closure of the braid on one strand: a polynomial ring on a generator of
polynomial degree two tensored with an exterior algebra on a generator of Hochschild degree
one, in cohomological degree zero. -/
theorem finrank_tripleHomology_regular_one (i p b : ℤ) :
    Module.finrank ℚ (tripleHomology (regular ℚ 1) i p b) =
      if b = 0 ∧ (i = 0 ∨ i = 1) ∧ 0 ≤ p ∧ Even p then 1 else 0 := by
  obtain ⟨e⟩ := tripleHomology_equiv_of_d_eq_zero (regular ℚ 1) rfl i p b
  rw [e.finrank_eq, finrank_hochschildHomology_regular_one]

/-- A complex of bimodules with a contracting homotopy has no triply graded homology. -/
theorem subsingleton_tripleHomology_of_contraction (M : BimoduleComplex k n)
    (h : M.carrier →ₗ[k] M.carrier) (hxl : ∀ i, h ∘ₗ M.xl i = M.xl i ∘ₗ h)
    (hxr : ∀ i, h ∘ₗ M.xr i = M.xr i ∘ₗ h)
    (hmem : ∀ a b m, m ∈ M.piece a b → h m ∈ M.piece a (b - 1))
    (hd : M.d ∘ₗ h + h ∘ₗ M.d = LinearMap.id) (i p b : ℤ) :
    Subsingleton (tripleHomology M i p b) := by
  have hcomm : ∀ g : Finset (Fin n) → M.carrier,
      M.hochschildDiff (h.compLeft (Finset (Fin n)) g) =
        h.compLeft (Finset (Fin n)) (M.hochschildDiff g) := by
    intro g
    refine koszulDiff_compLeft _ _ (fun j => ?_) g
    rw [LinearMap.comp_sub, LinearMap.sub_comp, hxl, hxr]
  have hpiece : ∀ (i' p' b' : ℤ) (g : Finset (Fin n) → M.carrier),
      g ∈ M.koszulChains i' p' b' →
        h.compLeft (Finset (Fin n)) g ∈ M.koszulChains i' p' (b' - 1) := by
    intro i' p' b' g hg
    rw [mem_koszulChains] at hg ⊢
    intro I
    refine ⟨fun hI => hmem _ _ _ ((hg I).1 hI), fun hI => ?_⟩
    simp [(hg I).2 hI]
  have hle : LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl) ≤
      LinearMap.range (hochschildHomologyMap M i p (b - 1) b (sub_add_cancel b 1)) := by
    intro z hz
    obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective M i p b z
    rw [LinearMap.mem_ker, hochschildHomologyMap_mk, hochschildHomology.mk_eq_zero_iff] at hz
    obtain ⟨g, hg, hgf⟩ := hz
    have hf' : h.compLeft (Finset (Fin n)) f ∈ M.hochschildCycles i p (b - 1) := by
      refine Submodule.mem_inf.mpr ⟨hpiece i p b f (Submodule.mem_inf.mp hf).1, ?_⟩
      rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp (Submodule.mem_inf.mp hf).2, map_zero]
    refine ⟨hochschildHomology.mk M i p (b - 1) ⟨h.compLeft (Finset (Fin n)) f, hf'⟩, ?_⟩
    rw [hochschildHomologyMap_mk, ← sub_eq_zero, ← map_sub, hochschildHomology.mk_eq_zero_iff]
    show M.d.compLeft (Finset (Fin n)) (h.compLeft (Finset (Fin n)) f) - f ∈
      M.hochschildBoundaries i p b
    have hg' : h.compLeft (Finset (Fin n)) g ∈ M.koszulChains (i + 1) (p - 2) b := by
      have := hpiece _ _ _ g hg
      rwa [add_sub_cancel_right] at this
    refine ⟨-(h.compLeft (Finset (Fin n)) g), Submodule.neg_mem _ hg', ?_⟩
    rw [map_neg, hcomm, hgf]
    funext I
    have hI := LinearMap.congr_fun hd (f I)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hI
    show -(h (M.d (f I))) = M.d (h (f I)) - f I
    exact (eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hI, sub_self])).symm
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := tripleClass_surjective M i p b x
  rw [tripleClass_eq_zero_iff]
  exact hle hz

/-- The cone of the identity of a complex of graded bimodules: the sum of the complex and of
its copy moved up by one homological degree, with the differential `(x, y) ↦ (d x, x - d y)`. -/
noncomputable abbrev idCone (M : BimoduleComplex k n) : BimoduleComplex k n where
  carrier := M.carrier × M.carrier
  xl i := (M.xl i).prodMap (M.xl i)
  xr i := (M.xr i).prodMap (M.xr i)
  xl_comm i j := by rw [LinearMap.prodMap_comp, LinearMap.prodMap_comp, M.xl_comm]
  xr_comm i j := by rw [LinearMap.prodMap_comp, LinearMap.prodMap_comp, M.xr_comm]
  xl_xr_comm i j := by rw [LinearMap.prodMap_comp, LinearMap.prodMap_comp, M.xl_xr_comm]
  piece a b := (M.piece a b).prod (M.piece a (b - 1))
  isInternal := Internal.isInternal_prod _ _ M.isInternal
    (Internal.isInternal_comp_equiv (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
      ((Equiv.refl ℤ).prodCongr (Equiv.subRight 1)))
  xl_mem i a b m hm := ⟨M.xl_mem i a b _ hm.1, M.xl_mem i a (b - 1) _ hm.2⟩
  xr_mem i a b m hm := ⟨M.xr_mem i a b _ hm.1, M.xr_mem i a (b - 1) _ hm.2⟩
  d := (M.d ∘ₗ LinearMap.fst k _ _).prod (LinearMap.fst k _ _ - M.d ∘ₗ LinearMap.snd k _ _)
  d_xl i := by
    ext x <;> simp [M.d_xl_apply]
  d_xr i := by
    ext x <;> simp [M.d_xr_apply]
  d_mem a b m hm := by
    refine ⟨M.d_mem a b _ hm.1, Submodule.sub_mem _ ?_ ?_⟩
    · rw [add_sub_cancel_right]
      exact hm.1
    · have := M.d_mem a (b - 1) _ hm.2
      rwa [sub_add_cancel, ← add_sub_cancel_right b 1] at this
  d_comp_d := by
    ext x <;> simp [M.d_d_apply]

/-- The cone of the identity has no triply graded homology. -/
theorem subsingleton_tripleHomology_idCone (M : BimoduleComplex k n) (i p b : ℤ) :
    Subsingleton (tripleHomology (idCone M) i p b) := by
  refine subsingleton_tripleHomology_of_contraction (idCone M)
    ((LinearMap.snd k M.carrier M.carrier).prod 0) (fun j => ?_) (fun j => ?_) ?_ ?_ i p b
  · ext x <;> simp
  · ext x <;> simp
  · intro a b m hm
    exact ⟨hm.2, zero_mem _⟩
  · ext x <;> simp

/-- The constant polynomial one, as an element of the regular bimodule in one variable. -/
noncomputable def regularOne : (regular ℚ 1).carrier :=
  (1 : MvPolynomial (Fin 1) ℚ)

/-- The cone of the identity of the regular bimodule has Hochschild homology, although it has
no triply graded homology. -/
theorem nontrivial_hochschildHomology_idCone_regular :
    Nontrivial (hochschildHomology (idCone (regular ℚ 1)) 1 0 0) := by
  have h1 : (regularOne, (0 : (regular ℚ 1).carrier)) ∈
      (idCone (regular ℚ 1)).piece 0 0 ⊓
        ⨅ i, LinearMap.ker ((idCone (regular ℚ 1)).xl i - (idCone (regular ℚ 1)).xr i) := by
    refine Submodule.mem_inf.mpr ⟨⟨?_, zero_mem _⟩, (Submodule.mem_iInf _).mpr fun i => ?_⟩
    · show (1 : MvPolynomial (Fin 1) ℚ) ∈ (if (0 : ℤ) = 0 then polyPiece ℚ 1 0 else ⊥)
      rw [if_pos rfl]
      exact one_mem_polyPiece ℚ 1
    · rw [show (idCone (regular ℚ 1)).xl i = (idCone (regular ℚ 1)).xr i from rfl, sub_self,
        LinearMap.ker_zero]
      trivial
  have hne : (⟨_, h1⟩ : ↥((idCone (regular ℚ 1)).piece 0 0 ⊓
      ⨅ i, LinearMap.ker ((idCone (regular ℚ 1)).xl i - (idCone (regular ℚ 1)).xr i))) ≠ 0 := by
    intro h
    have h2 : regularOne = 0 := congrArg (fun z => z.1.1) h
    exact one_ne_zero (α := MvPolynomial (Fin 1) ℚ) h2
  exact ⟨⟨_, 0, fun h => hne (topClass_injective _ 0 0 (h.trans (map_zero _).symm))⟩⟩

/-- In the degree in which the cone of the identity of the regular bimodule in one variable has
Hochschild homology (Hochschild degree one, polynomial degree zero, homological degree zero)
its triply graded homology is zero: the map induced by the differential is injective there. -/
theorem subsingleton_tripleHomology_idCone_regular :
    Subsingleton (tripleHomology (idCone (regular ℚ 1)) 1 0 0) :=
  subsingleton_tripleHomology_idCone (regular ℚ 1) 1 0 0

/-! ### Functoriality and homotopy invariance -/

/-- Hochschild homology is a functor: a homomorphism of bimodules of homological degree `e`
induces a linear map on Hochschild homology, which sends the class of a cycle to the class of
its image. -/
theorem exists_hochschildHomology_map (M N : BimoduleComplex k n) (e : ℤ)
    (f : M.carrier →ₗ[k] N.carrier) (hf : M.IsHom N e f) (i p b : ℤ) :
    ∃ φ : hochschildHomology M i p b →ₗ[k] hochschildHomology N i p (b + e),
      ∀ (x : ↥(M.hochschildCycles i p b))
        (hx : f.compLeft (Finset (Fin n)) x ∈ N.hochschildCycles i p (b + e)),
        φ (hochschildHomology.mk M i p b x) =
          hochschildHomology.mk N i p (b + e) ⟨f.compLeft (Finset (Fin n)) x, hx⟩ :=
  ⟨(ChainHom.ofIsHom f hf).hom i p b (add_zero i) (add_zero p) rfl, fun _ _ => rfl⟩

/-- Homotopy equivalent complexes of graded bimodules have isomorphic triply graded homology in
all degrees. -/
theorem tripleHomology_equiv_of_homotopyEquivalent (M N : BimoduleComplex k n)
    (e : M.HomotopyEquivalent N) (i p b : ℤ) :
    Nonempty (tripleHomology M i p b ≃ₗ[k] tripleHomology N i p b) :=
  BimoduleComplex.tripleHomology_equiv_of_homotopyEquivalent e i p b

/-! ### Comparison with Hochschild cohomology -/

/-- The Hochschild homology of degree `i` of a graded bimodule over the polynomial ring in `n`
variables is its Hochschild cohomology of degree `n - i`; the polynomial degree `p` of the
homology is the internal degree `p - 2 * (n - i)` of the cohomology. -/
theorem hochschildHomology_equiv_hochschildCohomology (M : BimoduleComplex k n) (i p b : ℤ) :
    Nonempty (hochschildHomology M i p b ≃ₗ[k]
      M.hochschildCohomology (p - 2 * (n - i)) (n - i) b) := by
  have e := M.hochschildCohomologyEquivHomology (p - 2 * (n - i)) (n - i) b
  rw [sub_sub_cancel, sub_add_cancel] at e
  exact ⟨e.symm⟩

/-- The triply graded homology computed from Hochschild homology is the triply graded homology
computed from Hochschild cohomology, with the Hochschild degree `i` replaced by `n - i` and the
polynomial degree `p` by the internal degree `p - 2 * (n - i)`. -/
theorem tripleHomology_equiv_HHH (M : BimoduleComplex k n) (i p b : ℤ) :
    Nonempty (tripleHomology M i p b ≃ₗ[k] HHH M (p - 2 * (n - i)) (n - i) b) := by
  have e := HHH.equivTripleHomology M (p - 2 * (n - i)) (n - i) b
  rw [sub_sub_cancel, sub_add_cancel] at e
  exact ⟨e.symm⟩

/-! ### The braids with one crossing on two strands -/

/-- The triply graded homology of the Rouquier complex `B → R{-1}` of the braid `σ_1` on two
strands, whose closure is the unknot: rank one in cohomological degree one, Hochschild degrees
one and two and every odd polynomial degree from `-1` on, and zero otherwise.  The differential
of this complex is onto, so its cohomology lies in degree zero, but the Hochschild homology of
the terms is taken first and the homology lies in degree one. -/
theorem finrank_tripleHomology_rouquierEH_crossing (i p b : ℤ) :
    Module.finrank ℚ (tripleHomology (rouquierEH ℚ 2 [(0, true)]) i p b) =
      if b = 1 ∧ (i = 1 ∨ i = 2) ∧ -1 ≤ p ∧ Odd p then 1 else 0 := by
  obtain ⟨e⟩ := tripleHomology_equiv_HHH (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), true)]) i p b
  rw [e.finrank_eq, Crossing.finrank_HHH_rouquierEH_crossing]
  refine if_congr ?_ rfl rfl
  rw [Int.odd_iff, Int.odd_iff]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The triply graded homology of the Rouquier complex `R{1} → B` of the braid `σ_1⁻¹` on two
strands, whose closure is the unknot: rank one in cohomological degree zero, Hochschild degrees
zero and one and every odd polynomial degree from `-1` on, and zero otherwise. -/
theorem finrank_tripleHomology_rouquierEH_inverse_crossing (i p b : ℤ) :
    Module.finrank ℚ (tripleHomology (rouquierEH ℚ 2 [(0, false)]) i p b) =
      if b = 0 ∧ (i = 0 ∨ i = 1) ∧ -1 ≤ p ∧ Odd p then 1 else 0 := by
  obtain ⟨e⟩ := tripleHomology_equiv_HHH (rouquierEH ℚ 2 [((0 : Fin (2 - 1)), false)]) i p b
  rw [e.finrank_eq, Crossing.finrank_HHH_rouquierEH_inverse_crossing]
  refine if_congr ?_ rfl rfl
  rw [Int.odd_iff, Int.odd_iff]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### The torus knots on two strands -/

/-- The triply graded homology of the Rouquier complex of the braid word `σ_1^(2r+1)` on two
strands, whose closure is the torus knot of type `(2, 2r + 1)`.  Its ranks are those of
`2r + 1` shifted copies of the triply graded homology of the braid `σ_1`, whose closure is the
unknot: `r + 1` copies in the Hochschild degrees one and two, one for each odd cohomological
degree `b` from `1` to `2r + 1`, in the odd polynomial degrees from `2r + 1 - 2b` on; and `r`
copies in the Hochschild degrees zero and one, one for each odd cohomological degree `b` from
`1` to `2r - 1`, in the odd polynomial degrees from `2r - 1 - 2b` on.  For `r = 0` this is the
homology of the braid `σ_1`. -/
theorem finrank_tripleHomology_rouquierEH_replicate_odd (r : ℕ) (i p b : ℤ) :
    Module.finrank ℚ
        (tripleHomology (rouquierEH ℚ 2 (List.replicate (2 * r + 1) (0, true))) i p b) =
      (if Odd b ∧ 1 ≤ b ∧ b ≤ 2 * r + 1 ∧ (i = 1 ∨ i = 2) ∧ 2 * r + 1 - 2 * b ≤ p ∧ Odd p
        then 1 else 0) +
      (if Odd b ∧ 1 ≤ b ∧ b < 2 * r + 1 ∧ (i = 0 ∨ i = 1) ∧ 2 * r - 1 - 2 * b ≤ p ∧ Odd p
        then 1 else 0) := by
  obtain ⟨e₁⟩ := tripleHomology_equiv_HHH
    (rouquierEH ℚ 2 (List.replicate (2 * r + 1) ((0 : Fin (2 - 1)), true))) i p b
  obtain ⟨e₂⟩ := Crossing.HHH_rouquierEH_nonempty_linearEquiv ℚ 2
    (List.replicate (2 * r + 1) ((0 : Fin (2 - 1)), true)) (p - 2 * ((2 : ℕ) - i)) ((2 : ℕ) - i) b
  have hsum : ((List.replicate (2 * r + 1) ((0 : Fin (2 - 1)), true)).map
      fun x => if x.2 then (1 : ℤ) else -1).sum = 2 * r + 1 := by
    simp
  rw [hsum] at e₂
  rw [e₁.finrank_eq, e₂.finrank_eq,
    (rouquierHM_replicate_htpyEquiv ℚ 2 0 (2 * r)).homotopyEquivalent.finrank_HHH_eq,
    TwoStrand.finrank_HHH_minimalTower, Crossing.finrank_HHH_positiveHM,
    Crossing.finrank_HHH_positiveHM, Crossing.finrank_HHH_negativeHM]
  simp only [Int.even_iff, Int.odd_iff]
  push_cast
  simp only [true_and]
  split_ifs <;> omega

end Soergel.HochschildHomologySanity
