import Canon.Lemmas.StatementNotions.WebsterWilliamson.CoefficientField
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RankOneMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ConstantComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocalisedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ZeroStalks
import Canon.StatementNotions.WebsterWilliamson.PerverseSystem.Sanity
import Canon.StatementNotions.WebsterWilliamson.RationalSystem
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology.Sanity

/-!
# Tests of the equivariant derived category over the algebraic closure

The category does not depend on the field `E`. Its idempotents split, and every involution of a
complex is a square. Every complex is a direct summand of a constructible complex of `ℓ`-adic
sheaves over the ring of integers, and the maps between these are combinations of maps over the ring
of integers. So a constructible complex vanishes if and only if a power of `ℓ` kills it. The
constant sheaves do not vanish, and they are determined by the action of the Frobenius automorphism.
All complexes are bounded. The complexes of projective systems give the same category as those of
`ℓ`-adic sheaves.

The maps from a constant sheaf of rank one to the shifts of a complex have exact sequences with the
hypercohomology groups of the complex. On the point, only the scalars and one extension remain. On
the classifying stack of the multiplicative group, there are extensions in all higher degrees.
-/

namespace WebsterWilliamson.Weil.RationalComplex.Sanity

open CategoryTheory Limits DerivedCategory QuotientStack StatementNotions.WebsterWilliamson
open TensorProduct

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (S F E) in
/-- The category does not depend on the field `E` of the lattices. -/
theorem nonempty_equivalence (E' : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
    [FiniteDimensional ℚ_[ℓ] E'] : Nonempty (RationalComplex S F E ≌ RationalComplex S F E') := by
  obtain ⟨Ψ, -, -, _, -⟩ := exists_rationalComplex_equivalence S F E
  obtain ⟨Ψ', -, -, _, -⟩ := exists_rationalComplex_equivalence S F E'
  exact ⟨Ψ.asEquivalence.symm.trans ((nonempty_rationalComplex_equivalence S F E E').some.trans
    Ψ'.asEquivalence)⟩

variable (S F E) in
/-- Idempotents split. -/
theorem isIdempotentComplete : IsIdempotentComplete (RationalComplex S F E) := inferInstance

/-- Every involution is a square, since the coefficients contain a square root of `-1`. -/
theorem exists_mul_self (K : RationalComplex S F E) {u : End K} (hu : u * u = 1) :
    ∃ f : End K, f * f = u := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ_[ℓ]) two_pos
  refine ⟨((1 + i) / 2) • 1 + ((1 - i) / 2) • u, ?_⟩
  simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, hu]
  match_scalars
  · linear_combination hi / 2
  · linear_combination -hi / 2

/-- Every complex is a direct summand of a constructible complex over the ring of integers. -/
theorem exists_retract (K : RationalComplex S F E) :
    ∃ L, Nonempty (Retract K ((ofConstructible S F E).obj L)) :=
  ⟨K.X.obj, ⟨K.retract⟩⟩

/-- The maps between constructible complexes are the linear combinations of maps over the ring of
integers, with coefficients in the algebraic closure. -/
theorem nonempty_hom_equiv (L M : (constructibleComplex S F E).FullSubcategory) :
    Nonempty (((ofConstructible S F E).obj L ⟶ (ofConstructible S F E).obj M)
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ] ⊗[IntegerRing E] (L ⟶ M)) :=
  ⟨{ toFun f := f.f
     map_add' _ _ := rfl
     map_smul' _ _ := rfl
     invFun f := (Idempotents.toKaroubi _).map f
     left_inv _ := Idempotents.Karoubi.hom_ext _ _ rfl
     right_inv _ := rfl }⟩

/-- A constructible complex vanishes if and only if a power of `ℓ` kills it. -/
theorem isZero_iff (L : (constructibleComplex S F E).FullSubcategory) :
    IsZero ((ofConstructible S F E).obj L) ↔ ∃ m : ℕ, ℓ ^ m • 𝟙 L = 0 :=
  ScalarExtension.isZero_iff

/-- All complexes are bounded. -/
theorem exists_isLE (K : RationalComplex S F E) : ∃ m : ℤ, HasLattice (·.IsLE m) K := by
  obtain ⟨L, r⟩ := exists_retract_ofLattice K
  obtain ⟨m, hm⟩ := WebsterWilliamson.exists_isLE L.property
  exact ⟨m, hasLattice_iff.2 ⟨L, hm, r⟩⟩

/-- The complexes of projective systems give the same category as those of `ℓ`-adic sheaves. -/
theorem isEquivalence_lattices : (ScalarExtension.mapKaroubi (IntegerRing E)
    (AlgebraicClosure ℚ_[ℓ]) (constructibleOfLattice S F E)).IsEquivalence :=
  inferInstance

/-- The maps from a constant sheaf of rank one to the shifts of a complex have exact sequences with
the hypercohomology groups of the complex. The maps between these are the difference of the
geometric Frobenius automorphism and the unit by which it acts on the sheaf. -/
theorem exists_exact (L : (constructibleComplex S F E).FullSubcategory) (u : (IntegerRing E)ˣ)
    (j : ℤ) :
    let K := AlgebraicClosure ℚ_[ℓ]
    let H (i : ℤ) := (hypercohomology S F E i).obj ((ofConstructible S F E).obj L)
    let φ (i : ℤ) (x : H i) := (H i).ρ (.ofAdd 1) x - algebraMap (IntegerRing E) K u • x
    ∃ (δ : H (j - 1) →ₗ[K] rankOneSheaf S F u ⟶ ((ofConstructible S F E).obj L)⟦j⟧)
      (ε : (rankOneSheaf S F u ⟶ ((ofConstructible S F E).obj L)⟦j⟧) →ₗ[K] H j),
      Function.Exact (φ (j - 1)) δ ∧ Function.Exact δ ε ∧ Function.Exact ε (φ j) :=
  exists_exact_rankOneSheaf L u j

section Maps

open hypercohomology.Sanity
open scoped Classical

/-- On the point, the endomorphisms of a constant sheaf of rank one are the scalars, and its
extensions by itself form a space of dimension one. There are no other maps between the shifts of
such sheaves. -/
theorem rank_maps_basePoint (u v : (IntegerRing E)ˣ) (j : ℤ) :
    Module.rank (AlgebraicClosure ℚ_[ℓ]) (rankOneSheaf (basePoint k) F u ⟶
      (rankOneSheaf _ F v)⟦j⟧) = if u = v ∧ (j = 0 ∨ j = 1) then 1 else 0 := by
  let K := AlgebraicClosure ℚ_[ℓ]
  let H (i : ℤ) := (hypercohomology (basePoint k) F E i).obj (rankOneSheaf _ F v)
  let a := algebraMap (IntegerRing E) K
  refine (rank_of_exact (H := fun i ↦ H i) (φ := fun i ↦ frobeniusSub (H i) (a u))
    (exists_exact_rankOneSheaf ((constructibleOfLattice _ F E).obj
      ⟨_, latticeComplex_rankOne (basePoint k) F v⟩) u j) (d := fun _ : Unit ↦ 0)
        (c := fun _ ↦ a v - a u) (by simp) (fun _ ↦ ?_) fun i hi ↦ ?_).trans (if_congr ?_ rfl rfl)
  · exact (exists_equiv_basePoint k F v).imp fun e he x ↦ (map_sub e _ _).trans
      ((congrArg₂ (· - ·) (he x) (map_smul e _ _)).trans (sub_mul _ _ _).symm)
  · exact (Rep.isZero_iff _ _ _).1 (isZero_basePoint k F v (hi ()))
  · simp only [exists_const, zero_add, sub_eq_zero]
    exact and_congr_left' ⟨fun h ↦ Units.ext
      (FaithfulSMul.algebraMap_injective (IntegerRing E) K h.symm), fun h ↦ h ▸ rfl⟩

/-- On the classifying stack of the multiplicative group, the constant sheaf has also extensions in
higher degrees. In the degrees `2 * n` and `2 * n + 1`, they are extensions by the sheaf on which
the Frobenius automorphism acts as `q ^ n`. -/
theorem rank_maps_multiplicativeStack (u : (IntegerRing E)ˣ) (j : ℤ) :
    Module.rank (AlgebraicClosure ℚ_[ℓ]) (rankOneSheaf (multiplicativeStack k) F u ⟶
      (rankOneSheaf _ F 1)⟦j⟧) = if ∃ n : ℕ, (Nat.card k : IntegerRing E) ^ n = u ∧
        (j = 2 * n ∨ j = 2 * n + 1) then 1 else 0 := by
  let K := AlgebraicClosure ℚ_[ℓ]
  let H (i : ℤ) := (hypercohomology (multiplicativeStack k) F E i).obj (rankOneSheaf _ F 1)
  let a := algebraMap (IntegerRing E) K
  refine (rank_of_exact (H := fun i ↦ H i) (φ := fun i ↦ frobeniusSub (H i) (a u))
    (exists_exact_rankOneSheaf ((constructibleOfLattice _ F E).obj
      ⟨_, latticeComplex_rankOne (multiplicativeStack k) F 1⟩) u j) (d := fun n : ℕ ↦ (2 * n : ℕ))
        (c := fun n ↦ (Nat.card k : K) ^ n - a u) (by lia) (fun n ↦ ?_)
          fun i hi ↦ ?_).trans (if_congr (exists_congr fun n ↦ and_congr ?_ ?_) rfl rfl)
  · exact (exists_equiv_multiplicativeStack k F n).imp fun e he x ↦ (map_sub e _ _).trans
      ((congrArg₂ (· - ·) (he x) (map_smul e _ _)).trans (sub_mul _ _ _).symm)
  · refine (Rep.isZero_iff _ _ _).1 (isZero_multiplicativeStack k F ?_)
    by_contra! h
    obtain ⟨m, hm⟩ := Int.not_odd_iff_even.1 h.2
    exact hi m.toNat (by lia)
  · rw [sub_eq_zero, ← map_natCast a, ← map_pow]
    exact (FaithfulSMul.algebraMap_injective (IntegerRing E) K).eq_iff
  · push_cast
    rfl

end Maps

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The constant sheaves on the stack of a closed braid do not vanish. -/
theorem not_isZero (u : (IntegerRing E)ˣ) : ¬ IsZero (rankOneSheaf (braidStack w k) F u) :=
  fun h ↦ by
  obtain ⟨m, hm⟩ := ScalarExtension.isZero_iff.1 (((toLattices _ F E).map_isZero h).of_iso
    ((toLatticesIso _ F E).symm.app ⟨_, latticeComplex_rankOne _ F u⟩))
  let G := (latticeComplex (braidStack w k) F E).ι ⋙ Plus.homologyFunctor _ 0
  let e : G.obj ⟨_, latticeComplex_rankOne _ F u⟩ ≅ constantSystem _ F (scalarAut _ u) :=
    (singleFunctorCompHomologyFunctorIso _ 0).app _
  exact pow_smul_id_constantSystem_ne_zero (k := k) (F := F) (w := w) u m
    (by simpa using congr(e.inv ≫ G.map $hm ≫ e.hom))

/-- The complexes have a Frobenius automorphism: the constant sheaves on which it acts by different
units are not isomorphic. -/
theorem nonempty_iso_iff (u v : (IntegerRing E)ˣ) :
    Nonempty (rankOneSheaf (braidStack w k) F u ≅ rankOneSheaf _ F v) ↔ u = v :=
  ⟨fun ⟨i⟩ ↦ (eq_of_nonempty_rankOneSheaf_iso ⟨(shiftFunctor _ (0 : ℤ)).mapIso i⟩).1,
    fun h ↦ h ▸ ⟨.refl _⟩⟩

/-- The complexes depend on the space: the constant sheaves on the closures of strata of different
dimensions are not isomorphic. -/
theorem card_eq_of_nonempty_iso {T T' : Finset (Fin w.length)} {u v : (IntegerRing E)ˣ}
    (h : Nonempty (stratumSheaf k F T u ≅ stratumSheaf k F T' v)) : T.card = T'.card := by
  obtain ⟨i⟩ := h
  have h := (IsPerverse.Sanity.isPerverse_stratumSheaf_iff v).1
    (IsPerverse.Sanity.isPerverse_of_retract (.ofIso ((shiftFunctor _ _).mapIso i.symm))
      ((IsPerverse.Sanity.isPerverse_stratumSheaf_iff u).2 rfl))
  lia

end WebsterWilliamson.Weil.RationalComplex.Sanity
