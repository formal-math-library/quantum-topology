import Mathlib.LinearAlgebra.Matrix.Cartan
import Canon.QuantumGroup.LevelParameter
import Canon.Tilting.QuantumGroupRibbon
import Canon.Tilting.QuantumGroupIntegerWeight
import Canon.TensorCat.Prime
import Canon.TensorCat.RestrictTwist
import Canon.TensorCat.GrothendieckEquivalence
import Canon.TensorCat.Invertible
import Canon.TensorCat.Integral

/-!
# Prime modular categories of rank at most five

The statement of the classification, up to Grothendieck equivalence, of the prime modular
categories over `ℂ` of rank `2` to `5`, by a list of twelve categories of quantum group type.

All twelve come from one construction.  The parameter of the quantum group of a Cartan datum `C`
at the level `k` is `QuantumGroup.CartanDatum.levelRMatrixRoot C k`, a root `s` of
`q = exp (π i / (k + h))` with `h` the dual Coxeter number, `N` for type `A_{N-1}` and `6` for
type `D₄`.  The category of the quantum group at the level `k` is
`Tilting.quantumGroupCategory C q`, the tilting modules modulo the negligible morphisms.  Its
braiding and its twist are those of the R-matrix, `Tilting.quantumGroupCategory.IsRMatrixRibbon`.
The category `PSU(N)_k` is the full subcategory of `SU(N)_k` on the objects with integer
weights, `Tilting.quantumGroupCategory.integerWeight`, with the braiding and the twist that it
inherits.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory QuantumGroup Tilting

/-- **Classification of the prime modular categories of rank at most `5`, up to Grothendieck
equivalence.**  Let `A n` be the Cartan datum of type `A_n` and `D` that of type `D₄`, with all
symmetrizers `1`.  For such a datum `C` and a level `k` let `s` be the parameter of the quantum
group of `C` at the level `k` and `q = s ^ f`, with `f` the determinant of the Cartan matrix;
let `G C k` be the category of the quantum group of `C` at `q` and `H C k` its full subcategory
on the objects with integer weights.  So `SU(N)_k` is `G (A (N - 1)) k`, `PSU(N)_k` is
`H (A (N - 1)) k` and `SO(8)_1` is `G D 1`.  The list consists of twelve `ℂ`-linear monoidal
categories:

* rank `2`: `PSU(2)_3` and `SU(2)_1`;
* rank `3`: `SU(3)_1`, `SU(2)_2` and `PSU(2)_5`;
* rank `4`: `SU(4)_1`, `SO(8)_1` and `PSU(2)_7`;
* rank `5`: `SU(5)_1`, `SU(2)_4`, `PSU(2)_9` and `PSU(3)_4`.

Three things are asserted of the list.  No `ℂ`-linear monoidal category is Grothendieck
equivalent to two different entries; as each entry is equivalent to itself, no two entries are
equivalent to one another.  Every prime modular category over `ℂ` whose rank is between `2`
and `5` is Grothendieck equivalent to exactly one entry.  Every entry is a prime modular
category of the rank shown, for the structure of the quantum group: `G C k` has a braiding and a
twist that are those of the R-matrix, and it has duals; with these, every `SU(N)_k` of the list
and `SO(8)_1` is a prime modular category of its rank (`M`), and so is every `PSU(N)_k` of the
list with the braiding and the twist restricted from `SU(N)_k` (`M'`).  Moreover `SU(2)_1`,
`SU(3)_1`, `SU(4)_1`, `SO(8)_1` and `SU(5)_1` are pointed, and `SU(2)_2` and `SU(2)_4` are
weakly integral.

Catalogue: qt-ex-classification-of-modular-tensor-categories-of-rank-at-most
First proved or stated (we believe): Ostrik (2003), Fusion categories of rank 2 [rank 2, rank 3 in 2008]; Rowell, Stong, Wang (2009), On classification of modular tensor categories [unitary case of rank 4]; Bruillard, Ng, Rowell, Wang (2016), On classification of modular categories by rank [rank 5]. -/
theorem primeModular_rank_le_five_classification :
    let A : ∀ n : ℕ, CartanDatum (Fin n) := fun n =>
      ⟨CartanMatrix.A n, fun _ => 1, congrFun (CartanMatrix.A_diag n),
        CartanMatrix.A_apply_le_zero_of_ne n, fun _ => Nat.one_pos,
        fun i j => congrArg _ ((CartanMatrix.A_isSymm n).apply i j).symm⟩
    let D : CartanDatum (Fin 4) :=
      ⟨CartanMatrix.D 4, fun _ => 1, CartanMatrix.D_diag 4, CartanMatrix.D_off_diag_nonpos 4,
        fun _ => Nat.one_pos, fun i j => congrArg _ ((CartanMatrix.D_isSymm 4).apply i j).symm⟩
    let G : ∀ {n : ℕ}, CartanDatum (Fin n) → ℕ → Type 1 := fun C k =>
      quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)
    let H : ∀ {n : ℕ}, CartanDatum (Fin n) → ℕ → Type 1 := fun C k =>
      (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index)).FullSubcategory
    (∀ (𝒞 : Type u) [Category.{v} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalCategory 𝒞],
      let L : Fin 12 → Prop :=
        ![IsGrothendieckEquivalent 𝒞 (H (A 1) 3),
          IsGrothendieckEquivalent 𝒞 (G (A 1) 1),
          IsGrothendieckEquivalent 𝒞 (G (A 2) 1),
          IsGrothendieckEquivalent 𝒞 (G (A 1) 2),
          IsGrothendieckEquivalent 𝒞 (H (A 1) 5),
          IsGrothendieckEquivalent 𝒞 (G (A 3) 1),
          IsGrothendieckEquivalent 𝒞 (G D 1),
          IsGrothendieckEquivalent 𝒞 (H (A 1) 7),
          IsGrothendieckEquivalent 𝒞 (G (A 4) 1),
          IsGrothendieckEquivalent 𝒞 (G (A 1) 4),
          IsGrothendieckEquivalent 𝒞 (H (A 1) 9),
          IsGrothendieckEquivalent 𝒞 (H (A 2) 4)]
      (∀ i j, L i → L j → i = j) ∧
      ∀ [BraidedCategory 𝒞] [RightRigidCategory 𝒞] (θ : 𝟭 𝒞 ≅ 𝟭 𝒞),
        IsPrimeModular ℂ θ → 2 ≤ rank 𝒞 → rank 𝒞 ≤ 5 → ∃! i, L i) ∧
    let M : ∀ {n : ℕ}, CartanDatum (Fin n) → ℕ → ℕ → Prop := fun C k r =>
      ∃ (_ : BraidedCategory (G C k)) (_ : RightRigidCategory (G C k))
        (θ : 𝟭 (G C k) ≅ 𝟭 (G C k)),
        quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) θ ∧ IsPrimeModular ℂ θ ∧
          rank (G C k) = r
    let M' : ∀ {n : ℕ}, CartanDatum (Fin n) → ℕ → ℕ → Prop := fun C k r =>
      ∃ (_ : BraidedCategory (G C k)) (_ : RightRigidCategory (H C k))
        (θ : 𝟭 (G C k) ≅ 𝟭 (G C k)),
        quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) θ ∧
        IsPrimeModular ℂ
          (restrictTwist (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index))
            θ) ∧
        rank (H C k) = r
    M' (A 1) 3 2 ∧ M (A 1) 1 2 ∧ IsPointed (G (A 1) 1) ∧
    M (A 2) 1 3 ∧ IsPointed (G (A 2) 1) ∧ M (A 1) 2 3 ∧
    IsWeaklyIntegral ℂ (G (A 1) 2) ∧ M' (A 1) 5 3 ∧
    M (A 3) 1 4 ∧ IsPointed (G (A 3) 1) ∧ M D 1 4 ∧ IsPointed (G D 1) ∧
    M' (A 1) 7 4 ∧
    M (A 4) 1 5 ∧ IsPointed (G (A 4) 1) ∧ M (A 1) 4 5 ∧
    IsWeaklyIntegral ℂ (G (A 1) 4) ∧ M' (A 1) 9 5 ∧ M' (A 2) 4 5 :=
  sorry

end TensorCat
