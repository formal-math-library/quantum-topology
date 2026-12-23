import Canon.Subfactor.StandardInvariant.Realisations
import Canon.Subfactor.StandardInvariant.Sanity

/-!
# Tests for the standard invariant of a subfactor as a class of λ-lattices

`Subfactor.standardInvariant N M 𝔄` is shown to hold the λ-lattice of the higher relative
commutants of every Jones tower of `N ⊆ M`, to be one full isomorphism class of standard
λ-lattices, to be inhabited for every inclusion of factors of type II₁ of finite index and empty
for the others, and to determine the index and the first relative commutant. Values: the trivial
λ-lattice for a factor in itself, the tensor λ-lattice of modulus `n` for a factor in the
`n × n` matrices over it, the torus λ-lattice for the diagonal inclusion twisted by an outer
automorphism. These are told apart; the last two have the same index.
-/

namespace Subfactor

namespace StandardInvariantRealisationsSanity

open LambdaLattice StandardInvariantSanity JonesAmplification MatrixAmplification

open scoped ENNReal

universe u v w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {𝔅 : Type v} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-! ### The class and the relation -/

/-- A λ-lattice of commuting squares on `𝔄` lies in the standard invariant of `N ⊆ M` exactly
when it is a standard invariant of `N ⊆ M` in the sense of `Subfactor.IsStandardInvariant`. -/
theorem mem_standardInvariant_iff {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄} :
    G ∈ standardInvariant N M 𝔄 ↔ IsStandardInvariant N M G :=
  Iff.rfl

/-- The source's system: for a Jones tower `T 0 ⊆ T 1 ⊆ T 2 ⊆ …` of `N ⊆ M`, the lattice of the
relative commutants `(T i)' ∩ T j`, with the Jones projections of the tower and its
conditional expectations, lies in the standard invariant of `N ⊆ M`. -/
theorem lattice_mem_standardInvariant {N M : VonNeumannAlgebra H} {B : Type (max u w)} [Ring B]
    [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (hJ : IsJonesTower N M T e tr) :
    Tower.lattice hJ ∈ standardInvariant N M _ :=
  isStandardInvariant_lattice hJ

/-- The members of the standard invariant are standard λ-lattices: `A i j` commutes with
`A k l` for `i ≤ j ≤ k ≤ l`. -/
theorem isStandard_of_mem {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    (h : G ∈ standardInvariant N M 𝔄) : G.IsStandard :=
  isStandard h

/-! ### One isomorphism class -/

/-- Any two members of the standard invariant of `N ⊆ M`, on algebras of any two universes, are
isomorphic λ-lattices of commuting squares. -/
theorem isomorphic_of_mem {N M : VonNeumannAlgebra H} {G₁ : CommutingSquareLattice 𝔄}
    {G₂ : CommutingSquareLattice 𝔅} (h₁ : G₁ ∈ standardInvariant N M 𝔄)
    (h₂ : G₂ ∈ standardInvariant N M 𝔅) : G₁.Isomorphic G₂ :=
  isomorphic h₁ h₂

/-- The standard invariant of `N ⊆ M` on `𝔄` is one full isomorphism class: it consists of the
λ-lattices of commuting squares on `𝔄` isomorphic to any one of its members. -/
theorem standardInvariant_eq_setOf_isomorphic {N M : VonNeumannAlgebra H}
    {G : CommutingSquareLattice 𝔄} (h : G ∈ standardInvariant N M 𝔄) :
    standardInvariant N M 𝔄 = {G' | G.Isomorphic G'} :=
  Set.ext fun _ => ⟨fun h' => isomorphic h h', fun h' => of_isomorphic h h'⟩

/-! ### Existence, and the standing assumption -/

/-- Every inclusion of factors of type II₁ of finite index has a standard invariant: on a
suitable algebra the class is inhabited. -/
theorem exists_standardInvariant_nonempty {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (𝔄 : Type u) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄),
      (standardInvariant N M 𝔄).Nonempty := by
  obtain ⟨𝔄, i1, i2, i3, i4, G, hG, -⟩ := exists_isStandardInvariant hN hM hNM h
  exact ⟨𝔄, i1, i2, i3, i4, G, hG⟩

/-- Outside the standing assumption there is no standard invariant: if the class is inhabited,
`N ⊆ M` is an inclusion of factors of type II₁ of finite index. -/
theorem isIIOneFactor_and_index_ne_top_of_nonempty {N M : VonNeumannAlgebra H}
    (h : (standardInvariant N M 𝔄).Nonempty) :
    N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M ≠ ⊤ :=
  isIIOneFactor_and_index_ne_top h.choose_spec

/-- An inclusion of infinite index has an empty standard invariant. -/
theorem standardInvariant_eq_empty_of_jonesIndex_eq_top {N M : VonNeumannAlgebra H}
    (h : VonNeumannAlgebra.jonesIndex N M = ⊤) : standardInvariant N M 𝔄 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ => not_isStandardInvariant_of_jonesIndex_eq_top h

/-- A concrete inclusion of factors of type II₁ with an empty standard invariant: the group von
Neumann algebra of the stabiliser of `0` in that of the group of all permutations of `ℕ`; its
index is infinite. -/
theorem standardInvariant_groupVN_stabilizer_eq_empty :
    standardInvariant (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm ℕ) 0))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) 𝔄 = ∅ :=
  Set.eq_empty_of_forall_notMem fun G => not_isStandardInvariant_groupVN_stabilizer 0 G

/-- The index is read off the standard invariant: `[M : N] = d²` for the modulus `d` of any of
its members. -/
theorem jonesIndex_eq_of_mem {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    (h : G ∈ standardInvariant N M 𝔄) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (G.modulus ^ 2) :=
  jonesIndex_eq h

/-! ### Values -/

/-- The standard invariant of a factor of type II₁ in itself is the class of the trivial
λ-lattice, on the complex numbers. -/
theorem standardInvariant_self {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    standardInvariant M M ℂ =
      {G | LambdaLattice.trivial.toCommutingSquareLattice.Isomorphic G} :=
  standardInvariant_eq_setOf_isomorphic (isStandardInvariant_trivial hM)

/-- A closed instance: the trivial λ-lattice lies in the standard invariant of the group von
Neumann algebra of the group of all permutations of `ℕ` in itself. -/
theorem trivial_mem_standardInvariant_groupVN :
    LambdaLattice.trivial.toCommutingSquareLattice ∈
      standardInvariant (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) ℂ :=
  isStandardInvariant_trivial_groupVN

/-- A closed instance of index `4`: the tensor λ-lattice of modulus `2` lies in the standard
invariant of the group von Neumann algebra of the permutations of `ℕ`, sitting diagonally in the
`2 × 2` matrices over it. -/
theorem tensorLattice_two_mem_standardInvariant_groupVN :
    (tensorLattice 2).toCommutingSquareLattice ∈
      standardInvariant
        (diagonalAlgebra (Fin 2) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))
        (matrixAlgebra (Fin 2) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))
        (TensorTower 2) :=
  isStandardInvariant_tensorLattice_groupVN 2

/-- The standard invariant of a factor `M₀` of type II₁ in the `n × n` matrices over it is the
class of the tensor λ-lattice of modulus `n`. -/
theorem standardInvariant_diagonalAlgebra_matrixAlgebra (n : ℕ) [NeZero n]
    {M₀ : VonNeumannAlgebra H} (hM₀ : M₀.IsIIOneFactor) :
    standardInvariant (diagonalAlgebra (Fin n) M₀) (matrixAlgebra (Fin n) M₀) (TensorTower n) =
      {G | (tensorLattice n).toCommutingSquareLattice.Isomorphic G} :=
  standardInvariant_eq_setOf_isomorphic (isStandardInvariant_tensorLattice n hM₀)

/-! ### The first relative commutant -/

/-- The algebra `A 0 1` of a member of the standard invariant is a copy of `N' ∩ M`: for an
irreducible inclusion it consists of the scalars. -/
theorem alg_zero_one_eq_bot_of_mem {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    (h : G ∈ standardInvariant N M 𝔄)
    (hNM : relativeCommutant N.toStarSubalgebra M.toStarSubalgebra = ⊥) : G.alg 0 1 = ⊥ :=
  alg_zero_one_eq_bot h hNM

/-! ### A diagonal inclusion twisted by an outer automorphism -/

/-- An inclusion built from a group of outer automorphisms. Let `θ` be the automorphism of the
von Neumann algebra `L(S_∞)` of the finitary permutations of `ℕ` given by conjugation with the
left translation by a shift; no power of it is inner. The torus λ-lattice, whose algebra
`A i j` is the part of the algebra of the sites `i, …, j - 1` of the tensor power of `M_2(ℂ)`
that is invariant under a circle of diagonal unitaries, lies in the standard invariant of
`{diag (x, θ x)} ⊆ M_2(L(S_∞))`. -/
theorem torusLattice_mem_standardInvariant_twisted :
    torusLattice.toCommutingSquareLattice ∈
      standardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge TensorTower.torusTop :=
  isStandardInvariant_torusLattice

/-- The standard invariant of the twisted diagonal inclusion is the class of the torus
λ-lattice. -/
theorem standardInvariant_twisted :
    standardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge TensorTower.torusTop =
      {G | torusLattice.toCommutingSquareLattice.Isomorphic G} :=
  standardInvariant_eq_setOf_isomorphic torusLattice_mem_standardInvariant_twisted

/-- The relative commutant of the twisted diagonal inclusion is commutative: in every member of
its standard invariant the elements of `A 0 1` commute with each other. -/
theorem mul_comm_of_mem_standardInvariant_twisted {G : CommutingSquareLattice 𝔄}
    (h : G ∈ standardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge 𝔄) {x y : 𝔄}
    (hx : x ∈ G.alg 0 1) (hy : y ∈ G.alg 0 1) : x * y = y * x :=
  mul_comm_of_isStandardInvariant_twisted h hx hy

/-- The tensor λ-lattice of modulus `2`, whose algebra `A 0 1` is the `2 × 2` matrices, does not
lie in the standard invariant of the twisted diagonal inclusion. -/
theorem tensorLattice_two_notMem_standardInvariant_twisted :
    (tensorLattice 2).toCommutingSquareLattice ∉
      standardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge (TensorTower 2) :=
  not_isStandardInvariant_twisted_tensorLattice

/-- Some inclusion has the torus λ-lattice in its standard invariant and not the tensor
λ-lattice of modulus `2`, though both are standard λ-lattices of modulus `2`: the twisted
diagonal inclusion. -/
theorem exists_torusLattice_mem_standardInvariant_and_notMem :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H),
      torusLattice.toCommutingSquareLattice ∈ standardInvariant N M TensorTower.torusTop ∧
        (tensorLattice 2).toCommutingSquareLattice ∉ standardInvariant N M (TensorTower 2) :=
  ⟨_, _, _, _, _, _, torusLattice_mem_standardInvariant_twisted,
    tensorLattice_two_notMem_standardInvariant_twisted⟩

/-- The standard invariant is finer than the index. The diagonal copy of `L(S_∞)` has index `4`
in the `2 × 2` matrices over `L(S_∞)` and in the twisted matrices, and the standard invariants
of the two inclusions differ. -/
theorem jonesIndex_eq_four_and_standardInvariant_ne_twisted :
    VonNeumannAlgebra.jonesIndex TwistedTower.twistedSmall TwistedTower.twistedLarge = 4 ∧
      VonNeumannAlgebra.jonesIndex TwistedTower.twistedSmall
        (matrixAlgebra (Fin 2) (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm)) = 4 ∧
      standardInvariant TwistedTower.twistedSmall
          (matrixAlgebra (Fin 2) (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm))
          (TensorTower 2) ≠
        standardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge (TensorTower 2) := by
  have hmem : (tensorLattice 2).toCommutingSquareLattice ∈
      standardInvariant TwistedTower.twistedSmall
        (matrixAlgebra (Fin 2) (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm))
        (TensorTower 2) :=
    isStandardInvariant_tensorLattice 2 GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm
  refine ⟨?_, ?_, fun h => tensorLattice_two_notMem_standardInvariant_twisted (h ▸ hmem)⟩
  · rw [jonesIndex_eq_of_mem torusLattice_mem_standardInvariant_twisted]
    show ENNReal.ofReal ((2 : ℝ) ^ 2) = 4
    norm_num
  · rw [jonesIndex_eq_of_mem hmem]
    show ENNReal.ofReal (((2 : ℕ) : ℝ) ^ 2) = 4
    norm_num

/-! ### The invariant separates -/

/-- The tensor λ-lattice of modulus `2` does not lie in the standard invariant of the group von
Neumann algebra of the permutations of `ℕ` in itself, whose index is `1` and not `4`: being a
standard λ-lattice is not enough. -/
theorem tensorLattice_two_notMem_standardInvariant_groupVN :
    (tensorLattice 2).toCommutingSquareLattice ∉
      standardInvariant (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) (TensorTower 2) :=
  not_isStandardInvariant_self_tensorLattice _

/-- Some factor has the trivial λ-lattice in its standard invariant in itself and not the tensor
λ-lattice of modulus `2`: the von Neumann algebra of the permutations of `ℕ`. -/
theorem exists_trivial_mem_standardInvariant_self_and_notMem :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H),
      LambdaLattice.trivial.toCommutingSquareLattice ∈ standardInvariant M M ℂ ∧
        (tensorLattice 2).toCommutingSquareLattice ∉ standardInvariant M M (TensorTower 2) :=
  ⟨_, _, _, _, _, trivial_mem_standardInvariant_groupVN,
    tensorLattice_two_notMem_standardInvariant_groupVN⟩

/-- The trivial λ-lattice does not lie in the standard invariant of a factor in the `n × n`
matrices over it for `n ≥ 2`, whose index is `n²` and not `1`. -/
theorem trivial_notMem_standardInvariant_matrixAlgebra {M₀ : VonNeumannAlgebra H}
    (hM₀ : ∃ τ₀, M₀.IsTrace τ₀) {n : ℕ} (hn : 2 ≤ n) :
    LambdaLattice.trivial.toCommutingSquareLattice ∉
      standardInvariant (diagonalAlgebra (Fin n) M₀) (matrixAlgebra (Fin n) M₀) ℂ :=
  not_isStandardInvariant_trivial_matrixAlgebra hM₀ hn

/-- The order of the two algebras matters: some inclusion `N ⊆ M` has the tensor λ-lattice of
modulus `2` in its standard invariant although `M` is not contained in `N`; the smaller algebra
comes first. -/
theorem exists_mem_standardInvariant_not_le :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H),
      (tensorLattice 2).toCommutingSquareLattice ∈ standardInvariant N M (TensorTower 2) ∧
        ¬ M ≤ N :=
  ⟨_, _, _, _, _, _, isStandardInvariant_tensorLattice_groupVN 2,
    not_matrixAlgebra_le_diagonalAlgebra_perm⟩

/-- The standard invariant depends on the inclusion: some inclusion has the tensor λ-lattice of
modulus `2` in its standard invariant and not that of modulus `3`, though both are standard
λ-lattices; its index is `4` and not `9`. -/
theorem exists_mem_standardInvariant_and_notMem :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H),
      (tensorLattice 2).toCommutingSquareLattice ∈ standardInvariant N M (TensorTower 2) ∧
        (tensorLattice 3).toCommutingSquareLattice ∉ standardInvariant N M (TensorTower 3) := by
  refine ⟨_, _, _, _, _, _, isStandardInvariant_tensorLattice_groupVN 2, fun h => ?_⟩
  have h1 := jonesIndex_eq h
  rw [jonesIndex_diagonalAlgebra_matrixAlgebra (Fin 2)
    GroupVonNeumann.isIIOneFactor_groupVN_perm_nat.2.2, Fintype.card_fin] at h1
  have h2 : ENNReal.ofReal ((tensorLattice 3).toCommutingSquareLattice.modulus ^ 2) = 9 := by
    show ENNReal.ofReal (((3 : ℕ) : ℝ) ^ 2) = 9
    norm_num
  rw [h2] at h1
  norm_num at h1

/-- The standard invariant is an invariant of the inclusion: conjugate inclusions have the same
standard invariant on every algebra. -/
theorem standardInvariant_eq_of_conjugate {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N M : VonNeumannAlgebra H}
    {P Q : VonNeumannAlgebra K} (hP : P.IsIIOneFactor) (hQ : Q.IsIIOneFactor) (hPQ : P ≤ Q)
    (hidx : VonNeumannAlgebra.jonesIndex P Q ≠ ⊤)
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (hθ : ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N)
    {G : CommutingSquareLattice 𝔄} (h : G ∈ standardInvariant N M 𝔄) :
    G ∈ standardInvariant P Q 𝔄 :=
  of_conjugate hP hQ hPQ hidx θ hθ h

end StandardInvariantRealisationsSanity

end Subfactor
