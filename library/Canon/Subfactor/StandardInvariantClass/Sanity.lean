import Canon.Subfactor.StandardInvariantClass
import Canon.Subfactor.StandardInvariant.Sanity
import Canon.LambdaLattice.Dual.Sanity
import Canon.LambdaLattice.TemperleyLiebJones.Sanity
import Canon.Lemmas.LambdaLattice.IndexTwoGenerated
import Canon.Subfactor.Index.Sanity
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.Subfactor.Witnesses.DualStandardInvariant

/-!
# Tests of the classes of standard invariants

* The three predicates do not depend on the standard invariants chosen.
* Isomorphic standard invariants occur only for inclusions of factors of type II₁ of finite,
  and then equal, index; conjugate inclusions have them, and so do any two factors in their
  matrices of the same size.
* A factor in itself and an irreducible inclusion of index two are Temperley–Lieb–Jones, so the
  fixed-point subfactor of index two in the group von Neumann algebra of the affine group of the
  rational line is one with Jones projections different from `1`; their projections satisfy the
  Temperley–Lieb–Jones relations with the inverse of the index as parameter.
* The factor in its two by two matrices is its own dual and is not Temperley–Lieb–Jones; the
  twisted diagonal inclusion of the same index is neither dual to it nor Temperley–Lieb–Jones.
* The basic construction has the dual standard invariant. For a crossed product by `S₃` this is
  not the invariant of the inclusion, which is thus not self-dual.
-/

namespace Subfactor.StandardInvariantClassSanity

universe u v

open LambdaLattice RelativeCommutantSanity JonesAmplification MatrixAmplification TwistedTower

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Every inclusion that has a standard invariant has one isomorphic to its own. -/
theorem refl_self {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    HaveIsomorphicStandardInvariants M M M M :=
  ⟨ℂ, ℂ, _, _, _, _, _, _, _, _, _, _, StandardInvariantSanity.isStandardInvariant_trivial hM,
    StandardInvariantSanity.isStandardInvariant_trivial hM, .refl _⟩

/-- A factor in itself and the same factor in its two by two matrices differ. -/
theorem not_self_matrix {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    ¬ HaveIsomorphicStandardInvariants M M (diagonalAlgebra (Fin 2) M)
      (matrixAlgebra (Fin 2) M) := by
  rintro ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, h⟩
  have e₁ := (StandardInvariantSanity.isomorphic_trivial h₁).modulus_eq
  have e₂ := (StandardInvariantSanity.isomorphic_tensorLattice 2 hM h₂).modulus_eq
  have e₃ := h.modulus_eq
  rw [e₁, e₂] at e₃
  change (1 : ℝ) = ((2 : ℕ) : ℝ) at e₃
  norm_num at e₃

/-- Isomorphism of standard invariants is symmetric. -/
theorem symm_of {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    (h : HaveIsomorphicStandardInvariants N M P Q) : HaveIsomorphicStandardInvariants P Q N M := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, h⟩ := h
  exact ⟨𝔅, 𝔄, j₁, j₂, j₃, j₄, i₁, i₂, i₃, i₄, G₂, G₁, h₂, h₁, h.symm⟩

/-- The standard invariant of a factor in itself is its own dual. -/
theorem dual_self {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    HaveDualStandardInvariants M M M M :=
  ⟨ℂ, ℂ, _, _, _, _, _, _, _, _, _, _, StandardInvariantSanity.isStandardInvariant_trivial hM,
    StandardInvariantSanity.isStandardInvariant_trivial hM,
    CommutingSquareLattice.DualSanity.trivial_isDual_self⟩

/-- The invariant of a factor in its matrices is not the dual of that of the factor in itself. -/
theorem not_dual_self_matrix {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    ¬ HaveDualStandardInvariants M M (diagonalAlgebra (Fin 2) M) (matrixAlgebra (Fin 2) M) := by
  rintro ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, h⟩
  have hd := CommutingSquareLattice.DualSanity.finrank_alg_eq h 0 1
  obtain ⟨φ, hφ, -⟩ := StandardInvariantSanity.isomorphic_tensorLattice 2 hM h₂
  obtain ⟨χ, hχ, -⟩ := StandardInvariantSanity.isomorphic_trivial h₁
  let a : G₂.alg 0 1 ≃ₗ[ℂ] (tensorLattice 2).toCommutingSquareLattice.alg 0 1 :=
    { toFun := fun x => ⟨φ x, (hφ 0 1 x).1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add φ _ _)
      map_smul' := fun c x => Subtype.ext (map_smul φ c _)
      invFun := fun y => ⟨φ.symm y, (hφ 0 1 _).2 (by simpa using y.2)⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply _) }
  have ha : Module.finrank ℂ (G₂.alg 0 1) = 4 := by
    rw [a.finrank_eq]
    show Module.finrank ℂ (TensorTower.loc 2 (Finset.Ico 0 1)) = 4
    rw [TensorTower.finrank_loc, Nat.card_Ico]
    norm_num
  let f : G₁.alg 1 2 →ₗ[ℂ] ℂ :=
    { toFun := fun x => χ x
      map_add' := fun x y => map_add χ _ _
      map_smul' := fun c x => map_smul χ c _ }
  have hb : Module.finrank ℂ (G₁.alg 1 2) ≤ Module.finrank ℂ ℂ :=
    LinearMap.finrank_le_finrank_of_injective (f := f)
      fun x y hxy => Subtype.ext (χ.injective hxy)
  rw [Module.finrank_self] at hb
  simp only [Nat.reduceAdd] at hd
  omega

/-- A factor in itself is Temperley–Lieb–Jones. -/
theorem isTemperleyLiebJones_self {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    IsTemperleyLiebJones M M :=
  ⟨ℂ, _, _, _, _, _, StandardInvariantSanity.isStandardInvariant_trivial hM,
    CommutingSquareLattice.TemperleyLiebJonesSanity.trivial_isTemperleyLiebJones⟩

/-- A factor in its two by two matrices is not Temperley–Lieb–Jones. -/
theorem not_isTemperleyLiebJones_matrix {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    ¬ IsTemperleyLiebJones (diagonalAlgebra (Fin 2) M) (matrixAlgebra (Fin 2) M) := by
  rintro ⟨𝔄, i₁, i₂, i₃, i₄, G, h, hG⟩
  exact CommutingSquareLattice.TemperleyLiebJonesSanity.tensor_not_isTemperleyLiebJones
    (CommutingSquareLattice.TemperleyLiebJonesSanity.of_isomorphic
      (StandardInvariantSanity.isomorphic_tensorLattice 2 hM h) hG)

/-- There are factors of type II₁ to which these tests apply. -/
theorem exists_isTemperleyLiebJones :
    IsTemperleyLiebJones (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) :=
  isTemperleyLiebJones_self GroupVonNeumann.isIIOneFactor_groupVN_perm_nat

/-- Every inclusion of factors of type II₁ of finite index is related to itself. -/
theorem refl_of_isIIOneFactor {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    HaveIsomorphicStandardInvariants N M N M := by
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG, -⟩ :=
    StandardInvariantSanity.exists_isStandardInvariant hN hM hNM h
  obtain ⟨𝔅, j₁, j₂, j₃, j₄, G', hG', -⟩ := StandardInvariantSanity.exists_isStandardInvariant_type hG
  exact ⟨𝔅, 𝔅, j₁, j₂, j₃, j₄, j₁, j₂, j₃, j₄, G', G', hG', hG', .refl _⟩

/-- The relation is transitive. -/
theorem trans_of {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K} {R S : VonNeumannAlgebra L}
    (h : HaveIsomorphicStandardInvariants N M P Q)
    (h' : HaveIsomorphicStandardInvariants P Q R S) :
    HaveIsomorphicStandardInvariants N M R S := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, e⟩ := h
  obtain ⟨ℭ, 𝔇, k₁, k₂, k₃, k₄, l₁, l₂, l₃, l₄, G₃, G₄, h₃, h₄, e'⟩ := h'
  exact ⟨𝔄, 𝔇, i₁, i₂, i₃, i₄, l₁, l₂, l₃, l₄, G₁, G₄, h₁, h₄,
    e.trans ((StandardInvariantSanity.isomorphic h₂ h₃).trans e')⟩

/-- Two inclusions of the same index, the factor in its matrices and the twisted diagonal one,
have different standard invariants. -/
theorem not_matrix_twisted {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    ¬ HaveIsomorphicStandardInvariants (diagonalAlgebra (Fin 2) M) (matrixAlgebra (Fin 2) M)
      twistedSmall twistedLarge := by
  rintro ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, h⟩
  exact StandardInvariantSanity.not_isStandardInvariant_twisted_tensorLattice
    (StandardInvariantSanity.of_isomorphic h₂
      (h.symm.trans (StandardInvariantSanity.isomorphic_tensorLattice 2 hM h₁)))

/-- The standard invariant of a factor in its matrices is its own dual. -/
theorem dual_matrix {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    HaveDualStandardInvariants (diagonalAlgebra (Fin 2) M) (matrixAlgebra (Fin 2) M)
      (diagonalAlgebra (Fin 2) M) (matrixAlgebra (Fin 2) M) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    StandardInvariantSanity.isStandardInvariant_tensorLattice 2 hM,
    StandardInvariantSanity.isStandardInvariant_tensorLattice 2 hM,
    CommutingSquareLattice.DualSanity.tensorLattice_isDual_self 2⟩

/-- Equal index does not make two standard invariants dual: the twisted diagonal inclusion has a
commutative relative commutant, the basic construction of a factor in its matrices has not. -/
theorem not_dual_matrix_twisted {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    ¬ HaveDualStandardInvariants (diagonalAlgebra (Fin 2) M) (matrixAlgebra (Fin 2) M)
      twistedSmall twistedLarge := by
  rintro ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, ψ, -, hmem, hsurj, -⟩
  obtain ⟨φ, hφ, -⟩ := StandardInvariantSanity.isomorphic_tensorLattice 2 hM h₁
  have hu : ∀ k l : Fin 2, ∃ x ∈ G₂.alg 0 1, φ (ψ x) = TensorTower.siteUnit 1 k l := by
    intro k l
    have h : φ.symm (TensorTower.siteUnit 1 k l) ∈ G₁.alg (0 + 1) (1 + 1) := by
      rw [hφ (0 + 1) (1 + 1), φ.apply_symm_apply]
      exact TensorTower.loc_mono (by simp) (TensorTower.siteUnit_mem_loc 1 k l)
    obtain ⟨x, hx⟩ := hsurj 0 1 _ h
    exact ⟨x, (hmem 0 1 x).2 (hx ▸ h), by rw [hx, φ.apply_symm_apply]⟩
  obtain ⟨x, hx, ex⟩ := hu 0 1
  obtain ⟨y, hy, ey⟩ := hu 1 0
  have h := congrArg (fun z => φ (ψ z))
    (StandardInvariantSanity.mul_comm_of_isStandardInvariant_twisted h₂ hx hy)
  simp only [map_mul, ex, ey, TensorTower.siteUnit_mul_siteUnit_same] at h
  have h' := congrArg (fun z => TensorTower.siteUnit (n := 2) 1 0 0 * z) h
  simp only [TensorTower.siteUnit_mul_siteUnit_same] at h'
  rw [TensorTower.siteUnit_mul_siteUnit_of_ne 1 (by decide)] at h'
  exact TensorTower.siteUnit_ne_zero 1 0 0 h'

/-- The twisted diagonal inclusion is not Temperley–Lieb–Jones, though its relative commutant is
commutative. -/
theorem not_isTemperleyLiebJones_twisted :
    ¬ IsTemperleyLiebJones twistedSmall twistedLarge := by
  rintro ⟨𝔄, i₁, i₂, i₃, i₄, G, h, hG⟩
  have hT := CommutingSquareLattice.TemperleyLiebJonesSanity.of_isomorphic
    (StandardInvariantSanity.isomorphic_torusLattice h) hG
  have hp : TensorTower.siteUnit (n := 2) 0 1 1 ∈ TensorTower.torus 0 1 :=
    TensorTower.mem_torus.2 ⟨TensorTower.loc_mono (by simp) (TensorTower.siteUnit_mem_loc 0 1 1),
      by simp [TensorTower.charge]⟩
  have hb : (⟨_, TensorTower.torus_le_torusTop 0 1 hp⟩ : TensorTower.torusTop) ∈
      (⊥ : StarSubalgebra ℂ TensorTower.torusTop) := by
    rw [← CommutingSquareLattice.TemperleyLiebJonesSanity.alg_succ_eq_bot hT 0]
    exact hp
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 hb
  have hval : algebraMap ℂ (TensorTower 2) c = TensorTower.siteUnit 0 1 1 :=
    congrArg Subtype.val hc
  have h0 := congrArg (fun z => TensorTower.siteUnit (n := 2) 0 0 0 * z) hval
  rw [TensorTower.siteUnit_mul_siteUnit_of_ne 0 (by decide), Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one] at h0
  have hc0 : c = 0 := (smul_eq_zero.1 h0).resolve_right (TensorTower.siteUnit_ne_zero 0 0 0)
  rw [hc0, map_zero] at hval
  exact TensorTower.siteUnit_ne_zero 0 1 1 hval.symm

/-- An algebra that is not a factor of type II₁ has no standard invariant, Temperley–Lieb–Jones
or other. -/
theorem not_isTemperleyLiebJones_scalarOperators :
    ¬ IsTemperleyLiebJones (VonNeumannAlgebra.scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (VonNeumannAlgebra.scalarOperators (EuclideanSpace ℂ (Fin 2))) := by
  rintro ⟨𝔄, i₁, i₂, i₃, i₄, G, h, -⟩
  exact (StandardInvariantSanity.isIIOneFactor_and_index_ne_top h).1.2.1
    (FiniteDimensional.finiteDimensional_submodule
      (VonNeumannAlgebra.scalarOperators
        (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra.toSubalgebra.toSubmodule)

/-- The index does not determine the relation. -/
theorem exists_same_index_not_isomorphic :
    ∃ (H K : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra H) (P Q : VonNeumannAlgebra K) (𝔄 𝔅 : Type) (_ : Ring 𝔄)
      (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄) (_ : Ring 𝔅) (_ : StarRing 𝔅)
      (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅) (G₁ : CommutingSquareLattice 𝔄)
      (G₂ : CommutingSquareLattice 𝔅),
      IsStandardInvariant N M G₁ ∧ IsStandardInvariant P Q G₂ ∧ G₁.modulus = G₂.modulus ∧
        ¬ HaveIsomorphicStandardInvariants N M P Q :=
  ⟨_, _, _, _, _, _, _, _, _, _, twistedSmall, twistedLarge, _, _, _, _, _, _, _, _, _, _, _, _,
    StandardInvariantSanity.isStandardInvariant_tensorLattice_groupVN 2,
    StandardInvariantSanity.isStandardInvariant_torusLattice, rfl,
    not_matrix_twisted GroupVonNeumann.isIIOneFactor_groupVN_perm_nat⟩

/-- The index does not determine the relation. -/
theorem exists_same_index_not_dual :
    ∃ (H K : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra H) (P Q : VonNeumannAlgebra K) (𝔄 𝔅 : Type) (_ : Ring 𝔄)
      (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄) (_ : Ring 𝔅) (_ : StarRing 𝔅)
      (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅) (G₁ : CommutingSquareLattice 𝔄)
      (G₂ : CommutingSquareLattice 𝔅),
      IsStandardInvariant N M G₁ ∧ IsStandardInvariant P Q G₂ ∧ G₁.modulus = G₂.modulus ∧
        ¬ HaveDualStandardInvariants N M P Q :=
  ⟨_, _, _, _, _, _, _, _, _, _, twistedSmall, twistedLarge, _, _, _, _, _, _, _, _, _, _, _, _,
    StandardInvariantSanity.isStandardInvariant_tensorLattice_groupVN 2,
    StandardInvariantSanity.isStandardInvariant_torusLattice, rfl,
    not_dual_matrix_twisted GroupVonNeumann.isIIOneFactor_groupVN_perm_nat⟩

/-- A commutative relative commutant does not make a standard invariant Temperley–Lieb–Jones. -/
theorem exists_commutative_not_isTemperleyLiebJones :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄)
      (_ : StarModule ℂ 𝔄) (G : CommutingSquareLattice 𝔄),
      IsStandardInvariant N M G ∧ (∀ x ∈ G.alg 0 1, ∀ y ∈ G.alg 0 1, x * y = y * x) ∧
        ¬ IsTemperleyLiebJones N M :=
  ⟨_, _, _, _, twistedSmall, twistedLarge, _, _, _, _, _, _,
    StandardInvariantSanity.isStandardInvariant_torusLattice,
    fun _ hx _ hy => StandardInvariantSanity.mul_comm_of_isStandardInvariant_twisted
      StandardInvariantSanity.isStandardInvariant_torusLattice hx hy,
    not_isTemperleyLiebJones_twisted⟩

/-- The predicate is false outside factors of type II₁. -/
theorem exists_not_isIIOneFactor_not_isTemperleyLiebJones :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), ¬ N.IsIIOneFactor ∧ ¬ IsTemperleyLiebJones N M :=
  ⟨_, inferInstance, inferInstance, inferInstance, _, _, fun h => h.2.1
    (FiniteDimensional.finiteDimensional_submodule
      (VonNeumannAlgebra.scalarOperators
        (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra.toSubalgebra.toSubmodule),
    not_isTemperleyLiebJones_scalarOperators⟩

/-- **The choice of standard invariant does not matter for being Temperley–Lieb–Jones**: the
inclusion is one exactly when any given standard invariant of it is one. -/
theorem isTemperleyLiebJones_iff {N M : VonNeumannAlgebra H} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄}
    (hG : IsStandardInvariant N M G) :
    IsTemperleyLiebJones N M ↔ G.IsTemperleyLiebJones := by
  constructor
  · rintro ⟨𝔅, j₁, j₂, j₃, j₄, G', hG', h⟩
    exact CommutingSquareLattice.TemperleyLiebJonesSanity.of_isomorphic
      (StandardInvariantSanity.isomorphic hG' hG) h
  · intro h
    obtain ⟨𝔅, j₁, j₂, j₃, j₄, G', hG', e⟩ :=
      StandardInvariantSanity.exists_isStandardInvariant_type hG
    exact ⟨𝔅, j₁, j₂, j₃, j₄, G', hG',
      CommutingSquareLattice.TemperleyLiebJonesSanity.of_isomorphic e h⟩

/-- The standard invariant of a Temperley–Lieb–Jones inclusion is generated by projections
`e 1, e 2, …` with the Temperley–Lieb–Jones relations for `λ = [M : N]⁻¹`. -/
theorem exists_relations_of_isTemperleyLiebJones {N M : VonNeumannAlgebra H}
    (h : IsTemperleyLiebJones N M) :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (G : CommutingSquareLattice 𝔄) (d : ℝ), IsStandardInvariant N M G ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (d ^ 2) ∧
        (∀ j, G.alg 0 j = StarAlgebra.adjoin ℂ {x | ∃ k, 0 < k ∧ k < j ∧ x = G.e k}) ∧
        (∀ j, 1 ≤ j → IsStarProjection (G.e j) ∧
          G.e j * G.e (j + 1) * G.e j = ((d : ℂ)⁻¹ ^ 2) • G.e j ∧
          G.e (j + 1) * G.e j * G.e (j + 1) = ((d : ℂ)⁻¹ ^ 2) • G.e (j + 1)) ∧
        ∀ i j, 1 ≤ i → i + 2 ≤ j → G.e i * G.e j = G.e j * G.e i := by
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG, hT⟩ := h
  exact ⟨𝔄, i₁, i₂, i₃, i₄, G, G.modulus, hG, StandardInvariantSanity.jonesIndex_eq hG,
    fun j => hT 0 j, fun j hj => ⟨G.e_isStarProjection j hj, G.e_mul_e_succ_mul_e j hj,
      G.e_succ_mul_e_mul_e_succ j hj⟩, G.e_mul_comm⟩

/-- **An irreducible inclusion of index two is Temperley–Lieb–Jones.** -/
theorem isTemperleyLiebJones_of_jonesIndex_eq_two {N M : VonNeumannAlgebra H}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h2 : VonNeumannAlgebra.jonesIndex N M = 2)
    (hirr : relativeCommutant N.toStarSubalgebra M.toStarSubalgebra = ⊥) :
    IsTemperleyLiebJones N M := by
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG, -, hd⟩ :=
    StandardInvariantSanity.exists_isStandardInvariant hN hM hNM (by rw [h2]; norm_num)
  refine (isTemperleyLiebJones_iff hG).2
    (G.isTemperleyLiebJones_of_modulus_sq_eq_two ?_
      (StandardInvariantSanity.alg_zero_one_eq_bot hG hirr))
  rw [h2] at hd
  have := congrArg ENNReal.toReal hd
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at this
  simpa using this.symm

/-- **A nontrivial example**: the fixed-point subfactor of index two in the group von Neumann
algebra of the affine group of the rational line is Temperley–Lieb–Jones. -/
theorem isTemperleyLiebJones_fixedVN_posAffine :
    IsTemperleyLiebJones (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine)
        (GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) ∧
      VonNeumannAlgebra.jonesIndex (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine)
        (GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) = 2 := by
  obtain ⟨hN, hM, h2⟩ := VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN_posAffine
  refine ⟨isTemperleyLiebJones_of_jonesIndex_eq_two hN hM (GroupVonNeumann.fixedVN_le _) h2 ?_,
    h2⟩
  obtain ⟨u, -, -, -, -, hu⟩ := GroupVonNeumann.exists_unit_comap_fixedVN_posAffine
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [mem_relativeCommutant_iff] at hx
  obtain ⟨c, hc⟩ := hu ⟨x, hx.1⟩ fun n hn => Subtype.ext (hx.2 n hn).symm
  exact StarSubalgebra.mem_bot.2 ⟨c, by
    rw [Algebra.algebraMap_eq_smul_one]; exact (congrArg Subtype.val hc).symm⟩

/-- Duality of λ-lattices respects isomorphism on both sides. -/
theorem isDual_of_isomorphic {𝔄 𝔅 𝔄' 𝔅' : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] [Ring 𝔄'] [StarRing 𝔄']
    [Algebra ℂ 𝔄'] [StarModule ℂ 𝔄'] [Ring 𝔅'] [StarRing 𝔅'] [Algebra ℂ 𝔅'] [StarModule ℂ 𝔅']
    {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    {K₁ : CommutingSquareLattice 𝔄'} {K₂ : CommutingSquareLattice 𝔅'}
    (h₁ : L.Isomorphic K₁) (h₂ : L'.Isomorphic K₂) (h : L.IsDual L') : K₁.IsDual K₂ := by
  obtain ⟨φ, hφ, hφe, hφR, hφL⟩ := h₁
  obtain ⟨χ, hχ, hχe, hχR, hχL⟩ := h₂
  obtain ⟨ψ, hψ, hmem, hsurj, he, hR, hL⟩ := h
  refine ⟨((φ : 𝔄 →⋆ₐ[ℂ] 𝔄').comp ψ).comp (χ.symm : 𝔅' →⋆ₐ[ℂ] 𝔅),
    fun x y hxy => χ.symm.injective (hψ (φ.injective hxy)), fun i j x => ?_, fun i j y hy => ?_,
    fun j hj => ?_, fun i j x y hxy => ?_, fun i j x y hxy => ?_⟩
  · show x ∈ K₂.alg i j ↔ φ (ψ (χ.symm x)) ∈ K₁.alg (i + 1) (j + 1)
    rw [← hφ, ← hmem, hχ, χ.apply_symm_apply]
  · obtain ⟨x, hx⟩ := hsurj i j (φ.symm y) (by rw [hφ, φ.apply_symm_apply]; exact hy)
    exact ⟨χ x, show φ (ψ (χ.symm (χ x))) = y by
      rw [χ.symm_apply_apply, hx, φ.apply_symm_apply]⟩
  · show φ (ψ (χ.symm (K₂.e j))) = K₁.e (j + 1)
    rw [← hχe, χ.symm_apply_apply, he j hj, hφe]
  · change φ (ψ (χ.symm x)) = y at hxy
    have hx : χ.symm x ∈ L'.alg i (j + 1) := by rw [hχ, χ.apply_symm_apply]; exact x.2
    have hy : φ.symm y ∈ L.alg (i + 1) (j + 1 + 1) := by
      rw [hφ, φ.apply_symm_apply]; exact y.2
    show φ (ψ (χ.symm (K₂.condR i j x))) = K₁.condR (i + 1) (j + 1) y
    rw [← hχR i j ⟨_, hx⟩ x (χ.apply_symm_apply _), χ.symm_apply_apply,
      hR i j ⟨_, hx⟩ ⟨_, hy⟩ ((φ.symm_apply_apply _).symm.trans (congrArg φ.symm hxy)),
      hφR (i + 1) (j + 1) ⟨_, hy⟩ y (φ.apply_symm_apply _)]
  · change φ (ψ (χ.symm x)) = y at hxy
    have hx : χ.symm x ∈ L'.alg i j := by rw [hχ, χ.apply_symm_apply]; exact x.2
    have hy : φ.symm y ∈ L.alg (i + 1) (j + 1) := by rw [hφ, φ.apply_symm_apply]; exact y.2
    show φ (ψ (χ.symm (K₂.condL i j x))) = K₁.condL (i + 1) (j + 1) y
    rw [← hχL i j ⟨_, hx⟩ x (χ.apply_symm_apply _), χ.symm_apply_apply,
      hL i j ⟨_, hx⟩ ⟨_, hy⟩ ((φ.symm_apply_apply _).symm.trans (congrArg φ.symm hxy)),
      hφL (i + 1) (j + 1) ⟨_, hy⟩ y (φ.apply_symm_apply _)]

/-- **The choice of standard invariants does not matter for duality**: with any given standard
invariants of the two inclusions, the second inclusion has the dual standard invariant exactly
when its lattice is the dual of the first, one step up in the tower. -/
theorem haveDualStandardInvariants_iff {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] [Ring 𝔅] [StarRing 𝔅]
    [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {G₁ : CommutingSquareLattice 𝔄}
    {G₂ : CommutingSquareLattice 𝔅} (h₁ : IsStandardInvariant N M G₁)
    (h₂ : IsStandardInvariant P Q G₂) :
    HaveDualStandardInvariants N M P Q ↔ G₁.IsDual G₂ := by
  constructor
  · rintro ⟨𝔄', 𝔅', i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, L, L', hL, hL', h⟩
    exact isDual_of_isomorphic (StandardInvariantSanity.isomorphic hL h₁)
      (StandardInvariantSanity.isomorphic hL' h₂) h
  · intro h
    obtain ⟨𝔄', i₁, i₂, i₃, i₄, L, hL, e⟩ :=
      StandardInvariantSanity.exists_isStandardInvariant_type h₁
    obtain ⟨𝔅', j₁, j₂, j₃, j₄, L', hL', e'⟩ :=
      StandardInvariantSanity.exists_isStandardInvariant_type h₂
    exact ⟨𝔄', 𝔅', i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, L, L', hL, hL', isDual_of_isomorphic e e' h⟩

/-- The source's setting: the relation holds only between inclusions of factors of type II₁ of
finite index, and then the two indices are equal. -/
theorem isIIOneFactor_and_jonesIndex_eq {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    (h : HaveIsomorphicStandardInvariants N M P Q) :
    (N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M) ∧ (P.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ P ≤ Q) ∧
      VonNeumannAlgebra.jonesIndex N M ≠ ⊤ ∧
        VonNeumannAlgebra.jonesIndex N M = VonNeumannAlgebra.jonesIndex P Q := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, e⟩ := h
  obtain ⟨hN, hM, hNM, hfin⟩ := StandardInvariantSanity.isIIOneFactor_and_index_ne_top h₁
  obtain ⟨hP, hQ, hPQ, -⟩ := StandardInvariantSanity.isIIOneFactor_and_index_ne_top h₂
  refine ⟨⟨hN, hM, hNM⟩, ⟨hP, hQ, hPQ⟩, hfin, ?_⟩
  rw [StandardInvariantSanity.jonesIndex_eq h₁, StandardInvariantSanity.jonesIndex_eq h₂,
    e.modulus_eq]

/-- Invariance: inclusions of finite index that an isomorphism of the larger factors carries into
one another have isomorphic standard invariants. -/
theorem of_conjugate {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (hθ : ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N)
    (h : HaveIsomorphicStandardInvariants N M N M)
    (h' : HaveIsomorphicStandardInvariants P Q P Q) :
    HaveIsomorphicStandardInvariants N M P Q := by
  obtain ⟨𝔄, -, i₁, i₂, i₃, i₄, -, -, -, -, G₁, -, h₁, -, -⟩ := h
  obtain ⟨𝔅, -, j₁, j₂, j₃, j₄, -, -, -, -, G₂, -, h₂, -, -⟩ := h'
  exact ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂,
    StandardInvariantSanity.isomorphic_of_conjugate θ hθ h₁ h₂⟩

/-- Different factors, on different spaces, in their `n` by `n` matrices have isomorphic standard
invariants: the standard invariant forgets the factor. -/
theorem matrix_matrix (n : ℕ) [NeZero n] {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor)
    {Q : VonNeumannAlgebra K} (hQ : Q.IsIIOneFactor) :
    HaveIsomorphicStandardInvariants (diagonalAlgebra (Fin n) M) (matrixAlgebra (Fin n) M)
      (diagonalAlgebra (Fin n) Q) (matrixAlgebra (Fin n) Q) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    StandardInvariantSanity.isStandardInvariant_tensorLattice n hM,
    StandardInvariantSanity.isStandardInvariant_tensorLattice n hQ, .refl _⟩

/-- Both inclusions must have a standard invariant: a factor in itself is not related to the
scalar operators on a plane in themselves, which are no factors of type II₁. -/
theorem exists_isStandardInvariant_not_isomorphic :
    ∃ (H K : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra H) (P Q : VonNeumannAlgebra K) (𝔄 : Type) (_ : Ring 𝔄)
      (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄) (G : CommutingSquareLattice 𝔄),
      IsStandardInvariant N M G ∧ ¬ HaveIsomorphicStandardInvariants N M P Q := by
  refine ⟨_, EuclideanSpace ℂ (Fin 2), _, _, _, _, _, _, _, _,
    VonNeumannAlgebra.scalarOperators (EuclideanSpace ℂ (Fin 2)),
    VonNeumannAlgebra.scalarOperators (EuclideanSpace ℂ (Fin 2)), _, _, _, _, _, _,
    StandardInvariantSanity.isStandardInvariant_trivial_groupVN, fun h => ?_⟩
  exact (isIIOneFactor_and_jonesIndex_eq h).2.1.1.2.1
    (FiniteDimensional.finiteDimensional_submodule
      (VonNeumannAlgebra.scalarOperators
        (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra.toSubalgebra.toSubmodule)

/-- **The basic construction has the dual standard invariant**: it is an inclusion `M ⊆ M₁` of
the same index, generated by `M` and the Jones projection of `N ⊆ M`. -/
theorem exists_basicConstruction_dual {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (M₁ : VonNeumannAlgebra H) (p : H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      M₁.IsIIOneFactor ∧ M ≤ M₁ ∧
        VonNeumannAlgebra.jonesIndex M M₁ = VonNeumannAlgebra.jonesIndex N M ∧
        IsJonesProjection N.toStarSubalgebra M.toStarSubalgebra p tr ∧
        StarAlgebra.adjoin ℂ ((M.toStarSubalgebra : Set (H →L[ℂ] H)) ∪ {p}) =
          M₁.toStarSubalgebra ∧
        HaveDualStandardInvariants N M M M₁ :=
  exists_haveDualStandardInvariants_basicConstruction hN hM hNM h

/-- Inclusions with dual standard invariants have the same index. -/
theorem jonesIndex_eq_of_dual {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    (h : HaveDualStandardInvariants N M P Q) :
    VonNeumannAlgebra.jonesIndex N M = VonNeumannAlgebra.jonesIndex P Q := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, hd⟩ := h
  rw [StandardInvariantSanity.jonesIndex_eq h₁, StandardInvariantSanity.jonesIndex_eq h₂,
    hd.modulus_eq]

/-- The source's setting: duality holds only between inclusions of factors of type II₁ of finite
index. -/
theorem isIIOneFactor_of_dual {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    (h : HaveDualStandardInvariants N M P Q) :
    (N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M ≠ ⊤) ∧
      (P.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ P ≤ Q ∧ VonNeumannAlgebra.jonesIndex P Q ≠ ⊤) := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, -⟩ := h
  exact ⟨StandardInvariantSanity.isIIOneFactor_and_index_ne_top h₁,
    StandardInvariantSanity.isIIOneFactor_and_index_ne_top h₂⟩

/-- All inclusions dual to one inclusion have isomorphic standard invariants. -/
theorem isomorphic_of_dual_dual {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    {R S : VonNeumannAlgebra L} (h : HaveDualStandardInvariants N M P Q)
    (h' : HaveDualStandardInvariants N M R S) : HaveIsomorphicStandardInvariants P Q R S := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, h₁, h₂, hd⟩ := h
  obtain ⟨ℭ, 𝔇, k₁, k₂, k₃, k₄, l₁, l₂, l₃, l₄, G₃, G₄, h₃, h₄, hd'⟩ := h'
  exact ⟨𝔅, 𝔇, j₁, j₂, j₃, j₄, l₁, l₂, l₃, l₄, G₂, G₄, h₂, h₄,
    hd.isomorphic (hd'.congr (StandardInvariantSanity.isomorphic h₃ h₁) (.refl _))⟩

/-- **Dual standard invariants that are not isomorphic.** An inclusion `N ⊆ M` of index six, a
crossed product by `S₃`, and its basic construction `M ⊆ M₁`: each has the dual standard
invariant of the other, and they do not have isomorphic ones. -/
theorem exists_dual_not_isomorphic :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M M₁ : VonNeumannAlgebra H), VonNeumannAlgebra.jonesIndex N M = 6 ∧
        HaveDualStandardInvariants N M M M₁ ∧ HaveDualStandardInvariants M M₁ N M ∧
        ¬ HaveIsomorphicStandardInvariants N M M M₁ ∧
        ¬ HaveDualStandardInvariants N M N M :=
  exists_haveDualStandardInvariants_not_haveIsomorphicStandardInvariants

/-- An inclusion with a standard invariant need not be dual to itself. -/
theorem exists_isStandardInvariant_not_dual_self :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄)
      (_ : StarModule ℂ 𝔄) (G : CommutingSquareLattice 𝔄),
      IsStandardInvariant N M G ∧ ¬ HaveDualStandardInvariants N M N M := by
  obtain ⟨H, k₁, k₂, k₃, N, M, M₁, -, ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, -, -⟩, -,
    -, hn⟩ := exists_dual_not_isomorphic
  exact ⟨H, k₁, k₂, k₃, N, M, 𝔄, i₁, i₂, i₃, i₄, G, hG, hn⟩

end Subfactor.StandardInvariantClassSanity
