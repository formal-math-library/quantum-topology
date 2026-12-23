import Canon.LambdaLattice.Dual
import Canon.Subfactor.Witnesses.RelativeCommutantLattice

/-!
# The lattice of the tower one step up is the dual lattice

For a Jones tower `T 0 ⊆ T 1 ⊆ ⋯` with projections `e` of an inclusion `N ⊆ M`, the tower
`T 1 ⊆ T 2 ⊆ ⋯` with the projections `e 2, e 3, …` is the Jones tower of the basic construction
`M ⊆ M₁`. Its lattice of relative commutants is the dual of that of the tower `T`: the algebra
`(T' i)' ∩ T' j` is `(T (i + 1))' ∩ T (j + 1)`, and the Jones projections and both expectations
are those of `T` one step up.
-/

namespace Subfactor

namespace Tower

universe u v w

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T T' : ℕ → StarSubalgebra ℂ B} {e e' : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- The inclusion of a star-subalgebra in a larger one does not change the element. -/
private theorem coe_inclusion {S₁ S₂ : StarSubalgebra ℂ B} (hle : S₁ ≤ S₂) (x : S₁) :
    ((StarSubalgebra.inclusion hle x : S₂) : B) = x :=
  rfl

/-- **The lattice of the tower one step up is the dual lattice.** If `T, e` is a Jones tower and
`T' j = T (j + 1)`, `e' j = e (j + 1)` for `j ≥ 1` is one too, for the same trace, then the
lattice of relative commutants of `T'` is the dual of that of `T`. -/
theorem isDual_lattice (hJ : IsJonesTower N M T e tr) (hJ' : IsJonesTower P Q T' e' tr)
    (hT : ∀ j, T' j = T (j + 1)) (he : ∀ j, 1 ≤ j → e' j = e (j + 1)) :
    (lattice hJ).IsDual (lattice hJ') := by
  have h := hJ.isAlgebraic
  have h' := hJ'.isAlgebraic
  have hle : relativeCommutantUnion T' ≤ relativeCommutantUnion T := iSup_le fun j => by
    rw [hT, hT]
    exact relativeCommutant_le_iSup h 1 (j + 1)
  have hι : ∀ x : relativeCommutantUnion T',
      ((StarSubalgebra.inclusion hle x : relativeCommutantUnion T) : B) = x := coe_inclusion hle
  refine ⟨StarSubalgebra.inclusion hle, StarSubalgebra.inclusion_injective hle,
    fun i j x => ?_, fun i j y hy => ?_, fun j hj => ?_, fun i j x y hxy => ?_,
    fun i j x y hxy => ?_⟩
  · rw [mem_lattice_alg, mem_lattice_alg, hι, hT, hT]
  · have hy' : (y : B) ∈ relativeCommutant (T' i) (T' j) := by
      rw [hT, hT]
      exact (mem_lattice_alg hJ).1 hy
    exact ⟨⟨y, relativeCommutant_le_iSup h' i j hy'⟩, Subtype.ext rfl⟩
  · apply Subtype.ext
    rw [hι, lattice_e, lattice_e]
    exact he j hj
  · apply Subtype.ext
    have hxy' : ((x : relativeCommutantUnion T') : B) = (y : relativeCommutantUnion T) :=
      (hι x).symm.trans (congrArg Subtype.val hxy)
    rw [hι]
    refine h.eq_of_tr_mul_eq (k := j + 1) ?_ ?_ fun z hz => ?_
    · rw [← hT]
      exact mem_of_mem_relativeCommutant ((mem_lattice_alg hJ').1 ((lattice hJ').condR i j x).2)
    · exact mem_of_mem_relativeCommutant
        ((mem_lattice_alg hJ).1 ((lattice hJ).condR (i + 1) (j + 1) y).2)
    · rw [tr_lattice_condR_mul hJ' i j x ((hT j).symm ▸ hz : z ∈ T' j),
        tr_lattice_condR_mul hJ (i + 1) (j + 1) y hz, hxy']
  · apply Subtype.ext
    have hxy' : ((x : relativeCommutantUnion T') : B) = (y : relativeCommutantUnion T) :=
      (hι x).symm.trans (congrArg Subtype.val hxy)
    rw [hι]
    obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h' i
    have hab' : IsBasisPairAt T e (i + 1) a b :=
      ⟨fun k => hT (i + 1) ▸ hab.1 k, fun k => hT (i + 1) ▸ hab.2.1 k,
        by rw [← he (i + 1) (Nat.le_add_left 1 i)]; exact hab.2.2⟩
    rw [lattice_condL hJ' hab j x, lattice_condL hJ hab' (j + 1) y, hxy', he 1 le_rfl, h.tr_e 1]

end Tower

end Subfactor
