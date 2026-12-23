import Canon.Skein.Representation.SmallSurface

noncomputable section

open Set Topology

namespace Skein.SmallSurfaceWidening.NegCurveTrace

/-- Two reals give the same point of `ℝ/ℤ` exactly when they differ by an integer.
See more: Takenov, Representations of the Kauffman skein algebra of small surfaces, §4.1, pdf p. 5.

Catalogue: qt-not-notation-t-i-tr-r-x-i. -/
theorem coe_eq_coe_iff {a b : ℝ} :
    ((a : UnitAddCircle) = (b : UnitAddCircle)) ↔ ∃ n : ℤ, (n : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]

/-- The corner of the square torus is not its only point: `(½, 0)` is another.
See more: Takenov, Representations of the Kauffman skein algebra of small surfaces, §4.1, pdf p. 5.

Catalogue: qt-not-notation-t-i-tr-r-x-i. -/
theorem squareTorusMk_half_ne_corner : squareTorusMk (1 / 2) 0 ≠ squareTorusMk 0 0 := by
  intro h
  obtain ⟨n, hn⟩ := coe_eq_coe_iff.1 (congrArg Prod.fst h)
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- The one-puncture torus `S_{1,1}` (the module's `PuncturedSquareTorus`) is not compact: else
the corner would be an open point of the connected torus.
See more: Takenov, Representations of the Kauffman skein algebra of small surfaces, §4.1, pdf p. 5.

Catalogue: qt-not-notation-t-i-tr-r-x-i. -/
theorem not_compactSpace_puncturedSquareTorus : ¬CompactSpace PuncturedSquareTorus := by
  intro hK
  have hcl : IsClosed ({squareTorusMk 0 0}ᶜ : Set (UnitAddCircle × UnitAddCircle)) := by
    have h := (isCompact_range
      (continuous_subtype_val (p := fun p => p ≠ squareTorusMk 0 0))).isClosed
    rw [Subtype.range_coe_subtype] at h
    exact h
  have hcc : IsClopen ({squareTorusMk 0 0} : Set (UnitAddCircle × UnitAddCircle)) :=
    ⟨isClosed_singleton, isClosed_compl_iff.1 hcl⟩
  rcases isClopen_iff.1 hcc with h0 | h1
  · exact singleton_ne_empty _ h0
  · have hm : squareTorusMk (1 / 2) 0 ∈ ({squareTorusMk 0 0} : Set _) := h1 ▸ mem_univ _
    exact squareTorusMk_half_ne_corner hm

/-- The trace of a loop at the character of a representation `ρ` of the fundamental group: the
trace of `ρ` at the loop, based through a path.
See more: Takenov, Representations of the Kauffman skein algebra of small surfaces, §4.2, pdf p. 5.

Catalogue: qt-not-notation-t-i-tr-r-x-i. -/
theorem hasLoopTrace_mk_iff {F : Type*} [TopologicalSpace F] [PathConnectedSpace F]
    (ρ : PathConnectedSpace.FundamentalGroup F →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ℓ : C(Circle, F)) (c : ℂ) :
    HasLoopTrace (sl2CharacterVariety.mk ρ) ℓ c ↔
      ∃ p : Path (PathConnectedSpace.nonempty (X := F)).some (ℓ 1),
        (ρ (FundamentalGroup.Concat.mk ((p.trans ℓ.circleLoop).trans p.symm)) :
          Matrix (Fin 2) (Fin 2) ℂ).trace = c := by
  have key : ∀ γ, SLRepRing.lift ρ
      (characterTrace ℂ 2 (PathConnectedSpace.FundamentalGroup F) γ).1 =
      (ρ γ : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    intro γ
    change SLRepRing.lift ρ
      (∑ i, Ideal.Quotient.mk (slRepIdeal ℂ 2 (PathConnectedSpace.FundamentalGroup F))
        (MvPolynomial.X (γ, i, i))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact MvPolynomial.aeval_X (R := ℂ)
      (fun y : PathConnectedSpace.FundamentalGroup F × Fin 2 × Fin 2 =>
        (ρ y.1 : Matrix (Fin 2) (Fin 2) ℂ) y.2.1 y.2.2) (γ, i, i)
  refine exists_congr fun p => ?_
  change _ ∈ RingHom.ker _ ↔ _
  simp only [RingHom.mem_ker, map_sub, AlgHom.comp_apply, AlgHom.commutes, Subalgebra.coe_val,
    key, Algebra.algebraMap_self_apply, sub_eq_zero]

/-- The horizontal loop of height `½` on the closed torus `(ℝ/ℤ)²`, run once.
See more: Takenov, Representations of the Kauffman skein algebra of small surfaces, §4.1, pdf p. 5.

Catalogue: qt-not-notation-t-i-tr-r-x-i. -/
def horizontalLoop : C(Circle, UnitAddCircle × UnitAddCircle) :=
  ⟨fun z => ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm z,
    ((1 / 2 : ℝ) : UnitAddCircle)), by fun_prop⟩

/-- The instance: on the closed torus `(ℝ/ℤ)²` (no corner removed), at the trivial character,
the horizontal curve of height `½` has `t = -Tr r(C) = -2`.
See more: Takenov, Representations of the Kauffman skein algebra of small surfaces, §4.2, pdf p. 5.
Catalogue: qt-not-notation-t-i-tr-r-x-i. -/
theorem isNegCurveTrace_closedTorus :
    IsNegCurveTrace (F := UnitAddCircle × UnitAddCircle) (sl2CharacterVariety.mk 1)
      {p | p.2 = ((1 / 2 : ℝ) : UnitAddCircle)} (-2) := by
  have hinj : Function.Injective horizontalLoop := fun a b h =>
    (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.injective (congrArg Prod.fst h)
  refine ⟨horizontalLoop,
    (horizontalLoop.continuous.isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hp
      refine ⟨AddCircle.homeomorphCircle (one_ne_zero (α := ℝ)) p.1, ?_⟩
      exact Prod.ext (Homeomorph.symm_apply_apply _ _) hp.symm
  · refine (hasLoopTrace_mk_iff 1 horizontalLoop _).2
      ⟨(PathConnectedSpace.joined _ _).somePath, ?_⟩
    simp only [MonoidHom.one_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one,
      Fintype.card_fin, neg_neg]
    norm_num

/-- The source's assumption fails of the instance: the closed torus, on which the instance
lives, is not homeomorphic to `PuncturedSquareTorus` (it is compact, `PuncturedSquareTorus` is not).
See more: Takenov, Representations of the Kauffman skein algebra of small surfaces, §4.1, pdf p. 5.
Catalogue: qt-not-notation-t-i-tr-r-x-i. -/
theorem closedTorus_not_homeomorphic :
    ¬Nonempty ((UnitAddCircle × UnitAddCircle) ≃ₜ PuncturedSquareTorus) := fun ⟨e⟩ =>
  not_compactSpace_puncturedSquareTorus e.compactSpace

end Skein.SmallSurfaceWidening.NegCurveTrace
