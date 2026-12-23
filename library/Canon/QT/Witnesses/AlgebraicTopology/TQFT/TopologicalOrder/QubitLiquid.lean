import Canon.AlgebraicTopology.TQFT.TopologicalOrder.QubitLiquid
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.QubitLiquid.Sanity

open Geometry Set

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.QubitLiquid

open scoped Classical in
/-- The plaquette rule: at a vertex `σ = {v}` the term flips every qubit of the closed star
`Γ_{st v}` (`X ⊗ ⋯ ⊗ X`, the plaquette operator of the toric code); higher simplices carry no
term. It is invariant under simplicial isomorphism and every term is Hermitian. -/
def plaquetteRule : QubitLocalRule where
  rule _ σ := if σ.card = 1 then flipAll _ else 0
  rule_map e L L' h σ := by
    rw [Finset.card_map]
    split_ifs
    · exact (flipAll_submatrix
        (PreAbstractSimplicialComplex.dualGraphHom_mapEdgeSet_surjective e h _)).symm
    · rfl
  rule_isHermitian _ σ := by
    by_cases hσ : σ.card = 1
    · simpa only [if_pos hσ] using flipAll_isHermitian _
    · simpa only [if_neg hσ] using Matrix.isHermitian_zero

/-- The plaquette rule is not the zero rule: at a vertex `v` it flips every qubit of `st v`. -/
theorem plaquetteRule_rule_singleton {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (v : Fin n) : plaquetteRule.rule (K.star {v}) {v} = flipAll _ := by
  classical
  change (if ({v} : Finset (Fin n)).card = 1 then flipAll _ else 0 :
    Matrix ((K.star {v}).dualGraph.edgeSet → Fin 2) _ ℂ) = _
  rw [Finset.card_singleton, if_pos rfl]

/-- The coordinate `EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ`. -/
abbrev coordEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The unit vector `e₀` of `EuclideanSpace ℝ (Fin 1)`, the vertex at coordinate `1`. -/
abbrev unitPt : EuclideanSpace ℝ (Fin 1) := coordEquiv.symm 1

theorem zero_ne_unitPt : (0 : EuclideanSpace ℝ (Fin 1)) ≠ unitPt := by
  intro h
  have := congrArg coordEquiv h
  simp at this

/-- The segment complex in `EuclideanSpace ℝ (Fin 1)`: the edge `{0, e₀}` and its two vertices. -/
def intervalComplex : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 1)) :=
  SimplicialComplex.ofAffineIndependent
    { faces := {t | t.Nonempty ∧ t ⊆ {0, unitPt}}
      isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩ }
    ((affineIndependent_of_ne (k := ℝ) zero_ne_unitPt).range.mono (by
      intro x hx
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe] at hx
      obtain ⟨t, ⟨-, ht⟩, hxt⟩ := hx
      rcases Finset.mem_insert.1 (ht hxt) with rfl | h
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp [Finset.mem_singleton.1 h]⟩))

theorem intervalComplex_faces_finite : intervalComplex.faces.Finite :=
  (Finset.powerset {0, unitPt}).finite_toSet.subset fun _ ht =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 ht.2)

theorem intervalComplex_space : intervalComplex.space = segment ℝ 0 unitPt := by
  rw [← convexHull_pair]
  apply subset_antisymm
  · refine Set.iUnion₂_subset fun t ht => convexHull_mono fun x hx => ?_
    have := ht.2 (Finset.mem_coe.1 hx)
    simpa using this
  · have h : ({0, unitPt} : Finset (EuclideanSpace ℝ (Fin 1))) ∈ intervalComplex.faces :=
      ⟨⟨0, Finset.mem_insert_self _ _⟩, subset_rfl⟩
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨_, h, ?_⟩
    rwa [Finset.coe_pair]

theorem coordEquiv_image_space : coordEquiv '' intervalComplex.space = Icc (0 : ℝ) 1 := by
  rw [intervalComplex_space, ← segment_eq_Icc zero_le_one]
  have := image_segment ℝ (coordEquiv.toLinearEquiv.toLinearMap.toAffineMap) 0 unitPt
  rw [show ((coordEquiv.toLinearEquiv.toLinearMap.toAffineMap :
    EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ) = coordEquiv from rfl]
    at this
  rw [this, map_zero, ContinuousLinearEquiv.apply_symm_apply]

/-- The unit interval `[0, 1]` triangulated by a single edge. -/
def intervalTriangulation : Triangulation (Icc (0 : ℝ) 1) where
  N := 1
  complex := intervalComplex
  finite_faces := intervalComplex_faces_finite
  homeo := (coordEquiv.toHomeomorph.image _).trans (Homeomorph.setCongr coordEquiv_image_space)

/-- The vertex of the segment labelled `i`: `0 ↦ 0`, `1 ↦ e₀`. -/
def intervalVertex (i : Fin 2) : intervalTriangulation.complex.vertices :=
  ⟨![0, unitPt] i, by
    refine ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.2 ?_⟩
    fin_cases i
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

theorem intervalVertex_bijective : Function.Bijective intervalVertex := by
  refine ⟨fun i j hij => ?_, fun ⟨x, hx⟩ => ?_⟩
  · have h : ![(0 : EuclideanSpace ℝ (Fin 1)), unitPt] i = ![0, unitPt] j :=
      congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h zero_ne_unitPt
    · exact absurd h.symm zero_ne_unitPt
    · rfl
  · have hx' : x ∈ ({0, unitPt} : Finset _) :=
      (hx : ({x} : Finset _) ∈ intervalComplex.faces).2 (Finset.mem_singleton_self x)
    rcases Finset.mem_insert.1 hx' with rfl | h
    · exact ⟨0, rfl⟩
    · exact ⟨1, Subtype.ext (Finset.mem_singleton.1 h).symm⟩

/-- The unit interval `[0, 1]` triangulated by one edge, its two vertices labelled by `Fin 2`
(`0` at the left end, `1` at the right end). -/
def intervalLabelledTriangulation : LabelledTriangulation (Icc (0 : ℝ) 1) 2 where
  toTriangulation := intervalTriangulation
  label := Equiv.ofBijective _ intervalVertex_bijective

/-- The configuration of `n` particles at `(0,0), (1,0), …, (n-1,0)` in the plane. -/
def lineConfiguration (n : ℕ) : UnorderedConfigurationSpace (Fin n) (Fin 2 → ℝ) :=
  Quot.mk _ ⟨fun i => ![(i : ℝ), 0], fun i j h => by
    have := congrFun h 0
    simp only [Matrix.cons_val_zero, Nat.cast_inj] at this
    exact Fin.ext this⟩

/-- Bosonic statistics in the plane `ℝ²`: the `n`-particle states form the line `ℂ`, based at
`n` particles on the `x`-axis, and every loop of configurations (every braid of `B_n`) acts as
the identity. -/
def bosonStatistics : ParticleStatistics (Fin 2 → ℝ) fun _ => ℂ where
  basepoint := lineConfiguration
  rep _ := 1

/-- Bosons are abelian: every `n`-particle space is the line `ℂ`. -/
theorem bosonStatistics_not_isNonAbelian : ¬ bosonStatistics.IsNonAbelian :=
  ParticleStatistics.not_isNonAbelian_of_rank_le_one _ fun _ => (Module.rank_self ℂ).le

end QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.QubitLiquid

