import Canon.PlanarAlgebra.AnnularTL.Witnesses.Small
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence

/-!
# The representation above an eigenvector of the rotation

The vectors of a representation of the shaded category that every diagram carries to zero below
`[k]` and into an eigenspace of the rotation at `[k]` form a representation of lowest weight `k`
on whose lowest weight space the rotation is that scalar, as soon as one such vector at `[k]` is
not zero: a source of examples for the tests.
-/

namespace AnnularTL.Witnesses

universe u

variable {δ : ℝ} (V : ShadedRep.{u} δ) (k : ℕ+) (ω : ℂ)

/-- The conditions at each object: nothing below `[k]`, the eigenvalue `ω` of the rotation at
`[k]`, anything above. -/
noncomputable def eigenPart : ∀ y, Submodule ℂ (V.space y)
  | .empty _ => ⊥
  | .marked j =>
    if (j : ℕ) < k then ⊥ else if (j : ℕ) = k then
      ((V.map (ShadedDiagram.rho j) - ω • ContinuousLinearMap.id ℂ _ :
        V.space (.marked j) →L[ℂ] V.space (.marked j)) :
          V.space (.marked j) →ₗ[ℂ] V.space (.marked j)).ker
    else ⊤

/-- The conditions are closed. -/
theorem isClosed_eigenPart (y : ShadedObj) :
    IsClosed (eigenPart V k ω y : Set (V.space y)) := by
  rcases y with s | j
  · simp [eigenPart]
  · simp only [eigenPart]
    split_ifs
    · simp
    · exact ContinuousLinearMap.isClosed_ker _
    · simp

/-- The representation on the vectors that every diagram carries into the conditions. -/
noncomputable def eigenRep : ShadedRep.{u} δ :=
  carriedRep V (eigenPart V k ω) (isClosed_eigenPart V k ω)

variable {V k ω}

/-- An eigenvector of the rotation that every diagram with a returning curve kills is carried
into the conditions. -/
theorem mem_carried_eigenPart {ξ : V.space (.marked k)}
    (hkill : ∀ {y} (D : ShadedDiagram (.marked k) y), D.1.throughCount ≠ 2 * (k : ℕ) →
      V.map D ξ = 0)
    (hω : V.map (ShadedDiagram.rho k) ξ = ω • ξ) :
    ξ ∈ carried V (eigenPart V k ω) (.marked k) := by
  simp only [carried, Submodule.mem_iInf, Submodule.mem_comap]
  intro y D
  show V.map D ξ ∈ eigenPart V k ω y
  by_cases h : D.1.throughCount = 2 * (k : ℕ)
  swap
  · rw [hkill D h]
    exact zero_mem _
  have hle := D.1.throughCount_le
  rw [h] at hle
  rcases y with s | j
  · have := k.pos
    simp [ShadedObj.size, ShadedObj.weight] at hle
  change 2 * (k : ℕ) ≤ 2 * (j : ℕ) at hle
  simp only [eigenPart]
  split_ifs with h1 h2
  · omega
  · obtain rfl : j = k := PNat.eq h2
    obtain ⟨i, hi⟩ := ShadedDiagram.exists_looselyEquivalent_rotation D h
    have hpow : ∀ i : ℕ, (V.map (ShadedDiagram.rho j) ^ i) ξ = ω ^ i • ξ := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hω, smul_smul, pow_succ]
    rw [V.map_marked_eq D hi, hpow]
    refine Submodule.smul_mem _ _ ?_
    show V.map (ShadedDiagram.rho j) ξ - ω • ξ = 0
    rw [hω, sub_self]
  · exact Submodule.mem_top

/-- What is carried into the conditions satisfies them. -/
theorem mem_eigenPart {x : ShadedObj} {v : V.space x}
    (hv : v ∈ carried V (eigenPart V k ω) x) : v ∈ eigenPart V k ω x := by
  simp only [carried, Submodule.mem_iInf, Submodule.mem_comap] at hv
  have h := hv x ⟨Diagram.id _, Diagram.isShaded_id _⟩
  rw [V.map_id] at h
  exact h

/-- With a nonzero vector carried into the conditions at `[k]` the lowest weight is `k`. -/
theorem hasLowestWeight_eigenRep {ξ : V.space (.marked k)}
    (hξ : ξ ∈ carried V (eigenPart V k ω) (.marked k)) (h0 : ξ ≠ 0) :
    (eigenRep V k ω).HasLowestWeight k := by
  refine ⟨⟨.marked k, rfl, ⟨⟨ξ, hξ⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩,
    fun x hx => ⟨fun v w => ?_⟩⟩
  have hbot : eigenPart V k ω x = ⊥ := by
    rcases x with s | j
    · rfl
    · have hj : 2 * (j : ℕ) < 2 * (k : ℕ) := hx
      simp [eigenPart, show (j : ℕ) < k by omega]
  have z : ∀ v : (eigenRep V k ω).space x, v = 0 := fun v => Subtype.ext
    ((Submodule.mem_bot ℂ).1 (hbot ▸ mem_eigenPart v.2))
  rw [z v, z w]

/-- The rotation acts as `ω` at `[k]`. -/
theorem map_rho_eigenRep (v : (eigenRep V k ω).space (.marked k)) :
    (eigenRep V k ω).map (ShadedDiagram.rho k) v = ω • v := by
  refine Subtype.ext ?_
  have h := mem_eigenPart v.2
  have h' : V.map (ShadedDiagram.rho k) v.1 - ω • v.1 = 0 := by
    simpa [eigenPart] using h
  exact sub_eq_zero.1 h'

end AnnularTL.Witnesses
