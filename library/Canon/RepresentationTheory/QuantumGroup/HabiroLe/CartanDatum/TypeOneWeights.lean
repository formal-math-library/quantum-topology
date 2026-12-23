import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.WeightCartan

noncomputable section

open TensorProduct

namespace QuantumGroup.TypeOneWeights

open DrinfeldJimbo WeightCartan

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : _root_.CartanDatum ι}
  {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]

/-- The integral weight vectors of a representation `ρ` of `U_q(g)` of a Cartan datum: the vectors
`x` for which there is a weight `w ∈ ℤ^I` with `K_β x = v^{β · w} x` for every `β ∈ ℤ^I`. The zero
vector is a weight vector of every weight.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def weightVectors (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V) : Set V :=
  {x | ∃ w : ι → ℤ, ∀ β : ι → ℤ,
    ρ (K β) x = ((ratParam k ^ (β ⬝ᵥ w) : (RatFunc k)ˣ) : RatFunc k) • x}

/-- A representation `ρ` of `U_q(g)` of a Cartan datum on `V` is of type 1 when `V` is the
`k(v)`-linear span of its integral weight vectors (`weightVectors`).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def IsTypeOne (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V) : Prop :=
  Submodule.span (RatFunc k) (weightVectors ρ) = ⊤

section Proj

variable {κ : Type*} [Fintype κ]

/-- For a basis `b` of `V` and a weight `wt j` attached to each `b_j`, the projection onto the
span of the `b_j` of weight `w`, along the other `b_j`: `x ↦ Σ_{wt j = w} x_j b_j`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def weightProj (b : Module.Basis κ (RatFunc k) V) (wt : κ → ι → ℤ) (w : ι → ℤ) :
    Module.End (RatFunc k) V :=
  ∑ j ∈ Finset.univ.filter (fun j => wt j = w), (b.coord j).smulRight (b j)

omit [DecidableEq ι] in
/-- `weightProj b wt w x = Σ_{wt j = w} x_j b_j`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weightProj_apply (b : Module.Basis κ (RatFunc k) V) (wt : κ → ι → ℤ) (w : ι → ℤ) (x : V) :
    weightProj b wt w x = ∑ j ∈ Finset.univ.filter (fun j => wt j = w), b.repr x j • b j := by
  simp [weightProj, LinearMap.sum_apply, Module.Basis.coord_apply]

omit [DecidableEq ι] in
/-- `weightProj b wt w b_i = b_i` if `wt i = w`, and `0` otherwise.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weightProj_basis (b : Module.Basis κ (RatFunc k) V) (wt : κ → ι → ℤ) (w : ι → ℤ) (i : κ) :
    weightProj b wt w (b i) = if wt i = w then b i else 0 := by
  rw [weightProj_apply]
  by_cases h : wt i = w
  · rw [if_pos h, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Module.Basis.repr_self, Ne.symm hj]
    · intro hi
      simp [h] at hi
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := by
      rintro rfl
      simp [h] at hj
    simp [Module.Basis.repr_self, Ne.symm hji]

variable {ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V}

/-- For a basis `b` of weight vectors, `b_j` of weight `wt j`, the projections `weightProj b wt w`
(`w` running over the weights that occur) form a weight decomposition of `ρ`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isWeightDecomposition_weightProj (b : Module.Basis κ (RatFunc k) V) (wt : κ → ι → ℤ)
    (hb : ∀ j β, ρ (K β) (b j) = ((ratParam k ^ (β ⬝ᵥ wt j) : (RatFunc k)ˣ) : RatFunc k) • b j) :
    IsWeightDecomposition ρ (Finset.univ.image wt) (weightProj b wt) where
  sum_eq_one := by
    refine b.ext fun i => ?_
    rw [LinearMap.sum_apply]
    simp only [weightProj_basis, Module.End.one_apply]
    rw [Finset.sum_ite_eq]
    simp
  mul_self w _ := by
    refine b.ext fun i => ?_
    simp only [Module.End.mul_apply, weightProj_basis]
    split_ifs with h
    · rw [weightProj_basis, if_pos h]
    · exact map_zero _
  mul_of_ne w w' _ _ hne := by
    refine b.ext fun i => ?_
    simp only [Module.End.mul_apply, weightProj_basis, LinearMap.zero_apply]
    split_ifs with h
    · rw [weightProj_basis, if_neg]
      rintro rfl
      exact hne h
    · exact map_zero _
  K_mul β w _ := by
    refine b.ext fun i => ?_
    simp only [Module.End.mul_apply, LinearMap.smul_apply, weightProj_basis]
    split_ifs with h
    · rw [hb, h]
    · simp

end Proj

variable {ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V}

/-- A representation with a weight decomposition is of type 1: `x = Σ_w π_w x`, and `π_w x` is a
weight vector of weight `w`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isTypeOne_of_isWeightDecomposition {S : Finset (ι → ℤ)}
    {π : (ι → ℤ) → Module.End (RatFunc k) V} (hπ : IsWeightDecomposition ρ S π) :
    IsTypeOne ρ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = ∑ w ∈ S, π w x := by
    rw [← LinearMap.sum_apply, hπ.sum_eq_one, Module.End.one_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun w hw => Submodule.subset_span ⟨w, fun β => ?_⟩
  rw [← Module.End.mul_apply, hπ.K_mul β w hw, LinearMap.smul_apply]

/-- A finite-dimensional representation of type 1 has a weight decomposition: a basis of `V` is
chosen among the weight vectors, and its vectors are grouped by weight (`weightProj`).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem exists_isWeightDecomposition [FiniteDimensional (RatFunc k) V] (h : IsTypeOne ρ) :
    ∃ (S : Finset (ι → ℤ)) (π : (ι → ℤ) → Module.End (RatFunc k) V),
      IsWeightDecomposition ρ S π := by
  obtain ⟨t, ht, hspan, hli⟩ := exists_linearIndependent (RatFunc k) (weightVectors ρ)
  have hsp : ⊤ ≤ Submodule.span (RatFunc k) (Set.range ((↑) : t → V)) := by
    rw [Subtype.range_coe, hspan, h]
  let b : Module.Basis t (RatFunc k) V := Module.Basis.mk hli hsp
  have : Finite t := Module.Finite.finite_basis b
  let _ : Fintype t := Fintype.ofFinite t
  choose wt hwt using fun j : t => ht j.2
  refine ⟨Finset.univ.image wt, weightProj b wt, isWeightDecomposition_weightProj b wt ?_⟩
  intro j β
  rw [Module.Basis.mk_apply]
  exact hwt j β

/-- In finite dimension, being of type 1 is having a weight decomposition.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isTypeOne_iff_exists_isWeightDecomposition [FiniteDimensional (RatFunc k) V] :
    IsTypeOne ρ ↔ ∃ (S : Finset (ι → ℤ)) (π : (ι → ℤ) → Module.End (RatFunc k) V),
      IsWeightDecomposition ρ S π :=
  ⟨exists_isWeightDecomposition, fun ⟨_, _, hπ⟩ => isTypeOne_of_isWeightDecomposition hπ⟩

end QuantumGroup.TypeOneWeights
