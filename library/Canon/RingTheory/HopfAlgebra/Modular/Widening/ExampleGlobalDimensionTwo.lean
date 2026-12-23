import Canon.RingTheory.HopfAlgebra.Modular.Widening.ExampleSignCharacters

noncomputable section

namespace GlobalDimensionSignExample

open CategoryTheory HopfAlgebra GoodBadSignExample

/-- The antipode fixes `σ = [-1]`: `S [u] = [u⁻¹]` and `(-1)⁻¹ = -1`.
See more: walker-1991-tqft-notes, (8.9).

Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
theorem antipode_sigma : antipode ℚ sigma = sigma := by
  simp [sigma, MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single]

/-- The pivotal element `g = σ` of `ℚ[ℤˣ]`: `σ` is grouplike, and `S² = id = Ad σ` since
`ℚ[ℤˣ]` is commutative and `S σ = σ`.
See more: walker-1991-tqft-notes, (8.9).

Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
def pivotalSigma : PivotalElement ℚ SignAlgebra where
  val := sigma
  isGroupLikeElem := MonoidAlgebra.isGroupLikeElem_of _
  antipode_antipode x := by
    rw [antipode_sigma, mul_comm sigma x, mul_assoc, sigma_mul_sigma, mul_one]
    induction x using MonoidAlgebra.induction_on with
    | of m => simp [MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul r x hx => rw [map_smul, map_smul, hx]

/-- The ribbon structure `R = 1 ⊗ 1`, `v = σ` of the cocommutative Hopf algebra `ℚ[ℤˣ]`:
`v` is central, `S v = v`, `Δ v = v ⊗ v`, and `u = Σ S(r') r = 1 = g v` for `g = σ`, since
`σ² = 1`. Constructed here.
See more: walker-1991-tqft-notes, §8, unnumbered Definition (p. 76).

Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
def sigmaRibbon : RibbonStructure ℚ SignAlgebra where
  rMatrix := 1
  isUnit_rMatrix := isUnit_one
  comul_comm x := by
    rw [mul_one, one_mul]
    induction x using MonoidAlgebra.induction_on with
    | of m =>
      rw [(MonoidAlgebra.isGroupLikeElem_of (R := ℚ) m).comul_eq_tmul_self,
        Algebra.TensorProduct.comm_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul r x hx => rw [map_smul, map_smul, hx]
  comul_map_left := by rw [map_one, map_one, map_one, one_mul]
  comul_map_right := by rw [map_one, map_one, map_one, one_mul]
  ribbon := ⟨sigma, sigma, sigma_mul_sigma, sigma_mul_sigma⟩
  ribbon_mul_comm x := mul_comm _ _
  antipode_ribbon := antipode_sigma
  comul_ribbon := by
    show Coalgebra.comul (R := ℚ) sigma *
      (Algebra.TensorProduct.comm ℚ SignAlgebra SignAlgebra 1 * 1) = sigma ⊗ₜ[ℚ] sigma
    rw [map_one, mul_one, mul_one]
    exact (MonoidAlgebra.isGroupLikeElem_of (R := ℚ) (-1 : ℤˣ)).comul_eq_tmul_self
  pivotal := pivotalSigma
  pivotal_mul_ribbon := by
    show sigma * sigma = _
    rw [sigma_mul_sigma, map_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      LinearMap.mul'_apply, antipode_one, LinearMap.id_apply, mul_one]

/-- At `g = σ` the quantum dimension is the trace of `σ`.
See more: walker-1991-tqft-notes, (8.9).

Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
theorem quantumDimension_pivotalSigma (X : FDRep ℚ SignAlgebra) :
    FDRep.quantumTrace pivotalSigma (𝟙 X) = LinearMap.trace ℚ X (X.ρ sigma) := by
  show LinearMap.trace ℚ X (X.ρ sigma ∘ₗ LinearMap.id) = _
  rw [LinearMap.comp_id]

/-- The two labels `1` and `sgn` are distinct members of `L`.
See more: walker-1991-tqft-notes, (8.9).

Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
theorem trivial_ne_sgnRep' : FDRep.trivial (k := ℚ) (U := SignAlgebra) ℚ ≠ sgnRep := fun h =>
  trivial_ne_sgnRep (congrArg (fun X => (FDRep.classOf X)) h)

/-- (8.9) at `ℚ[ℤˣ]`, `g = 1`, `L = {1, sgn}`: `Σ_{a ∈ L} (dimq a)² = 1² + 1² = 2`, the order
of the group.
See more: walker-1991-tqft-notes, (8.9).
Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
theorem globalDimension_signLabels : globalDimension pivotalOne signLabels = 2 := by
  classical
  rw [globalDimension, signLabels, Finset.sum_pair trivial_ne_sgnRep',
    quantumDimension_pivotalOne, quantumDimension_pivotalOne, trivial_eq_charRep, sgnRep,
    finrank_charRep_self, finrank_charRep_self]
  norm_num

/-- The same value at the pivotal element `u v⁻¹ = 1` of the trivial ribbon structure.
See more: walker-1991-tqft-notes, (8.9).
Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
theorem globalDimension_trivialRibbon :
    globalDimension trivialRibbon.pivotal signLabels = 2 :=
  globalDimension_signLabels

/-- At `g = σ` the sign label has quantum dimension `-1`.
See more: walker-1991-tqft-notes, (8.9).
Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
theorem quantumDimension_pivotalSigma_sgnRep :
    FDRep.quantumTrace pivotalSigma (𝟙 sgnRep) = -1 := by
  rw [quantumDimension_pivotalSigma, sgnRep, trace_charRep, sign_sigma, finrank_charRep_self]
  norm_num

/-- At `g = σ` the quantum dimensions of `1` and `sgn` cancel: `Σ_{a ∈ L} dimq a = 1 - 1 = 0`.
See more: walker-1991-tqft-notes, (8.9).
Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
theorem sum_quantumDimension_pivotalSigma :
    ∑ a ∈ signLabels, FDRep.quantumTrace pivotalSigma (𝟙 a) = 0 := by
  classical
  rw [signLabels, Finset.sum_pair trivial_ne_sgnRep', quantumDimension_pivotalSigma,
    quantumDimension_pivotalSigma, trivial_eq_charRep, sgnRep, trace_charRep, trace_charRep,
    counit_sigma, sign_sigma, finrank_charRep_self, finrank_charRep_self]
  norm_num

/-- (8.9) at `ℚ[ℤˣ]`, `g = σ`, `L = {1, sgn}`: `Σ_{a ∈ L} (dimq a)² = 1² + (-1)² = 2`, though
`Σ dimq a = 0`.
See more: walker-1991-tqft-notes, (8.9).
Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
theorem globalDimension_signLabels_sigma : globalDimension pivotalSigma signLabels = 2 := by
  classical
  rw [globalDimension, signLabels, Finset.sum_pair trivial_ne_sgnRep',
    quantumDimension_pivotalSigma, quantumDimension_pivotalSigma, trivial_eq_charRep, sgnRep,
    trace_charRep, trace_charRep, counit_sigma, sign_sigma, finrank_charRep_self,
    finrank_charRep_self]
  norm_num

/-- The same value at the pivotal element `u v⁻¹ = σ` of the ribbon structure `R = 1 ⊗ 1`,
`v = σ`.
See more: walker-1991-tqft-notes, (8.9).
Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
theorem globalDimension_sigmaRibbon : globalDimension sigmaRibbon.pivotal signLabels = 2 :=
  globalDimension_signLabels_sigma

/-- Near miss: at `g = σ` the one-member set `{1 ⊕ sgn}` has global dimension `0`, since
`dimq (1 ⊕ sgn) = tr σ = 1 - 1 = 0`. It is not a label set: `1 ⊕ sgn` is not irreducible.
See more: walker-1991-tqft-notes, (8.9).
Catalogue: qt-def-mha-axiom-nondegeneracy-figure-39. -/
theorem globalDimension_regRep_sigma : globalDimension pivotalSigma {regRep} = 0 := by
  rw [globalDimension, Finset.sum_singleton, quantumDimension_pivotalSigma, regRep, trace_prod,
    trivial_eq_charRep, sgnRep, trace_charRep, trace_charRep, counit_sigma, sign_sigma,
    finrank_charRep_self, finrank_charRep_self]
  norm_num

end GlobalDimensionSignExample
