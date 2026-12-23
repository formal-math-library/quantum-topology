import Canon.RepresentationTheory.Semilinear.Basic
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Group
import Mathlib.Topology.Instances.Rat

open Module groupCohomology

namespace SemilinearRep

/-- The group `{±1} = ℤˣ` under a new name, so that it carries no action on rings other
than the trivial one given below (`ℤˣ` itself acts on `ℤ` by multiplication). -/
def Sgn : Type := ℤˣ

/-- The group structure of `ℤˣ`. -/
instance : CommGroup Sgn := inferInstanceAs (CommGroup ℤˣ)

/-- The discrete topology. -/
instance : TopologicalSpace Sgn := ⊥

/-- The discrete topology. -/
instance : DiscreteTopology Sgn := ⟨rfl⟩

/-- `Sgn` acts trivially on every semiring. -/
instance (R : Type*) [Semiring R] : MulSemiringAction Sgn R where
  smul _ r := r
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The trivial action is continuous. -/
instance (R : Type*) [Semiring R] [TopologicalSpace R] : ContinuousSMul Sgn R := ⟨continuous_snd⟩

/-- The element `-1` of `Sgn`. -/
def sgnNeg : Sgn := (-1 : ℤˣ)

/-- The sign representation of `{±1}` on `ℤ` (trivial action on the ring `ℤ`): `ε` acts by
multiplication by `ε`. -/
def signRep : SemilinearRep Sgn ℤ ℤ where
  act := DistribMulAction.toAddMonoidEnd ℤˣ ℤ
  finite := inferInstance
  act_smul g a x := by
    exact mul_left_comm (Units.val (show ℤˣ from g)) a x
  continuous_act := continuous_of_discreteTopology

/-- `{±1} = ℤˣ` under a new name, with the indiscrete topology. -/
def SgnIndisc : Type := ℤˣ

/-- The group structure of `ℤˣ`. -/
instance : CommGroup SgnIndisc := inferInstanceAs (CommGroup ℤˣ)

/-- The indiscrete topology. -/
instance : TopologicalSpace SgnIndisc := ⊤

/-- The indiscrete topology (so `SgnIndisc` is a topological group). -/
instance : IndiscreteTopology SgnIndisc := ⟨rfl⟩

/-- `SgnIndisc` acts trivially on every semiring. -/
instance (R : Type*) [Semiring R] : MulSemiringAction SgnIndisc R where
  smul _ r := r
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The trivial action is continuous. -/
instance (R : Type*) [Semiring R] [TopologicalSpace R] : ContinuousSMul SgnIndisc R :=
  ⟨continuous_snd⟩

variable (G B : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing B]
  [TopologicalSpace B] [IsTopologicalRing B] [MulSemiringAction G B] [ContinuousSMul G B]

/-- `B^d` with the coordinatewise action of `G`. -/
def natRep (d : ℕ) : SemilinearRep G B (Fin d → B) where
  act := DistribMulAction.toAddMonoidEnd G (Fin d → B)
  finite := inferInstance
  act_smul g a v := funext fun i => smul_mul' g a (v i)
  continuous_act := continuous_smul

/-- `B` itself with the given action of `G` (`g(λ) = g·λ`) is a `B`-representation; this action is
semilinear, not linear, when `G` moves `B`.
Catalogue: nt-def-semilinear-representation. -/
theorem exists_self : ∃ ρ : SemilinearRep G B B, ∀ (g : G) (b : B), ρ.act g b = g • b :=
  ⟨{ act := DistribMulAction.toAddMonoidEnd G B
     finite := inferInstance
     act_smul := fun g a x => smul_mul' g a x
     continuous_act := continuous_smul }, fun _ _ => rfl⟩

/-- A `B`-representation need not be free: the trivial action of `{±1}` on the finite `ℤ`-module
`ℤ/2` is a `ℤ`-representation.
Catalogue: nt-def-semilinear-representation. -/
theorem nonempty_zmod_two [TopologicalSpace (ZMod 2)] [IsModuleTopology ℤ (ZMod 2)] :
    Nonempty (SemilinearRep Sgn ℤ (ZMod 2)) :=
  ⟨{ act := 1
     finite := inferInstance
     act_smul := fun _ _ _ => rfl
     continuous_act := continuous_snd }⟩

/-- Non-instance: `ℚ^{(ℕ)}` is not of finite type over `ℚ`, so it carries no structure of
`ℚ`-representation (for the trivial group action on `ℚ`).
Catalogue: nt-def-semilinear-representation. -/
theorem isEmpty_finsupp [TopologicalSpace (ℕ →₀ ℚ)] [IsModuleTopology ℚ (ℕ →₀ ℚ)] :
    IsEmpty (SemilinearRep Sgn ℚ (ℕ →₀ ℚ)) :=
  ⟨fun ρ => by
    have := ρ.finite
    have : Finite ℕ :=
      Module.Finite.finite_basis (Finsupp.basisSingleOne : Basis ℕ ℚ (ℕ →₀ ℚ))
    exact not_finite ℕ⟩

/-- Non-instance (continuity): for `{±1}` with the indiscrete topology, acting trivially on `ℤ`,
no `ℤ`-representation on `ℤ` has `-1` acting by negation; the sign action `(g, x) ↦ gx` is
semilinear and of finite type but not continuous.
Catalogue: nt-def-semilinear-representation. -/
theorem not_exists_neg_sgnIndisc :
    ¬ ∃ ρ : SemilinearRep SgnIndisc ℤ ℤ, ∀ x : ℤ, ρ.act (-1 : ℤˣ) x = -x := by
  rintro ⟨ρ, hρ⟩
  have hc : Continuous fun g : SgnIndisc => ρ.act g 1 :=
    ρ.continuous_act.comp (continuous_id.prodMk continuous_const)
  have hopen : IsOpen ((fun g : SgnIndisc => ρ.act g 1) ⁻¹' {1}) :=
    (isOpen_discrete _).preimage hc
  replace hopen := (IndiscreteTopology.isOpen_iff _).1 hopen
  have h1 : (1 : SgnIndisc) ∈ (fun g : SgnIndisc => ρ.act g 1) ⁻¹' {1} :=
    congrArg (fun f : AddMonoid.End ℤ => f 1) (map_one ρ.act)
  rcases hopen with h | h
  · rw [h] at h1
    exact h1
  · have h2 : ((-1 : ℤˣ) : SgnIndisc) ∈ (fun g : SgnIndisc => ρ.act g 1) ⁻¹' {1} := by
      rw [h]
      trivial
    have h3 : ρ.act (-1 : ℤˣ) 1 = 1 := h2
    rw [hρ] at h3
    exact absurd h3 (by decide)

/-- The sign representation of `{±1}` on `ℤ` is free.
Catalogue: nt-def-free-b-representation-of-g. -/
theorem signRep_isFree : signRep.IsFree :=
  inferInstanceAs (Module.Free ℤ ℤ)

/-- Non-instance: a `ℤ`-representation on `ℤ/2` is not free (finite type is not freeness).
Catalogue: nt-def-free-b-representation-of-g. -/
theorem not_isFree_zmod_two [TopologicalSpace (ZMod 2)] [IsModuleTopology ℤ (ZMod 2)]
    (ρ : SemilinearRep Sgn ℤ (ZMod 2)) : ¬ ρ.IsFree := by
  intro h
  have : Module.Free ℤ (ZMod 2) := h
  have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by
    rw [two_smul ℤ (1 : ZMod 2)]
    decide
  rcases smul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact absurd h (by decide)

/-- Characterisation: `g(e_j) = Σᵢ a_{ij}(g) eᵢ` for the cocycle `α(g) = (a_{ij}(g))` (the index
order: column `j` of `α(g)` holds the coordinates of `g(e_j)`).
Catalogue: nt-con-the-1-cocycle-attached-to-a-free-b-representation-and-basis. -/
theorem act_basis_eq_sum {X : Type*} [AddCommGroup X] [Module B X] [TopologicalSpace X]
    [IsModuleTopology B X] (ρ : SemilinearRep G B X) {d : ℕ} (e : Basis (Fin d) B X) (g : G)
    (j : Fin d) : ρ.act g (e j) = ∑ i, Units.val (ρ.cocycle e g) i j • e i :=
  (e.sum_repr (ρ.act g (e j))).symm

/-- The cocycle of `B^d` (coordinatewise action) in its standard basis is the trivial cocycle.
Catalogue: nt-con-the-1-cocycle-attached-to-a-free-b-representation-and-basis. -/
theorem natRep_cocycle_eq_one (d : ℕ) (g : G) :
    (natRep G B d).cocycle (Pi.basisFun B (Fin d)) g = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (Pi.basisFun B (Fin d)).repr (g • Pi.basisFun B (Fin d) j) i =
    (1 : Matrix (Fin d) (Fin d) B) i j
  rw [Pi.basisFun_repr, Pi.basisFun_apply, Pi.smul_apply, Pi.single_apply, Matrix.one_apply]
  split_ifs <;> simp only [smul_one, smul_zero]

/-- The sign representation of `{±1}` on `ℤ` has non-trivial class in
`H¹({±1}, GL_1(ℤ))` (the action on `ℤ` is trivial, so a cohomologous cocycle is conjugate).
Catalogue: nt-con-the-1-cocycle-attached-to-a-free-b-representation-and-basis. -/
theorem cohomologyClass_signRep_ne_one :
    signRep.cohomologyClass (Basis.singleton (Fin 1) ℤ) ≠ 1 := by
  intro h
  have h' : Quotient.mk (ContinuousCocycle₁.cohomologousSetoid Sgn (GL (Fin 1) ℤ))
      (signRep.cocycle (Basis.singleton (Fin 1) ℤ)) = Quotient.mk _ 1 := h
  have hc : ContinuousCocycle₁.Cohomologous (signRep.cocycle (Basis.singleton (Fin 1) ℤ)) 1 :=
    Quotient.exact h'
  obtain ⟨a, ha⟩ := hc
  have hfix : sgnNeg • a = a := Units.ext (Matrix.ext fun _ _ => rfl)
  have h1 : (1 : GL (Fin 1) ℤ) = a⁻¹ * signRep.cocycle (Basis.singleton (Fin 1) ℤ) sgnNeg * a := by
    have := ha sgnNeg
    rw [hfix] at this
    exact this
  have h2 : signRep.cocycle (Basis.singleton (Fin 1) ℤ) sgnNeg = 1 := by
    calc _ = a * (a⁻¹ * signRep.cocycle (Basis.singleton (Fin 1) ℤ) sgnNeg * a) * a⁻¹ := by group
      _ = 1 := by rw [← h1]; group
  have h3 : Units.val (signRep.cocycle (Basis.singleton (Fin 1) ℤ) sgnNeg) 0 0 = -1 := by
    change (Basis.singleton (Fin 1) ℤ).repr (signRep.act sgnNeg (Basis.singleton (Fin 1) ℤ 0)) 0
      = -1
    rw [Basis.singleton_repr, Basis.singleton_apply]
    rfl
  rw [h2] at h3
  simp only [Fin.isValue, Units.val_one, Matrix.one_apply_eq, Int.reduceNeg, reduceCtorEq] at h3

/-- `B^d` with the coordinatewise action is trivial (its standard basis is `G`-invariant).
Catalogue: nt-def-trivial-representation-b-admissibility-sense. -/
theorem natRep_isTrivial (d : ℕ) : (natRep G B d).IsTrivial := by
  refine ⟨d, Pi.basisFun B (Fin d), fun g i => ?_⟩
  change g • Pi.basisFun B (Fin d) i = Pi.basisFun B (Fin d) i
  rw [Pi.basisFun_apply]
  funext j
  rw [Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp only [smul_one, smul_zero]

/-- Non-instance: the sign representation of `{±1}` on `ℤ` is free but not trivial (no basis
vector `±1` of `ℤ` is fixed by `-1`).
Catalogue: nt-def-trivial-representation-b-admissibility-sense. -/
theorem signRep_not_isTrivial : ¬ signRep.IsTrivial := by
  rintro ⟨d, b, hb⟩
  have h0 : ∀ i, b i = 0 := fun i => by
    have h := hb sgnNeg i
    change ((-1 : ℤˣ) : ℤ) * b i = b i at h
    simp only [Units.val_neg, Units.val_one, neg_one_mul] at h
    omega
  have h1 := b.sum_repr 1
  simp only [h0, Int.zsmul_eq_mul, mul_zero, Finset.sum_const_zero, zero_ne_one] at h1

/-- The sign representation, as a linear representation, sends `-1` to multiplication by `-1`.
Catalogue: nt-not-linear-representation-trivial-g-action-on-b. -/
theorem toRepresentation_signRep_apply :
    signRep.toRepresentation (fun _ _ => rfl) sgnNeg 1 = -1 :=
  rfl

/-- Agreement: `B^d` with the coordinatewise action of a group acting trivially on `B` is Mathlib's
trivial representation.
Catalogue: nt-not-linear-representation-trivial-g-action-on-b. -/
theorem toRepresentation_natRep (d : ℕ) :
    (natRep Sgn B d).toRepresentation (fun _ _ => rfl) = Representation.trivial B Sgn (Fin d → B) :=
  MonoidHom.ext fun _ => LinearMap.ext fun _ => rfl

end SemilinearRep

/-- `Λ₀ = 𝒪ⁿ` is an `𝒪`-lattice in `Fⁿ` (for `n = 1`: `𝒪` is a lattice in `F`); stated
for any ring map `𝒪 → F` to a field.
Catalogue: nt-def-lattice-in-a-vector-space-over-a-complete-discretely-valued. -/
theorem Submodule.isLattice_range_compLeft (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    (n : ℕ) :
    Submodule.IsLattice K (LinearMap.range ((Algebra.linearMap R K).compLeft (Fin n))) where
  fg := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  span_eq_top := by
    rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span (LinearMap.mem_range.2 ⟨Pi.single i 1, ?_⟩)
    funext j
    change Algebra.linearMap R K ((Pi.single i 1 : Fin n → R) j) = Pi.basisFun K (Fin n) i j
    rw [Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp only [Algebra.linearMap_apply, map_one, map_zero]

section FractionRing

variable (G B L : Type*) [Group G] [CommRing B] [MulSemiringAction G B] [Field L] [Algebra B L]
  [IsFractionRing B L]

/-- Agreement: the extended action of `G` on `L = Frac B` restricts to the given action on `B`,
`g(b) = g · b` for `b ∈ B ⊆ L`.
Catalogue: nt-con-extension-of-the-g-action-from-a-domain-b-to-its-fraction-fi. -/
theorem IsFractionRing.mulSemiringAction_smul_algebraMap (g : G) (b : B) :
    letI := IsFractionRing.mulSemiringAction G B L
    g • algebraMap B L b = algebraMap B L (g • b) := by
  let := IsFractionRing.mulSemiringAction G B L
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one]

/-- Agreement: the source's formula `g(b₁/b₂) = g(b₁)/g(b₂)` for the extended action of `G` on
`L = Frac B`.
Catalogue: nt-con-extension-of-the-g-action-from-a-domain-b-to-its-fraction-fi. -/
theorem IsFractionRing.mulSemiringAction_smul_div (g : G) (b₁ b₂ : B) :
    letI := IsFractionRing.mulSemiringAction G B L
    g • (algebraMap B L b₁ / algebraMap B L b₂) =
      algebraMap B L (g • b₁) / algebraMap B L (g • b₂) := by
  let := IsFractionRing.mulSemiringAction G B L
  rw [smul_div₀', IsFractionRing.mulSemiringAction_smul_algebraMap,
    IsFractionRing.mulSemiringAction_smul_algebraMap]

end FractionRing

/-- Test (as written): `𝒪` is an `𝒪`-lattice in `F`, i.e. the image of `R → K` is a lattice in
the field `K`, for any ring map `R → K`.
Catalogue: nt-def-lattice-in-a-vector-space-over-a-complete-discretely-valued. -/
theorem Submodule.isLattice_range_algebraLinearMap (R K : Type*) [CommRing R] [Field K]
    [Algebra R K] : Submodule.IsLattice K (LinearMap.range (Algebra.linearMap R K)) where
  fg := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  span_eq_top := by
    refine eq_top_iff.2 fun v _ => ?_
    have h1 : (1 : K) ∈ Submodule.span K (LinearMap.range (Algebra.linearMap R K) : Set K) :=
      Submodule.subset_span ⟨1, by rw [Algebra.linearMap_apply, map_one]⟩
    simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ v h1

/-- Non-instance: the zero submodule is not a lattice in the nonzero `K`-vector space `K` (it does
not span).
Catalogue: nt-def-lattice-in-a-vector-space-over-a-complete-discretely-valued. -/
theorem Submodule.not_isLattice_bot (R K : Type*) [CommRing R] [Field K] [Algebra R K] :
    ¬ Submodule.IsLattice K (⊥ : Submodule R K) := fun h => by
  have := h.span_eq_top
  rw [Submodule.bot_coe, Submodule.span_zero_singleton] at this
  exact bot_ne_top this
