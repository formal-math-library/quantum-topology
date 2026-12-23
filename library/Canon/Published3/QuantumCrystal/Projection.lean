/-
Kashiwara's projection from the crystal of the negative part to the crystal of a module.
-/
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.TorusCrystal

/-!
# The projection `B(∞) → B(λ) ⊔ {0}`

Let `f` be the negative part of the quantum group of a Cartan datum and `V(λ)` the integrable module
of highest weight `λ`, with highest weight vector `u_λ`.  The map `f → V(λ)`, `P ↦ P u_λ`, sends the
crystal lattice `L(∞)` into `L(λ)`.  The map that it induces modulo `q` sends `B(∞)` into
`B(λ) ⊔ {0}`.

## Main definitions

* `Published3.QuantumCrystal.infinityElement C`: the element `u_∞` of `B(∞)`.
* `Published3.QuantumCrystal.highestWeightElement W lam hlam`: the element `u_λ` of `B(λ)`.
* `Published3.QuantumCrystal.projection W lam hlam`: the projection `B(∞) → B(λ) ⊔ {0}`.
-/

namespace Published3.QuantumCrystal

open _root_.QuantumGroup

open scoped Pointwise

section Elements

variable {I : Type*} (C : CartanDatum I)

/-- The element `u_∞` of the crystal `B(∞)` of the negative part of the quantum group: the class of
`1` in `L(∞) / q L(∞)`, which is the only element of weight `0`.

See more: kashiwara-saito-geometric-crystal p.7 -/
noncomputable def infinityElement : LusztigAlgebraB.crystal C :=
  ⟨Submodule.Quotient.mk ⟨1, Crystal.mem_monomialSpan_self (LusztigAlgebraB.kashiwaraF C) 1⟩,
    (LusztigAlgebraB.mk_mem_crystal_iff C _).mpr (LusztigAlgebraB.mk_one_mem_monomialResidues C)⟩

variable {C} {P : Type*} [AddCommGroup P] (W : WeightLattice C P) (lam : P)
variable (hlam : W.IsDominant lam)

/-- The element `u_lam` of the crystal `B(lam)` of the integrable highest weight module `V(lam)`:
the class in `L(lam) / q L(lam)` of the highest weight vector.

See more: kashiwara-saito-geometric-crystal p.4 -/
noncomputable def highestWeightElement : IntegrableModule.crystal W lam hlam :=
  ⟨Submodule.Quotient.mk ⟨IntegrableModule.vector W lam hlam, Submodule.subset_span ⟨[], rfl⟩⟩,
    (IntegrableModule.mk_mem_crystal_iff W lam hlam _).mpr
      (IntegrableModule.RootForm.mk_vector_mem_crystalImage C _)⟩

end Elements

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The map `L(∞) → L(lam)`, `P ↦ P u_lam`, linear over the ring `A₀` of rational functions regular
at `q = 0`. -/
noncomputable def latticeMap : LusztigAlgebraB.crystalLattice C →ₗ[Crystal.regularAtZero]
    IntegrableModule.crystalLattice W lam hlam where
  toFun x := ⟨(x : LusztigAlgebraB C) • IntegrableModule.vector W lam hlam, by
    rw [IntegrableModule.crystalLattice_eq]
    exact (IntegrableModule.RootForm.loopOutput C).smul_vector_mem x.2 _⟩
  map_add' x y := Subtype.ext (add_smul (x : LusztigAlgebraB C) y _)
  map_smul' a x := Subtype.ext (smul_assoc (a : RatFunc ℚ) (x : LusztigAlgebraB C) _)

/-- The map `L(∞) / q L(∞) → L(lam) / q L(lam)` induced by `P ↦ P u_lam`. -/
noncomputable def residueMap :
    (↥(LusztigAlgebraB.crystalLattice C) ⧸
        Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
          ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) →ₗ[Crystal.regularAtZero]
      ↥(IntegrableModule.crystalLattice W lam hlam) ⧸
        Submodule.comap (IntegrableModule.crystalLattice W lam hlam).subtype
          ((RatFunc.X : RatFunc ℚ) • IntegrableModule.crystalLattice W lam hlam) :=
  Submodule.mapQ _ _ (latticeMap W lam hlam) fun x hx => by
    obtain ⟨y, hy, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, (latticeMap W lam hlam ⟨y, hy⟩).2, ?_⟩
    exact (smul_assoc (RatFunc.X : RatFunc ℚ) y _).symm.trans
      (congrArg (· • IntegrableModule.vector W lam hlam) hyx)

open Classical in
/-- Kashiwara's projection from the crystal `B(∞)` of the negative part `f` of the quantum group to
`B(lam) ⊔ {0}`, for the crystal `B(lam)` of the integrable module `V(lam)` of highest weight `lam`:
the map that `P ↦ P u_lam` induces from `L(∞) / q L(∞)` to `L(lam) / q L(lam)`, restricted to
`B(∞)`.  The value `none` stands for `0`; it is taken on the elements that go to the class zero.

See more: standard textbooks -/
noncomputable def projection (b : LusztigAlgebraB.crystal C) :
    Option (IntegrableModule.crystal W lam hlam) :=
  if h : residueMap W lam hlam b ∈ IntegrableModule.crystal W lam hlam then some ⟨_, h⟩ else none

end Published3.QuantumCrystal
