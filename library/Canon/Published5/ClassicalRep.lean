/-
Representations of a reductive group as weight representations of its quantum group at `q = 1`.
-/
import Canon.Published5.GroupRootDatum
import Canon.QuantumGroup.LusztigRep
import Canon.Lemmas.Published5.ClassicalRep.AtOne

/-!
# The classical representations, at `q = 1`

Let `G` be a connected complex reductive group with maximal torus `T`.  The objects of `Rep(G)` are
the locally finite-dimensional modules of the Lie algebra of `G` on which the Lie algebra of `T`
acts diagonally, with characters of `T` as weights.  Such a module is graded by the weight lattice
of `G`.  With the Chevalley generators as `E_i` and `F_i` it is an object of `Rep_q(G)` at `q = 1`.

## Main definition

* `Published5.IsRootDatumOf.classicalRep`: this object of `Rep_q(G)` at `q = 1`.
-/

open LinearAlgebraicGroup QuantumGroup

noncomputable section

namespace Published5

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)} {I : Type*} [Fintype I]
  {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {D : ReductiveDatum I Λ}
  {d : Λ →+ Module.Dual ℂ (lieSubalgebra G T)} {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  {b : Λ →+ Λ →+ ℂ}

/-- The action of the enveloping algebra of the root datum of `G` on a module of the Lie algebra of
`G`. -/
def envelopingAction (φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G) (V : Type*) [AddCommGroup V]
    [Module ℂ V] [LieRingModule (lieAlgebra G) V] [LieModule ℂ (lieAlgebra G) V] :
    D.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V :=
  UniversalEnvelopingAlgebra.lift ℂ ((LieModule.toEnd ℂ (lieAlgebra G) V).comp φ)

variable (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule (lieAlgebra G) V]
  [LieModule ℂ (lieAlgebra G) V]

/-- The enveloping algebra acts through the Lie algebra of `G`. -/
theorem envelopingAction_ι (x : D.lieAlgebra ℂ) (v : V) :
    envelopingAction φ V (ReductiveDatum.envelopingAlgebra.ι D ℂ x) v = ⁅φ x, v⁆ :=
  congrArg (fun f : Module.End ℂ V => f v) (UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ _)

/-- In a locally finite-dimensional module each vector lies in a finite-dimensional subspace that is
stable under the enveloping algebra. -/
theorem exists_finite_envelopingAction_mem (φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G)
    (hfin : ∀ v : V, ∃ N : LieSubmodule ℂ (lieAlgebra G) V, v ∈ N ∧ Module.Finite ℂ N) (v : V) :
    ∃ N : Submodule ℂ V, v ∈ N ∧ Module.Finite ℂ N ∧
      ∀ a, ∀ w ∈ N, envelopingAction φ V a w ∈ N := by
  obtain ⟨N, hv, hN⟩ := hfin v
  have key : ∀ x, ∀ w ∈ N.toSubmodule,
      envelopingAction φ V (ReductiveDatum.envelopingAlgebra.ι D ℂ x) w ∈ N.toSubmodule :=
    fun x w hw => by rw [envelopingAction_ι]; exact N.lie_mem hw
  exact ⟨N.toSubmodule, hv, hN, fun a _ => ReductiveDatum.envelopingAlgebra.map_mem_of_generators
    (envelopingAction φ V) N.toSubmodule (fun _ => key _) (fun _ => key _) (fun _ => key _) a⟩

variable (h : IsRootDatumOf G T κ D d φ b)
  (hV : ⨆ l ∈ characterLattice G T, LieModule.weightSpace V l = ⊤)
include h hV

/-- The weight spaces at the elements of the lattice span the module. -/
theorem IsRootDatumOf.iSup_weightSpace :
    ⨆ x, (LieModule.weightSpace V (d x)).toSubmodule = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule, LieSubmodule.toSubmodule_eq_top, ← top_le_iff, ← hV]
  refine iSup₂_le fun l hl => ?_
  rw [← h.range_weight] at hl
  obtain ⟨x, rfl⟩ := hl
  exact le_iSup (fun x => LieModule.weightSpace V (d x)) x

/-- The weight spaces for the torus are those for the coweights. -/
theorem IsRootDatumOf.weightSpace_eq (x : Λ) :
    (LieModule.weightSpace V (d x)).toSubmodule =
      ReductiveDatum.envelopingAlgebra.weightSpace D ℂ (envelopingAction φ V) x := by
  refine ReductiveDatum.eq_weightSpace_of_le (envelopingAction φ V)
    (W := fun x => (LieModule.weightSpace V (d x)).toSubmodule) (fun x v hv => ?_)
    (h.iSup_weightSpace V hV) x
  refine ReductiveDatum.envelopingAlgebra.mem_weightSpace.2 fun μ => ?_
  obtain ⟨t, ht, hμ⟩ := h.apply_h μ
  rw [envelopingAction_ι, ht, ← hμ]
  exact (LieModule.mem_weightSpace (d x) v).1 hv t

omit h hV

/-- The **classical representation** at `q = 1`: an object `V` of `Rep(G)`, for the connected
reductive group `G`, as an object of the category `Rep_q(G)` at `q = 1`, for the root datum `D` of
`G`.  So `V` is a module of the Lie algebra `𝔤` of `G` in which each vector lies in a
finite-dimensional submodule, and on which the Lie algebra `𝔱` of the torus `T` acts diagonally with
characters of `T` as weights.  The vector space is `V`, and

* the vectors of degree `x` are those on which `𝔱` acts through the character `d x`;
* `E_i^(r)` and `F_i^(r)` act as `e_i ^ r / r!` and `f_i ^ r / r!`, where `e_i` and `f_i` are the
  Chevalley generators of `𝔤`, the images under `φ` of those of `D`, and every `K_μ` acts as `1`.

For this the enveloping algebra of `D` acts through `φ`, and Lusztig's form of the quantum group at
`q = 1` through its homomorphism to the enveloping algebra, which is the quantum Frobenius
homomorphism at `q = 1`.

See more: standard textbooks
Convention: at `q = 1` the weights are seen by the grading and the binomial elements, not by the `K_μ`; such modules are the representations of `G`; complex groups of matrices, with the root datum as in `Published5.IsRootDatumOf`. -/
def IsRootDatumOf.classicalRep (h : IsRootDatumOf G T κ D d φ b) (V : Type) [AddCommGroup V]
    [Module ℂ V] [LieRingModule (lieAlgebra G) V] [LieModule ℂ (lieAlgebra G) V]
    (hfin : ∀ v : V, ∃ N : LieSubmodule ℂ (lieAlgebra G) V, v ∈ N ∧ Module.Finite ℂ N)
    (hV : ⨆ l ∈ characterLattice G T, LieModule.weightSpace V l = ⊤) :
    LusztigRep D ℂ 1 where
  V := V
  ρ := (envelopingAction φ V).comp
    (D.quantumFrobenius 1 : RestrictedUq D.latticeDatum ℂ 1 →ₐ[ℂ] D.envelopingAlgebra ℂ)
  weight x := (LieModule.weightSpace V (d x)).toSubmodule
  iSupIndep_weight := by
    rw [funext (h.weightSpace_eq V hV)]
    exact ReductiveDatum.envelopingAlgebra.iSupIndep_weightSpace _
  iSup_weight := h.iSup_weightSpace V hV
  K_apply μ x v _ := by
    rw [one_zpow, Units.val_one, one_smul]
    exact ReductiveDatum.IsQuantumFrobenius.pullback_K_apply (envelopingAction φ V)
      (D.quantumFrobenius 1) μ v
  kBinomial_apply i c t x v hv := by
    rw [h.weightSpace_eq V hV] at hv
    exact ReductiveDatum.kBinomial_apply_of_mem_weightSpace_one (envelopingAction φ V) hv i c t
  E_mem i r x v hv := by
    rw [h.weightSpace_eq V hV] at hv ⊢
    exact ReductiveDatum.E_mem_weightSpace_one (envelopingAction φ V) i r hv
  F_mem i r x v hv := by
    rw [h.weightSpace_eq V hV] at hv ⊢
    exact ReductiveDatum.F_mem_weightSpace_one (envelopingAction φ V) i r hv
  finite_E := ReductiveDatum.finite_E_one (envelopingAction φ V)
    (exists_finite_envelopingAction_mem V φ hfin)
    (funext (h.weightSpace_eq V hV) ▸ h.iSup_weightSpace V hV)
  finite_F := ReductiveDatum.finite_F_one (envelopingAction φ V)
    (exists_finite_envelopingAction_mem V φ hfin)
    (funext (h.weightSpace_eq V hV) ▸ h.iSup_weightSpace V hV)

end Published5

end
