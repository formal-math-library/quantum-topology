import Canon.Lie.StandardRMatrix
import Canon.LinearAlgebraicGroup.LieAlgebra
import Canon.LinearAlgebraicGroup.Torus
import Canon.QuantumGroup.ClassicalRep

/-!
# The root datum of a complex reductive group

A connected reductive subgroup `G` of `GL n ℂ` with a maximal torus `T` and a system of simple
roots has a root datum `D`: its weights are the characters of `T`, and the Lie algebra of `G` has
Chevalley generators, which satisfy the relations of the Lie algebra presented by `D`.  A
finite-dimensional module of the Lie algebra of `G` on which the Lie algebra of `T` acts diagonally
with weights in the weight lattice is then an object of the category `Rep(D)` of modules of the
enveloping algebra.

## Main definitions

* `Published2.ReductiveGroup.HasRootDatum G T D w φ`: `D` is the root datum of `G` and `T`.
* `Published2.ReductiveGroup.HasRootDatum.classicalRep`: a module of the Lie algebra of `G` with
  integral weights as an object of `Rep(D)`.
-/

noncomputable section

namespace Published2.ReductiveGroup

open LinearAlgebraicGroup QuantumGroup QuantumGroup.ReductiveDatum

attribute [local instance] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I] {Λ : Type*}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The **root datum of a complex reductive group**: the subgroup `G` of `GL n ℂ` is a connected
reductive group with maximal torus `T`, and `D` is its root datum, for some system of simple roots.
The map `w` sends a weight of `D` to the differential of a character of `T`, a linear form on the
Lie algebra `𝔥` of `T`, and `φ` sends the Lie algebra that the Chevalley–Serre relations of `D`
present to the Lie algebra of `G`, such that

* `w` maps the weight lattice of `D` onto the character lattice `X*(T)`;
* the elements `φ e_i`, `φ f_i` are Chevalley generators of the Lie algebra of `G` for the simple
  roots `w α_i`;
* `φ h_μ` is the element of `𝔥` on which every weight `x` takes the value `⟨x, μ⟩`, so that it is
  the coroot `⁅φ e_i, φ f_i⁆` for `μ = α_i^∨`.

Then `w` is an isomorphism onto `X*(T)`, and `φ` is onto the Lie algebra of `G`.

See more: getz-hahn p.13
See more: bzbj-integrating-quantum-groups p.50; entries p.7272
Convention: the root datum is based and the simple root vectors, which it leaves open, are given by `φ`; `G` is embedded in `GL n ℂ` and the characters of `T` are given by their differentials. -/
structure HasRootDatum (G T : Subgroup (GL n ℂ)) (D : ReductiveDatum I Λ)
    (w : Λ →+ Module.Dual ℂ (lieSubalgebra G T)) (φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G) :
    Prop where
  /-- The group is reductive. -/
  isReductive : IsReductive G
  /-- The group is connected. -/
  isConnected : @IsConnected (GL n ℂ) (zariskiTopology n ℂ) (G : Set (GL n ℂ))
  /-- The subgroup `T` is a maximal torus. -/
  isMaximalTorus : IsMaximalTorus G T
  /-- The weights are the characters of the torus. -/
  range_eq : w.range = characterLattice G T
  /-- The generators `e_i` and `f_i` go to Chevalley generators for the simple roots. -/
  isChevalleyGenerators : (lieSubalgebra G T).IsChevalleyGenerators (fun i => w (D.root i))
    (fun i => φ (lieAlgebra.e D ℂ i)) fun i => φ (lieAlgebra.f D ℂ i)
  /-- The generator `h_μ` goes to the coweight `μ`, as an element of the Lie algebra of `T`. -/
  exists_coweight : ∀ μ : Λ →+ ℤ, ∃ H : lieSubalgebra G T,
    (H : lieAlgebra G) = φ (lieAlgebra.h D ℂ μ) ∧ ∀ x, w x H = μ x

namespace HasRootDatum

variable {G T : Subgroup (GL n ℂ)} {D : ReductiveDatum I Λ}
  {w : Λ →+ Module.Dual ℂ (lieSubalgebra G T)} {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A vector on which the Lie algebra of the torus acts by a weight of `D` lies in the sum of the
weight spaces of the enveloping algebra. -/
private theorem mem_iSup_weightSpace (h : HasRootDatum G T D w φ)
    (ρ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) {x : Λ} {v : V}
    (hv : ∀ H : lieSubalgebra G T, ρ H v = w x H • v) :
    v ∈ ⨆ y, envelopingAlgebra.weightSpace D ℂ (envelopingAlgebra.lift D ℂ (ρ.comp φ)) y := by
  refine Submodule.mem_iSup_of_mem x (envelopingAlgebra.mem_weightSpace.2 fun μ => ?_)
  obtain ⟨H, hH, hw⟩ := h.exists_coweight μ
  rw [envelopingAlgebra.lift_ι, LieHom.comp_apply, ← hH, hv, hw]

/-- A **module of the Lie algebra of a reductive group as an object of `Rep(D)`**, for the root
datum `D` of the group.  The module `V` has finite dimension, and it is spanned by vectors on which
the Lie algebra of the maximal torus acts by a weight of `D`.  The enveloping algebra of `D` acts
on `V` through the presentation `φ`: the Chevalley generators `e_i` and `f_i` of `D` act as those
of the Lie algebra of `G`.

See more: ganev-jordan-safronov p.7
Convention: this is the classical enveloping algebra of that page, the case `q = 1`, where the generators `K_μ` of the quantum group act as the identity; over the complex numbers and in finite dimension. -/
def classicalRep (h : HasRootDatum G T D w φ) [Module.Finite ℂ V]
    (ρ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hρ : ⨆ x : Λ, ⨅ H : lieSubalgebra G T, Module.End.eigenspace (ρ H) (w x H) = ⊤) :
    ClassicalRep D ℂ where
  V := V
  ρ := envelopingAlgebra.lift D ℂ (ρ.comp φ)
  locallyFinite _ := ⟨⊤, trivial, inferInstance, fun _ _ _ => trivial⟩
  iSup_weightSpace := eq_top_iff.2 <| hρ.ge.trans <| iSup_le fun x v hv =>
    h.mem_iSup_weightSpace ρ fun H => by
      simpa using (Submodule.mem_iInf _).1 hv H

end HasRootDatum

end Published2.ReductiveGroup

end
