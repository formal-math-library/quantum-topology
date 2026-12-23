/-
The quantum affine algebra of `sl(2)` at a node, and restriction to it.
-/
import Canon.Lemmas.Links2.QuantumLoop.Node
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Restriction to a node

The generators of a quantum affine algebra at one node `i` are the images of the generators of the
quantum affine algebra of `sl(2)` with the parameter `q_i`.

## Main definitions

* `Published2.QuantumLoop.nodeHom C q i`: this homomorphism.
* `Published2.QuantumLoop.nodeRestriction C q i`: the restriction of modules along it.
-/

noncomputable section

universe v

namespace Published2.QuantumLoop

open CategoryTheory QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ) (i : I)

/-- The homomorphism from the quantum affine algebra of `sl(2)` with the parameter `q_i` to that of
the Cartan datum `C` with the parameter `q`, at the node `i`: it takes `x^±_r` to `x^±_{i,r}` and
`φ^±_r` to `φ^±_{i,r}`.

See more: chari-a-n-pressley-quantum-affine-algebras p.14
Convention: the central elements `c^{±1/2}`, which the source does not mention here, go to `c^{±1/2}`. -/
def nodeHom : QuantumAffine CartanDatum.slTwo (qPow C q i) →ₐ[ℂ] QuantumAffine C q :=
  QuantumAffine.lift (nodeValue C q i) (lift_nodeValue_rel C q i)

/-- The **restriction to the node `i`** of the modules over a quantum affine algebra: the same space
as a module over the quantum affine algebra of `sl(2)` with the parameter `q_i`, on which `x^±_r`
and `φ^±_r` act as `x^±_{i,r}` and `φ^±_{i,r}`.

See more: frenkel-reshetikhin-q-characters-representations p.9
Convention: the source restricts to the subalgebra that the generators of the node generate, and identifies it with the quantum affine algebra of `sl(2)`; the restriction is taken along that identification. -/
def nodeRestriction : ModuleCat.{v} (QuantumAffine C q) ⥤
    ModuleCat.{v} (QuantumAffine CartanDatum.slTwo (qPow C q i)) :=
  ModuleCat.restrictScalars (nodeHom C q i).toRingHom

end Published2.QuantumLoop
