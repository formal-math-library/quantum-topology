/-
The root datum of GL_N.
-/
import Canon.QuantumGroup.GlCartan
import Canon.QuantumGroup.ReductiveDatum
import Canon.Lemmas.RootSystem.TypeAFinite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The root datum of `GL_N`

`QuantumGroup.ReductiveDatum.gl N` is the based root datum of `GL_N` with the diagonal torus and
the upper triangular Borel subgroup: the quantum group of `GL_N` in Lusztig's form, the Lie algebra
`𝔤𝔩_N` and the quantum Frobenius between them are those of this datum.
-/

namespace QuantumGroup.ReductiveDatum

/-- The root datum of `GL_N`: the weight lattice is `ℤ^N`, the simple root `α_p` is
`ε_p - ε_(p+1)`, and the simple coroot `α_p^∨` takes a weight `x` to `x_p - x_(p+1)`.

See more: standard textbooks
Convention: the Borel subgroup is that of upper triangular matrices; indices start at 0, so `p` runs over `Fin (N - 1)` and the weight of the `a`-th basis vector of `ℂ^N` is the `a`-th unit vector. -/
def gl (N : ℕ) : ReductiveDatum (Fin (N - 1)) (Fin N → ℤ) where
  cartan := glCartan N
  isFiniteType := CartanDatum.isFiniteType_typeA _
  isNormalized := fun _ hs _ => ⟨hs.choose, hs.choose_spec, rfl⟩
  root p :=
    Pi.single (⟨p, by have := p.isLt; omega⟩ : Fin N) 1 -
      Pi.single (⟨p + 1, by have := p.isLt; omega⟩ : Fin N) 1
  coroot p :=
    Pi.evalAddMonoidHom (fun _ => ℤ) (⟨p, by have := p.isLt; omega⟩ : Fin N) -
      Pi.evalAddMonoidHom (fun _ => ℤ) (⟨p + 1, by have := p.isLt; omega⟩ : Fin N)
  coroot_root i j := by
    simp only [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply,
      AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply, Pi.sub_apply, Pi.single_apply,
      Fin.ext_iff]
    split_ifs <;> omega

end QuantumGroup.ReductiveDatum
