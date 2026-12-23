/-
Tests for the root datum of GL_N.
-/
import Canon.QuantumGroup.GlDatum
import Canon.QuantumGroup.GlVector
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Mathlib.Tactic.FinCases

/-!
# Tests for the root datum of `GL_N`

The simple roots and coroots of `GL_3` and their agreement with the datum `gl3`, every pairing with
a unit weight, agreement of the lattice data with `glLattice N`, the torus `GL_1`, and the fact
that for `N ≥ 1` the datum is neither simply connected nor adjoint.
-/

namespace QuantumGroup.GlDatumSanity

open ReductiveDatum

/-- The roots and coroots of `GL_3` are those of the datum `gl3`. -/
theorem three :
    (gl 3).root 0 = ![1, -1, 0] ∧ (gl 3).root 1 = ![0, 1, -1] ∧
      (∀ x, (gl 3).coroot 0 x = x 0 - x 1) ∧ (∀ x, (gl 3).coroot 1 x = x 1 - x 2) ∧
      (gl 3).root = gl3.root ∧ (gl 3).cartan = glCartan 3 := by
  refine ⟨by decide, by decide, fun x => rfl, fun x => rfl, by decide, rfl⟩

/-- For every `N` the simple root and the simple coroot have the coordinates `1` at `p`, `-1` at
`p + 1`, and `0` elsewhere. -/
theorem coordinates (N : ℕ) (p : Fin (N - 1)) (a : Fin N) :
    (gl N).root p a = (if (a : ℕ) = p then 1 else 0) - (if (a : ℕ) = p + 1 then 1 else 0) ∧
      (gl N).coroot p (Pi.single a 1) =
        (if (a : ℕ) = p then 1 else 0) - (if (a : ℕ) = p + 1 then 1 else 0) := by
  constructor <;>
  simp [gl, Pi.single_apply, Fin.ext_iff, eq_comm]

/-- The lattice data agree with those of the quantum group of `gl_N` on `glLattice N`, a coweight
`μ` corresponding to the vector of its values on the unit weights. -/
theorem latticeDatum_glLattice (N : ℕ) (p : Fin (N - 1)) (μ : (Fin N → ℤ) →+ ℤ) :
    (gl N).latticeDatum.pairing p μ =
        (glLattice N).pairing p (fun a => μ (Pi.single a 1)) ∧
      (fun a => (gl N).latticeDatum.root p (Pi.single a 1)) = (glLattice N).root p := by
  constructor
  · simp [gl, glLattice]
  · funext a
    rw [latticeDatum_root]
    show _ = ((Pi.single (⟨p, _⟩ : Fin N) (1 : ℤ) - Pi.single (⟨p + 1, _⟩ : Fin N) 1 :
      Fin N → ℤ)) a
    simp [gl, glCartan, CartanDatum.typeA, CartanDatum.ofSymm, Pi.single_apply,
      Fin.ext_iff, eq_comm]

/-- `GL_1` is a torus of rank one: there is no root. -/
theorem one : IsEmpty (Fin (1 - 1)) ∧ Module.finrank ℤ (Fin 1 → ℤ) = 1 :=
  ⟨Fin.isEmpty, by simp⟩

/-- The determinant weight `(1, …, 1)` pairs to zero with every coroot, so the group is not
semisimple; the first unit weight pairs to one with the first coroot. -/
theorem central_weight (N : ℕ) (p : Fin (N - 1)) :
    (gl N).coroot p (fun _ => 1) = 0 ∧
      (gl N).coroot p (Pi.single ⟨p, by have := p.isLt; omega⟩ 1) = 1 := by
  constructor
  · simp [gl]
  · simp [gl]

/-- For `N ≥ 1` the group is not adjoint, as the roots do not generate the weights: their
coordinates sum to zero. -/
theorem closure_root_ne_top {N : ℕ} (hN : 0 < N) :
    AddSubgroup.closure (Set.range (gl N).root) ≠ ⊤ := fun h => by
  have hle : AddSubgroup.closure (Set.range (gl N).root) ≤
      (∑ a, Pi.evalAddMonoidHom (fun _ : Fin N => ℤ) a).ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨p, rfl⟩
    simp [gl]
  have h1 := hle (h ▸ AddSubgroup.mem_top (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℤ)))
  simp at h1

/-- For `N ≥ 1` the group is not simply connected, as the coroots do not generate the coweights:
they vanish on the determinant weight. -/
theorem closure_coroot_ne_top {N : ℕ} (hN : 0 < N) :
    AddSubgroup.closure (Set.range (gl N).coroot) ≠ ⊤ := fun h => by
  have hle : AddSubgroup.closure (Set.range (gl N).coroot) ≤
      (AddMonoidHom.eval (fun _ : Fin N => (1 : ℤ)) : ((Fin N → ℤ) →+ ℤ) →+ ℤ).ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨p, rfl⟩
    exact (central_weight N p).1
  have h1 := hle (h ▸ AddSubgroup.mem_top (Pi.evalAddMonoidHom (fun _ => ℤ) (⟨0, hN⟩ : Fin N)))
  simp at h1

end QuantumGroup.GlDatumSanity
