/-
The permutation modules of the Hecke algebra of type A.
-/
import Canon.Lemmas.Links.Hecke.TensorSpace

/-!
# Permutation modules of the Hecke algebra of type A

The Hecke algebra of type A acts on the tensor power `V^{⊗n}` of a free module `V` with the basis
`e_0, …, e_{N-1}` (`Published.Hecke.tensorRep`).  A generator exchanges two neighbouring basis
vectors in a tensor `e_{w 0} ⊗ ⋯ ⊗ e_{w (n - 1)}` and adds a multiple of this tensor, so the number
of times that each basis vector occurs does not change.  The tensors with given numbers span a
subrepresentation.  For the quantum group of `gl_N` it is a weight space of `V^{⊗n}`.

## Main definitions

* `Published.Hecke.permutationModule`: the submodule of `V^{⊗n}`.
* `Published.Hecke.permutationRep`: the representation of the Hecke algebra on it.
-/

namespace Published.Hecke

open TensorProduct

variable {R : Type*} [CommRing R] {N n : ℕ}

variable (R n) in
/-- The *permutation module* `M^b` of a composition `b` of `n`: the submodule of the tensor power
`V^{⊗n}` that is spanned by the tensors `e_{w 0} ⊗ ⋯ ⊗ e_{w (n - 1)}` of basis vectors in which each
`e_i` occurs precisely `b i` times.  If the sum of the numbers `b i` is not `n`, it is zero.

See more: liu-peng-proof-labastida-marino p.14 -/
noncomputable def permutationModule (b : Fin N → ℕ) : Submodule R (⨂[R]^n (Fin N → R)) :=
  Submodule.span R (word R '' {w : Fin n → Fin N | ∀ i, (Finset.univ.filter (w · = i)).card = b i})

/-- Exchanging two letters of a word does not change how often each letter occurs. -/
theorem card_filter_exchanged (w : Fin n → Fin N) (k : Fin (n - 1)) (i : Fin N) :
    (Finset.univ.filter (exchanged w k · = i)).card = (Finset.univ.filter (w · = i)).card :=
  Finset.card_equiv (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩) fun j => by
    rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
    rfl

/-- The Hecke algebra preserves the permutation modules. -/
theorem tensorRep_mem_permutationModule (q : Rˣ) {b : Fin N → ℕ}
    (h : HeckeAlgebraB R ((q : R) - (q⁻¹ : Rˣ)) 1 n) {x : ⨂[R]^n (Fin N → R)}
    (hx : x ∈ permutationModule R n b) : tensorRep q N n h x ∈ permutationModule R n b := by
  have hh : h ∈ Algebra.adjoin R (Set.range (HeckeAlgebraB.T _ _)) := by
    rw [HeckeAlgebraB.adjoin_range_T]
    trivial
  induction hh using Algebra.adjoin_induction generalizing x with
  | mem h hh =>
    obtain ⟨i, rfl⟩ := hh
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have hw0 : word R w ∈ permutationModule R n b := Submodule.subset_span ⟨w, hw, rfl⟩
      have hw1 : word R (exchanged w i) ∈ permutationModule R n b :=
        Submodule.subset_span ⟨_, fun j => (card_filter_exchanged w i j).trans (hw j), rfl⟩
      rw [tensorRep_T_word]
      split_ifs
      · exact Submodule.smul_mem _ _ hw0
      · exact Submodule.add_mem _ hw1 (Submodule.smul_mem _ _ hw0)
      · exact Submodule.add_mem _ hw1 (Submodule.zero_mem _)
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Submodule.smul_mem _ _ hx
  | add h h' _ _ hh hh' =>
    rw [map_add]
    exact Submodule.add_mem _ (hh hx) (hh' hx)
  | mul h h' _ _ hh hh' =>
    rw [map_mul]
    exact hh (hh' hx)

/-- The representation of the Hecke algebra `T i * T i = (q - q⁻¹) • T i + 1` of type A on the
permutation module `M^b`, by restriction of its representation on the tensor power `V^{⊗n}`.

See more: liu-peng-proof-labastida-marino p.14
See more: crampe-d-andecy-fused-braids-centralisers p.27
Convention: `q` is the `q^{-1/2}` of Liu and Peng; Crampé and Poulain d'Andecy have the action on the whole of `V^{⊗n}`, of which this is the restriction to the submodule, with the basis of `V` numbered backwards; generators, places and letters are numbered from 0. -/
noncomputable def permutationRep (q : Rˣ) (b : Fin N → ℕ) :
    HeckeAlgebraB R ((q : R) - (q⁻¹ : Rˣ)) 1 n →ₐ[R] Module.End R (permutationModule R n b) where
  toFun h := (tensorRep q N n h).restrict fun _ => tensorRep_mem_permutationModule q h
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' h h' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_add' h h' := LinearMap.ext fun x => Subtype.ext (by simp)
  commutes' r := LinearMap.ext fun x => Subtype.ext (by simp)

end Published.Hecke
