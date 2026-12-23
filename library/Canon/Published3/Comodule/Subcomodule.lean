/-
Subcomodules and quotient comodules.
-/
import Canon.Lemmas.Comodule.ActComm

/-!
# Subcomodules and quotient comodules

Let `M` be a finite-dimensional right comodule over a coalgebra `A` over a field.  A subspace `W`
of `M` which the coaction sends into `W ⊗ A` is itself a comodule, and so is the quotient `M ⧸ W`.
For a map of comodules the kernel and the image are such subspaces; the subcomodule on the kernel
and the quotient by the image are the kernel and the cokernel in the category of comodules.

## Main definitions

* `Published3.subcomodule M W hW`: the subspace `W` with the restricted coaction.
* `Published3.quotientComodule M W hW`: the quotient `M ⧸ W` with the induced coaction.
-/

open scoped TensorProduct

universe u v

namespace Published3

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]
  (M : FDComod k A) (W : Submodule k M)

/-- The *subcomodule* of a finite-dimensional right comodule `M` on a subspace `W` with
`coact W ⊆ W ⊗ A`: the vector space `W` with the coaction of `M` restricted to it.

Convention: comodules are finite-dimensional here, the objects of the category of Proposition 1.9.5.

See more: egno-tensor-categories p.29 -/
noncomputable def subcomodule
    (hW : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) : FDComod k A :=
  FDComod.ofStable M W fun φ w hw => by
    obtain ⟨t, ht⟩ := hW w hw
    rw [FDComod.act_apply, ← ht, FDComod.rid_lTensor_rTensor]
    exact Subtype.property _

/-- If `coact W ⊆ W ⊗ A`, then the coaction modulo `W` vanishes on `W`. -/
theorem le_ker_rTensor_mkQ_comp_coact
    (hW : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) :
    W ≤ LinearMap.ker (W.mkQ.rTensor A ∘ₗ M.coact) := fun w hw => by
  obtain ⟨t, ht⟩ := hW w hw
  have h : W.mkQ ∘ₗ W.subtype = 0 :=
    LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero W).2 x.2
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← ht, ← LinearMap.rTensor_comp_apply, h,
    LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- The *quotient comodule* of a finite-dimensional right comodule `M` by a subspace `W` with
`coact W ⊆ W ⊗ A`: the vector space `M ⧸ W`, where the coaction of the class of `m` is the class of
`coact m` in `(M ⧸ W) ⊗ A`.

Convention: comodules are finite-dimensional here.

See more: standard notion (Stufler, Hopf algebras, Section 5, Definition 5.1) -/
noncomputable def quotientComodule
    (hW : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) : FDComod k A :=
  FDComod.ofSurjective M W.mkQ W.mkQ_surjective
    (W.liftQ (W.mkQ.rTensor A ∘ₗ M.coact) (le_ker_rTensor_mkQ_comp_coact M W hW))
    (W.liftQ_mkQ _ _)

end Published3
