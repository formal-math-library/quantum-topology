/-
The classical limit of a module over the h-adic quantized enveloping algebra.
-/
import Canon.Published3.QuantumGroup.UhClassicalLimit

/-!
# The classical limit of a module over `U_h(𝔤)`

For a module `M` over the quantized enveloping algebra `U_h(𝔤)` the quotient `M / h M` is a module
over `U_h(𝔤) / h U_h(𝔤)`, which is the enveloping algebra of `𝔤`.

## Main definition

* `Published3.DrinfeldJimbo.moduleLimit ρ`: this module over the enveloping algebra, for the
  representation `ρ` of `U_h(𝔤)` on `M`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup

variable {k : Type*} [Field k] [Algebra ℚ k] {I : Type*} [DecidableEq I] {C : CartanDatum I}
  {t : k⟦X⟧} {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [Module k M] [IsScalarTower k k⟦X⟧ M]

/-- The endomorphism of `M / h M` that an endomorphism of a module `M` over the power series in `h`
induces, as a homomorphism of rings. -/
def reduceEnd : Module.End k⟦X⟧ M →+*
    Module.End k (M ⧸ (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ M)) where
  toFun f := (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top _ f)).restrictScalars k
  map_one' := LinearMap.ext (by rintro ⟨m⟩; rfl)
  map_mul' _ _ := LinearMap.ext (by rintro ⟨m⟩; rfl)
  map_zero' := LinearMap.ext (by rintro ⟨m⟩; rfl)
  map_add' _ _ := LinearMap.ext (by rintro ⟨m⟩; rfl)

/-- The action of `U_h(𝔤) / h U_h(𝔤)` on `M / h M`, for a representation of `U_h(𝔤)` on `M`. -/
def modHAction (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ M) : UhB.ModH k C t →ₐ[k]
    Module.End k (M ⧸ (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ M)) :=
  { (UhB.hCon k C t).lift (reduceEnd.comp (ρ : UhB k C t →+* Module.End k⟦X⟧ M))
      fun x y ⟨z, hz⟩ => (RingCon.ker_apply _).2 <| LinearMap.ext <| by
        rintro ⟨m⟩
        refine (Submodule.Quotient.eq _).2 ?_
        change ρ x m - ρ y m ∈ _
        rw [← LinearMap.sub_apply, ← map_sub, hz, map_smul]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top with
    commutes' := fun c => LinearMap.ext <| by
      rintro ⟨m⟩
      exact congrArg Submodule.Quotient.mk
        ((LinearMap.congr_fun (ρ.commutes (PowerSeries.C c)) m).trans (algebraMap_smul k⟦X⟧ c m)) }

/-- The **classical limit** of a representation `ρ` of the quantized enveloping algebra `U_h(𝔤)` of
a Cartan datum on a module `M` over the power series in `h`: the representation of the enveloping
algebra `U(𝔤)` on the vector space `M / h M` in which the reduction modulo `h` of an element `x` of
`U_h(𝔤)` sends the class of `m` to the class of `x m`.

Original citation: Chari, Pressley, A Guide to Quantum Groups.
See more: standard notion (Etingof and Semenyakin, A brief introduction to quantum groups, arXiv:2106.05252,
Definition 4.5)
Convention: `𝔤` is given by Serre's presentation over a field of characteristic zero, with one `h_i` for each index; the parameter of `U_h(𝔤)` is `q = e^{t h}` for a power series `t`. -/
def moduleLimit (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ M) :
    UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k]
      Module.End k (M ⧸ (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ M)) :=
  (modHAction ρ).comp (modHEquiv k C t).symm.toAlgHom

end Published3.DrinfeldJimbo

end
