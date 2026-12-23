/-
The deformation functor, from the representations of a Lie algebra to those of a quantized
enveloping algebra.
-/
import Canon.Lemmas.DrinfeldCategory.TwistFunctor

/-!
# The deformation functor

Let `A` be an algebra over `k[[ℏ]]`, such as the quantum group `U_ℏ(g)` of a semisimple Lie algebra
`g`, and let `ψ` be an isomorphism of algebras from `A` onto `U(g)[[ℏ]]`.  Through `ψ` a
representation `V[[ℏ]]` of `g` becomes a representation of `A`, its deformation.

## Main definitions

* `Published5.deformation ψ`: the functor that sends a representation of `g` to its deformation.

## See more

* V. G. Drinfeld, *Quasi-Hopf algebras*, Leningrad Math. J. 1 (1990)
* P. Etingof, D. Kazhdan, *Quantization of Lie bialgebras, I*, Section 6.3
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Section 8.27.7
-/

universe u v

open CategoryTheory PowerSeries

namespace Published5

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- A morphism of representations of `g` commutes with the action of `U(g)[[ℏ]]`. -/
theorem intertwines_extend_act {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y)
    (a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.Intertwines f.1 (Hadic.FormalSeries.extend X.act a)
      (Hadic.FormalSeries.extend Y.act a) :=
  FormalHom.comp_ofSeries_extend (fun u => TopologicallyFreeLieModule.comp_act f.2 u) _

variable {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  (ψ : A ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))

/-- The **deformation functor** of an algebra `A` over `k[[ℏ]]` with an isomorphism `ψ` onto
`U(g)[[ℏ]]`.  It sends a topologically free representation `V[[ℏ]]` of the Lie algebra `g` to the
representation of `A` on `V[[ℏ]]` in which `a` acts as the series `ψ a` over `U(g)` does, and it
keeps the linear map of a morphism.

See more: etingof-kazhdan-quantization-lie-bialgebras p.21
See more: egno-tensor-categories p.286
Convention: the source has `A = U_q(g)` over `ℂ[[ℏ]]` and `ψ` the identity modulo `ℏ`; here `A`, `ψ` and the commutative ring `k` are arbitrary. -/
noncomputable def deformation :
    TopologicallyFreeLieModule k g ⥤ Hadic.TopologicallyFreeModule k A where
  obj X := { V := X.V, ρ := (Hadic.FormalSeries.extend X.act).comp ψ.toAlgHom }
  map f := ⟨f.1, fun a => intertwines_extend_act f (ψ a)⟩

end Published5
