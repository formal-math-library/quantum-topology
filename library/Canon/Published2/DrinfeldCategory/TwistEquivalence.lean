/-
Twist equivalences between topological bialgebras and Drinfeld's quasi-Hopf algebras.
-/
import Canon.Hadic.TensorSquare
import Canon.Lie.LegPair

/-!
# Twist equivalences

For a Lie algebra `g` with a symmetric invariant tensor `t`, Drinfeld's quasi-Hopf algebra is
`U(g)[[ℏ]]` with the coproduct of `U(g)`, the R-matrix `exp(ℏ t / 2)` and an associator `Φ`.

## Main definition

* `Published2.DrinfeldCategory.IsTwistEquivalence Δ ε R t Φ ψ F`: the isomorphism `ψ` and the twist
  `F` identify an algebra with coproduct `Δ`, counit `ε` and R-matrix `R` with a twist of it.
-/

universe u v w

namespace Published2.DrinfeldCategory

open Hadic Hadic.FormalSeries PowerSeries TensorProduct UniversalEnvelopingAlgebra

/-- A **twist equivalence**, or gauge equivalence, between an algebra `A` over `k[[ℏ]]` with the
coproduct `Δ`, the counit `ε` and the R-matrix `R`, and Drinfeld's quasi-Hopf algebra `U(g)[[ℏ]]` with
the coproduct `Δ₀` and the counit of `U(g)`, the R-matrix `exp(ℏ t / 2)` and the associator `Φ`.  It
consists of an isomorphism of algebras `ψ : A → U(g)[[ℏ]]` and an invertible series `F` in
`U(g)^{⊗ 2}[[ℏ]]` with constant term `1` and `(ε ⊗ id)(F) = (id ⊗ ε)(F) = 1`, such that `ψ` carries the
structure of `A` to the twist by `F`: the counit to the counit, the coproduct to `x ↦ F Δ₀(x) F⁻¹` and
the R-matrix to `F₂₁ exp(ℏ t / 2) F⁻¹`, while the associator of the twist,
`F₂₃ (id ⊗ Δ₀)(F) Φ (Δ₀ ⊗ id)(F)⁻¹ F₁₂⁻¹`, is `1`.  By Drinfeld's theorem the quantised enveloping
algebra `U_ℏ(g)` of a semisimple Lie algebra has one.

See more: le-murakami-universal-vk p.21
See more: egno-tensor-categories p.128
Convention: the two structures may live on two algebras, which `ψ` identifies; the twist `J` of the second page is `F⁻¹`.  No law is asked of `Δ`, `ε`, `R` and `Φ` themselves: those of a quasi-triangular bialgebra pass from one side to the other. -/
structure IsTwistEquivalence {k : Type u} [CommRing k] [Algebra ℚ k] {A : Type v} [Ring A]
    [Algebra k⟦X⟧ A] (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧)
    (R : completedTensor k A A) {g : Type w} [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g)
    (Φ : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)⟦X⟧)
    (ψ : A ≃ₐ[k⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k g))
    (F : ((⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)⟦X⟧)ˣ) : Prop where
  /-- The constant term of the twist is `1`. -/
  coeff_zero : coeff 0 F.1 = 1
  /-- The counit sends both factors of the twist to `1`. -/
  counit_twist (i : Fin 2) : PowerSeries.map (counitAt k g i).toRingHom F.1 = 1
  /-- The isomorphism carries the counit to the counit. -/
  counit (x : A) : PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
    (toPowerSeries (ψ x)) = ε x
  /-- The isomorphism carries the coproduct to the twisted coproduct. -/
  comul (x : A) : toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g)
      (completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ x))) =
    F.1 * PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom (toPowerSeries (ψ x)) *
      F⁻¹.1
  /-- The isomorphism carries the R-matrix to the twisted R-matrix. -/
  rMatrix : toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g)
      (completedTensorMap k ψ.toAlgHom ψ.toAlgHom R)) =
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom F.1 *
      expHalf k g t * F⁻¹.1
  /-- The twisted associator is `1`. -/
  associator : twistedAssociator k g F⁻¹ Φ = 1

end Published2.DrinfeldCategory
