import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.StandardForms.LieQuantization

/-!
# Quantisation of quasitriangular Lie bialgebras: statement

A quasitriangular Lie bialgebra over a field of characteristic zero has a quasitriangular
quantisation whose algebra is the undeformed `U(g)⟦h⟧`, and a triangular one has a triangular
quantisation of this kind.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace StandardForms

namespace LieQuantization

/-- **Etingof–Kazhdan: quantisation of quasitriangular Lie bialgebras.** Let `r` solve the
classical Yang–Baxter equation with `r + r₂₁` invariant. Then `δ x = ⁅x, r⁆` is the cobracket of
a Lie bialgebra, and there are a QUE algebra `A` and an element `R` of its completed tensor
square, given by their coefficients, such that
(1) the multiplication and unit of `A` are those of `U(g)⟦h⟧`, and `A / hA` is `U(g)` as a Hopf
algebra, the antipode included;
(2) `A` quantises `δ`: for every lift `X` of `x` in `g`, `Δ X - Δᵒᵖ X` vanishes modulo `h` and
its term of index `1` is `δ x`;
(3) `R` is a quasitriangular structure;
(4) `R` is `1 + h r` modulo `h²`;
(5) if `r + r₂₁ = 0`, then `(A, R)` is triangular: `R₂₁ R = 1`.

Catalogue: qt-thm-w-std-quantisation-of-quasitriangular-lie-bialgebras-e

See more: etingof-kazhdan-quantization-lie-bialgebras p.20 -/
theorem exists_quasitriangular_quantization (k : Type u) [Field k] [CharZero k]
    (g : Type v) [LieRing g] [LieAlgebra k g] (r : g ⊗[k] g)
    (hr : LieAlgebra.IsClassicalYangBaxter k r)
    (hinv : ∀ x : g, ⁅x, r + TensorProduct.comm k g g r⁆ = 0) :
    ∃ B : LieBialgebra k g, (∀ x : g, B.cobracket x = ⁅x, r⁆) ∧
      let U := UniversalEnvelopingAlgebra k g
      ∃ j : g →ₗ[k] U, (∀ x : g, j x = UniversalEnvelopingAlgebra.ι k x) ∧
        ∃ (A : QUEAlgebra k g) (R : ℕ → U ⊗[k] U),
        (A.mul = Pi.single 0 (LinearMap.mul' k U) ∧
          A.unit = Pi.single 0 (Algebra.linearMap k U) ∧
          ∀ x : g, A.antipode 0 (j x) = -j x) ∧
        (A.IsQuantization B.cobracket ∧
          ∀ (x : g) (X : ℕ → U), X 0 = j x →
            let D : ℕ → U ⊗[k] U := fun n =>
              (∑ p ∈ Finset.antidiagonal n, A.comul p.1 (X p.2)) -
                TensorProduct.comm k U U (∑ p ∈ Finset.antidiagonal n, A.comul p.1 (X p.2))
            D 0 = 0 ∧ D 1 = TensorProduct.map j j (B.cobracket x)) ∧
        A.IsQuasitriangular R ∧
        (R 0 = 1 ∧ R 1 = TensorProduct.map j j r) ∧
        (r + TensorProduct.comm k g g r = 0 → IsTriangular A R) :=
  sorry

end LieQuantization

end StandardForms

end
