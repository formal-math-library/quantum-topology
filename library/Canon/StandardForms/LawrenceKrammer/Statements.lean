import Canon.Braid.Basic
import Canon.Braid.Homological.HalfTwist
import Canon.Braid.Homological.Representation
import Canon.LawrenceKrammer.Matrix
import Canon.StandardForms.LawrenceKrammer
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The matrices of the Lawrence–Krammer representation

Bigelow's Theorem 4.1 for an arbitrary set of punctures of the unit disc: the covering of the
space of pairs belongs to the kernel of `φ`, its second homology is free, and the standard Artin
generators act by the six-case formula.
-/

namespace StandardForms.LawrenceKrammer

open Braid

/-- **Bigelow's matrices.**  Let `D` be the closed unit disc, `P` a set of `n ≥ 1` interior
punctures, `C` the space of unordered pairs of distinct unpunctured points, based at the pair
`c₀` of boundary points `PairConfig.base P`, and `C̃ = LKCover P`.  Then

* `C̃` is path connected, `φ = windingHom P` maps the fundamental group of `C` at `c₀` onto
  `ℤ × ℤ`, and a path lifting a loop `γ` ends at the translate of its origin by `φ γ`, so it is
  closed exactly when `φ γ = 1`;
* if one point of a pair runs once counterclockwise round a circle enclosing exactly one
  puncture and the other stands still outside, every lift ends at the translate by `q = (1, 0)`;
  if the two points change places by a counterclockwise half turn of a disc without punctures,
  at the translate by `t = (0, 1)`;
* a homeomorphism `h` in `discHomeoGroup P` fixes `c₀`, and its lift lies above its action,
  commutes with the covering transformations and fixes every point `x` above `c₀`; it is the
  only continuous map above the action that fixes `x`; it fixes as well every point above any
  pair of boundary points, so any two such points may stand for `d₁` and `d₂`;
* the second homology of `C̃` is free of rank `n (n - 1) / 2` over the group ring of `ℤ × ℤ`;
* some homeomorphism of the disc fixing the boundary pointwise carries the standard punctures
  onto `P`, and for each such `g` there is an isomorphism of Artin's braid group with the braid
  group of the punctured disc sending `σ i` to the class of the conjugate by `g` of the half
  twist of the standard punctures `i` and `i + 1`; over the fraction field `K` the space
  `K ⊗ H₂` then has a basis indexed by the pairs `j < k` in which every `σ i` has the matrix
  `LawrenceKrammer.genMatrix q t n i`.

Convention: `D` is the closed unit disc centred at the origin, as in the source's proof (every closed disc is homeomorphic to it); punctures, strands, generators and the indices `j < k` are numbered from 0.

Catalogue: qt-thm-w-std-lawrence-krammer-representation-matrix-formula -/
theorem artinGenerators_matrix (n : ℕ) (hn : 1 ≤ n) (P : Finset (Metric.ball (0 : ℂ) 1))
    (hP : P.card = n) :
    PathConnectedSpace (LKCover P) ∧
      (Function.Surjective (windingHom P) ∧
        ∀ (γ : Path (PairConfig.base P) (PairConfig.base P)) (Γ : C(unitInterval, LKCover P)),
          (∀ s, (LKCover P).proj (Γ s) = γ s) →
            Γ 1 = LKCover.deck P
                (windingHom P (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
                (Γ 0) ∧
              (Γ 1 = Γ 0 ↔
                windingHom P (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1)) ∧
      (∀ (α β : C(unitInterval, Metric.closedBall (0 : ℂ) 1))
        (hα : ∀ s, ∀ p ∈ P, (α s : ℂ) ≠ (p : ℂ)) (hβ : ∀ s, ∀ p ∈ P, (β s : ℂ) ≠ (p : ℂ))
        (hαβ : ∀ s, α s ≠ β s),
        (∀ Γ : C(unitInterval, LKCover P),
          (∀ s, (LKCover P).proj (Γ s) = pairArc P α β hα hβ hαβ s) →
          (∀ p ∈ P, ∀ (r : ℝ) (y : ℂ), 0 < r → r < ‖y - p‖ →
            (∀ p' ∈ P, ‖(p' : ℂ) - p‖ ≤ r → p' = p) →
            (∀ s : unitInterval,
              (α s : ℂ) = p + r * Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I) ∧
                (β s : ℂ) = y) →
              Γ 1 = LKCover.deck P (Multiplicative.ofAdd (1, 0)) (Γ 0)) ∧
          (∀ (m : ℂ) (r : ℝ), 0 < r → (∀ p' ∈ P, r < ‖(p' : ℂ) - m‖) →
            (∀ s : unitInterval,
              (α s : ℂ) = m + r * Complex.exp (Real.pi * (s : ℝ) * Complex.I) ∧
                (β s : ℂ) = m - r * Complex.exp (Real.pi * (s : ℝ) * Complex.I)) →
              Γ 1 = LKCover.deck P (Multiplicative.ofAdd (0, 1)) (Γ 0))) ∧
        (∀ (h : discHomeoGroup P) (x : LKCover P), ‖(α 0 : ℂ)‖ = 1 → ‖(β 0 : ℂ)‖ = 1 →
          (LKCover P).proj x = pairArc P α β hα hβ hαβ 0 → LKCover.lift P h x = x)) ∧
      (∀ h : discHomeoGroup P,
        PairConfig.map P h (PairConfig.base P) = PairConfig.base P ∧
        (∀ y, (LKCover P).proj (LKCover.lift P h y) = PairConfig.map P h ((LKCover P).proj y)) ∧
        (∀ a y, LKCover.lift P h (LKCover.deck P a y) = LKCover.deck P a (LKCover.lift P h y)) ∧
        ∀ x, (LKCover P).proj x = PairConfig.base P →
          LKCover.lift P h x = x ∧
            ∀ F : C(LKCover P, LKCover P),
              (∀ y, (LKCover P).proj (F y) = PairConfig.map P h ((LKCover P).proj y)) →
                F x = x → ∀ y, F y = LKCover.lift P h y) ∧
      Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (coverHomology P 2) ∧
      Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (coverHomology P 2) =
        (n.choose 2 : Cardinal) ∧
      (∃ g : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1,
        (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = z) ∧
          ∀ z : Metric.closedBall (0 : ℂ) 1,
            (∃ p ∈ P, (p : ℂ) = g z) ↔ ∃ p ∈ standardPunctures n, (p : ℂ) = z) ∧
      ∀ g : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1,
        (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = z) →
        (∀ z : Metric.closedBall (0 : ℂ) 1,
          (∃ p ∈ P, (p : ℂ) = g z) ↔ ∃ p ∈ standardPunctures n, (p : ℂ) = z) →
        ∃ f : Braid.BraidGroup n ≃* DiscBraidGroup P,
          (∀ i : Fin (n - 1), ∃ h : discHomeoGroup P,
            (h : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1) =
                (g.symm.trans (halfTwist n i).1).trans g ∧
              f (Braid.BraidGroup.σ i) = QuotientGroup.mk h) ∧
          ∃ v : Module.Basis {p : Fin n × Fin n // p.1 < p.2}
              (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
              (TensorProduct (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))) (coverHomology P 2)),
            ∀ i : Fin (n - 1),
              LinearMap.toMatrix v v
                  (LinearMap.baseChange (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                    (coverHomologyRep P 2 (f (Braid.BraidGroup.σ i))).val) =
                _root_.LawrenceKrammer.genMatrix
                  (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                    (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                    (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
                  (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
                    (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
                    (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
                  n i :=
  sorry

end StandardForms.LawrenceKrammer
