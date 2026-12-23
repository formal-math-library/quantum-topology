/-
Moves between balanced diagrams of one sutured manifold.
-/
import Canon.Manifold3.HeegaardMove
import Canon.Sutured.GeneratorSpinc

/-!
# Moves of balanced diagrams

Balanced diagrams of a sutured manifold are placed in it.  They are changed by isotopies and
handleslides of their circles on a fixed surface and by stabilisations inside a ball; a
diffeomorphism of diagrams compatible up to isotopy with the identifications is a diffeomorphism
of the sutured manifold, isotopic to the identity, carrying one diagram to the other.

## Main definitions

* `Sutured.BalancedDiagram.IsIsotopy`, `IsHandleslide`, `IsStabilisation`: the three moves.
* `Sutured.BalancedDiagram.IsAdmissibleMove`: a move, or a destabilisation, between admissible
  diagrams.
* `Sutured.BalancedDiagram.AreDiffeomorphic`: diffeomorphic compatibly up to isotopy.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The lower circles as curves in `M`. -/
def lowerInM (D : BalancedDiagram γ) (i : Fin D.size) : Circle → M :=
  D.inclusion ∘ D.lower i

/-- The upper circles as curves in `M`. -/
def upperInM (D : BalancedDiagram γ) (i : Fin D.size) : Circle → M :=
  D.inclusion ∘ D.upper i

/-- The diagram `D'` is obtained from `D` by an *isotopy*: it has the same surface, and each
family of circles moves to the new one through families of disjoint simple closed curves in it.

See more: juhasz-holomorphic-discs-sutured p.6
Convention: an isotopy is a family of embedded circles in the interior of the surface, up to parametrisation. -/
def IsIsotopy (D D' : BalancedDiagram γ) : Prop :=
  ∃ h : D'.size = D.size, range D'.inclusion = range D.inclusion ∧
    Manifold3.IsCircleIsotopy (range D.inclusion) ∅ D.lowerInM
      (fun i => D'.lowerInM (Fin.cast h.symm i)) ∧
    Manifold3.IsCircleIsotopy (range D.inclusion) ∅ D.upperInM
      (fun i => D'.upperInM (Fin.cast h.symm i))

/-- The diagram `D'` is obtained from `D` by a *handleslide*: it has the same surface and one of
the families of circles, and one circle of the other family is slid over another one, the three
bounding a pair of pants in the surface that misses the rest of the family.

See more: juhasz-holomorphic-discs-sutured p.6
Convention: either family may be slid; circles count through their images only. -/
def IsHandleslide (D D' : BalancedDiagram γ) : Prop :=
  ∃ h : D'.size = D.size, range D'.inclusion = range D.inclusion ∧
    ((Manifold3.IsCircleHandleslide (range D.inclusion) ∅ D.lowerInM
        (fun i => D'.lowerInM (Fin.cast h.symm i)) ∧
        ∀ i, range (D'.upperInM (Fin.cast h.symm i)) = range (D.upperInM i)) ∨
      (Manifold3.IsCircleHandleslide (range D.inclusion) ∅ D.upperInM
        (fun i => D'.upperInM (Fin.cast h.symm i)) ∧
        ∀ i, range (D'.lowerInM (Fin.cast h.symm i)) = range (D.lowerInM i)))

/-- The set `S'` differs from `S` only inside `B`, and `B` meets `S` in a disc. -/
def IsDiscReplacement {X : Type*} [TopologicalSpace X] (S S' B : Set X) : Prop :=
  Nonempty (↥(S ∩ B) ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ S' \ interior B = S \ interior B

/-- The sets `a` and `e` lie inside `B` and have exactly one common point. -/
def MeetOnceInside {X : Type*} [TopologicalSpace X] (B a e : Set X) : Prop :=
  a ⊆ interior B ∧ e ⊆ interior B ∧ ∃ p, a ∩ e = {p}

/-- The diagram `D'` is obtained from `D` by a *stabilisation*: inside a ball that misses the
circles of `D` and meets its surface in a disc, the disc is replaced by a punctured torus with a
new lower and a new upper circle that meet in one point; outside the ball nothing changes.

See more: juhasz-holomorphic-discs-sutured p.6
Convention: the new piece is not asked to be standard by itself: with one more pair of circles meeting once and both being diagrams of (M, γ), it is a punctured torus. -/
def IsStabilisation (D D' : BalancedDiagram γ) : Prop :=
  ∃ (h : D'.size = D.size + 1) (B : Set M), IsInteriorBall B ∧
    IsDiscReplacement (range D.inclusion) (range D'.inclusion) B ∧
    ∃ a e : Fin (D.size + 1) ≃ Fin (D.size + 1),
      (∀ i : Fin D.size, Disjoint (range (D.lowerInM i)) B ∧ Disjoint (range (D.upperInM i)) B ∧
        range (D'.lowerInM (Fin.cast h.symm (a i.castSucc))) = range (D.lowerInM i) ∧
        range (D'.upperInM (Fin.cast h.symm (e i.castSucc))) = range (D.upperInM i)) ∧
      MeetOnceInside B (range (D'.lowerInM (Fin.cast h.symm (a (Fin.last _)))))
        (range (D'.upperInM (Fin.cast h.symm (e (Fin.last _)))))

/-- A single move between admissible diagrams: an isotopy, a handleslide, a stabilisation or a
destabilisation.

See more: juhasz-holomorphic-discs-sutured p.6 ; juhasz-holomorphic-discs-sutured p.18 -/
def IsAdmissibleMove (D D' : BalancedDiagram γ) : Prop :=
  D.IsAdmissible ∧ D'.IsAdmissible ∧
    (IsIsotopy D D' ∨ IsHandleslide D D' ∨ IsStabilisation D D' ∨ IsStabilisation D' D)

/-- The diagrams are *diffeomorphic compatibly up to isotopy*: a diffeomorphism of `(M, γ)` that
is isotopic to the identity through such diffeomorphisms carries the surface and both families
of circles of `D` onto those of `D'`.

See more: juhasz-holomorphic-discs-sutured p.6
Convention: with diagrams placed in M, compatibility of a diffeomorphism of diagrams with the identifications means it extends to one of (M, γ) isotopic to the identity. -/
def AreDiffeomorphic (D D' : BalancedDiagram γ) : Prop :=
  ∃ H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2) ∧
    (∀ q, H 0 q = q) ∧
    (∀ τ, H τ '' γ.rPlus = γ.rPlus ∧ H τ '' γ.rMinus = γ.rMinus ∧
      ∀ i, H τ '' range (γ.suture i) = range (γ.suture i)) ∧
    H 1 '' range D.inclusion = range D'.inclusion ∧
    ∃ (h : D'.size = D.size) (σ τ : Fin D.size ≃ Fin D.size),
      ∀ i, H 1 '' range (D.lowerInM i) = range (D'.lowerInM (Fin.cast h.symm (σ i))) ∧
        H 1 '' range (D.upperInM i) = range (D'.upperInM (Fin.cast h.symm (τ i)))

end Sutured.BalancedDiagram
