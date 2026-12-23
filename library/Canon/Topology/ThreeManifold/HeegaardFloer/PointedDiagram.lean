import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-- A pointed Heegaard diagram (Σ, α, β, w) with `k` basepoints on a closed connected oriented
surface Σ of genus `g`, recorded by its combinatorics: the points of α ∩ β (each on one α and
one β circle, with a crossing sign and a region in each of its four corners), the oriented arcs
of the `g + k − 1` α circles and `g + k − 1` β circles (with their ends, `none` for a circle
meeting no circle of the other family, and the regions on their left and right), the regions
(the components of Σ ∖ (α ∪ β)), and for each basepoint the region containing it. Each
component of Σ ∖ α and of Σ ∖ β holds exactly one basepoint. Y, f, the flow and the positions
of the basepoints are forgotten; this is not the link diagram (Σ, α, β, w, z).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.1 (pdf pp. 2–3) and §2.2 (the region, pdf p. 3).
Catalogue: qt-def-pointed-heegaard-diagram. -/
structure PointedHeegaardDiagram where
  /-- The genus of Σ. -/
  g : ℕ
  /-- The number of basepoints. -/
  k : ℕ
  one_le_k : 1 ≤ k
  /-- The points of α ∩ β. -/
  Point : Type
  [instFintypePoint : Fintype Point]
  /-- The α circle and the β circle through a point. -/
  alphaOf : Point → Fin (g + k - 1)
  betaOf : Point → Fin (g + k - 1)
  /-- The arcs of the α circles. -/
  AlphaArc : Type
  [instFintypeAlphaArc : Fintype AlphaArc]
  /-- The arcs of the β circles. -/
  BetaArc : Type
  [instFintypeBetaArc : Fintype BetaArc]
  alphaCircle : AlphaArc → Fin (g + k - 1)
  betaCircle : BetaArc → Fin (g + k - 1)
  /-- `some (tail, head)`, or `none` for a point-free circle. -/
  alphaEnds : AlphaArc → Option (Point × Point)
  betaEnds : BetaArc → Option (Point × Point)
  /-- The regions, the components of Σ ∖ (α ∪ β). -/
  Region : Type
  [instFintypeRegion : Fintype Region]
  alphaLeft : AlphaArc → Region
  alphaRight : AlphaArc → Region
  betaLeft : BetaArc → Region
  betaRight : BetaArc → Region
  /-- The crossing sign: `true` when the α direction followed by the β direction is a positive
  frame of Σ. -/
  positive : Point → Bool
  /-- `corner p s t`: the region at `p` on side `s` of α and side `t` of β (`true` = left). -/
  corner : Point → Bool → Bool → Region
  alphaEnds_circle : ∀ a p q, alphaEnds a = some (p, q) →
    alphaOf p = alphaCircle a ∧ alphaOf q = alphaCircle a
  betaEnds_circle : ∀ b p q, betaEnds b = some (p, q) →
    betaOf p = betaCircle b ∧ betaOf q = betaCircle b
  alpha_tail : ∀ p, ∃! a, ∃ q, alphaEnds a = some (p, q)
  alpha_head : ∀ q, ∃! a, ∃ p, alphaEnds a = some (p, q)
  beta_tail : ∀ p, ∃! b, ∃ q, betaEnds b = some (p, q)
  beta_head : ∀ q, ∃! b, ∃ p, betaEnds b = some (p, q)
  alphaCircle_surjective : Function.Surjective alphaCircle
  betaCircle_surjective : Function.Surjective betaCircle
  alpha_pointFree : ∀ a a', alphaEnds a = none → alphaCircle a' = alphaCircle a → a' = a
  beta_pointFree : ∀ b b', betaEnds b = none → betaCircle b' = betaCircle b → b' = b
  /-- The arcs of one α circle form one cycle. -/
  alpha_oneCycle : ∀ a a', alphaCircle a = alphaCircle a' → Relation.ReflTransGen
    (fun x y => ∃ p q r, alphaEnds x = some (p, q) ∧ alphaEnds y = some (q, r)) a a'
  beta_oneCycle : ∀ b b', betaCircle b = betaCircle b' → Relation.ReflTransGen
    (fun x y => ∃ p q r, betaEnds x = some (p, q) ∧ betaEnds y = some (q, r)) b b'
  /-- The sides of an α arc are the corners at its ends that the signs prescribe. -/
  alpha_corner : ∀ a p q, alphaEnds a = some (p, q) →
    alphaLeft a = corner p true (!positive p) ∧ alphaRight a = corner p false (!positive p) ∧
    alphaLeft a = corner q true (positive q) ∧ alphaRight a = corner q false (positive q)
  beta_corner : ∀ b p q, betaEnds b = some (p, q) →
    betaLeft b = corner p (positive p) true ∧ betaRight b = corner p (positive p) false ∧
    betaLeft b = corner q (!positive q) true ∧ betaRight b = corner q (!positive q) false
  /-- Σ is connected: the regions are joined across the arcs. -/
  connected : ∀ r r', Relation.EqvGen (fun x y => (∃ a, alphaLeft a = x ∧ alphaRight a = y) ∨
    (∃ b, betaLeft b = x ∧ betaRight b = y)) r r'
  /-- 2 − 2g = Σ_R χ(R) − #(arcs with ends) + #points, χ(R) = 2 − #(boundary cycles of R); a
  dart is an arc with a direction (`true` = along it) and the region on its left; a dart
  arriving at `p` turns into the dart of the other family leaving `p` whose direction the sign
  fixes; a point-free dart is a cycle of its own. -/
  euler_eq : (2 - 2 * (g : ℤ)) = (∑ R : Region, (2 - (Nat.card (Quot (fun d d' : {d : (AlphaArc ⊕
    BetaArc) × Bool // d.1.elim (fun a => cond d.2 (alphaLeft a) (alphaRight a))
      (fun b => cond d.2 (betaLeft b) (betaRight b)) = R} =>
    d.1.1.isLeft ≠ d'.1.1.isLeft ∧ ∃ p q q',
      (d.1.1.elim alphaEnds betaEnds).map (fun e => cond d.1.2 e e.swap) = some (q, p) ∧
      (d'.1.1.elim alphaEnds betaEnds).map (fun e => cond d'.1.2 e e.swap) = some (p, q') ∧
      d'.1.2 = (positive p == (d.1.1.isLeft == d.1.2)))) : ℤ))) -
    ((Nat.card {a // (alphaEnds a).isSome} : ℤ) + Nat.card {b // (betaEnds b).isSome}) +
    Nat.card Point
  /-- The region of each basepoint. -/
  basepoint : Fin k → Region
  /-- Each component of Σ ∖ α (a class of regions joined across β arcs) holds one basepoint. -/
  existsUnique_alpha : ∀ r, ∃! i,
    Relation.EqvGen (fun x y => ∃ b, betaLeft b = x ∧ betaRight b = y) r (basepoint i)
  /-- Each component of Σ ∖ β holds one basepoint. -/
  existsUnique_beta : ∀ r, ∃! i,
    Relation.EqvGen (fun x y => ∃ a, alphaLeft a = x ∧ alphaRight a = y) r (basepoint i)

attribute [instance] PointedHeegaardDiagram.instFintypePoint
  PointedHeegaardDiagram.instFintypeAlphaArc PointedHeegaardDiagram.instFintypeBetaArc
  PointedHeegaardDiagram.instFintypeRegion
