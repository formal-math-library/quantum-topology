import Canon.Topology.Knot.Kontsevich.Tangle
import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations

noncomputable section

open Set Filter Topology Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Â " X:max => TangleSkeleton.CompletedChordModule ℂ X

/-- The curves `γ` with every point moved by the distance `|ε|` along the part of the vector field
`ν` that is normal to the curve, backwards for negative `ε`. -/
def pushoffCurves {ι : Type*} (γ ν : ι → ℝ → ℝ³) (ε : ℝ) : ι → ℝ → ℝ³ := fun c s =>
  let n : ℝ³ := (ℝ ∙ deriv (γ c) s)ᗮ.starProjection (ν c s)
  γ c s + (ε / ‖n‖) • n

def IsFramedPairing {ι : Type*} (S : ι → Set ℝ) (γ γ' : ι → ℝ → ℝ³) {m : ℕ} (t : Fin m → ℝ)
    (P : Fin m → (ι × ℝ) × (ι × ℝ)) : Prop :=
  ∀ j, (P j).1.2 ∈ S (P j).1.1 ∧ (P j).2.2 ∈ S (P j).2.1 ∧ γ (P j).1.1 (P j).1.2 2 = t j ∧
    γ' (P j).2.1 (P j).2.2 2 = t j

def framedPairingWeight {ι : Type*} (γ γ' : ι → ℝ → ℝ³) {m : ℕ}
    (P : Fin m → (ι × ℝ) × (ι × ℝ)) : ℂ :=
  let z (δ : ι → ℝ → ℝ³) (c : ι) (s : ℝ) : ℂ := ⟨δ c s 0, δ c s 1⟩
  let h (δ : ι → ℝ → ℝ³) (a : ι × ℝ) : ℝ := deriv (fun s => δ a.1 s 2) a.2
  let σ (δ : ι → ℝ → ℝ³) (a : ι × ℝ) : ℂ := if h δ a < 0 then -1 else 1
  let v (δ : ι → ℝ → ℝ³) (a : ι × ℝ) : ℂ := deriv (z δ a.1) a.2 / (h δ a : ℂ)
  ∏ j, σ γ (P j).1 * σ γ' (P j).2 * (v γ (P j).1 - v γ' (P j).2) /
    (z γ (P j).1.1 (P j).1.2 - z γ' (P j).2.1 (P j).2.2)

open Classical in
def framedPairingFoot {X : TangleSkeleton} {m : ℕ}
    (P : Fin m → (X.Component × ℝ) × (X.Component × ℝ)) (k : Fin m × Bool) :
    JacobiDiagram.HalfEdge X Empty :=
  let a (k : Fin m × Bool) := if k.2 then (P k.1).2 else (P k.1).1
  let below (i : Fin m × Bool) : Prop := (a i).1 = (a k).1 ∧ ((a i).2 < (a k).2 ∨
    (a i).2 = (a k).2 ∧ 2 * i.1.val + i.2.toNat < 2 * k.1.val + k.2.toNat)
  .foot (a k).1 (Finset.univ.filter below).card

def IsFramedPairingDiagram {X : TangleSkeleton} {m : ℕ}
    (P : Fin m → (X.Component × ℝ) × (X.Component × ℝ)) (D : JacobiDiagram X Empty) : Prop :=
  D.ends = Finset.univ.image (framedPairingFoot P) ∧
    ∀ j, D.pair (framedPairingFoot P (j, false)) = framedPairingFoot P (j, true)

namespace TangleSkeleton

variable (X : TangleSkeleton)

open Classical in
def IsComponentSum {X : TangleSkeleton} (x : X.Component) (u : Â (linesCircles 0 1))
    (z w : Â X) : Prop :=
  ∃ (u' : ∀ a, (linesCircles 1 0).ChordGenerator a →₀ ℂ) (z' : ∀ b, X.ChordGenerator b →₀ ℂ),
    (∀ a, Submodule.Quotient.mk (closeLine ℂ 0 0 0 a (u' a)) = u a) ∧
    (∀ b, Submodule.Quotient.mk (z' b) = z b) ∧ ∀ m, w m = Submodule.Quotient.mk
      (((Finset.range (m + 1)).sum fun a => JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim
        (fun j => (j, 0)) id
        ((u' a).mapDomain Subtype.val) ((z' (m - a)).mapDomain Subtype.val)).subtypeDomain
          fun D => D.IsChordDiagram ∧ D.degree = m)

def IsIteratedComponentSum {X : TangleSkeleton} (u : Â (linesCircles 0 1)) :
    List X.Component → Â X → Â X → Prop
  | [], z, w => w = z
  | x :: l, z, w => ∃ v, IsIteratedComponentSum u l z v ∧ IsComponentSum x u v w

end TangleSkeleton

namespace Tangle

variable {X : TangleSkeleton} (T : Tangle X)

def criticalCount (c : X.Component) : ℕ :=
  {s ∈ X.paramDomain c | deriv (fun s => T.curve c s 2) s = 0}.ncard

def maxCount (c : X.Component) : ℕ :=
  {s ∈ X.paramDomain c | deriv (fun s => T.curve c s 2) s = 0 ∧
    deriv (deriv fun s => T.curve c s 2) s < 0}.ncard

end Tangle

namespace FramedTangle

variable {X : TangleSkeleton} (L : FramedTangle X)

def frame : X.Component → ℝ → ℝ³
  | .inl i => fun θ => L.circFrame i (Circle.exp θ)
  | .inr j => L.arcFrame j

/-- The **`ε`-pushoff** `K_ε` of a framed tangle, componentwise: every point is moved by the
distance `|ε|` along the unit vector of its framing.  The framing is a field of vectors normal to
the tangle; `L.frame` represents it by vectors that are nowhere tangent, and their normal parts are
its vectors.

See more: cdm-vassiliev-book p.260; cdm-vassiliev-book p.260
Convention: for any framed tangle and any real `ε`, knots and small positive `ε` included; the framing vector is normalised; no claim that the result is embedded. -/
def pushoff (ε : ℝ) : X.Component → ℝ → ℝ³ := pushoffCurves L.curve L.frame ε

/-- The number `ε` is positive, the framed tangle and its `ε`-pushoff are each in general position
with respect to the height, and they do not meet.  A critical point of one may be as high as a
critical point of the other. -/
def IsGenericPushoff (ε : ℝ) : Prop :=
  0 < ε ∧ L.IsStrictMorse ∧ IsStrictMorseCurveFamily X.paramDomain (L.pushoff ε) ∧
    Disjoint L.image (⋃ c, L.pushoff ε c '' X.paramDomain c)

/-- The assumption under which the framed Kontsevich integral is taken: for every small `ε > 0` the
framed tangle and its `ε`-pushoff are each in general position, and they do not meet.  This is a
property of the framed tangle and not the pushoff itself, which is `FramedTangle.pushoff`; it holds
as soon as the framed tangle is in general position. -/
def IsEventuallyGenericPushoff : Prop := ∀ᶠ ε in 𝓝[>] (0 : ℝ), L.IsGenericPushoff ε

end FramedTangle

namespace Tangle

inductive IsParenthesizedTensor (ε : ℝ) :
    BinaryTree Unit → List (TangleGenerator × Bool) → {X : TangleSkeleton} → Tangle X → Prop
  | leaf (g : TangleGenerator × Bool) {X : TangleSkeleton} (T : Tangle X) :
      T.IsSimpleModel [g] → IsParenthesizedTensor ε .nil [g] T
  | tensor {l r : BinaryTree Unit} {w₁ w₂ : List (TangleGenerator × Bool)}
      {X₁ X₂ X : TangleSkeleton} (T₁ : Tangle X₁) (T₂ : Tangle X₂) (T : Tangle X) :
      IsParenthesizedTensor ε l w₁ T₁ → IsParenthesizedTensor ε r w₂ T₂ →
      T₁.IsParamTensor ε T₂ T → IsParenthesizedTensor ε (.node () l r) (w₁ ++ w₂) T

def IsPaddedStack {X₁ X₂ X : TangleSkeleton} (T₁ : Tangle X₁) (T₂ : Tangle X₂) (T : Tangle X) :
    Prop :=
  T.width = max T₁.width T₂.width ∧ T.height = T₁.height + T₂.height ∧
    range T₁.bottomX = range T₂.topX ∧ T.orientedImage =
      (fun q => (q.1 + !₂[0, 0, T₂.height], q.2)) '' T₁.orientedImage ∪ T₂.orientedImage

inductive IsProductOf : List (Σ Y : TangleSkeleton, Tangle Y) → {X : TangleSkeleton} → Tangle X →
    Prop
  | single {Y : TangleSkeleton} (T : Tangle Y) : IsProductOf [⟨Y, T⟩] T
  | cons {Y X' X : TangleSkeleton} (T : Tangle Y) (l : List (Σ Y : TangleSkeleton, Tangle Y))
      (S : Tangle X') (U : Tangle X) : IsProductOf l S → T.IsPaddedStack S U →
      IsProductOf (⟨Y, T⟩ :: l) U

structure AssociatingFamily {X : TangleSkeleton} (K : Tangle X) where
  n : ℕ
  word : Fin n → List (TangleGenerator × Bool)
  parens : Fin n → BinaryTree Unit
  skel : Fin n → TangleSkeleton
  piece : ℝ → ∀ i, Tangle (skel i)
  assocSkel : Fin n → TangleSkeleton
  assoc : ℝ → ∀ i, Tangle (assocSkel i)
  family : ℝ → Tangle X
  isParenthesized : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ i,
    (piece ε i).IsParenthesizedTensor ε (parens i) (word i)
  assoc_crossingless : ∀ ε i, (assocSkel i).circles = 0 ∧
    (∀ j, ((assocSkel i).ends (j, false)).isLeft ≠ ((assocSkel i).ends (j, true)).isLeft) ∧
    InjOn (fun p : ℝ³ => (p 0, p 2)) (assoc ε i).image
  assoc_ends : ∀ ε i, range (assoc ε i).topX = range (piece ε i).bottomX ∧
    ∀ h : i.val + 1 < n, range (assoc ε i).bottomX = range (piece ε ⟨i.val + 1, h⟩).topX
  isFamily : ∀ ε ∈ Ioc (0 : ℝ) 1, (family ε).IsProductOf ((List.finRange n).flatMap fun i =>
    ⟨skel i, piece ε i⟩ :: if i.val + 1 < n then [⟨assocSkel i, assoc ε i⟩] else [])
  isProduct : (family 1).Equivalent K

end Tangle
