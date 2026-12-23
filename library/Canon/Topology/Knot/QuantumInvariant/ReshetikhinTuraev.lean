import Canon.Topology.Knot.Tangle.Category
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Associator

open TangleGenerator TensorProduct

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

def Module.End.IsYangBaxter (R : Module.End k (V ⊗[k] V)) : Prop :=
  let R₁₂ := (TensorProduct.assoc k V V V).conj (R.rTensor V); let R₂₃ := R.lTensor V
  R₁₂ * R₂₃ * R₁₂ = R₂₃ * R₁₂ * R₂₃

def Module.End.IsRMatrix (R : Module.End k (V ⊗[k] V)) : Prop := IsUnit R ∧ R.IsYangBaxter

namespace ReshetikhinTuraev

def sl2RMatrix (s : kˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := fun ab cd =>
  if cd = (0, 0) then (if ab = (0, 0) then ↑s else 0)
  else if cd = (0, 1) then (if ab = (1, 0) then ↑s⁻¹ else 0)
  else if cd = (1, 0) then
    (if ab = (0, 1) then ↑s⁻¹ else if ab = (1, 0) then ↑s - ↑(s ^ (-3 : ℤ)) else 0)
  else (if ab = (1, 1) then ↑s else 0)

def sl2RMatrixInv (s : kˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k := fun ab cd =>
  if cd = (0, 0) then (if ab = (0, 0) then ↑s⁻¹ else 0)
  else if cd = (0, 1) then
    (if ab = (1, 0) then ↑s else if ab = (0, 1) then ↑s⁻¹ - ↑(s ^ (3 : ℤ)) else 0)
  else if cd = (1, 0) then (if ab = (0, 1) then ↑s else 0)
  else (if ab = (1, 1) then ↑s⁻¹ else 0)

def slNRMatrix (N : ℕ) (s : kˣ) : Matrix (Fin N × Fin N) (Fin N × Fin N) k := fun ab cd =>
  if cd.1 < cd.2 then (if ab = cd.swap then ↑s⁻¹ else 0)
  else if cd.1 = cd.2 then (if ab = cd then ↑(s ^ ((N : ℤ) - 1)) else 0)
  else (if ab = cd.swap then ↑s⁻¹ else 0) +
    (if ab = cd then (↑(s ^ ((N : ℤ) - 1)) : k) - ↑(s ^ (-(N : ℤ) - 1)) else 0)

def slNRMatrixInv (N : ℕ) (s : kˣ) : Matrix (Fin N × Fin N) (Fin N × Fin N) k := fun ab cd =>
  if cd.1 < cd.2 then (if ab = cd.swap then ↑s else 0) +
    (if ab = cd then (↑(s ^ (1 - (N : ℤ))) : k) - ↑(s ^ ((N : ℤ) + 1)) else 0)
  else if cd.1 = cd.2 then (if ab = cd then ↑(s ^ (1 - (N : ℤ))) else 0)
  else (if ab = cd.swap then ↑s else 0)

structure TangleData (k : Type*) [CommRing k] (N : ℕ) where
  (rMatrix rMatrixInv : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
  (minRight minLeft maxRight maxLeft : Fin N → Fin N → k)

namespace TangleData
variable {N : ℕ} (D : TangleData k N)

/-- The matrix entry of the operator of an oriented elementary tangle, with the indices of the top
line first.  The letters `(pos, false)` and `(pos, true)` are the same elementary tangle, the
positive crossing of two upward strands, and have the same operator, the `R`-matrix; likewise for
`neg` and the inverse `R`-matrix.  A crossing with a downward strand is no elementary tangle: it is
a crossing of upward strands composed with maxima and minima.

See more: standard; cdm-vassiliev-book p.53
Convention: index words of the wrong length have entry `0`. -/
def generatorEntry : TangleGenerator × Bool → List (Fin N) → List (Fin N) → k
  | (.id, _), [a], [c] => if a = c then 1 else 0
  | (.pos, _), [a, b], [c, d] => D.rMatrix (a, b) (c, d)
  | (.neg, _), [a, b], [c, d] => D.rMatrixInv (a, b) (c, d)
  | (.max, false), [], [c, d] => D.maxRight c d
  | (.max, true), [], [c, d] => D.maxLeft c d
  | (.min, false), [a, b], [] => D.minRight a b
  | (.min, true), [a, b], [] => D.minLeft a b
  | _, _, _ => 0

def wordEntry : List (TangleGenerator × Bool) → List (Fin N) → List (Fin N) → k
  | [], t, b => if t = [] ∧ b = [] then 1 else 0
  | g :: w, t, b =>
    D.generatorEntry g (t.take (topSigns g).length) (b.take (bottomSigns g).length) *
      wordEntry w (t.drop (topSigns g).length) (b.drop (bottomSigns g).length)

def basisWords (N : ℕ) : ℕ → List (List (Fin N))
  | 0 => [[]]
  | n + 1 => (List.finRange N).flatMap fun i => (basisWords N n).map (i :: ·)

def stackEntry : List (List (TangleGenerator × Bool)) → List (Fin N) → List (Fin N) → k
  | [], t, b => if t = b then 1 else 0
  | w :: ws, t, b => ((basisWords N (w.flatMap bottomSigns).length).map fun m =>
      D.wordEntry w t m * stackEntry ws m b).sum

def diagramWrithe (K : List (List (TangleGenerator × Bool))) : ℤ :=
  (K.flatten.map fun g => if g.1 = .pos then (1 : ℤ) else if g.1 = .neg then -1 else 0).sum

/-- The matrices of `D` give an invariant of framed oriented tangles: `rMatrix` is an `R`-matrix with
inverse `rMatrixInv`, and the operator of a product of simple tangles does not change under the
Turaev moves of framed oriented tangles.  These are

* the oriented Turaev moves (T0) to (T6'), between further strands and inside a larger product,
  that keep the writhe.  The only moves that change it are those that remove a single curl;
* the framed version of (T1): two opposite curls, one after the other on the same side of an upward
  strand, are removed together.

See more: standard; cdm-vassiliev-book p.31 ; cdm-vassiliev-book p.32 ; cdm-vassiliev-book p.33
Convention: the framing is the blackboard framing of the diagram. -/
def IsConsistent : Prop :=
  D.rMatrix * D.rMatrixInv = 1 ∧ D.rMatrixInv * D.rMatrix = 1 ∧
  Module.End.IsRMatrix (Matrix.toLin
    ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N)))
    ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))) D.rMatrix) ∧
  (∀ w w' : List (List (TangleGenerator × Bool)), OrientedTuraevMove w w' →
    diagramWrithe w = diagramWrithe w' → D.stackEntry w = D.stackEntry w') ∧
  D.stackEntry [[(.id, false), (.max, false)], [(.pos, false), (.id, true)],
      [(.id, false), (.min, true)], [(.id, false), (.max, false)], [(.neg, false), (.id, true)],
      [(.id, false), (.min, true)]] =
    D.stackEntry [[(.id, false)]]

def tangleOperator (w : List (List (TangleGenerator × Bool))) (m n : ℕ) :
    ((Fin n → Fin N) → k) →ₗ[k] (Fin m → Fin N) → k :=
  Matrix.mulVecLin fun t b => D.stackEntry w (List.ofFn t) (List.ofFn b)

def topLen (w : List (List (TangleGenerator × Bool))) : ℕ :=
  ((w.head?.getD []).flatMap topSigns).length

def bottomLen (w : List (List (TangleGenerator × Bool))) : ℕ :=
  ((w.getLast?.getD []).flatMap bottomSigns).length

def tangleOperatorOf (w : List (List (TangleGenerator × Bool))) :
    ((Fin (bottomLen w) → Fin N) → k) →ₗ[k] (Fin (topLen w) → Fin N) → k :=
  D.tangleOperator w (topLen w) (bottomLen w)

def framedInvariant (K : List (List (TangleGenerator × Bool))) : k := D.stackEntry K [] []

def deframedInvariant (τ : kˣ) (K : List (List (TangleGenerator × Bool))) : k :=
  ↑(τ ^ (-diagramWrithe K)) * D.framedInvariant K

end TangleData

def TangleData.normalizedInvariant {k : Type*} [Field k] {N : ℕ} (D : TangleData k N)
    (K : List (List (TangleGenerator × Bool))) : k :=
  D.framedInvariant K / D.framedInvariant [[(.max, false)], [(.min, true)]]

def sl2TangleData (s : kˣ) : TangleData k 2 where
  rMatrix := sl2RMatrix s
  rMatrixInv := sl2RMatrixInv s
  minRight i j := if i = j then (if i = 0 then ↑(s ^ (-2 : ℤ)) else ↑(s ^ (2 : ℤ))) else 0
  minLeft i j := if i = j then 1 else 0
  maxRight i j := if i = j then (if i = 0 then ↑(s ^ (2 : ℤ)) else ↑(s ^ (-2 : ℤ))) else 0
  maxLeft i j := if i = j then 1 else 0

def slNTangleData (N : ℕ) (s : kˣ) : TangleData k N where
  rMatrix := slNRMatrix N s
  rMatrixInv := slNRMatrixInv N s
  minRight i j := if i = j then ↑(s ^ ((N : ℤ) * (1 - N) + 2 * N * i)) else 0
  minLeft i j := if i = j then 1 else 0
  maxRight i j := if i = j then ↑(s ^ ((N : ℤ) * (N - 1) - 2 * N * i)) else 0
  maxLeft i j := if i = j then 1 else 0

end ReshetikhinTuraev
