/-
The universal invariant of tangles for a ribbon Hopf algebra.
-/
import Canon.Diagram.Sliced
import Canon.Hopf.Ribbon
import Canon.Published3.Hopf.UniversalQuantumTrace
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.PiTensorProduct

/-!
# The universal invariant of tangles

Let `A` be a ribbon Hopf algebra with universal R-matrix `R`, ribbon element `v` and balancing
element `κ = u v⁻¹`.  The universal invariant of a tangle is computed from a diagram: the two legs
of `R` or of `R⁻¹` are put on the two strands of each crossing, and a power of `κ` on the strand at
each maximum and each minimum; then the elements are multiplied along every component, and for a
closed component the universal quantum trace is applied to `κ⁻¹` times the product.

* `Published3.tangleCrossingBeads k R pos underUp overUp`: the elements at a crossing.
* `Published3.extremumBead k R v isMin leftToRight`: the element at a maximum or a minimum.
* `Published3.universalTangleInvariant k R v w g c`: the universal invariant of the tangle drawn by
  `w`.
-/

open TensorProduct

namespace Published3

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The elements that the universal invariant puts on the two strands of a crossing, for a
universal R-matrix `R = ∑ α ⊗ β` with inverse `R⁻¹ = ∑ α' ⊗ β'`: the first factor belongs to the
strand that passes under, the second one to the strand that passes over.  With both strands directed
downwards they are `∑ α ⊗ β` at a positive crossing (`pos`) and `∑ α' ⊗ β'` at a negative one.
If in the same picture the under strand (`underUp`) or the over strand (`overUp`) is directed
upwards, its element is replaced by its antipode.

See more: habiro-bottom-tangles p.43
See more: habiro-bottom-tangles p.44
Convention: `pos` is the sign that the crossing has when both strands are directed downwards; `R` is any element of `A ⊗ A`, and its inverse is `Ring.inverse R`. -/
noncomputable def tangleCrossingBeads (R : A ⊗[k] A) (pos underUp overUp : Bool) : A ⊗[k] A :=
  TensorProduct.map (if underUp then HopfAlgebra.antipode k else LinearMap.id)
    (if overUp then HopfAlgebra.antipode k else LinearMap.id)
    (if pos then R else Ring.inverse R)

/-- The element that the universal invariant puts on a strand at a minimum (`isMin`) or at a
maximum, for a universal R-matrix `R` and a ribbon element `v`: the balancing element `κ = u v⁻¹`
at a minimum and `κ⁻¹` at a maximum if the strand runs through it from left to right
(`leftToRight`), and `1` if it runs from right to left.  In particular the arc `ev_↑` that closes a
bottom tangle from below, a minimum run through from left to right, carries `κ`.

See more: habiro-bottom-tangles p.43
See more: habiro-bottom-tangles p.44
See more: habiro-bottom-tangles p.46
Convention: `R`, `v` are any elements, and inverses are `Ring.inverse`. -/
noncomputable def extremumBead (R : A ⊗[k] A) (v : A) (isMin leftToRight : Bool) : A :=
  if leftToRight then
    if isMin then Hopf.balancingElement k R v else Ring.inverse (Hopf.balancingElement k R v)
  else 1

/-- The passages of `n` strands through the pieces of the diagram `w`: the pair `(i, e)` says that
the `i`-th strand, which is followed from the end `start i`, enters a piece at the end `e`.  The
strands are listed one after another, each in the order opposite to its direction. -/
def strandPassages (w : List (List Diagram.Elementary)) {n : ℕ} (start : Fin n → ℕ × Bool × ℕ) :
    List (Fin n × ℕ × Bool × ℕ) :=
  (List.finRange n).flatMap fun i => (Diagram.Sliced.orbit w (start i)).reverse.map (Prod.mk i)

/-- The elements put on two passages that enter pieces at the ends `e` and `e'`: those of a crossing
(`Published3.tangleCrossingBeads`) if the two passages run through the same crossing, the first one
under and the second one over, and `1 ⊗ 1` otherwise. -/
noncomputable def passageCrossingBeads (R : A ⊗[k] A) (w : List (List Diagram.Elementary))
    (e e' : ℕ × Bool × ℕ) : A ⊗[k] A :=
  match Diagram.Sliced.pieceAt w e, Diagram.Sliced.pieceAt w e' with
  | some (place, piece, i), some (place', _, i') =>
    if (e.1, place) = (e'.1, place') ∧ ¬ piece.over (e.2.1, i) ∧ piece.over (e'.2.1, i') then
      tangleCrossingBeads k R (piece = .crossPos) (!e.2.1) (!e'.2.1)
    else 1
  | _, _ => 1

/-- The element put on a passage that enters a piece at the end `e`: that of a minimum or a maximum
(`Published3.extremumBead`), which is run through from left to right if it is entered at its left
end, and `1` for the other pieces. -/
noncomputable def passageExtremumBead (R : A ⊗[k] A) (v : A) (w : List (List Diagram.Elementary))
    (e : ℕ × Bool × ℕ) : A :=
  match Diagram.Sliced.pieceAt w e with
  | some (_, .min, i) => extremumBead k R v true (i = 0)
  | some (_, .max, i) => extremumBead k R v false (i = 0)
  | _ => 1

/-- The sum `∑ x₁ ⊗ ⋯ ⊗ xₙ` of the products of the elements on `n` strands of the diagram `w`, which
are followed from the ends `start i`.  The elements of the crossings and of the extrema are put in a
tensor product of copies of `A`, one for each passage; then the factors of every strand are
multiplied, from left to right in the order opposite to its direction. -/
noncomputable def strandProducts (R : A ⊗[k] A) (v : A) (w : List (List Diagram.Elementary)) {n : ℕ}
    (start : Fin n → ℕ × Bool × ℕ) : PiTensorProduct k (fun _ : Fin n => A) :=
  let s := strandPassages w start
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k s.length (PiTensorProduct k fun _ : Fin n => A)).compLinearMap
      fun p => (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) s[p].1).toLinearMap)
    ((List.ofFn fun p => (List.ofFn fun q => LinearMap.mul' k _ (TensorProduct.map
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p).toLinearMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) q).toLinearMap
        (passageCrossingBeads k R w s[p].2 s[q].2))).prod).prod *
      PiTensorProduct.tprod k fun p => passageExtremumBead k R v w s[p].2)

/-- The **universal invariant** `J_T` of a framed tangle `T` with `l` arcs and `m` closed
components, all ordered and directed, for a ribbon Hopf algebra `A` with universal R-matrix `R`,
ribbon element `v` and balancing element `κ`:

`J_T = ∑ x₁ ⊗ ⋯ ⊗ x_l ⊗ tr_q (κ⁻¹ y₁) ⊗ ⋯ ⊗ tr_q (κ⁻¹ y_m)`, in `A^{⊗ l} ⊗ (A ⧸ N)^{⊗ m}`.

Elements of `A` are put on the strands at the crossings, the maxima and the minima of a diagram
(`Published3.tangleCrossingBeads`, `Published3.extremumBead`).  The product of the elements on the
`i`-th arc is `xᵢ`, and `yⱼ` is the product of those on the `j`-th closed component, read from any
point once around; both are written from left to right in the order opposite to the direction of the
component.  The map `tr_q` is the universal quantum trace, the projection of `A` onto the
coinvariants `A ⧸ N` of its adjoint action, and the sum comes from the sums in `R = ∑ α ⊗ β` and in
`R⁻¹`.

The diagram is the sliced word `w` with its blackboard framing.  The end `g i` is the starting point
of the `i`-th arc, at which it enters a first piece of the diagram, and `c j` is a point of the
`j`-th closed component, an end at which it enters a piece.

See more: habiro-bottom-tangles p.43
See more: habiro-bottom-tangles p.44
See more: habiro-bottom-tangles p.46
Convention: `R`, `v` are any elements and inverses are `Ring.inverse`; if `g` and `c` do not give one point as above for every component of `w`, the same formula is taken. -/
noncomputable def universalTangleInvariant (R : A ⊗[k] A) (v : A)
    (w : List (List Diagram.Elementary)) {l m : ℕ} (g : Fin l → ℕ × Bool × ℕ)
    (c : Fin m → ℕ × Bool × ℕ) : PiTensorProduct k (fun _ : Fin l => A) ⊗[k]
      PiTensorProduct k (fun _ : Fin m => A ⧸ adjointRelations k A) :=
  TensorProduct.map LinearMap.id (PiTensorProduct.map fun _ => universalQuantumTrace k A ∘ₗ
      LinearMap.mulLeft k (Ring.inverse (Hopf.balancingElement k R v)))
    (TensorPower.mulEquiv.symm (strandProducts k R v w (Fin.append g c)))

end Published3
