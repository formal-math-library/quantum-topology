import Canon.Other.Proofs.QuantumInvariant.Hennings.FormalWords
import Canon.Other.Proofs.HopfAlgebra.AdInvariant
import Canon.Other.Proofs.HopfAlgebra.Ribbon

/-!
# The bead calculus of a ribbon Hopf algebra

A coupon-free sliced diagram is decorated with elements of a ribbon Hopf algebra: the two legs of
the R-matrix or of its inverse at each crossing and the balanced element at some extrema. Along
each piece of strand the beads are kept as formal words, read against the orientation, so that a
starting point on a circle can still be chosen by rotating its word; only then are they
multiplied, and the product on a circle is taken to the coinvariants of the adjoint action.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

namespace BeadCalculus

open SlicedTangle SlicedTangle.StrandTrace

universe u

section Decoration

variable (k : Type*) {H : Type*} [CommRing k] [Ring H] [Algebra k H] {κ : Type u}
  {s t : List (TangleEnd κ)}

variable (H) in
/-- The decorations of the pieces below a line: a tensor of formal words of beads. -/
abbrev Words (p : StrandTrace s t) : Type _ := ⨂[k] _ : Fin p.numPieces, TensorAlgebra k H

/-- The two legs of `z` put on two strands, the first leg on the piece `i`, as `leg` says. -/
def putLegs (leg : Bool → H →ₗ[k] TensorAlgebra k H) {n : ℕ} (i j : Fin n) (upi upj : Bool) :
    H ⊗[k] H →ₗ[k] Module.End k (⨂[k] _ : Fin n, TensorAlgebra k H) :=
  TensorProduct.lift
    ((LinearMap.mul k (Module.End k (⨂[k] _ : Fin n, TensorAlgebra k H))).compl₁₂
      (putBead k i upi ∘ₗ leg upi) (putBead k j upj ∘ₗ leg upj))

variable {k}
variable (leg : Bool → H →ₗ[k] TensorAlgebra k H) (crossing : Bool → H ⊗[k] H)
  (cup cap : TangleEnd κ → TensorAlgebra k H)

/-- The beads of a crossing: the first leg goes to the lower strand, the second to the upper. -/
def addCrossing (l r : List (TangleEnd κ)) (a b : TangleEnd κ) (o : Bool)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) :
    Words k H p →ₗ[k] Words k H (p.addCrossing l r a b) :=
  let i := p.top (middle l [a, b] r ⟨0, by simp⟩)
  let j := p.top (middle l [a, b] r ⟨1, by simp⟩)
  if o then putLegs k leg j i b.2 a.2 (crossing o)
  else putLegs k leg i j a.2 b.2 (crossing o)

/-- The beads of a minimum. -/
def addCup (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : StrandTrace s (l ++ ([] ++ r))) : Words k H p →ₗ[k] Words k H (p.addCup l r a) :=
  appendPiece k (cup a)

/-- The beads of a maximum: two pieces are written one behind the other, or the word of a piece
that closes up receives the bead in front. -/
def addCap (l r : List (TangleEnd κ)) (a : TangleEnd κ) :
    ∀ p : StrandTrace s (l ++ ([a, a.flip] ++ r)),
      Words k H p →ₗ[k] Words k H (p.addCap l r a)
  | ⟨0, top, _⟩ => (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  | ⟨n + 1, top, bottom⟩ =>
    let i := top (middle l [a, a.flip] r ⟨0, by simp⟩)
    let j := top (middle l [a, a.flip] r ⟨1, by simp⟩)
    if h : i = j then
      recount k (by rw [StrandTrace.addCap, dif_pos h]) ∘ₗ putBead k i true (cap a)
    else
      recount k (by rw [StrandTrace.addCap, dif_neg h]) ∘ₗ joinPieces k i j h a.2 (cap a)

/-- The beads of one slice. -/
def addSlice : ∀ (x : Slice κ (NoCoupon κ)) (p : StrandTrace s x.src),
    Words k H p →ₗ[k] Words k H (StrandTrace.addSlice x p)
  | ⟨l, .crossing a b o, r⟩, p => addCrossing leg crossing l r a b o p
  | ⟨l, .cup a, r⟩, p => addCup cup l r a p
  | ⟨l, .cap a, r⟩, p => addCap cap l r a p
  | ⟨_, .coupon box, _⟩, _ => nomatch box

/-- The beads of a word of slices. -/
def addWord : ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
    (p : StrandTrace s t), Words k H p →ₗ[k] Words k H (StrandTrace.addWord w h p)
  | _, _, [], h, p => recount k (by cases h; rfl)
  | _, _, y :: w, h, p =>
    addWord w h.2 (StrandTrace.addSlice y (h.1.symm ▸ p)) ∘ₗ
      addSlice leg crossing cup cap y (h.1.symm ▸ p) ∘ₗ
      recount k (by obtain ⟨h, -⟩ := h; cases h; rfl)

/-- The tensor of the formal words of beads on the components of a diagram: each arc is read
against its orientation from its end, each circle from the place where it closes up. -/
def decorate (d : SlicedTangle κ (NoCoupon κ) s t) : Words k H d.strandTrace :=
  addWord leg crossing cup cap d.slices d.isPath (StrandTrace.initial s)
    (PiTensorProduct.tprod k fun _ => 1)

end Decoration

variable (k : Type*) {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {κ : Type u}
  {s t : List (TangleEnd κ)}

/-- The bead that a leg of a crossing puts on its strand: the antipode acts on upward strands. -/
def legBead (upward : Bool) : H →ₗ[k] TensorAlgebra k H :=
  TensorAlgebra.ι k ∘ₗ if upward then HopfAlgebra.antipode k else LinearMap.id

variable {k}
variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)

/-- The element of `H ⊗ H` at a crossing: `R` when the strand from the lower left to the upper
right is on top, its inverse when that strand is underneath. -/
def crossingElement (leftOver : Bool) : H ⊗[k] H :=
  if leftOver then R else ((hv.isUniversalRMatrix.isUnit.unit⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H)

/-- The bead on a minimum: the balanced element if it is run from left to right, that is if its
left end points down. -/
def cupBead (a : TangleEnd κ) : TensorAlgebra k H :=
  if a.2 then 1 else TensorAlgebra.ι k (balancedElement hv)

/-- The bead on a maximum: the inverse of the balanced element if it is run from left to right,
that is if its left end points up. -/
def capBead (a : TangleEnd κ) : TensorAlgebra k H :=
  if a.2 then TensorAlgebra.ι k (HopfAlgebra.antipode k (balancedElement hv)) else 1

/-- The decorations of a diagram in a ribbon Hopf algebra. -/
def wordTensor (d : SlicedTangle κ (NoCoupon κ) s t) : Words k H d.strandTrace :=
  decorate (legBead k) (crossingElement hv) (cupBead hv) (capBead hv) d

end BeadCalculus

open BeadCalculus in
/-- The class `tr_q (G⁻¹ w)` on each circle of a diagram, the circles numbered as `strandTrace`
numbers them; `w` is the product of the beads of the circle read against the orientation from the
point where it closes up. -/
def componentTensor {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
    (hv : IsRibbonElement R v) {κ : Type*}
    (d : SlicedTangle κ (SlicedTangle.NoCoupon κ) [] []) :
    ⨂[k] _ : Fin d.numComponents, H ⧸ adjointCoinvariantsKer k H :=
  PiTensorProduct.map
    (fun _ => universalQuantumTrace k H ∘ₗ
      LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv)) ∘ₗ readFrom 0)
    (wordTensor hv d)

/-- The universal invariant `J_D` of a diagram `D` whose components are circles given in an order,
an element of `(H/N)^{⊗n}`: `ord i` is the number of the `i`-th circle, and the `i`-th factor is
that of this circle. A bead is a leg of `R` or `R⁻¹` at a crossing, with the antipode on upward
strands, or `G^{±1}` at an extremum run from left to right. A circle gives `tr_q (G⁻¹ w)`, where
`w` is the product of its beads read against the orientation; every starting point gives the same
class. Sums are taken over all the indices of the R-matrices.

-/
def beadElement {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
    (hv : IsRibbonElement R v) {κ : Type*}
    (d : SlicedTangle κ (SlicedTangle.NoCoupon κ) [] []) {n : ℕ}
    (ord : Fin n ≃ Fin d.numComponents) :
    ⨂[k] _ : Fin n, H ⧸ adjointCoinvariantsKer k H :=
  PiTensorProduct.reindex k (fun _ : Fin d.numComponents => H ⧸ adjointCoinvariantsKer k H)
    ord.symm (componentTensor hv d)

open BeadCalculus in
/-- The universal invariant `J_T` of a bottom tangle diagram: the `i`-th factor is the product of
the beads on the `i`-th component, read against its orientation from its end.

-/
def universalInvariant {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}
    {v : H} (hv : IsRibbonElement R v) {n : ℕ} (T : BottomTangleDiagram n) :
    ⨂[k] _ : Fin n, H :=
  (PiTensorProduct.reindex k (fun _ : Fin T.diagram.strandTrace.numPieces => H)
      (Equiv.ofBijective _ T.bijective_component).symm).toLinearMap
    (PiTensorProduct.map (fun _ => readFrom 0) (wordTensor hv T.diagram))

end Canon
