/-
Labelled blob diagrams in a compact piecewise-linear manifold.
-/
import Canon.Lemmas.StatementNotions.PLBlobs.Cuts
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Labelled blob diagrams

The twigs of a configuration of blobs are the blobs that contain no other one.  A diagram on the
configuration is a field that splits along it, together with a local relation on each twig; the
restriction of the field to the twigs does not count.  The diagrams with given configuration span
the sum, over the fields outside the twigs, of the tensor products of the modules of local relations
on the twigs.

## Main definitions

* `PLBlob.LocalRelations.Labels U C Q`: the labelled diagrams on the configuration `Q`, with
  boundary value in `C`.
* `PLBlob.LocalRelations.diagram U C Q x v`: the diagram with field `x` and labels `v`.
* `PLBlob.LocalRelations.forgetDiagram U C P Q a x v`: the same diagram without the blob `a`.
-/

open Function DirectSum TensorProduct

universe w

noncomputable section

namespace PLBlob

/-- The **twigs** of a finite set of blobs: those that contain no other blob of the set. -/
abbrev Twig {k : ℕ} {X : Manifold (k + 1)} (Q : Finset (Blob X)) : Type :=
  {t : Blob X // Minimal (· ∈ Q) t}

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]

namespace SystemOfFields

variable (C : Set (S.Field X.boundary)) (Q : Finset (Blob X))

/-- The fields with boundary value in `C` that split along the configuration `Q`. -/
abbrev CutField : Type := {x : S.Field X // S.IsCut Q x ∧ S.bd x ∈ C}

/-- The fields outside the twigs of `Q`: fields that split along `Q`, where two fields are
identified if one is obtained from the other by replacing its restriction to a twig. -/
def Outside : Type :=
  Quot fun x y : CutField C Q => ∃ (t : Twig Q) (e : S.Field t.1.ball), y.1 = S.replace t.1 e x.1

variable {C Q} in
/-- A field outside the twigs. -/
def outside (x : CutField C Q) : Outside C Q := Quot.mk _ x

end SystemOfFields

open SystemOfFields

namespace LocalRelations

variable (U : LocalRelations S K)

/-- The local relations on a blob do not change with the field on a twig. -/
theorem relOn_replace {Q : Finset (Blob X)} {x : S.Field X} {a b : Blob X} (hx : S.IsCut Q x)
    (ha : Minimal (· ∈ Q) a) (hb : b ∈ Q) (e : S.Field a.ball) :
    U.relOn b (S.replace a e x) = U.relOn b x :=
  congrArg (U.rel _ _) (hx.bd_restrict_replace ha hb e)

variable {C : Set (S.Field X.boundary)} {Q : Finset (Blob X)} in
/-- The local relations on a twig with the boundary value of a field outside the twigs. -/
def relOutside (s : Outside C Q) (t : Twig Q) : Submodule K (S.Field t.1.ball →₀ K) :=
  s.lift (fun x => U.relOn t.1 x.1) fun x _ ⟨a, e, h⟩ =>
    (h ▸ U.relOn_replace x.2.1 a.2 t.2.1 e :).symm

variable (C : Set (S.Field X.boundary)) (P Q : Finset (Blob X))

/-- The **labelled diagrams** on the configuration `Q`: the sum, over the fields outside the twigs,
of the tensor products of the modules of local relations on the twigs.

See more: morrison-walker-blob-complex p.21 ; morrison-walker-blob-complex p.23
Convention: the labels of the twigs are elements of a tensor product, as on p.21, and the blobs of a configuration are distinct. -/
def Labels : ModuleCat.{w} K :=
  let A := ⨁ s : Outside C Q, ⨂[K] t : Twig Q, U.relOutside s t
  letI : AddCommGroup A := Module.addCommMonoidToAddCommGroup K
  .of K A

variable {C Q} in
open Classical in
/-- The summand of a field outside the twigs. -/
def summand (s : Outside C Q) : (⨂[K] t : Twig Q, U.relOutside s t) →ₗ[K] U.Labels C Q :=
  DirectSum.lof K _ (fun s : Outside C Q => ⨂[K] t : Twig Q, U.relOutside s t) s

/-- The field `x` and the labels `v t` of the twigs form a diagram on `Q`: the field splits along
`Q` and has its boundary value in `C`, and the labels are local relations with the boundary values
of `x`.  The labels of the other blobs do not count. -/
abbrev IsDiagram (x : S.Field X) (v : ∀ b : Blob X, S.Field b.ball →₀ K) : Prop :=
  (S.IsCut Q x ∧ S.bd x ∈ C) ∧ ∀ t, Minimal (· ∈ Q) t → v t ∈ U.relOn t x

open Classical in
/-- The **diagram** on `Q` with field `x` and labels `v`; zero if they form no diagram. -/
def diagram (x : S.Field X) (v : ∀ b : Blob X, S.Field b.ball →₀ K) : U.Labels C Q :=
  if h : U.IsDiagram C Q x v then
    U.summand (outside ⟨x, h.1⟩) (PiTensorProduct.tprod K fun t => ⟨v t.1, h.2 t.1 t.2⟩)
  else 0

open Classical in
/-- The labels after gluing the label of the blob `a` to the field `x` outside `a`: every blob
around `a` gets the combination of the restrictions of the resulting fields. -/
def gluedLabels (a : Blob X) (x : S.Field X) (v : ∀ b : Blob X, S.Field b.ball →₀ K) (b : Blob X) :
    S.Field b.ball →₀ K :=
  if a < b then (v a).mapDomain fun e => S.restrict b (S.replace a e x) else v b

open Classical in
/-- The diagram with field `x` and labels `v` on `Q` **without the blob** `a`, where `P` consists of
the other blobs.  If `a` is a twig, then its label is glued to the field outside `a`; this gives the
label of the blob around `a` that becomes a twig, if there is one, and otherwise a combination of
fields. -/
def forgetDiagram (a : Blob X) (x : S.Field X) (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
    U.Labels C P :=
  if Minimal (· ∈ Q) a ∧ ∀ b, Minimal (· ∈ P) b → ¬a < b then
    (v a).sum fun e c => c • U.diagram C P (S.replace a e x) v
  else U.diagram C P x (gluedLabels a x v)

variable {U C P Q} in
/-- The linear map `f` **forgets the blob** `a` of the diagrams on `Q`, where `P` consists of the
other blobs of `Q`.

See more: morrison-walker-blob-complex p.21 ; morrison-walker-blob-complex p.23
Convention: this is one term of the differential, without its sign. -/
def IsForget (a : Blob X) (f : U.Labels C Q →ₗ[K] U.Labels C P) : Prop :=
  a ∉ P ∧ (∀ b, b ∈ Q ↔ b = a ∨ b ∈ P) ∧
    ∀ x v, U.IsDiagram C Q x v → f (U.diagram C Q x v) = U.forgetDiagram C P Q a x v

end LocalRelations

end PLBlob

end
