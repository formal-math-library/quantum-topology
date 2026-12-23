import Canon.StringNet.ReorientRebase
import Canon.Lemmas.StringNet.VertexErasureLift
import Canon.Lemmas.StringNet.VertexMoveSlide

/-!
# The map of string-net spaces that fills in an erased vertex

When a vertex of valency two is erased from a cell decomposition `Δ` of a surface `Σ`, the
surface without the vertices of the new decomposition `Δ'` is the surface without the vertices
of `Δ` with one puncture filled in. A coloured graph in the smaller surface is a coloured graph
in the larger one, and this gives a linear map of string-net spaces. This file defines it on
the classes of the graphs dual to the two decompositions, for every orientation of the edges
and every choice of first sides of the faces of either decomposition.

## Main definitions

* `StringNet.eraseVertexNet`: the map from the string-net space of `Σ` without the vertices of
  `Δ` to the string-net space of `Σ` without the vertices of `Δ'`.
* `StringNet.eraseVertexNetOfCompatible`: its formula on graphs dual to `Δ` that are written
  with the orientation and the first sides induced from `Δ'`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory

section Compatible

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The map that fills in the erased vertex, on graphs written with an orientation and first
sides of the old map that agree with those of the new map on the darts that the two share: a
graph goes to `StringNet.erasedVertexGraph`, in which the two strands across the two edges at
the erased vertex are one strand, coloured by the tensor product of their colours. -/
noncomputable def eraseVertexNetOfCompatible (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    space k C M o base →ₗ[k] space k C M' o' base' :=
  lift
    (fun X ψ => mk k M' o' base' (erasedVertexGraph C h ho hbase ⟨X, ψ⟩).1
      (erasedVertexGraph C h ho hbase ⟨X, ψ⟩).2)
    (mk_erasedVertexGraph_add k h ho hbase hbase') (mk_erasedVertexGraph_smul k h ho hbase hbase')
    (fun _ _ g ψ => mk_erasedVertexGraph_slide k h ho hbase g ψ)

end Compatible

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The linear map from the string-net space of the surface of the map `M` without the vertices
of `M` to the string-net space of the same surface without the vertices of the map `M'`, which
is `M` with a vertex of valency two erased: the map that the inclusion of the first surface in
the second induces, filling in the puncture at the erased vertex.

Every graph dual to `M` is allowed, whatever the orientations `o`, `o'` of the edges and the
first sides `base`, `base'` of the faces of the two maps. The graph is first read, by
`StringNet.reorientRebase`, with the orientation and the first sides that `M'` induces on `M`:
reversing a strand replaces its colour by the dual, with the pivotal isomorphism where it is
needed, and a vertex is turned to its new first side. Seen in the larger surface it is then the
graph dual to `M'` in which the two parallel strands across the new edge are one strand,
coloured by the tensor product of their colours (`StringNet.eraseVertexNetOfCompatible`).

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-string-net-turaev-viro p.9
See more: kirillov-string-net-turaev-viro p.5
Convention: the move M1 of the proof of Lemma 5.2 (erasing a vertex of valency 2) on string nets: the map induced by the inclusion of the punctured surfaces, on nets in normal form dual to the two decompositions; one strand replaces parallel strands by the local relation; `base f`, `base' f` are sides of `f`. -/
noncomputable def eraseVertexNet (h : M.IsVertexErasure M' ι d)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f) :
    space k C M o base →ₗ[k] space k C M' o' base' :=
  eraseVertexNetOfCompatible k h (liftOrientation_apply h o') (liftBase_face h hbase') hbase' ∘ₗ
    (reorientRebase k o (liftOrientation h o')
      fun f => (hbase f).trans (face_liftBase h hbase' f).symm).toLinearMap

end StringNet
