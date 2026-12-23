import Canon.Lemmas.StringNet.SphereLoop
import Canon.Lemmas.TuraevViro.LabelNatural
import Canon.Lemmas.TuraevViro.LoopValues
import Canon.Lemmas.TuraevViro.SmallManifolds
import Canon.TuraevViro.CellInvariant

/-!
# Tests for the local invariant of a 3-cell

* A 2-cell with one side, run in the positive direction of its edge, has the colours
  `Hom(𝟙, A)` of the label `A` of the edge, and not those of the dual label.
* Its pairing with vectors in the dual spaces is the evaluation of the coloured dual graph, and
  it is the only vector with these pairings.
* With unit labels it is the product of the colours of the empty graph.
* On the ball cut by a loop, with the labels and colours of a loop coloured `A` around the vertex,
  it pairs to the dimension of `A`.
* Isomorphic labels have corresponding local invariants.
-/

namespace TuraevViro.CellInvariantSanity

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)

omit [IsAlgClosed k] [CharZero k] [Preadditive C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The word of a 2-cell with one side along the positive direction of its edge is the label of
the edge. -/
theorem loopBall_word (o : loopBall.EdgeOrientation) (b : loopBall.FirstSides) (f : Fin 2)
    (hd : o.1 ⟨(), (b.1 ()).1 f⟩ = true) (A : C) :
    boundaryWord (loopBall.sphere ()) (o.onCell ()) (b.1 ()).1
      (loopBall.cellLabel (fun _ => A) ()) f = A ⊗ 𝟙_ C := by
  change listObj _ (walk CombinatorialMapB.loopSphere ((b.1 ()).1 f)) = _
  rw [walk_loopSphere]
  change signed (o.1 ⟨(), (b.1 ()).1 f⟩) A ⊗ 𝟙_ C = _
  rw [hd]
  rfl

/-- The pairing of the local invariant with vectors in the dual spaces. -/
theorem cellVector_value (X : M.toCellGluing.MEdge → C) (p : M.Cell)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord (M.sphere p).mirror
      (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p)).1
      (M.cellLabel X p) f) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] f, M.coFaceColours k o b X p f (φ f))
        (M.cellVector k o b X p) =
      graphEvaluation k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
        (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
        (M.cellLabel X p) φ :=
  M.cellVector_pairing k o b X p φ

/-- No other vector has these pairings. -/
theorem cellVector_unique (X : M.toCellGluing.MEdge → C) (p : M.Cell)
    (z : ⨂[k] f : M.Face p, M.faceColours o b X ⟨p, f⟩)
    (h : ∀ φ, PiTensorProduct.dualDistrib (⨂ₜ[k] f, M.coFaceColours k o b X p f (φ f)) z =
      graphEvaluation k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
        (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
        (M.cellLabel X p) φ) :
    z = M.cellVector k o b X p := by
  have := fun f : M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere p) (o.onCell p) (b.1 p).1 (M.cellLabel X p) f)
  refine PiTensorProduct.ext_of_pairing fun ξ => ?_
  have h1 := (h fun f => (M.coFaceColours k o b X p f).symm (ξ f)).trans
    (M.cellVector_pairing k o b X p fun f => (M.coFaceColours k o b X p f).symm (ξ f)).symm
  simpa using h1

/-- With unit labels it is the product of the colours of the empty graph. -/
theorem cellVector_unit_labels (p : M.Cell) :
    M.cellVector k o b (fun _ => 𝟙_ C) p =
      ⨂ₜ[k] f, (unitWordIso (C := C) (o.onCell p).1
        (walk (M.sphere p) ((b.1 p).1 f))).inv :=
  M.cellVector_unit k o b p

/-- On the ball cut by a loop, a loop coloured `A` around the vertex gives the dimension of
`A`. -/
theorem cellVector_loopBall (o : loopBall.EdgeOrientation) (b : loopBall.FirstSides) (A : C) :
    let S := (loopBall.sphere ()).mirror
    let o' := mirrorOrientation (loopBall.sphere ()) (o.onCell ())
    let base' := mirrorBase (loopBall.sphere ()) (b.1 ())
    let G : Graph C S o' base'.1 :=
      ⟨fun _ => 𝟙_ C, fun f => (unitWordIso o'.1 (walk S (base'.1 f))).inv⟩
    let L := graphWithLoops C o' base'.1 (loopAt (0 : Fin 1) A) G
    let X : loopBall.toCellGluing.MEdge → C :=
      Quot.lift (fun w => L.1 w.2) fun _ _ ⟨_, hd, _⟩ => absurd rfl hd
    PiTensorProduct.dualDistrib (⨂ₜ[k] f, loopBall.coFaceColours k o b X () f (L.2 f))
        (loopBall.cellVector k o b X ()) =
      PivotalCategoryB.scalarDim k A := by
  intro S o' base' G L X
  refine (loopBall.cellVector_pairing k o b X () L.2).trans ?_
  exact graphEvaluation_loop k S _ o' base' (0 : Fin 1) A

/-- Isomorphic labels have corresponding local invariants. -/
theorem cellVector_iso_labels {X Y : M.toCellGluing.MEdge → C} (e : ∀ i, X i ≅ Y i) (p : M.Cell) :
    PiTensorProduct.map (fun f => M.colourMap o b e k ⟨p, f⟩) (M.cellVector k o b X p) =
      M.cellVector k o b Y p :=
  M.cellVector_iso k o b e p

end TuraevViro.CellInvariantSanity
