/-
Pieces without vertices and their canonical vectors.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedBeside

/-!
# Empty pieces

A closure by discs without vertices has one state without factors.  Uniting a vector with it gives
the vector back, relabellings and values of isomorphisms keep it.  So a union with an empty piece
moves to the other piece, the union with this state going to the vector itself.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.emptyState`: the state of a closure without vertices.

## Main results

* `Piece.coe_value_emptyState`: values of isomorphisms keep it.
* `Piece.IsPrismPiece.coe_glue_emptyState`: gluing keeps it.
* `Piece.IsUnion.exists_left_moveVector`, `exists_right_moveVector`: **the unit of union.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex StringNet
open TuraevViro.Excision (spaceCast exists_union_tprod cellWord)
open ShortProofs.TuraevViro (IsDisjointUnion IsPart)
open TwoBordism (Class)
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

section States

variable {n n' n₂ : ℕ} [IsEmpty (Fin n)] {ι ι' ι₂ : Type} [IsEmpty ι]
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S₂ : DiscClosure K₂ P₂ v₂}

/-- Without vertices there are no edges. -/
theorem isEmpty_ordEdge (K : PreAbstractSimplicialComplex (Fin n)) : IsEmpty K.OrdEdge :=
  ⟨fun e => isEmptyElim e.1.1⟩

/-- Without vertices there are no cells. -/
theorem isEmpty_cells (K : PreAbstractSimplicialComplex (Fin n)) :
    IsEmpty (K.OrdTriangle ⊕ ι) :=
  ⟨fun f => f.elim (fun t => isEmptyElim t.1.1) isEmptyElim⟩

/-- **The state of a closure without vertices.** -/
def emptyState (S : DiscClosure K P v) (Y : ι → Center C) : S.space k Y :=
  haveI := isEmpty_ordEdge K
  haveI := isEmpty_cells (ι := ι) K
  discLabelIncl k S.toMap S.orientation S.base (S.colours Y) isEmptyElim
    (PiTensorProduct.tprod k isEmptyElim)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- A summand without factors is the state. -/
theorem incl_tprod_eq_emptyState (S : DiscClosure K P v) (Y : ι → Center C)
    (l : K.OrdEdge → TensorCat.SimpleClass C)
    (ψ : ∀ f, 𝟙_ C ⟶ cellWord S.toMap S.orientation S.base (S.colours Y) l f) :
    discLabelIncl k S.toMap S.orientation S.base (S.colours Y) l (PiTensorProduct.tprod k ψ) =
      emptyState k S Y := by
  have := isEmpty_ordEdge K
  have := isEmpty_cells (ι := ι) K
  obtain rfl : l = isEmptyElim := funext fun e => isEmptyElim e
  obtain rfl : ψ = isEmptyElim := funext fun f => isEmptyElim f
  rfl

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The state at equal colours. -/
theorem spaceCast_emptyState {Y Y' : ι → Center C} (h : Y = Y') :
    spaceCast k S h (emptyState k S Y) = emptyState k S Y' := by
  subst h
  rfl

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- Every vector is a multiple of the state. -/
theorem exists_eq_smul_emptyState (S : DiscClosure K P v) (Y : ι → Center C) (x : S.space k Y) :
    ∃ c : k, x = c • emptyState k S Y := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, (zero_smul k (emptyState k S Y)).symm⟩
  | add a b ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    exact ⟨c + d, (add_smul c d _).symm⟩
  | of l y =>
    induction y using PiTensorProduct.induction_on with
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, ((map_add _ a b).trans (congrArg₂ (· + ·) hc hd)).trans (add_smul c d _).symm⟩
    | smul_tprod c ψ =>
      exact ⟨c, ((DirectSum.lof k _ _ l).map_smul c _).trans
        (congrArg (c • ·) (incl_tprod_eq_emptyState k S Y l ψ))⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- **Uniting with the state gives the vector back.** -/
theorem spaceUnion_emptyState {i : Fin n → Fin n₂} {j : ι → ι₂}
    (h : IsDisjointUnion S₂ S S₂ i id j id) (Y : ι₂ → Center C) (y : S₂.space k Y) :
    h.spaceUnion k Y (emptyState k S (Y ∘ j) ⊗ₜ y) = y := by
  classical
  induction y using DirectSum.induction_on with
  | zero => exact (congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _)
  | add a b ha hb =>
    exact (congrArg _ (TensorProduct.tmul_add _ a b)).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) ha hb))
  | of l y =>
    induction y using PiTensorProduct.induction_on with
    | add a b ha hb =>
      exact (congrArg (fun z => h.spaceUnion k Y (_ ⊗ₜ z)) (map_add _ a b)).trans
        (((congrArg _ (TensorProduct.tmul_add _ _ _)).trans (map_add _ _ _)).trans
          ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm))
    | smul_tprod c ψ =>
      refine (congrArg (fun z => h.spaceUnion k Y (_ ⊗ₜ z))
        ((DirectSum.lof k _ _ l).map_smul c _)).trans
        (((congrArg _ ((TensorProduct.mk k _ _ _).map_smul c _)).trans
          ((h.spaceUnion k Y).map_smul c _)).trans
          (Eq.trans ?_ ((DirectSum.lof k _ _ l).map_smul c _).symm))
      refine congrArg (c • ·) ?_
      have := isEmpty_ordEdge K
      have := isEmpty_cells (ι := ι) K
      have hid : ∀ e, h.right.embedding.edge e = e := fun e => Subtype.ext rfl
      obtain ⟨x, hx, -, hx₂⟩ := exists_union_tprod (hU := h) k Y (l := l)
        (l₁ := isEmptyElim) (l₂ := l) (fun e => isEmptyElim e) (fun e => congrArg l (hid e).symm)
        isEmptyElim ψ
      refine hx.trans (congrArg _ (congrArg _ (funext fun f => ?_)))
      have key : ∀ a, a = f → (∀ p, x a ≫ eqToHom p = ψ f) → x f = ψ f := by
        rintro _ rfl ha
        simpa using ha rfl
      exact key _ (by cases f <;> rfl) fun p => hx₂ f p

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- Uniting two states gives the state. -/
theorem spaceUnion_emptyState_emptyState [IsEmpty (Fin n₂)] [IsEmpty ι₂] [IsEmpty (Fin n')]
    [IsEmpty ι'] {i₁ : Fin n → Fin n'} {i₂ : Fin n₂ → Fin n'} {j₁ : ι → ι'} {j₂ : ι₂ → ι'}
    (h : IsDisjointUnion S' S S₂ i₁ i₂ j₁ j₂) (Y : ι' → Center C) :
    h.spaceUnion k Y (emptyState k S (Y ∘ j₁) ⊗ₜ emptyState k S₂ (Y ∘ j₂)) =
      emptyState k S' Y := by
  have := isEmpty_ordEdge K
  have := isEmpty_ordEdge K₂
  have := isEmpty_ordEdge K'
  have := isEmpty_cells (ι := ι) K
  have := isEmpty_cells (ι := ι₂) K₂
  obtain ⟨x, hx, -, -⟩ := exists_union_tprod (hU := h) k Y (l := isEmptyElim)
    (l₁ := isEmptyElim) (l₂ := isEmptyElim) (fun e => isEmptyElim e) (fun e => isEmptyElim e)
    isEmptyElim isEmptyElim
  exact hx.trans (incl_tprod_eq_emptyState k S' Y _ x)

omit [IsSpherical C] in
/-- **Relabelling keeps the state.** -/
theorem relabel_emptyState [IsEmpty (Fin n')] [IsEmpty ι']
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
    (R : IsRelabelling S S' σ e) (Y : ι' → Center C) :
    R.relabel k Y r (emptyState k S (Y ∘ e)) = emptyState k S' Y := by
  have := isEmpty_ordEdge K
  have := isEmpty_ordEdge K'
  have := isEmpty_cells (ι := ι) K
  have := isEmpty_cells (ι := ι') K'
  exact R.relabel_tprod k Y r hr (L := isEmptyElim) (fun a => isEmptyElim a)
    (fun a => isEmptyElim a) _ isEmptyElim (fun f => isEmptyElim f)

/-- Relabelling in the images at equal colours keeps the multiples of the state. -/
theorem coe_rangeRelabel_smul_emptyState [IsEmpty (Fin n')] [IsEmpty ι']
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
    (R : IsRelabelling S S' σ e) {Y₀ : ι → Center C} {Y : ι' → Center C} (h : Y₀ = Y ∘ e) (c : k)
    (x : LinearMap.range (S.projector k Y₀ r)) (hx : x.1 = c • emptyState k S Y₀) :
    (R.rangeRelabel k r Y (Piece.rangeCast k S r h x)).1 = c • emptyState k S' Y := by
  subst h
  exact ((R.coe_rangeRelabel k r Y _).trans (congrArg (R.relabel k Y r) hx)).trans
    (((R.relabel k Y r).map_smul c _).trans (congrArg (c • ·) (relabel_emptyState k r hr R Y)))

/-- A closure is its union with a closure without vertices. -/
theorem isDisjointUnion_empty (S : DiscClosure K P v) (S₂ : DiscClosure K₂ P₂ v₂) :
    IsDisjointUnion S₂ S S₂ isEmptyElim id isEmptyElim id where
  left :=
    { strictMono := fun a => isEmptyElim a
      image_mem := fun s hs => absurd (K.isRelLowerSet_faces hs).1
        (by simp [Finset.eq_empty_of_isEmpty s])
      orientation := fun t => isEmptyElim t.1.1
      rot := fun d => isEmptyElim d.1.1
      discBase := fun a => isEmptyElim a }
  right :=
    { strictMono := strictMono_id
      image_mem := fun s hs => by simpa using hs
      orientation := fun _ => Iff.rfl
      rot := fun d d' hd => by
        obtain rfl : d' = d := Subtype.ext hd
        rfl
      discBase := fun _ => rfl }
  disjoint x := isEmptyElim x
  cover s hs := Or.inr ⟨s, hs, Finset.image_id⟩
  discs := ⟨fun a b hab => by
      rcases a with a | a
      · exact isEmptyElim a
      · rcases b with b | b
        · exact isEmptyElim b
        · exact congrArg Sum.inr hab,
    fun a => ⟨Sum.inr a, rfl⟩⟩

/-- Uniting with the state in the images gives the vector back. -/
theorem rangeUnion_emptyState_left {Y : ι₂ → Center C} {Y₀ : ι → Center C}
    (h₀ : Y₀ = Y ∘ isEmptyElim) (x : LinearMap.range (S.projector k Y₀ r))
    (hx : x.1 = emptyState k S Y₀) (y : LinearMap.range (S₂.projector k Y r)) :
    (isDisjointUnion_empty S S₂).rangeUnion k Y r (Piece.rangeCast k S r h₀ x ⊗ₜ y) = y := by
  subst h₀
  refine Subtype.ext (((isDisjointUnion_empty S S₂).coe_rangeUnion_tmul k Y r _ y).trans ?_)
  exact (congrArg (fun a => (isDisjointUnion_empty S S₂).spaceUnion k Y (a ⊗ₜ y.1)) hx).trans
    (spaceUnion_emptyState k _ Y y.1)

/-- A relabelling onto a union with a closure without vertices adds the state. -/
theorem rangeRelabel_eq_rangeUnion_emptyState {n₄ : ℕ} {ι₄ : Type}
    {K₄ : PreAbstractSimplicialComplex (Fin n₄)} {P₄ : Set (Fin 3 → Fin n₄)} {v₄ : ι₄ → Fin n₄}
    {S₄ : DiscClosure K₄ P₄ v₄} (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {k₁ : Fin n₂ → Fin n₄} {k₂ : Fin n → Fin n₄} {t₁ : ι₂ → ι₄} {t₂ : ι → ι₄}
    (h' : IsDisjointUnion S₄ S₂ S k₁ k₂ t₁ t₂) {σ : Fin n₂ ≃ Fin n₄} {e : ι₂ ≃ ι₄}
    (R : IsRelabelling S₂ S₄ σ e) (hσ : ∀ x, σ x = k₁ x) (he : ∀ c, e c = t₁ c)
    {Z₀ : ι₂ → Center C} {Y₀ : ι → Center C} {Z : ι₄ → Center C} (hZ : Z₀ = Z ∘ e)
    (hA : Z₀ = Z ∘ t₁) (hB : Y₀ = Z ∘ t₂) (x : LinearMap.range (S.projector k Y₀ r))
    (hx : x.1 = emptyState k S Y₀) (y : LinearMap.range (S₂.projector k Z₀ r)) :
    R.rangeRelabel k r Z (Piece.rangeCast k S₂ r hZ y) =
      h'.rangeUnion k Z r (Piece.rangeCast k S₂ r hA y ⊗ₜ Piece.rangeCast k S r hB x) := by
  have h₀ : Y₀ = Z₀ ∘ isEmptyElim := funext fun c => isEmptyElim c
  have h₁ : Z₀ = Z₀ ∘ id := rfl
  have hself : (isDisjointUnion_empty S S₂).symm.rangeUnion k Z₀ r
      (Piece.rangeCast k S₂ r h₁ y ⊗ₜ Piece.rangeCast k S r h₀ x) = y :=
    (Piece.rangeUnion_symm k r _ Z₀ (Piece.rangeCast k S r h₀ x) y).trans
      (rangeUnion_emptyState_left k r h₀ x hx y)
  refine Eq.trans ?_ (Piece.rangeRelabel_rangeUnion_parts k r hr (isDisjointUnion_empty S S₂).symm
    h' R hσ (fun a => isEmptyElim a) he (fun a => isEmptyElim a) hZ h₁ h₀ hA hB y x)
  exact congrArg (fun a => R.rangeRelabel k r Z (Piece.rangeCast k S₂ r hZ a)) hself.symm

/-- Without circles and vertices an insertion of bands keeps the state. -/
theorem insertion_emptyState {m N : ℕ} {J κ : Type} [IsEmpty J] [IsEmpty κ] [IsEmpty (Fin m)]
    [DecidableEq J] [Fintype J] {L L₀ : PreAbstractSimplicialComplex (Fin m)}
    {O O₀ : Set (Fin 3 → Fin m)} {gA gR : Fin N → Fin m} {col : Fin N → J}
    {nxt : Equiv.Perm (Fin N)} {w' : κ → Fin m} {mk : J → Fin N}
    (h : Surfaces.IsBanded L O L₀ O₀ gA gR col nxt) (hmk : ∀ j, col (mk j) = j)
    {T : DiscClosure L O w'}
    (U : DiscClosure (Surfaces.bandComplex L L₀ gA gR col ∅)
      (Surfaces.bandOrientation L O L₀ gA gR col ∅) (Surfaces.bandMarked w' gA gR mk ∅))
    {sh : J → Excision.LadderShape} {o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N)}
    (hsh : ∀ j, Excision.IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (Surfaces.bandX nxt (mk j))
      (Surfaces.bandY nxt (mk j)) (Surfaces.bandTurn nxt (mk j)) (o j))
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (Z : κ ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
    (π : ∀ j, Z (Surfaces.rimDisc j false) ⊗ Z (Surfaces.rimDisc j true) ⟶ 𝟙_ (Center C)) :
    h.insertion k r hmk T U sh o hsh Z π (emptyState k U Z) = emptyState k T (Z ∘ Sum.inl) := by
  have hκ : IsEmpty (κ ⊕ {j : J // j ∉ (∅ : Set J)} × Bool) := ⟨fun a => a.elim isEmptyElim
    fun x => isEmptyElim x.1.1⟩
  let e : κ ⊕ {j : J // j ∉ (∅ : Set J)} × Bool ≃ κ := Equiv.equivOfIsEmpty _ _
  have R : IsRelabelling U T (Equiv.refl _) e :=
    ⟨fun a => isEmptyElim a, fun d => isEmptyElim d.1.1, fun a => isEmptyElim a⟩
  have hY : Z = (Z ∘ Sum.inl) ∘ e := funext fun c => isEmptyElim c
  refine (h.insertion_of_isEmpty k r hmk U hsh hr (fun c => isEmptyElim c) R Z π hY _).trans ?_
  exact (congrArg (R.relabel k _ r) (spaceCast_emptyState k hY)).trans
    (relabel_emptyState k r hr R _)

end States

namespace Piece

/-- A triangulation of an empty space has no vertices. -/
theorem isEmpty_vertices {X : Type*} [TopologicalSpace X] [IsEmpty X] (T : TriangulationB X) :
    IsEmpty (Fin T.numVertices) :=
  ⟨fun a => isEmptyElim (T.toHomeomorph ⟨_, vertex_mem_stdRealization T a⟩)⟩

section Moved

variable {M N M₁ N₁ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁} {f : BordismB M N} {f₁ : BordismB M₁ N₁}
  {P : Piece A B f} {P₁ : Piece A₁ B₁ f₁} [IsEmpty (Fin P.surface.triangulation.numVertices)]
  [IsEmpty (Fin P₁.surface.triangulation.numVertices)] [IsEmpty (B.sum A.reverse).Letter]
  [IsEmpty (B₁.sum A₁.reverse).Letter]

/-- Moving keeps the multiples of the state. -/
theorem coe_moveVector_smul_emptyState (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {σ : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
    {ea : A.Letter ≃ A₁.Letter} {eb : B.Letter ≃ B₁.Letter}
    (R : IsRelabelling P.surface.closure P₁.surface.closure σ (eb.sumCongr ea))
    {Y₀ : B.Letter → Center C} {X₀ : A.Letter → Center C} {Y : B₁.Letter → Center C}
    {X : A₁.Letter → Center C} (hY : Y₀ = Y ∘ eb) (hX : X₀ = X ∘ ea) (c : k)
    (x : P.space k r Y₀ X₀) (hx : x.1 = c • emptyState k P.surface.closure (Sum.elim Y₀ X₀)) :
    (moveVector k r R hY hX x).1 = c • emptyState k P₁.surface.closure (Sum.elim Y X) := by
  refine (congrArg Subtype.val (moveVector_apply k r R hY hX x)).trans ?_
  exact coe_rangeRelabel_smul_emptyState k r hr R (colours_sumCongr hY hX) c x hx

end Moved

section Value

variable {M N : BordismB.ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  {A : MarkedCurve M} {B : MarkedCurve N}
  {f g : BordismB M N} [IsEmpty f.carrier] [IsEmpty g.carrier]
  (r' : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **Values of isomorphisms keep the state.** -/
theorem coe_value_emptyState (hD₀ : D.1 ≠ 0) (P : Piece A B f) (Q : Piece A B g)
    [IsEmpty (Fin P.surface.triangulation.numVertices)]
    [IsEmpty (Fin Q.surface.triangulation.numVertices)]
    [IsEmpty (B.sum A.reverse).Letter]
    (q : CollarDiffeo f g) (Y : B.Letter → Center C) (X : A.Letter → Center C)
    (x : P.space k ⟨r'.1, r'.2.1⟩ Y X)
    (hx : x.1 = emptyState k P.surface.closure (Sum.elim Y X)) :
    (P.value k r' D Q Y X (Class.ofDiffeo q) x).1 =
      emptyState k Q.surface.closure (Sum.elim Y X) := by
  classical
  let σ : Fin P.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices :=
    Equiv.equivOfIsEmpty _ _
  have R : IsRelabelling P.surface.closure Q.surface.closure σ
      ((Equiv.refl B.Letter).sumCongr (Equiv.refl A.Letter)) :=
    ⟨fun a => isEmptyElim a, fun d => isEmptyElim d.1.1, fun a => isEmptyElim a⟩
  have R₀ : IsRelabelling Q.surface.closure Q.surface.closure (Equiv.refl _)
      ((Equiv.refl B.Letter).sumCongr (Equiv.refl A.Letter)) :=
    ⟨fun a => isEmptyElim a, fun d => isEmptyElim d.1.1, fun a => isEmptyElim a⟩
  have hfaces : ∀ s : Finset (Fin P.surface.triangulation.numVertices),
      s.image σ ∈ Q.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces := fun s => by
    rw [Finset.eq_empty_of_isEmpty s, Finset.image_empty]
    exact iff_of_false
      (fun h => Finset.not_nonempty_empty (Q.surface.triangulation.nonempty_of_mem _ h))
      (fun h => Finset.not_nonempty_empty (P.surface.triangulation.nonempty_of_mem _ h))
  let φ : ClosedOrientedManifold.OrientedDiffeo M M :=
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _⟩
  let ψ : ClosedOrientedManifold.OrientedDiffeo N N :=
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _⟩
  have : IsEmpty f.bendIn.carrier := ‹IsEmpty f.carrier›
  have : IsEmpty g.bendIn.carrier := ‹IsEmpty g.carrier›
  have hq : BordismB.IsOver φ.1 ψ.1 q.toDiffeomorph :=
    ⟨q.preserves, 1, one_pos, fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2⟩
  have hg : BordismB.IsOver φ.1 ψ.1 (Diffeomorph.refl (𝓡∂ 2) g.carrier ∞) :=
    ⟨(CollarDiffeo.refl g).preserves, 1, one_pos, fun p _ => isEmptyElim p.2,
      fun p _ => isEmptyElim p.2⟩
  -- the value of the identity of `Q`, read on `P` through `q`
  have key := Piece.value_moveVector k r' D (P := P) (Q := Q) (P₁ := Q) (Q₁ := Q) hq hg R hfaces
    (fun y => isEmptyElim (P.surface.triangulation.toHomeomorph y)) R₀
    (fun s => by simp) (fun y => isEmptyElim (Q.surface.triangulation.toHomeomorph y))
    (fun j => isEmptyElim j) hD₀ q (CollarDiffeo.refl g) (fun _ => rfl) (Y₀ := Y) (X₀ := X)
    (Y := Y) (X := X) rfl rfl x
  rw [Class.ofDiffeo_refl, Piece.value_refl (hD₀ := hD₀)] at key
  have hl := coe_moveVector_smul_emptyState k ⟨r'.1, r'.2.1⟩ r'.2.2.1 R (Y := Y) (X := X)
    rfl rfl 1 x (hx.trans (one_smul k _).symm)
  obtain ⟨c, hc⟩ := exists_eq_smul_emptyState k Q.surface.closure (Sum.elim Y X)
    (P.value k r' D Q Y X (Class.ofDiffeo q) x).1
  have hr₀ := coe_moveVector_smul_emptyState k ⟨r'.1, r'.2.1⟩ r'.2.2.1 R₀ (Y := Y) (X := X)
    rfl rfl c _ hc
  exact hc.trans (hr₀.symm.trans ((congrArg Subtype.val key).symm.trans
    (hl.trans (one_smul k _))))


end Value

namespace IsUnion

variable {M N M' N' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A' : MarkedCurve M'} {B' : MarkedCurve N'} {f : BordismB M N} {f' : BordismB M' N'}
  [IsEmpty f.carrier] [IsEmpty A.Letter] [IsEmpty B.Letter]
  {P : Piece A B f} [IsEmpty (B.sum A.reverse).Letter]
  [IsEmpty (Fin P.surface.triangulation.numVertices)] {Q : Piece A' B' f'}

set_option maxRecDepth 4096 in
/-- **A union with an empty piece on the left moves to the other piece.** -/
theorem exists_left_moveVector (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {U : Piece (A.sum A') (B.sum B') (f.sum f')}
    {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    (hU : IsUnion U P Q i₁ i₂) :
    ∃ (σ : Fin U.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices)
      (S : IsRelabelling U.surface.closure Q.surface.closure σ
        ((Equiv.emptySum B.Letter B'.Letter).sumCongr (Equiv.emptySum A.Letter A'.Letter))),
      (∀ s, s.image σ ∈ Q.surface.triangulation.faces ↔ s ∈ U.surface.triangulation.faces) ∧
      (∀ (z : U.surface.triangulation.complex.stdRealization)
        (z' : Q.surface.triangulation.complex.stdRealization),
        (∀ u, (z' : Fin Q.surface.triangulation.numVertices → ℝ) (σ u) =
          (z : Fin U.surface.triangulation.numVertices → ℝ) u) →
        Q.surface.triangulation.toHomeomorph z' =
          Equiv.emptySum f.carrier f'.carrier (U.surface.triangulation.toHomeomorph z)) ∧
      (∀ j, ∀ d ∈ walk U.surface.closure.toMap (U.surface.closure.base.1 (Sum.inr j)),
        (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1)) ∧
      ∀ {Y : B.Letter → Center C} {Y' : B'.Letter → Center C} {X : A.Letter → Center C}
        {X' : A'.Letter → Center C} (hY : Sum.elim Y Y' = Y' ∘ Equiv.emptySum B.Letter B'.Letter)
        (hX : Sum.elim X X' = X' ∘ Equiv.emptySum A.Letter A'.Letter)
        (x : P.space k r Y X) (_ : x.1 = emptyState k P.surface.closure (Sum.elim Y X))
        (y : Q.space k r Y' X'),
        moveVector k r S hY hX (hU.unionEquiv k r Y Y' X X' (x ⊗ₜ y)) = y := by
  let hu := hU.isSumSurface
  let hq := isDisjointUnion_empty P.surface.closure Q.surface.closure
  obtain ⟨σ, e, S, hσ₁, hσ₂, he₁, he₂⟩ :=
    IsRelabelling.exists_union hu.closure hq isRelabelling_refl isRelabelling_refl
  obtain rfl : e = (Equiv.emptySum B.Letter B'.Letter).sumCongr
      (Equiv.emptySum A.Letter A'.Letter) := by
    refine Equiv.ext fun c => ?_
    obtain ⟨d | d, rfl⟩ := (bijective_letters (A := A) (B := B) (A' := A') (B' := B')).2 c
    · exact isEmptyElim d
    · exact (he₂ d).trans (by cases d <;> rfl)
  have hc₂ : σ ∘ i₂ = id := funext hσ₂
  refine ⟨σ, S, hu.triangulation.image_mem_iff_of_comp σ (fun s => ?_) rfl hc₂, ?_, ?_, ?_⟩
  · refine ⟨fun hs => Or.inr ⟨s, hs, Finset.image_id⟩, ?_⟩
    rintro (⟨t, ht, -⟩ | ⟨t, ht, rfl⟩)
    · exact absurd (P.surface.triangulation.nonempty_of_mem t ht)
        (by simp [Finset.eq_empty_of_isEmpty t])
    · simpa using ht
  · refine ShortProofs.TuraevViro.point_of_map σ (hu.triangulation.point_map
      (Φ := Equiv.emptySum f.carrier f'.carrier) ?_ ?_)
    · intro x hx _
      exact isEmptyElim (α := f.carrier) (P.surface.triangulation.toHomeomorph ⟨_, hx⟩)
    · rw [hc₂]
      intro x hx hy
      exact congrArg Q.surface.triangulation.toHomeomorph
        (Subtype.ext (congrArg DFunLike.coe (stdSimplex.map_id_apply x)))
  · exact fun j d _ => hu.triangulation.lt_iff_of_comp (fun a => isEmptyElim a)
      (hc₂.symm ▸ strictMono_id) (Finset.pair_comm d.1.1 d.1.2 ▸ d.2.2)
  · intro Y Y' X X' hY hX x hx y
    refine (hU.moveVector_unionEquiv k r hr S hq hσ₁ hσ₂ he₁ he₂ hY hX
      (funext fun c => isEmptyElim c) rfl x y).trans (Subtype.ext ?_)
    refine (hq.coe_rangeUnion_tmul k _ r _ _).trans ?_
    refine (congrArg (fun a => hq.spaceUnion k _ (a ⊗ₜ _))
      ((congrArg (spaceCast k _ _) hx).trans (spaceCast_emptyState k _))).trans ?_
    exact spaceUnion_emptyState k hq _ y.1

set_option maxRecDepth 4096 in
/-- **A piece moves to its union with an empty piece on the right.** -/
theorem exists_right_moveVector (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {U : Piece (A'.sum A) (B'.sum B) (f'.sum f)}
    {i₁ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    (hU : IsUnion U Q P i₁ i₂) :
    ∃ (σ : Fin Q.surface.triangulation.numVertices ≃ Fin U.surface.triangulation.numVertices)
      (S : IsRelabelling Q.surface.closure U.surface.closure σ
        ((Equiv.sumEmpty B'.Letter B.Letter).symm.sumCongr
          (Equiv.sumEmpty A'.Letter A.Letter).symm)),
      (∀ s, s.image σ ∈ U.surface.triangulation.faces ↔ s ∈ Q.surface.triangulation.faces) ∧
      (∀ (z : Q.surface.triangulation.complex.stdRealization)
        (z' : U.surface.triangulation.complex.stdRealization),
        (∀ u, (z' : Fin U.surface.triangulation.numVertices → ℝ) (σ u) =
          (z : Fin Q.surface.triangulation.numVertices → ℝ) u) →
        U.surface.triangulation.toHomeomorph z' =
          (Equiv.sumEmpty f'.carrier f.carrier).symm (Q.surface.triangulation.toHomeomorph z)) ∧
      (∀ j, ∀ d ∈ walk Q.surface.closure.toMap (Q.surface.closure.base.1 (Sum.inr j)),
        (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1)) ∧
      ∀ {Y : B.Letter → Center C} {Y' : B'.Letter → Center C} {X : A.Letter → Center C}
        {X' : A'.Letter → Center C}
        (hY : Y' = Sum.elim Y' Y ∘ (Equiv.sumEmpty B'.Letter B.Letter).symm)
        (hX : X' = Sum.elim X' X ∘ (Equiv.sumEmpty A'.Letter A.Letter).symm)
        (x : P.space k r Y X) (_ : x.1 = emptyState k P.surface.closure (Sum.elim Y X))
        (y : Q.space k r Y' X'),
        moveVector k r S hY hX y = hU.unionEquiv k r Y' Y X' X (y ⊗ₜ x) := by
  let hu := hU.isSumSurface
  let hq := (isDisjointUnion_empty P.surface.closure Q.surface.closure).symm
  obtain ⟨σ, e, S, hσ₁, hσ₂, he₁, he₂⟩ :=
    IsRelabelling.exists_union hq hu.closure isRelabelling_refl isRelabelling_refl
  obtain rfl : e = (Equiv.sumEmpty B'.Letter B.Letter).symm.sumCongr
      (Equiv.sumEmpty A'.Letter A.Letter).symm :=
    Equiv.ext fun c => (he₁ c).trans (by cases c <;> rfl)
  have hσ : ⇑σ = i₁ := funext hσ₁
  refine ⟨σ, S, fun s => ?_, ShortProofs.TuraevViro.point_of_map σ ?_, ?_, ?_⟩
  · rw [hσ]
    exact hu.triangulation.image_left_mem_iff s
  · rw [hσ]
    exact hu.triangulation.point_left
  · exact fun j d _ => hσ ▸ hu.triangulation.strictMono_left.lt_iff_lt.symm
  · intro Y Y' X X' hY hX x hx y
    refine (moveVector_apply k r S hY hX y).trans ?_
    rw [hU.unionEquiv_tmul]
    exact rangeRelabel_eq_rangeUnion_emptyState k r hr hu.closure S hσ₁ he₁
      (colours_sumCongr hY hX) (colours_left Y' Y X' X) (colours_right Y' Y X' X) x hx y

end IsUnion

section Glued

variable {M N L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {E : MarkedCurve L} {f : BordismB M N} {g : BordismB N L} {h : BordismB M L}
  [IsEmpty A.Letter] [IsEmpty B.Letter] [IsEmpty E.Letter] [IsEmpty (B.sum A.reverse).Letter]
  [IsEmpty (E.sum B.reverse).Letter] [IsEmpty (E.sum A.reverse).Letter] {P : Piece A B f}
  {Q : Piece B E g}
  {R : Piece A E h} [IsEmpty (Fin P.surface.triangulation.numVertices)]
  [IsEmpty (Fin Q.surface.triangulation.numVertices)]
  [IsEmpty (Fin R.surface.triangulation.numVertices)] {jP : f.carrier → h.carrier}
  {jQ : g.carrier → h.carrier}
  {jT : PrismSpace 1 N.carrier → h.carrier} {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices} {y₀ : BordismB M N}
  {i₁ : f.carrier → y₀.carrier} {i₂ : (BordismB.cylinder N).carrier → y₀.carrier}
  {j₁ : y₀.carrier → h.carrier}

omit [IsEmpty A.Letter] [IsEmpty B.Letter] [IsEmpty E.Letter] in
/-- Gluing two states gives the state when the bands keep it. -/
theorem coe_glue_emptyState_of_ins (G : Glued.{s} k r P Q R) [IsEmpty (Fin G.size)]
    [IsEmpty (JoinLetter A B E)]
    (hins : ∀ Z π, G.ins Z π (emptyState k G.closure Z) =
      emptyState k R.surface.closure (Z ∘ outerDisc A B E))
    (Y : E.Letter → Center C) (z' z : B.Letter → Center C) (X : A.Letter → Center C)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (x : P.space k r z X) (y : Q.space k r Y z')
    (hx : x.1 = emptyState k P.surface.closure (Sum.elim z X))
    (hy : y.1 = emptyState k Q.surface.closure (Sum.elim Y z')) :
    (G.glue Y z' z X π x y).1 = emptyState k R.surface.closure (Sum.elim Y X) := by
  refine (G.coe_glue Y z' z X π x y).trans (Eq.trans ?_ (hins (Glued.joinColours Y z' z X) π))
  refine congrArg (G.ins (Glued.joinColours Y z' z X) π) ?_
  refine (congrArg (G.isUnion.spaceUnion k (Glued.joinColours Y z' z X)) (congrArg₂ (· ⊗ₜ[k] ·)
    ((congrArg (spaceCast k _ _) hy).trans (spaceCast_emptyState k _))
    ((congrArg (spaceCast k _ _) hx).trans (spaceCast_emptyState k _)))).trans ?_
  exact spaceUnion_emptyState_emptyState k G.isUnion _

open Classical in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
-- the closure of the glued piece is compared with that of the bands
/-- **Gluing two states gives the state.** -/
theorem IsPrismPiece.coe_glue_emptyState (hR : IsPrismPiece R P Q jP jQ jT gA gR)
    (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y₀ i₁ i₂)
    (hG₂ : BordismB.IsGluing y₀ g h j₁ jQ) (hjP : jP = j₁ ∘ i₁)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (Y : E.Letter → Center C)
    (z' z : B.Letter → Center C) (X : A.Letter → Center C)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (x : P.space k r z X) (y : Q.space k r Y z')
    (hx : x.1 = emptyState k P.surface.closure (Sum.elim z X))
    (hy : y.1 = emptyState k Q.surface.closure (Sum.elim Y z')) :
    ((hR.glued.{s} hG₁ hG₂ hjP k r hr).glue Y z' z X π x y).1 =
      emptyState k R.surface.closure (Sum.elim Y X) := by
  have : IsEmpty (JoinLetter A B E) :=
    ⟨fun a => a.elim (fun c => c.elim isEmptyElim isEmptyElim) fun x => isEmptyElim x.1.1⟩
  have : IsEmpty (Fin (hR.glued.{s} hG₁ hG₂ hjP k r hr).size) :=
    ‹IsEmpty (Fin R.surface.triangulation.numVertices)›
  refine coe_glue_emptyState_of_ins k r (hR.glued.{s} hG₁ hG₂ hjP k r hr) ?_ Y z' z X π x y hx hy
  delta IsPrismPiece.glued
  intro Z π
  exact insertion_emptyState k r (hR.banded_inSuccessor hG₁ hG₂ hjP) B.letter_mark
    (T := R.surface.closure) (hR.partClosure hG₁ hG₂ hjP)
    (fun j => Surfaces.isShapeOf_bandShape Q.inSuccessor (B.mark j)) hr Z π

end Glued

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
