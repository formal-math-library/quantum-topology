/-
The spaces of two pieces glued along their common curve.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.InsertionUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Union
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandChain

/-!
# Glued pieces

A piece is glued from two when its surface closed by discs comes from the disjoint union of
theirs by an insertion along the letters of the middle curve.  Then paired colours of the middle
letters give a bilinear map of the spaces, natural in the colours, and over all colours that glue
circles bijectively the spaces of the two pieces make up that of the glued one.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.Glued`: the data of a glued piece.
* `Glued.glue`: the bilinear map of the spaces.

## Main results

* `Glued.bijective_glue`: all colours of the middle letters together.
* `Glued.glue_natural`: naturality in the colours.
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped DirectSum TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {L M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L} {B : MarkedCurve M}
  {E : MarkedCurve N} {f : BordismB L M} {g : BordismB M N} {h : BordismB L N}

/-- The discs of two pieces side by side: the outer letters, then every middle letter on the
side of the first piece (`true`) and on that of the second. -/
abbrev JoinLetter (A : MarkedCurve L) (B : MarkedCurve M) (E : MarkedCurve N) : Type :=
  (E.Letter ⊕ A.Letter) ⊕ {b : B.Letter // b ∉ (∅ : Set B.Letter)} × Bool

/-- The disc of a middle letter at the first piece, where it is outgoing. -/
def outSide (A : MarkedCurve L) (B : MarkedCurve M) (E : MarkedCurve N) (b : B.Letter) :
    JoinLetter A B E :=
  Surfaces.rimDisc b true

/-- The disc of a middle letter at the second piece, where it is incoming. -/
def inSide (A : MarkedCurve L) (B : MarkedCurve M) (E : MarkedCurve N) (b : B.Letter) :
    JoinLetter A B E :=
  Surfaces.rimDisc b false

/-- The discs that stay: the outer letters. -/
def outerDisc (A : MarkedCurve L) (B : MarkedCurve M) (E : MarkedCurve N) :
    E.Letter ⊕ A.Letter → JoinLetter A B E :=
  Sum.inl

/-- The disc at a letter of the first piece. -/
def leftDisc : (B.sum A.reverse).Letter → JoinLetter A B E :=
  Sum.elim (outSide A B E) fun a => Sum.inl (Sum.inr a)

/-- The disc at a letter of the second piece. -/
def rightDisc : (E.sum B.reverse).Letter → JoinLetter A B E :=
  Sum.elim (fun e => Sum.inl (Sum.inl e)) (inSide A B E)

/-- The discs are those of the two pieces. -/
theorem bijective_discs :
    Bijective (Sum.elim (rightDisc (A := A) (B := B) (E := E))
      (leftDisc (A := A) (B := B) (E := E))) := by
  refine ⟨?_, ?_⟩
  · rintro ((a | a) | (a | a)) ((b | b) | (b | b)) h <;> cases h <;> rfl
  · rintro ((c | a) | ⟨⟨j, hj⟩, b⟩)
    · exact ⟨Sum.inl (Sum.inl c), rfl⟩
    · exact ⟨Sum.inr (Sum.inr a), rfl⟩
    · cases b
      · exact ⟨Sum.inl (Sum.inr j), rfl⟩
      · exact ⟨Sum.inr (Sum.inl j), rfl⟩

/-- The piece `R` is glued from `P` and `Q`: the disjoint union of their surfaces closed by discs,
with the second piece first, and an insertion along the middle letters into that of `R`. -/
structure Glued (P : Piece A B f) (Q : Piece B E g) (R : Piece A E h) where
  /-- The number of vertices of the union. -/
  size : ℕ
  /-- The complex of the union. -/
  complex : PreAbstractSimplicialComplex (Fin size)
  /-- The orientations of its triangles. -/
  orient : Set (Fin 3 → Fin size)
  /-- Its marked vertices. -/
  marked : JoinLetter A B E → Fin size
  /-- The union, closed by discs. -/
  closure : DiscClosure complex orient marked
  /-- The vertices of the second piece. -/
  left : Fin Q.surface.triangulation.numVertices → Fin size
  /-- The vertices of the first piece. -/
  right : Fin P.surface.triangulation.numVertices → Fin size
  isUnion : IsDisjointUnion closure Q.surface.closure P.surface.closure left right rightDisc leftDisc
  /-- The bands along the middle letters. -/
  ins : ∀ Y : JoinLetter A B E → Center C,
    (∀ b, Y (inSide A B E b) ⊗ Y (outSide A B E b) ⟶ 𝟙_ (Center C)) →
      (closure.space k Y →ₗ[k] R.surface.closure.space k (Y ∘ outerDisc A B E))
  isInsertion : IsInsertion.{s} k r closure R.surface.closure (outSide A B E) (inSide A B E)
    (outerDisc A B E) ins

open Classical in
omit [IsAlgClosed k] in
/-- Two sums of maps of tensor products which differ by the exchange of the factors. -/
theorem bijective_toModule_of_comm {ι : Type*} {V W : ι → Type*} {U : Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] [∀ i, AddCommMonoid (W i)]
    [∀ i, Module k (W i)] [AddCommMonoid U] [Module k U] (φ : ∀ i, V i ⊗[k] W i →ₗ[k] U)
    (ψ : ∀ i, W i ⊗[k] V i →ₗ[k] U) (h : ∀ i x y, φ i (x ⊗ₜ y) = ψ i (y ⊗ₜ x))
    (hψ : Function.Bijective (DirectSum.toModule k ι U ψ)) :
    Function.Bijective (DirectSum.toModule k ι U φ) := by
  let σ := fun i => TensorProduct.comm k (V i) (W i)
  have key : DirectSum.toModule k ι U φ =
      DirectSum.toModule k ι U ψ ∘ₗ (DFinsupp.mapRange.linearEquiv σ).toLinearMap := by
    refine DirectSum.linearMap_ext k fun i => TensorProduct.ext' fun x y => ?_
    refine (DirectSum.toModule_lof (M := fun i => V i ⊗[k] W i) k i (x ⊗ₜ y)).trans
      (Eq.symm ?_)
    refine (congrArg (DirectSum.toModule k ι U ψ)
      (DFinsupp.mapRange_single (f := fun i => σ i) (hf := fun i => map_zero (σ i))
        (i := i) (b := x ⊗ₜ y))).trans ?_
    exact (DirectSum.toModule_lof (M := fun i => W i ⊗[k] V i) k i (σ i (x ⊗ₜ y))).trans
      (h i x y).symm
  rw [key]
  exact hψ.comp (DFinsupp.mapRange.linearEquiv σ).bijective

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- Colour morphisms read at equal colours. -/
theorem colourMap_spaceCast_of_heq {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {O : Set (Fin 3 → Fin n)} {m : ι → Fin n} (T : DiscClosure K O m)
    {Y₀ Y₁ Z₀ Z₁ : ι → Center C} (hY : Y₀ = Y₁) (hZ : Z₀ = Z₁) (g : ∀ c, Y₀ c ⟶ Z₀ c)
    (g₁ : ∀ c, Y₁ c ⟶ Z₁ c) (hg : ∀ c, HEq (g c) (g₁ c)) (x : T.space k Y₀) :
    T.colourMap k g₁ (spaceCast k T hY x) = spaceCast k T hZ (T.colourMap k g x) := by
  subst hY hZ
  obtain rfl : g = g₁ := funext fun c => eq_of_heq (hg c)
  rfl

/-- Morphisms of the colours of both ends, as one family. -/
def endsMap {α β : Type} {Y Y₁ : α → Center C} {X X₁ : β → Center C} (gY : ∀ e, Y e ⟶ Y₁ e)
    (gX : ∀ a, X a ⟶ X₁ a) : ∀ c, Sum.elim Y X c ⟶ Sum.elim Y₁ X₁ c
  | Sum.inl e => gY e
  | Sum.inr a => gX a

namespace Glued

variable {k r} {P : Piece A B f} {Q : Piece B E g} {R : Piece A E h} (G : Glued.{s} k r P Q R)
  (Y : E.Letter → Center C) (z' z : B.Letter → Center C) (X : A.Letter → Center C)

/-- The colours of all discs of two pieces side by side. -/
def joinColours : JoinLetter A B E → Center C :=
  Sum.elim (Sum.elim Y X) fun x => cond x.2 (z x.1) (z' x.1)

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The colours of the second piece. -/
theorem joinColours_right :
    Sum.elim Y z' = joinColours Y z' z X ∘ (rightDisc (A := A) (B := B) (E := E)) :=
  funext fun c => by rcases c with c | c <;> rfl

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The colours of the first piece. -/
theorem joinColours_left :
    Sum.elim z X = joinColours Y z' z X ∘ (leftDisc (A := A) (B := B) (E := E)) :=
  funext fun c => by rcases c with c | c <;> rfl

/-- The states of the glued piece from those of the two, for pairings of the colours of the
middle letters. -/
def glue (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) :
    P.space k r z X →ₗ[k] Q.space k r Y z' →ₗ[k] R.space k r Y X :=
  ((G.isInsertion.union k r G.isUnion (joinColours Y z' z X) π).compl₁₂
    (Piece.rangeCast k Q.surface.closure r (joinColours_right Y z' z X)).toLinearMap
    (Piece.rangeCast k P.surface.closure r (joinColours_left Y z' z X)).toLinearMap).flip

/-- The value of the bilinear map. -/
theorem coe_glue (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (x : P.space k r z X)
    (y : Q.space k r Y z') :
    (G.glue Y z' z X π x y : R.surface.closure.space k (Sum.elim Y X)) =
      G.ins _ π (G.isUnion.spaceUnion k _
        (spaceCast k Q.surface.closure (joinColours_right Y z' z X) y.1 ⊗ₜ
          spaceCast k P.surface.closure (joinColours_left Y z' z X) x.1)) :=
  rfl

set_option maxHeartbeats 1000000 in
-- the colours of the union are compared with those of the two pieces letter by letter
/-- **Naturality** in the colours of all letters, for morphisms that keep the pairings. -/
theorem glue_natural {Y₁ : E.Letter → Center C} {w' w : B.Letter → Center C}
    {X₁ : A.Letter → Center C} (gY : ∀ e, Y e ⟶ Y₁ e) (gz' : ∀ b, z' b ⟶ w' b)
    (gz : ∀ b, z b ⟶ w b) (gX : ∀ a, X a ⟶ X₁ a) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (π' : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
    (hπ : ∀ b, ((gz' b).f ⊗ₘ (gz b).f) ≫ (π' b).f = (π b).f)
    (x : P.space k r z X) (y : Q.space k r Y z') :
    R.surface.closure.colourMap k (Y' := Sum.elim Y₁ X₁)
        (endsMap gY gX) (G.glue Y z' z X π x y).1 =
      (G.glue Y₁ w' w X₁ π'
        ⟨P.surface.closure.colourMap k (Y' := Sum.elim w X₁) (endsMap gz gX) x.1,
          colourMap_mem_range_projector k P.surface.closure r _ x.2⟩
        ⟨Q.surface.closure.colourMap k (Y' := Sum.elim Y₁ w') (endsMap gY gz') y.1,
          colourMap_mem_range_projector k Q.surface.closure r _ y.2⟩).1 := by
  let g' : ∀ c, joinColours Y z' z X c ⟶ joinColours Y₁ w' w X₁ c := fun c => match c with
    | Sum.inl c => endsMap gY gX c
    | Sum.inr (b, true) => gz b
    | Sum.inr (b, false) => gz' b
  have key := G.isInsertion.union_natural k r G.isUnion g' π π' hπ
    (Piece.rangeCast k Q.surface.closure r (joinColours_right Y z' z X) y)
    (Piece.rangeCast k P.surface.closure r (joinColours_left Y z' z X) x)
  refine key.trans (congrArg₂ (fun a b => (G.isInsertion.union k r G.isUnion
    (joinColours Y₁ w' w X₁) π' a b).1) (Subtype.ext ?_) (Subtype.ext ?_))
  · exact colourMap_spaceCast_of_heq k Q.surface.closure (joinColours_right Y z' z X)
      (joinColours_right Y₁ w' w X₁) (endsMap gY gz') _
      (fun c => by rcases c with c | c <;> exact HEq.rfl) _
  · exact colourMap_spaceCast_of_heq k P.surface.closure (joinColours_left Y z' z X)
      (joinColours_left Y₁ w' w X₁) (endsMap gz gX) _
      (fun c => by rcases c with c | c <;> exact HEq.rfl) _

/-- The value at pairings read at equal colours. -/
theorem union_castPairing (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) :
    G.isInsertion.union k r G.isUnion (joinColours Y z' z X)
        (fun q => castPairing rfl rfl (π q)) =
      G.isInsertion.union k r G.isUnion (joinColours Y z' z X) π :=
  congrArg (G.isInsertion.union k r G.isUnion (joinColours Y z' z X)) (funext fun q =>
    (congrArg (· ≫ π q) (eqToHom_refl _ _)).trans (Category.id_comp _))

set_option maxHeartbeats 1000000 in
-- the bilinear maps are compared through the union of the two closures
/-- **All colours of the middle letters together**: over colours that glue circles bijectively
the spaces of the two pieces make up that of the glued one. -/
theorem bijective_glue {I : Type s} [Finite I] [Fintype (B.Letter → I)]
    [inst : DecidableEq (B.Letter → I)] (z₁ z₂ : I → Center C)
    (π : ∀ i, z₂ i ⊗ z₁ i ⟶ 𝟙_ (Center C))
    (hglue : ∀ A' B' : C, Function.Bijective (tubeGlue k z₁ z₂ (fun i => (π i).f) A' B')) :
    Function.Bijective (DirectSum.toModule k (B.Letter → I) (R.space k r Y X) fun l =>
      TensorProduct.lift (G.glue Y (z₂ ∘ l) (z₁ ∘ l) X fun b => π (l b))) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  let _ : DecidableEq (B.Letter → I) := fun a b => Classical.propDecidable (a = b)
  let Z := fun l : B.Letter → I => joinColours Y (z₂ ∘ l) (z₁ ∘ l) X
  have h := G.isInsertion.bijective_sum_union k r G.isUnion z₁ z₂ π hglue Z (Sum.elim Y X)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl
  refine bijective_toModule_of_comm k
    (V := fun l => P.space k r (z₁ ∘ l) X) (W := fun l => Q.space k r Y (z₂ ∘ l))
    (fun l => TensorProduct.lift (G.glue Y (z₂ ∘ l) (z₁ ∘ l) X fun b => π (l b)))
    (fun l => TensorProduct.lift (G.glue Y (z₂ ∘ l) (z₁ ∘ l) X fun b => π (l b)).flip)
    (fun l x y => rfl) ?_
  refine bijective_toModule_comp_equiv h (fun l => TensorProduct.congr
    (Piece.rangeCast k Q.surface.closure r (joinColours_right Y (z₂ ∘ l) (z₁ ∘ l) X))
    (Piece.rangeCast k P.surface.closure r (joinColours_left Y (z₂ ∘ l) (z₁ ∘ l) X))) fun l => ?_
  refine TensorProduct.ext' fun y x => Subtype.ext ?_
  exact congrArg Subtype.val (LinearMap.congr_fun₂
    (G.union_castPairing Y (z₂ ∘ l) (z₁ ∘ l) X fun b => π (l b)).symm _ _)

end Glued

end ShortProofs.TuraevViroExtended.Pieces

end
