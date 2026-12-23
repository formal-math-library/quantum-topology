/-
The square of whiskered classes for insertions into surfaces glued onto one kept surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.InsertionReplacement
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.Insertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.KeptWhiskering

/-!
# The square of an insertion into kept gluings

Let surfaces be glued onto one kept surface, let insertions lead into them from the disjoint
unions of their parts, and let these insertions intertwine the maps of all replacements under
which the banded surfaces agree.  Then the state sums of whiskered classes carry an inserted
state to the inserted image with the same state of the kept piece.

## Main results

* `ShortProofs.TuraevViroExtended.exists_kept_square`: **the square.**
-/

open Set Function CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open TuraevViro.Excision TuraevViro.Surfaces
open ShortProofs.TuraevViro (IsDisjointUnion)
open ShortProofs.TuraevViroExtended.Pieces (MarkedCurve Piece)
open scoped Manifold ContDiff

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {M N : BordismB.ClosedOrientedManifold 1} {h : BordismB M N} {κ ι : Type} {q₀ : κ → M.carrier}
  {p : ι → N.carrier} {σ : Type*}
  {F : σ → BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {T : ∀ o, SurfaceTriangulation false (F o) q₀}
  {G : ∀ o, SurfaceTriangulation false (glue (F o) h) p}

open Classical in
/-- The replacement of a part is followed by the insertions into the banded surfaces `G o` and
`G o'` from the disjoint unions. -/
def IntertwinesReplacements {nR : ℕ} {ι₁ : Type} {j₁' : κ → ι₁}
    {j₂' : ι ⊕ κ → ι₁} {nV : σ → ℕ}
    {KV : ∀ o, PreAbstractSimplicialComplex (Fin (nV o))} {PV : ∀ o, Set (Fin 3 → Fin (nV o))}
    {vV : ∀ o, ι₁ → Fin (nV o)} (W : ∀ o, DiscClosure (KV o) (PV o) (vV o))
    (a₁ : ∀ o, Fin (T o).triangulation.numVertices → Fin (nV o))
    (a₂ : ∀ o, Fin nR → Fin (nV o))
    (insW : ∀ o (Y : ι₁ → Center C), (∀ q, Y (j₂' (Sum.inr q)) ⊗ Y (j₁' q) ⟶ 𝟙_ (Center C)) →
      ((W o).space k Y →ₗ[k] (G o).closure.space k (Y ∘ fun c => j₂' (Sum.inl c))))
    {N₁ : ℕ} (e : ∀ o, Fin (T o).triangulation.numVertices → Fin (G o).triangulation.numVertices)
    (K₀ : ∀ o, PreAbstractSimplicialComplex (Fin (G o).triangulation.numVertices))
    (gA gR : ∀ o, Fin N₁ → Fin (G o).triangulation.numVertices)
    (iP : ∀ o, Fin nR → Fin (G o).triangulation.numVertices) : Prop :=
  ∀ (o o' : σ) {mW mM : ℕ} {LW : PreAbstractSimplicialComplex (Fin mW)}
    {QW : Set (Fin 4 → Fin mW)} {WS : RelativeComplex (T o).closure (T o').closure LW QW}
    {q : Fin (G o).triangulation.numVertices → Fin mM}
    {q' : Fin (G o').triangulation.numVertices → Fin mM} {g : Fin mW → Fin mM}
    {Mc : PreAbstractSimplicialComplex (Fin mM)}
    (hrep : IsReplacement WS (G o).closure (G o').closure Mc (e o) (e o') q q' g),
    IsBandedReplacement (T o).triangulation.complex.toPreAbstractSimplicialComplex
      (T o').triangulation.complex.toPreAbstractSimplicialComplex (e o) (e o') q q'
      (G o).triangulation.complex.toPreAbstractSimplicialComplex
      {s | (G o).triangulation.IsPositiveOrdering (glue (F o) h).orientation s} (K₀ o) (gA o) (gR o)
      (G o').triangulation.complex.toPreAbstractSimplicialComplex
      {s | (G o').triangulation.IsPositiveOrdering (glue (F o') h).orientation s} (K₀ o') (gA o')
      (gR o') →
    (∀ x, q (iP o x) = q' (iP o' x)) →
    ∃ (M₀ : PreAbstractSimplicialComplex (Fin mM)) (q₀ : Fin (nV o) → Fin mM)
      (q₀' : Fin (nV o') → Fin mM)
      (h₀ : IsReplacement WS (W o) (W o') M₀ (a₁ o) (a₁ o') q₀ q₀' g),
      (∀ x, q₀ (a₂ o x) = q₀' (a₂ o' x)) ∧
        ∀ Y π, hrep.partialMap k (Y ∘ fun c => j₂' (Sum.inl c)) r D ∘ₗ insW o Y π =
          insW o' Y π ∘ₗ h₀.partialMap k Y r D

variable {nR : ℕ} {KR : PreAbstractSimplicialComplex (Fin nR)} {PR : Set (Fin 3 → Fin nR)}
  {vR : ι ⊕ κ → Fin nR} {Rp : DiscClosure KR PR vR} {ι₁ : Type} {j₁' : κ → ι₁}
  {j₂' : ι ⊕ κ → ι₁} {nV : σ → ℕ}
  {KV : ∀ o, PreAbstractSimplicialComplex (Fin (nV o))} {PV : ∀ o, Set (Fin 3 → Fin (nV o))}
  {vV : ∀ o, ι₁ → Fin (nV o)} {W : ∀ o, DiscClosure (KV o) (PV o) (vV o)}
  {a₁ : ∀ o, Fin (T o).triangulation.numVertices → Fin (nV o)}
  {a₂ : ∀ o, Fin nR → Fin (nV o)}
  {insW : ∀ o (Y : ι₁ → Center C), (∀ q, Y (j₂' (Sum.inr q)) ⊗ Y (j₁' q) ⟶ 𝟙_ (Center C)) →
    ((W o).space k Y →ₗ[k] (G o).closure.space k (Y ∘ fun c => j₂' (Sum.inl c)))}
  {A₁ : MarkedCurve M} {B₁ : MarkedCurve N}
  {P₀ : Piece A₁ B₁ h} {R : TriangulationB h.carrier}
  {e₀ : Fin P₀.T.numVertices → Fin R.numVertices}
  {bot : Fin A₁.triangulation.numVertices → Fin R.numVertices}
  {Tb : TriangulationB N.carrier}
  {tb : Fin Tb.numVertices → Fin P₀.T.numVertices} {mk : ι → Fin Tb.numVertices}
  {ιA : ∀ o, Fin A₁.triangulation.numVertices → Fin (T o).triangulation.numVertices}
  {e : ∀ o, Fin (T o).triangulation.numVertices → Fin (G o).triangulation.numVertices}
  {iR : ∀ o, Fin R.numVertices → Fin (G o).triangulation.numVertices}

variable [Fintype κ]

open Classical in
/-- **The square:** the state sums of whiskered classes follow the insertions of every state of
the kept piece. -/
theorem exists_kept_square
    (hG : ∀ o, IsKeptGluing P₀ R e₀ bot Tb tb mk (T o) (ιA o) (G o) (e o) (iR o))
    (hIW : ∀ o, IsInsertion.{t} k ⟨r.1, r.2.1⟩ (W o) (G o).closure j₁'
      (fun q => j₂' (Sum.inr q)) (fun c => j₂' (Sum.inl c)) (insW o))
    (hUW : ∀ o, IsDisjointUnion (W o) (T o).closure Rp (a₁ o) (a₂ o) j₁' j₂')
    (φ : Fin nR → Fin P₀.T.numVertices)
    (hins : IntertwinesReplacements r D W a₁ a₂ insW e
      (fun o => imageUnion (T o).triangulation.complex.toPreAbstractSimplicialComplex
        P₀.T.complex.toPreAbstractSimplicialComplex (e o) (iR o ∘ e₀))
      (fun o => e o ∘ ιA o) (fun o => (iR o ∘ e₀) ∘ P₀.ι₀) fun o => iR o ∘ e₀ ∘ φ)
    {o o' : σ} {η : TwoBordism.Class (F o) (F o')} {X : TwoBordism (F o) (F o')}
    (hX : TwoBordism.Class.mk X = η) (K : CobordismTriangulation X (T o) (T o'))
    (U₁ : SurfaceTriangulation false (glue (F o) h) p) (hchord : U₁.IsChordFree)
    (hagree : U₁.AgreeOnCircles (G o)) :
    ∃ (X₀ : TwoBordism (glue (F o) h) (glue (F o) h)) (L : CobordismTriangulation X₀ U₁ (G o))
      (X₁ : TwoBordism (glue (F o) h) (glue (F o') h)) (K₁ : CobordismTriangulation X₁ U₁ (G o')),
      TwoBordism.Class.mk X₀ = TwoBordism.Class.id (glue (F o) h) ∧
        TwoBordism.Class.mk X₁ = TwoBordism.Class.hglue η (TwoBordism.Class.id h) ∧
      ∀ (Y : ι → DrinfeldCenter C) (i : κ → DrinfeldCenter C) c a b x,
        K.relative.map k (fun j => (i j : Center C)) r D a.1 = b.1 →
        L.relative.map k (fun j => (Y j : Center C)) r D x =
          ((hIW o).insertPiece k ⟨r.1, r.2.1⟩ (hUW o) (Y := fun j => (Y j : Center C))
            (fun q => evalPairing (i q)) a c).1 →
        K₁.relative.map k (fun j => (Y j : Center C)) r D x =
          ((hIW o').insertPiece k ⟨r.1, r.2.1⟩ (hUW o') (Y := fun j => (Y j : Center C))
            (fun q => evalPairing (i q)) b c).1 := by
  obtain ⟨X₀, L, X₁, K₁, h₀, h₁, mM, Mc, q, q', g, hrep, hmap, hkept, hbanded⟩ :=
    exists_kept_whiskering (U₁ := U₁) r D (hG o) (hG o') hX K hchord hagree
  obtain ⟨M₀, q₀, q₀', hrep₀, hkept₀, hsq⟩ :=
    hins o o' hrep hbanded fun x => hkept (φ x)
  refine ⟨X₀, L, X₁, K₁, h₀, h₁, fun Y i c a b x hab hx => ?_⟩
  refine (LinearMap.congr_fun (hmap _) x).trans ((congrArg _ hx).trans ?_)
  exact (hIW o).partialMap_insertPiece k r D (hIW o') (hUW o) (hUW o') hrep hrep₀ hsq hkept₀
    (fun q => evalPairing (i q)) hab c

end ShortProofs.TuraevViroExtended
