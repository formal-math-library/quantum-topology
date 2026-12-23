/-
Glued pieces pulled back along relabellings of their triangulations.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscsTrans
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedNested
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedTensor
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedMoved

/-!
# Pulled back glued pieces

A glued piece is pulled back along an increasing relabelling of its closed surface: the two parts
and the bands between them lie in the relabelled surface, and the relabelling of the states carries
the banded union of two states there to the glued state.

## Main results

* `Piece.IsPrismPiece.exists_banded_moved`: the parts and bands of the pulled back piece.
* `Piece.IsPrismPiece.relabel_glued_moved`: **the glued states correspond.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex TuraevViro.Surfaces TuraevViro.Excision
open ShortProofs.TuraevViro (IsPart IsDisjointUnion)
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces

section Pullback

variable {n n' n₁ n₂ : ℕ} {ι ι' ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S₁ : DiscClosure K₁ P₁ v₁}
  {S₂ : DiscClosure K₂ P₂ v₂} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}

/-- A part pulled back along an increasing relabelling. -/
theorem IsRelabelling.isPart_pullback (R : IsRelabelling S S' σ e) (hσ : StrictMono σ)
    (hfaces : ∀ s, s.image σ ∈ K'.faces ↔ s ∈ K.faces)
    (hP : ∀ a b c, ![σ a, σ b, σ c] ∈ P' ↔ ![a, b, c] ∈ P) {i : Fin n₁ → Fin n'} {j : ι₁ → ι'}
    (h : IsPart S' S₁ i j) {i₀ : Fin n₁ → Fin n} (hi : ∀ x, σ (i₀ x) = i x) {j₀ : ι₁ → ι}
    (hj : ∀ a, e (j₀ a) = j a) : IsPart S S₁ i₀ j₀ where
  strictMono x y hxy := hσ.lt_iff_lt.1 (by rw [hi, hi]; exact h.strictMono hxy)
  image_mem s hs := (hfaces _).1 (by
    rw [Finset.image_image, show σ ∘ i₀ = i from funext hi]
    exact h.image_mem s hs)
  orientation t := (hP _ _ _).symm.trans (by simp only [hi]; exact h.orientation t)
  rot d d' hd := by
    have key := R.rot d' (R.mapDart d') rfl
    rw [h.rot d (R.mapDart d') (Prod.ext ((congrArg σ (congrArg Prod.fst hd)).trans (hi _))
      ((congrArg σ (congrArg Prod.snd hd)).trans (hi _)))] at key
    exact Prod.ext (σ.injective ((congrArg Prod.fst key).symm.trans (hi _).symm))
      (σ.injective ((congrArg Prod.snd key).symm.trans (hi _).symm))
  discBase a := by
    have key := R.discBase (j₀ a)
    rw [hj, h.discBase] at key
    exact Prod.ext (σ.injective ((congrArg Prod.fst key).symm.trans (hi _).symm))
      (σ.injective ((congrArg Prod.snd key).symm.trans (hi _).symm))

/-- A disjoint union pulled back along an increasing relabelling. -/
theorem IsRelabelling.isDisjointUnion_pullback (R : IsRelabelling S S' σ e) (hσ : StrictMono σ)
    (hfaces : ∀ s, s.image σ ∈ K'.faces ↔ s ∈ K.faces)
    (hP : ∀ a b c, ![σ a, σ b, σ c] ∈ P' ↔ ![a, b, c] ∈ P) {i₁ : Fin n₁ → Fin n'}
    {i₂ : Fin n₂ → Fin n'} {j₁ : ι₁ → ι'} {j₂ : ι₂ → ι'}
    (h : IsDisjointUnion S' S₁ S₂ i₁ i₂ j₁ j₂) {a₁ : Fin n₁ → Fin n} (ha₁ : ∀ x, σ (a₁ x) = i₁ x)
    {a₂ : Fin n₂ → Fin n} (ha₂ : ∀ x, σ (a₂ x) = i₂ x) {c₁ : ι₁ → ι}
    (hc₁ : ∀ a, e (c₁ a) = j₁ a) {c₂ : ι₂ → ι} (hc₂ : ∀ a, e (c₂ a) = j₂ a) :
    IsDisjointUnion S S₁ S₂ a₁ a₂ c₁ c₂ where
  left := R.isPart_pullback hσ hfaces hP h.left ha₁ hc₁
  right := R.isPart_pullback hσ hfaces hP h.right ha₂ hc₂
  disjoint x y he := h.disjoint x y ((ha₁ x).symm.trans ((congrArg σ he).trans (ha₂ y)))
  cover s hs := by
    refine (h.cover _ ((hfaces s).2 hs)).imp (fun ⟨t, ht, he⟩ => ⟨t, ht, ?_⟩)
      fun ⟨t, ht, he⟩ => ⟨t, ht, ?_⟩ <;>
      refine Finset.image_injective σ.injective ((Finset.image_image).trans ?_)
    · rwa [show σ ∘ a₁ = i₁ from funext ha₁]
    · rwa [show σ ∘ a₂ = i₂ from funext ha₂]
  discs := by
    rw [show Sum.elim c₁ c₂ = e.symm ∘ Sum.elim j₁ j₂ from funext fun c => e.injective (by
      rcases c with c | c <;> simp [hc₁, hc₂])]
    exact e.symm.bijective.comp h.discs

end Pullback

section Colours

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {n n₁ n₂ N : ℕ} {J ι ι₁ ι₂ : Type} [DecidableEq J] [Fintype J]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- A state at equal colours is the same state. -/
theorem spaceCast_heq {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    {v : ι → Fin n} (S : DiscClosure K P v) {Y Y' : ι → Center C} (h : Y = Y') (x : S.space k Y) :
    HEq (spaceCast k S h x) x := by
  subst h
  rfl

/-- Bands after a union, at equal colours. -/
theorem insertion_spaceUnion_heq {K K₀ : PreAbstractSimplicialComplex (Fin n)}
    {P P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n} {col : Fin N → J}
    {nxt : Equiv.Perm (Fin N)} (h : IsBanded K P K₀ P₀ gA gR col nxt) {v : ι → Fin n}
    {mk : J → Fin N} {hmk : ∀ j, col (mk j) = j} {T : DiscClosure K P v}
    {U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
      (bandMarked v gA gR mk ∅)}
    {sh : J → LadderShape} {o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N)}
    {hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
      (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j)}
    {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
    {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)}
    {v₂ : ι₂ → Fin n₂} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
    {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n}
    {j₁ : ι₁ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
    {j₂ : ι₂ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
    (hu : IsDisjointUnion U S₁ S₂ i₁ i₂ j₁ j₂)
    {W Z : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C} (hW : W = Z)
    {π : ∀ j, W (rimDisc j false) ⊗ W (rimDisc j true) ⟶ 𝟙_ (Center C)}
    {π' : ∀ j, Z (rimDisc j false) ⊗ Z (rimDisc j true) ⟶ 𝟙_ (Center C)}
    (hπ : ∀ j, HEq (π j) (π' j)) {x : S₁.space k (W ∘ j₁)} {x' : S₁.space k (Z ∘ j₁)}
    (hx : HEq x x') {y : S₂.space k (W ∘ j₂)} {y' : S₂.space k (Z ∘ j₂)} (hy : HEq y y') :
    HEq (h.insertion k r hmk T U sh o hsh W π (hu.spaceUnion k W (x ⊗ₜ y)))
      (h.insertion k r hmk T U sh o hsh Z π' (hu.spaceUnion k Z (x' ⊗ₜ y'))) := by
  subst hW
  obtain rfl : π = π' := funext fun j => eq_of_heq (hπ j)
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rfl

end Colours

namespace Piece.IsPrismPiece

section Moved

variable {M N L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {E : MarkedCurve L} {f : BordismB M N} {g : BordismB N L} {h h' : BordismB M L}
  {P : Piece A B f} {Q : Piece B E g} {R : Piece A E h} {R' : Piece A E h'}
  {jP : f.carrier → h'.carrier} {jQ : g.carrier → h'.carrier}
  {jT : PrismSpace 1 N.carrier → h'.carrier}
  {gA : Fin P.T.numVertices → Fin R'.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R'.T.numVertices} (hR : IsPrismPiece R' P Q jP jQ jT gA gR)
  {y : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h'.carrier}
  (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
  (hG₂ : BordismB.IsGluing y g h' j₁ jQ) (hjP : jP = j₁ ∘ i₁)
  {τ : Fin R.surface.triangulation.numVertices ≃ Fin R'.surface.triangulation.numVertices}
  (hmono : StrictMono τ)
  (RT : IsRelabelling R.surface.closure R'.surface.closure τ (Equiv.refl _))
  (hfaces : ∀ s, s.image τ ∈ R'.surface.triangulation.faces ↔ s ∈ R.surface.triangulation.faces)
  {a : Fin P.surface.triangulation.numVertices → Fin R.surface.triangulation.numVertices}
  {b : Fin Q.surface.triangulation.numVertices → Fin R.surface.triangulation.numVertices}
  (ha : ∀ x, τ (a x) = P.surfaceMap R' gA x) (hb : ∀ x, τ (b x) = Q.surfaceMap R' gR x)

include ha hb in
/-- The two surfaces in the moved glued piece. -/
theorem mem_imageUnion_moved (s : Finset (Fin R.surface.triangulation.numVertices)) :
    s.image τ ∈ (imageUnion P.complex Q.complex (P.surfaceMap R' gA) (Q.surfaceMap R' gR)).faces ↔
      s ∈ (imageUnion P.complex Q.complex a b).faces := by
  rw [← show τ ∘ a = P.surfaceMap R' gA from funext ha,
    ← show τ ∘ b = Q.surfaceMap R' gR from funext hb]
  refine or_congr (exists_congr fun t => and_congr_right fun _ => ?_)
    (exists_congr fun t => and_congr_right fun _ => ?_) <;>
    rw [← Finset.image_image, (Finset.image_injective τ.injective).eq_iff]

open Classical in
include hR hG₁ hG₂ hjP hmono RT hfaces ha hb in
/-- **A glued piece pulled back along a relabelling** is banded along the middle curve. -/
theorem exists_banded_moved :
    ∃ (_ : IsBanded R.complex R.orderings (imageUnion P.complex Q.complex a b)
        (partOrientation R.orderings (imageUnion P.complex Q.complex a b))
        (a ∘ P.outVertex) (b ∘ Q.inVertex) B.letter Q.inSuccessor)
      (U : DiscClosure (bandComplex R.complex (imageUnion P.complex Q.complex a b)
          (a ∘ P.outVertex) (b ∘ Q.inVertex) B.letter (∅ : Set B.Letter))
        (bandOrientation R.complex R.orderings (imageUnion P.complex Q.complex a b)
          (a ∘ P.outVertex) (b ∘ Q.inVertex) B.letter (∅ : Set B.Letter))
        (bandMarked R.surface.marked (a ∘ P.outVertex) (b ∘ Q.inVertex) B.mark
          (∅ : Set B.Letter))),
      IsDisjointUnion U Q.surface.closure P.surface.closure b a (rightDisc (A := A))
          (leftDisc (E := E)) ∧
        IsRelabelling U (hR.partClosure hG₁ hG₂ hjP) τ
          (IsBanded.discMove (Equiv.refl _) (Equiv.refl _) (S := ∅) (S' := ∅)
            fun _ => Iff.rfl) := by
  have hor := RT.mem_orientation_iff (isTriangleOrder_positive R.surface.smooth)
    (isTriangleOrder_positive R'.surface.smooth) hfaces
  have hK₀ := mem_imageUnion_moved ha hb
  have hb' := hR.banded_inSuccessor hG₁ hG₂ hjP
  have hB : IsBanded R.complex R.orderings (imageUnion P.complex Q.complex a b)
      (partOrientation R.orderings (imageUnion P.complex Q.complex a b))
      (a ∘ P.outVertex) (b ∘ Q.inVertex) B.letter Q.inSuccessor :=
    IsBanded.of_equiv hmono hb' hfaces hK₀ hor
      (fun u v w => and_congr (hor u v w) (by simpa using hK₀ {u, v, w}))
      (fun u => (ha _).symm) fun u => (hb _).symm
  obtain ⟨U⟩ := hB.nonempty_discClosure R.surface.closure B.mark B.letter_mark ∅
  have hA' : ∀ u, (P.surfaceMap R' gA ∘ P.outVertex) (Equiv.refl _ u) =
      τ ((a ∘ P.outVertex) u) := fun u => (ha _).symm
  have hB' : ∀ u, (Q.surfaceMap R' gR ∘ Q.inVertex) (Equiv.refl _ u) =
      τ ((b ∘ Q.inVertex) u) := fun u => (hb _).symm
  have hcol : ∀ u, B.letter (Equiv.refl _ u) = Equiv.refl _ (B.letter u) := fun _ => rfl
  have RU := IsBanded.isRelabelling_stage (g := Equiv.refl _) hA' hB' hcol hB hb' hfaces hK₀ hor
    (fun c => RT.marked_map c) (fun j => rfl) (S := ∅) (S' := ∅) (fun _ => Iff.rfl) U
    (hR.partClosure hG₁ hG₂ hjP)
  have hmem := IsBanded.mem_bandComplex_image_iff (K := R.complex) (K' := R'.complex)
    hA' hB' hcol hfaces hK₀ (S := ∅) (S' := ∅)
    fun _ => Iff.rfl
  refine ⟨hB, U, ?_, RU⟩
  exact RU.isDisjointUnion_pullback hmono hmem
    (fun u v w => by
      rw [mem_bandOrientation, mem_bandOrientation]
      exact and_congr (hor u v w) (by simpa using hmem {u, v, w}))
    (hR.exists_partClosure (hR.orderings_of_isGluing hG₁ hG₂ hjP).1
      (hR.orderings_of_isGluing hG₁ hG₂ hjP).2 hb').choose_spec
    hb ha (fun c => by rcases c with c | c <;> rfl) fun c => by rcases c with c | c <;> rfl

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hdual : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)

open Classical in
include hfaces ha hb in
/-- **The glued states correspond.** -/
theorem relabel_glued_moved {nxt : Equiv.Perm (Fin B.triangulation.numVertices)}
    (hnxt : nxt = Q.inSuccessor)
    (hB : IsBanded R.complex R.orderings (imageUnion P.complex Q.complex a b)
      (partOrientation R.orderings (imageUnion P.complex Q.complex a b))
      (a ∘ P.outVertex) (b ∘ Q.inVertex) B.letter nxt)
    {U : DiscClosure (bandComplex R.complex (imageUnion P.complex Q.complex a b)
        (a ∘ P.outVertex) (b ∘ Q.inVertex) B.letter (∅ : Set B.Letter))
      (bandOrientation R.complex R.orderings (imageUnion P.complex Q.complex a b)
        (a ∘ P.outVertex) (b ∘ Q.inVertex) B.letter (∅ : Set B.Letter))
      (bandMarked R.surface.marked (a ∘ P.outVertex) (b ∘ Q.inVertex) B.mark (∅ : Set B.Letter))}
    (hu : IsDisjointUnion U Q.surface.closure P.surface.closure b a (rightDisc (A := A))
      (leftDisc (E := E)))
    (RU : IsRelabelling U (hR.partClosure hG₁ hG₂ hjP) τ
      (IsBanded.discMove (Equiv.refl _) (Equiv.refl _) (S := ∅) (S' := ∅) fun _ => Iff.rfl))
    (Z : JoinLetter A B E → Center C)
    (π : ∀ j, Z (rimDisc j false) ⊗ Z (rimDisc j true) ⟶ 𝟙_ (Center C))
    (q : Q.surface.closure.space k (Z ∘ rightDisc (A := A)))
    (p : P.surface.closure.space k (Z ∘ leftDisc (E := E))) :
    RT.relabel k (Z ∘ Sum.inl) r
        (hB.insertion k r B.letter_mark R.surface.closure U
          (fun j => bandShape nxt (B.mark j)) (fun j => bandOrder nxt (B.mark j))
          (fun j => isShapeOf_bandShape nxt (B.mark j)) Z π (hu.spaceUnion k Z (q ⊗ₜ p))) =
      (hR.glued.{s} hG₁ hG₂ hjP k r hdual).ins Z π
        ((hR.glued.{s} hG₁ hG₂ hjP k r hdual).isUnion.spaceUnion k Z (q ⊗ₜ p)) := by
  subst hnxt
  have hor := RT.mem_orientation_iff (isTriangleOrder_positive R.surface.smooth)
    (isTriangleOrder_positive R'.surface.smooth) hfaces
  have hb' := hR.banded_inSuccessor hG₁ hG₂ hjP
  have hA' : ∀ u, (P.surfaceMap R' gA ∘ P.outVertex) (Equiv.refl _ u) =
      τ ((a ∘ P.outVertex) u) := fun u => (ha _).symm
  have hB' : ∀ u, (Q.surfaceMap R' gR ∘ Q.inVertex) (Equiv.refl _ u) =
      τ ((b ∘ Q.inVertex) u) := fun u => (hb _).symm
  have hcol : ∀ u, B.letter (Equiv.refl _ u) = Equiv.refl _ (B.letter u) := fun _ => rfl
  let e : JoinLetter A B E ≃ JoinLetter A B E :=
    IsBanded.discMove (Equiv.refl _) (Equiv.refl _) (S := ∅) (S' := ∅) fun _ => Iff.rfl
  have hc₁ : ∀ c, e (rightDisc (A := A) c) = rightDisc (A := A) c := fun c => by
    rcases c with c | c <;> rfl
  have hc₂ : ∀ c, e (leftDisc (E := E) c) = leftDisc (E := E) c := fun c => by
    rcases c with c | c <;> rfl
  have hZ : Z ∘ e = Z := funext fun c => congrArg Z (by rcases c with c | c <;> rfl)
  have eq₁ : Z ∘ rightDisc (A := A) = (Z ∘ e) ∘ rightDisc (A := A) :=
    funext fun c => (congrArg Z (hc₁ c)).symm
  have eq₂ : Z ∘ leftDisc (E := E) = (Z ∘ e) ∘ leftDisc (E := E) :=
    funext fun c => (congrArg Z (hc₂ c)).symm
  have hcast := eq_of_heq (insertion_spaceUnion_heq k r hB (T := R.surface.closure)
    (hmk := B.letter_mark) (hsh := fun j =>
      isShapeOf_bandShape Q.inSuccessor (B.mark j)) hu hZ (π := fun j => π j) (π' := π)
    (fun j => HEq.rfl) (spaceCast_heq k Q.surface.closure eq₁ q)
    (spaceCast_heq k P.surface.closure eq₂ p))
  rw [← hcast]
  have hu' : IsDisjointUnion (hR.partClosure hG₁ hG₂ hjP) _ _ _ _ _ _ :=
    (hR.exists_partClosure (hR.orderings_of_isGluing hG₁ hG₂ hjP).1
      (hR.orderings_of_isGluing hG₁ hG₂ hjP).2 hb').choose_spec
  have R₁' : IsRelabelling Q.surface.closure Q.surface.closure (Equiv.refl _) (Equiv.refl _) :=
    IsRelabelling.of_marked_eq _ _ rfl rfl _ fun _ => rfl
  have R₂' : IsRelabelling P.surface.closure P.surface.closure (Equiv.refl _) (Equiv.refl _) :=
    IsRelabelling.of_marked_eq _ _ rfl rfl _ fun _ => rfl
  have key := relabel_spaceCast_spaceUnion k r hu hu' hb ha hc₁ hc₂ RU R₁' R₂' hdual Z
    (Y₀ := Z ∘ e) rfl eq₁ eq₂ (Z₁ := Z ∘ rightDisc (A := A)) (Z₂ := Z ∘ leftDisc (E := E))
    rfl rfl rfl rfl q p
  have hq := IsRelabelling.relabel_refl_discs k (Z ∘ rightDisc (A := A)) r hdual R₁' q
  have hp := IsRelabelling.relabel_refl_discs k (Z ∘ leftDisc (E := E)) r hdual R₂' p
  have key' := key.trans (congrArg₂ (fun u w => hu'.spaceUnion k Z (u ⊗ₜ w)) hq hp)
  have hins := IsBanded.relabel_insertion (g := Equiv.refl _) hA' hB' hcol hB hb' hfaces
    (mem_imageUnion_moved ha hb) hor (fun c => RT.marked_map c) (fun j => rfl) k r B.letter_mark
    B.letter_mark R.surface.closure R'.surface.closure U (hR.partClosure hG₁ hG₂ hjP)
    (fun j => bandShape Q.inSuccessor (B.mark j)) (fun j => bandOrder Q.inSuccessor (B.mark j))
    (fun j => isShapeOf_bandShape Q.inSuccessor (B.mark j))
    (fun j => bandShape Q.inSuccessor (B.mark j)) (fun j => bandOrder Q.inSuccessor (B.mark j))
    (fun j => isShapeOf_bandShape Q.inSuccessor (B.mark j)) hdual (fun _ => rfl)
    (fun _ _ _ hlt => hlt) RT RU Z π
    (hu.spaceUnion k (Z ∘ e)
      (spaceCast k Q.surface.closure eq₁ q ⊗ₜ spaceCast k P.surface.closure eq₂ p))
  dsimp only [glued]
  -- insertions, unions and relabellings are compared as they stand
  generalize @IsBanded.insertion.{w, v, u} = ins at hins ⊢
  generalize @IsDisjointUnion.spaceUnion.{w, v, u} = su at hins key' ⊢
  generalize @IsRelabelling.relabel.{w, v, u} = rel at hins key' ⊢
  exact hins.trans (congrArg _ key')

end Moved

end Piece.IsPrismPiece

end ShortProofs.TuraevViroExtended.Pieces

end
