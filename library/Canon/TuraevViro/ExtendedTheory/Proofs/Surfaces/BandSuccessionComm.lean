/-
The second family of bands first.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandSuccession

/-!
# Two orders of two families of bands

On a surface banded along two families of circles the bands of the second family beside none of
the first, followed by those of the first, also give the map of all bands; so the two orders give
one map.

## Main results

* `TuraevViro.Surfaces.IsBanded.gridInsertion_right`: the second family first.
* `TuraevViro.Surfaces.IsBanded.insertion_comp_comm`: **the two orders agree.**
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open TuraevViro.Excision ShortProofs.TuraevViroExtended.Pieces

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Surfaces

variable {n N N' : ℕ} {J J' ι : Type}

/-- The discs of the part of the second family, beside none of the first, among those of both. -/
abbrev rightBase :
    (ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool) ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool →
      ι ⊕ {x : J ⊕ J' // x ∉ (∅ : Set (J ⊕ J'))} × Bool :=
  gridDiscRight (fun i _ => Set.notMem_empty (Sum.inl i)) fun i _ => Set.notMem_empty (Sum.inr i)

namespace IsBanded

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₁ K₂ : PreAbstractSimplicialComplex (Fin n)} {P₁ P₂ : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} {gA gR : Fin N → Fin n} {mk : J → Fin N} {gA' gR' : Fin N' → Fin n}
  {mk' : J' → Fin N'}
  {col : Fin N → J} {col' : Fin N' → J'} {nxt : Equiv.Perm (Fin N)} {nxt' : Equiv.Perm (Fin N')}
  (h₁ : IsBanded K P K₁ P₁ gA gR col nxt) (h₂ : IsBanded K P K₂ P₂ gA' gR' col' nxt')
  (hdisj : ∀ u w, gA u ≠ gA' w ∧ gA u ≠ gR' w ∧ gR u ≠ gA' w ∧ gR u ≠ gR' w)
  (hmk : ∀ j, col (mk j) = j) (hmk' : ∀ j, col' (mk' j) = j) (T : DiscClosure K P v)
  [DecidableEq J] [Fintype J] [DecidableEq J'] [Fintype J']
  (Ug : DiscClosure (gridComplex K K₁ K₂ gA gR col gA' gR' col' (∅ : Set J) (∅ : Set J'))
    (gridOrientation K P K₁ K₂ gA gR col gA' gR' col' (∅ : Set J) (∅ : Set J'))
    (gridMarked v gA gR mk gA' gR' mk' (∅ : Set (J ⊕ J'))))
  (sh : J → LadderShape) (sh' : J' → LadderShape)
  (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (o' : ∀ j, Fin ((sh' j).period + (sh' j).period) → Fin (N' + N'))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
  (hsh' : ∀ j, IsShapeOf (sh' j) (minimalPeriod (⇑nxt') (mk' j)) (bandX nxt' (mk' j))
    (bandY nxt' (mk' j)) (bandTurn nxt' (mk' j)) (o' j))

variable
  (hdisj' : ∀ w u, gA' w ≠ gA u ∧ gA' w ≠ gR u ∧ gR' w ≠ gA u ∧ gR' w ≠ gR u)
  (U₁ : DiscClosure (bandComplex K K₁ gA gR col (∅ : Set J))
    (bandOrientation K P K₁ gA gR col (∅ : Set J)) (bandMarked v gA gR mk (∅ : Set J)))
  (U' : DiscClosure (gridComplex K K₂ K₁ gA' gR' col' gA gR col (∅ : Set J') (∅ : Set J))
    (gridOrientation K P K₂ K₁ gA' gR' col' gA gR col (∅ : Set J') (∅ : Set J))
    (bandMarked (bandMarked v gA gR mk (∅ : Set J)) gA' gR' mk' (∅ : Set J')))

set_option maxRecDepth 4096 in
-- the stages are compared up to definitional unfolding
/-- **The second family first**, then the first: the bands of both. -/
theorem gridInsertion_right (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (R : IsRelabelling U' Ug (Equiv.refl _)
      (gridEquivRight (S := (∅ : Set (J ⊕ J'))) (fun _ => Iff.rfl) fun _ => Iff.rfl))
    (Y : ι ⊕ {x : J ⊕ J' // x ∉ (∅ : Set (J ⊕ J'))} × Bool → Center C)
    (π : ∀ x : J ⊕ J', Y (rimDisc x false) ⊗ Y (rimDisc x true) ⟶ 𝟙_ (Center C))
    (x : U'.space k (Y ∘ rightBase)) :
    gridInsertion k r h₁ h₂ hdisj hmk hmk' T Ug sh sh' o o' hsh hsh' Y π (R.relabel k Y r x) =
      h₁.insertion k r hmk T U₁ sh o hsh ((Y ∘ rightBase) ∘ Sum.inl) (fun j => π (Sum.inl j))
        ((bandComplex_isBanded h₂ h₁ hdisj' ∅).insertion k r hmk' U₁ U' sh' o' hsh'
          (Y ∘ rightBase) (fun j => π (Sum.inr j)) x) := by
  classical
  have : IsEmpty ({x : J ⊕ J' // x ∉ ((Finset.univ : Finset (J ⊕ J')) : Set (J ⊕ J'))} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  have : IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  have : IsEmpty ({j : J' // j ∉ ((Finset.univ : Finset J') : Set J')} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  have : IsEmpty ({x : J ⊕ J' // x ∉
      (((Finset.univ : Finset J).disjSum (Finset.univ : Finset J') : Finset (J ⊕ J')) :
        Set (J ⊕ J'))} × Bool) := ⟨fun x => x.1.2 (by simp)⟩
  let B := gridStages h₁ h₂ hdisj hmk hmk' T sh sh' o o' hsh hsh'
  have hb := bandComplex_isBanded h₂ h₁ hdisj' (∅ : Set J)
  let B₁ := hb.stages hmk' U₁ sh' o' hsh'
  let B₂ := h₁.stages hmk T sh o hsh
  let E₁ : ∀ S : Finset J', B₁.Disc S ≃ B.Disc ((∅ : Finset J).disjSum S) := fun S =>
    gridEquivRight (S := (((∅ : Finset J).disjSum S : Finset (J ⊕ J')) : Set (J ⊕ J')))
      (S₁ := (∅ : Set J)) (S₂ := (S : Set J')) (fun j => by simp) fun j => by simp
  let E₂ : ∀ S : Finset J, B₂.Disc S ≃ B.Disc (S.disjSum Finset.univ) := fun S =>
    (Equiv.sumEmpty _ ({j : J' // j ∉ (Set.univ : Set J')} × Bool)).symm.trans
      (gridEquivRight (S := ((S.disjSum (Finset.univ : Finset J') : Finset (J ⊕ J')) :
        Set (J ⊕ J'))) (S₁ := (S : Set J)) (S₂ := Set.univ) (fun j => by simp) fun j => by simp)
  have hd₁ : ∀ S, B.disc ((∅ : Finset J).disjSum S) ∘ E₁ S = rightBase ∘ B₁.disc S := fun S =>
    funext fun z => by rcases z with (z | z) | z <;> rfl
  have hd₂ : ∀ S, B.disc (S.disjSum Finset.univ) ∘ E₂ S = (rightBase ∘ Sum.inl) ∘ B₂.disc S :=
    fun S => funext fun z => by rcases z with z | z <;> rfl
  have hpre : ∀ (S : Finset J) (S' : Finset J'),
      Sum.inl ⁻¹' ((S.disjSum S' : Finset (J ⊕ J')) : Set (J ⊕ J')) = (S : Set J) ∧
        Sum.inr ⁻¹' ((S.disjSum S' : Finset (J ⊕ J')) : Set (J ⊕ J')) = (S' : Set J') :=
    fun S S' => ⟨by ext j; simp, by ext j; simp⟩
  have hG : ∀ S S', gridComplex K K₁ K₂ gA gR col gA' gR' col' S S' =
      gridComplex K K₂ K₁ gA' gR' col' gA gR col S' S ∧
      gridOrientation K P K₁ K₂ gA gR col gA' gR' col' S S' =
        gridOrientation K P K₂ K₁ gA' gR' col' gA gR col S' S := fun S S' => bandComplex_grid S S'
  have hR₁ : ∀ S, IsRelabelling (B₁.closure S) (B.closure ((∅ : Finset J).disjSum S))
      (Equiv.refl _) (E₁ S) := fun S => IsRelabelling.of_marked_eq _ _
      (show gridComplex K K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre ∅ S).1, (hpre ∅ S).2, Finset.coe_empty, (hG _ _).1]
        rfl)
      (show gridOrientation K P K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre ∅ S).1, (hpre ∅ S).2, Finset.coe_empty, (hG _ _).2]
        rfl) _ (gridMarked_right _ _)
  have hR₂ : ∀ S, IsRelabelling (B₂.closure S) (B.closure (S.disjSum Finset.univ))
      (Equiv.refl _) (E₂ S) := fun S => IsRelabelling.of_marked_eq _ _
      (show gridComplex K K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre S _).1, (hpre S _).2, Finset.coe_univ, (hG _ _).1]
        exact (bandComplex_isBanded h₂ h₁ hdisj' _).bandComplex_univ.1)
      (show gridOrientation K P K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre S _).1, (hpre S _).2, Finset.coe_univ, (hG _ _).2]
        exact (bandComplex_isBanded h₂ h₁ hdisj' _).bandComplex_univ.2)
      _ fun a => gridMarked_right (S₂ := (Set.univ : Set J')) (fun j => by simp)
        (fun j => by simp) (Sum.inl a)
  have hC₁ : B₁.complex Finset.univ = bandComplex K K₁ gA gR col (∅ : Set J) := by
    show bandComplex _ _ gA' gR' col' ((Finset.univ : Finset J') : Set J') = _
    rw [Finset.coe_univ, hb.bandComplex_univ.1]
  have hO₁ : B₁.orient Finset.univ = bandOrientation K P K₁ gA gR col (∅ : Set J) := by
    show bandOrientation _ _ _ gA' gR' col' ((Finset.univ : Finset J') : Set J') = _
    rw [Finset.coe_univ, hb.bandComplex_univ.2]
  have hC₂ : B₂.complex Finset.univ = K := by
    show bandComplex K K₁ gA gR col ((Finset.univ : Finset J) : Set J) = _
    rw [Finset.coe_univ, h₁.bandComplex_univ.1]
  have hO₂ : B₂.orient Finset.univ = P := by
    show bandOrientation K P K₁ gA gR col ((Finset.univ : Finset J) : Set J) = _
    rw [Finset.coe_univ, h₁.bandComplex_univ.2]
  let B₁' : BandStages n ((ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool) ⊕
      {j : J' // j ∉ (∅ : Set J')} × Bool) fun j => (Sum.elim sh sh' (Sum.inr j)).plan := B₁
  let B₂' : BandStages n (ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool)
      fun j => (Sum.elim sh sh' (Sum.inl j)).plan := B₂
  have key := BandStages.family_succession (J := J ⊕ J') (J₁ := J') (J₂ := J) k r
    (Pl := fun x => (Sum.elim sh sh' x).plan) (f₁ := Sum.inr) (f₂ := Sum.inl) B B₁' B₂'
    (p₁ := rightBase) (p₂ := rightBase ∘ Sum.inl) (S₁ := Finset.univ) (S₂ := Finset.univ)
    (e₁ := fun S => (∅ : Finset J).disjSum S) (e₂ := fun S => S.disjSum Finset.univ) hdual
    (fun hj => by simpa using hj) (fun hj => by simpa using hj)
    (fun S j => by ext (i | i) <;> simp) (fun S j => by ext (i | i) <;> simp)
    (by ext (i | i) <;> simp) rfl
    (fun j => rfl) (fun j => rfl) (fun j => rfl) (fun j => rfl) (fun j d => rfl) (fun j d => rfl)
    (fun j => rfl) (fun j => rfl) E₁ E₂ hd₁ hd₂ hR₁ hR₂
    (KU := gridComplex K K₂ K₁ gA' gR' col' gA gR col (∅ : Set J') (∅ : Set J))
    (PU := gridOrientation K P K₂ K₁ gA' gR' col' gA gR col (∅ : Set J') (∅ : Set J))
    (U := U') (G := Ug) (V := U₁) (T := T)
    ⟨congrArg (bandComplex _ _ gA' gR' col') Finset.coe_empty,
      congrArg (bandOrientation _ _ _ gA' gR' col') Finset.coe_empty,
      (congrArg₂ (gridComplex K K₁ K₂ gA gR col gA' gR' col') (by simp) (by simp)).trans
        (hG ∅ ∅).1,
      (congrArg₂ (gridOrientation K P K₁ K₂ gA gR col gA' gR' col') (by simp) (by simp)).trans
        (hG ∅ ∅).2, (hG ∅ ∅).1, (hG ∅ ∅).2⟩
    ⟨(congrArg (bandComplex K K₁ gA gR col) Finset.coe_empty).trans hC₁.symm,
      (congrArg (bandOrientation K P K₁ gA gR col) Finset.coe_empty).trans hO₁.symm,
      hC₁.symm, hO₁.symm,
      (congrArg₂ (gridComplex K K₁ K₂ gA gR col gA' gR' col')
        ((hpre _ _).1.trans Finset.coe_empty) (hpre _ _).2).trans (hG _ _).1,
      (congrArg₂ (gridOrientation K P K₁ K₂ gA gR col gA' gR' col')
        ((hpre _ _).1.trans Finset.coe_empty) (hpre _ _).2).trans (hG _ _).2⟩
    ⟨(show gridComplex K K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre _ _).1, (hpre _ _).2, Finset.coe_univ, Finset.coe_univ, hC₂,
          (gridComplex_univ h₁ h₂ hdisj).1]),
      (show gridOrientation K P K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre _ _).1, (hpre _ _).2, Finset.coe_univ, Finset.coe_univ, hO₂,
          (gridComplex_univ h₁ h₂ hdisj).2]), hC₂.symm, hO₂.symm⟩
    (hb.isRelabelling_empty hmk' U₁ U' sh' o' hsh')
    (isRelabelling_grid_empty h₁ h₂ hdisj hmk hmk' T Ug sh sh' o o' hsh hsh') R
    (fun a c e => e.symm) (hb.isRelabelling_univ U₁ _)
    (h₁.isRelabelling_empty hmk T U₁ sh o hsh)
    (fun a c e => by
      rcases a with a | a
      · obtain rfl : a = Equiv.ofBijective _ (h₁.bijective_disc_empty hmk T sh o hsh) c := e
        rfl
      · exact isEmptyElim a)
    (isRelabelling_grid_univ h₁ h₂ hdisj hmk hmk' T sh sh' o o' hsh hsh')
    (h₁.isRelabelling_univ T _) (fun a => by rcases a with a | a <;> [rfl; exact isEmptyElim a])
    Y π (fun j => π (Sum.inr j)) (fun j => π (Sum.inl j))
    (fun j => (Category.id_comp _).symm) (fun j => (Category.id_comp _).symm)
    (ZU := Y ∘ rightBase) (ZG := Y) (ZV := (Y ∘ rightBase) ∘ Sum.inl) (ZT := Y ∘ Sum.inl)
    rfl rfl rfl (hb.colours_univ hmk' U₁ sh' o' hsh' (Y ∘ rightBase)) rfl
    (funext fun a => by rcases a with a | a <;> [rfl; exact isEmptyElim a])
    (h₁.colours_univ hmk T sh o hsh ((Y ∘ rightBase) ∘ Sum.inl)) x
  simp only [gridInsertion, IsBanded.insertion, LinearMap.comp_apply, LinearEquiv.coe_coe]
  -- the stages' maps and the relabellings are compared as they stand
  generalize @BandStages.family.{w, v, u} = fam at key ⊢
  generalize @IsRelabelling.relabel.{w, v, u} = rel at key ⊢
  exact key

variable
  (U₂ : DiscClosure (bandComplex K K₂ gA' gR' col' (∅ : Set J'))
    (bandOrientation K P K₂ gA' gR' col' (∅ : Set J')) (bandMarked v gA' gR' mk' (∅ : Set J')))
  (U : DiscClosure (gridComplex K K₁ K₂ gA gR col gA' gR' col' (∅ : Set J) (∅ : Set J'))
    (gridOrientation K P K₁ K₂ gA gR col gA' gR' col' (∅ : Set J) (∅ : Set J'))
    (bandMarked (bandMarked v gA' gR' mk' (∅ : Set J')) gA gR mk (∅ : Set J)))

/-- **The two orders agree** on states of the two parts that are one state of the part of both. -/
theorem insertion_comp_comm (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (R : IsRelabelling U Ug (Equiv.refl _)
      (gridEquivLeft (S := (∅ : Set (J ⊕ J'))) (fun _ => Iff.rfl) fun _ => Iff.rfl))
    (R' : IsRelabelling U' Ug (Equiv.refl _)
      (gridEquivRight (S := (∅ : Set (J ⊕ J'))) (fun _ => Iff.rfl) fun _ => Iff.rfl))
    (Y : ι ⊕ {x : J ⊕ J' // x ∉ (∅ : Set (J ⊕ J'))} × Bool → Center C)
    (π : ∀ x : J ⊕ J', Y (rimDisc x false) ⊗ Y (rimDisc x true) ⟶ 𝟙_ (Center C))
    (x : U.space k (Y ∘ leftBase)) (x' : U'.space k (Y ∘ rightBase))
    (hx : R.relabel k Y r x = R'.relabel k Y r x') :
    h₂.insertion k r hmk' T U₂ sh' o' hsh' ((Y ∘ leftBase) ∘ Sum.inl) (fun j => π (Sum.inr j))
        ((bandComplex_isBanded h₁ h₂ hdisj ∅).insertion k r hmk U₂ U sh o hsh (Y ∘ leftBase)
          (fun j => π (Sum.inl j)) x) =
      h₁.insertion k r hmk T U₁ sh o hsh ((Y ∘ rightBase) ∘ Sum.inl) (fun j => π (Sum.inl j))
        ((bandComplex_isBanded h₂ h₁ hdisj' ∅).insertion k r hmk' U₁ U' sh' o' hsh'
          (Y ∘ rightBase) (fun j => π (Sum.inr j)) x') :=
  (gridInsertion_left k r h₁ h₂ hdisj hmk hmk' T Ug sh sh' o o' hsh hsh' U₂ U hdual R Y π
      x).symm.trans ((congrArg _ hx).trans
    (gridInsertion_right k r h₁ h₂ hdisj hmk hmk' T Ug sh sh' o o' hsh hsh' hdisj' U₁ U' hdual R'
      Y π x'))

end IsBanded

end TuraevViro.Surfaces

end
