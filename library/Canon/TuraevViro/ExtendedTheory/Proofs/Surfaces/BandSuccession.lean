/-
Two families of bands put in one after the other.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesSuccession
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandGridStages
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedInsertion

/-!
# One family of bands after another

On a surface banded along two families of circles the bands of the first family beside none of
the second, followed by those of the second, give the map of all bands.

## Main definitions

* `TuraevViro.Surfaces.IsBanded.gridInsertion`: the bands of both families.

## Main results

* `TuraevViro.Surfaces.IsBanded.gridInsertion_left`: **the first family first.**
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open TuraevViro.Excision ShortProofs.TuraevViroExtended.Pieces

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Surfaces

variable {n N N' : ℕ} {J J' ι : Type}

/-- No disc of a circle is left beside all circles. -/
instance isEmpty_circle_univ {J : Type} :
    IsEmpty ({j : J // j ∉ (Set.univ : Set J)} × Bool) :=
  ⟨fun x => x.1.2 (Set.mem_univ _)⟩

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

omit [Fintype J] [Fintype J'] in
/-- **The first stage is the part of both families.** -/
theorem isRelabelling_grid_empty :
    IsRelabelling ((gridStages h₁ h₂ hdisj hmk hmk' T sh sh' o o' hsh hsh').closure ∅) Ug
      (Equiv.refl _) (Equiv.ofBijective _
        (bijective_circleDisc (ι := ι) ((∅ : Finset (J ⊕ J')) : Set (J ⊕ J'))
          fun x => by simp)) := by
  refine IsRelabelling.of_marked_eq _ Ug ?_ ?_ _ fun a => ?_
  · show _ = gridComplex K K₁ K₂ gA gR col gA' gR' col'
      (Sum.inl ⁻¹' ((∅ : Finset (J ⊕ J')) : Set (J ⊕ J')))
      (Sum.inr ⁻¹' ((∅ : Finset (J ⊕ J')) : Set (J ⊕ J')))
    simp
  · show _ = gridOrientation K P K₁ K₂ gA gR col gA' gR' col'
      (Sum.inl ⁻¹' ((∅ : Finset (J ⊕ J')) : Set (J ⊕ J')))
      (Sum.inr ⁻¹' ((∅ : Finset (J ⊕ J')) : Set (J ⊕ J')))
    simp
  · rcases a with a | a <;> rfl

include h₁ h₂ hdisj in
omit [DecidableEq J] [Fintype J] [DecidableEq J'] [Fintype J'] in
/-- With all bands of both families the stage is the surface. -/
theorem gridComplex_univ :
    gridComplex K K₁ K₂ gA gR col gA' gR' col' (Set.univ : Set J) (Set.univ : Set J') = K ∧
      gridOrientation K P K₁ K₂ gA gR col gA' gR' col' (Set.univ : Set J) (Set.univ : Set J') =
        P :=
  ⟨(bandComplex_isBanded h₁ h₂ hdisj Set.univ).bandComplex_univ.1.trans h₂.bandComplex_univ.1,
    (bandComplex_isBanded h₁ h₂ hdisj Set.univ).bandComplex_univ.2.trans h₂.bandComplex_univ.2⟩

/-- **The last stage is the surface.** -/
theorem isRelabelling_grid_univ
    [IsEmpty ({x : J ⊕ J' // x ∉ ((Finset.univ : Finset (J ⊕ J')) : Set (J ⊕ J'))} × Bool)] :
    IsRelabelling ((gridStages h₁ h₂ hdisj hmk hmk' T sh sh' o o' hsh hsh').closure Finset.univ) T
      (Equiv.refl _) (Equiv.sumEmpty ι _) := by
  refine IsRelabelling.of_marked_eq _ T ?_ ?_ _ fun a => ?_
  · show _ = gridComplex K K₁ K₂ gA gR col gA' gR' col'
      (Sum.inl ⁻¹' ((Finset.univ : Finset (J ⊕ J')) : Set (J ⊕ J')))
      (Sum.inr ⁻¹' ((Finset.univ : Finset (J ⊕ J')) : Set (J ⊕ J')))
    rw [Finset.coe_univ, Set.preimage_univ, Set.preimage_univ, (gridComplex_univ h₁ h₂ hdisj).1]
  · show _ = gridOrientation K P K₁ K₂ gA gR col gA' gR' col'
      (Sum.inl ⁻¹' ((Finset.univ : Finset (J ⊕ J')) : Set (J ⊕ J')))
      (Sum.inr ⁻¹' ((Finset.univ : Finset (J ⊕ J')) : Set (J ⊕ J')))
    rw [Finset.coe_univ, Set.preimage_univ, Set.preimage_univ, (gridComplex_univ h₁ h₂ hdisj).2]
  · rcases a with a | a
    exacts [rfl, isEmptyElim a]

/-- **The bands of both families.** -/
def gridInsertion (Y : ι ⊕ {x : J ⊕ J' // x ∉ (∅ : Set (J ⊕ J'))} × Bool → Center C)
    (π : ∀ x : J ⊕ J', Y (rimDisc x false) ⊗ Y (rimDisc x true) ⟶ 𝟙_ (Center C)) :
    Ug.space k Y →ₗ[k] T.space k (Y ∘ Sum.inl) :=
  haveI : IsEmpty ({x : J ⊕ J' // x ∉ ((Finset.univ : Finset (J ⊕ J')) : Set (J ⊕ J'))} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  ((isRelabelling_grid_univ h₁ h₂ hdisj hmk hmk' T sh sh' o o' hsh hsh').relabel k
      (Y ∘ Sum.inl) r).toLinearMap ∘ₗ
    spaceCast k ((gridStages h₁ h₂ hdisj hmk hmk' T sh sh' o o' hsh hsh').closure Finset.univ)
      (funext fun x => by
        rcases x with x | x
        exacts [rfl, isEmptyElim x]) ∘ₗ
      (gridStages h₁ h₂ hdisj hmk hmk' T sh sh' o o' hsh hsh').family k r Y π Finset.univ ∘ₗ
        ((isRelabelling_grid_empty h₁ h₂ hdisj hmk hmk' T Ug sh sh' o o' hsh hsh').relabel k Y
          r).symm.toLinearMap

variable
  (U₂ : DiscClosure (bandComplex K K₂ gA' gR' col' (∅ : Set J'))
    (bandOrientation K P K₂ gA' gR' col' (∅ : Set J')) (bandMarked v gA' gR' mk' (∅ : Set J')))
  (U : DiscClosure (gridComplex K K₁ K₂ gA gR col gA' gR' col' (∅ : Set J) (∅ : Set J'))
    (gridOrientation K P K₁ K₂ gA gR col gA' gR' col' (∅ : Set J) (∅ : Set J'))
    (bandMarked (bandMarked v gA' gR' mk' (∅ : Set J')) gA gR mk (∅ : Set J)))

/-- The discs of the part of the first family, beside none of the second, among those of both. -/
abbrev leftBase :
    (ι ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool) ⊕ {j : J // j ∉ (∅ : Set J)} × Bool →
      ι ⊕ {x : J ⊕ J' // x ∉ (∅ : Set (J ⊕ J'))} × Bool :=
  gridDiscLeft (fun i _ => Set.notMem_empty (Sum.inl i)) fun i _ => Set.notMem_empty (Sum.inr i)

set_option maxRecDepth 4096 in
-- the stages are compared up to definitional unfolding
/-- **The first family first**, then the second: the bands of both. -/
theorem gridInsertion_left (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (R : IsRelabelling U Ug (Equiv.refl _)
      (gridEquivLeft (S := (∅ : Set (J ⊕ J'))) (fun _ => Iff.rfl) fun _ => Iff.rfl))
    (Y : ι ⊕ {x : J ⊕ J' // x ∉ (∅ : Set (J ⊕ J'))} × Bool → Center C)
    (π : ∀ x : J ⊕ J', Y (rimDisc x false) ⊗ Y (rimDisc x true) ⟶ 𝟙_ (Center C))
    (x : U.space k (Y ∘ leftBase)) :
    gridInsertion k r h₁ h₂ hdisj hmk hmk' T Ug sh sh' o o' hsh hsh' Y π (R.relabel k Y r x) =
      h₂.insertion k r hmk' T U₂ sh' o' hsh' ((Y ∘ leftBase) ∘ Sum.inl) (fun j => π (Sum.inr j))
        ((bandComplex_isBanded h₁ h₂ hdisj ∅).insertion k r hmk U₂ U sh o hsh (Y ∘ leftBase)
          (fun j => π (Sum.inl j)) x) := by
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
  have hb := bandComplex_isBanded h₁ h₂ hdisj (∅ : Set J')
  let B₁ := hb.stages hmk U₂ sh o hsh
  let B₂ := h₂.stages hmk' T sh' o' hsh'
  let E₁ : ∀ S : Finset J, B₁.Disc S ≃ B.Disc (S.disjSum ∅) := fun S =>
    gridEquivLeft (S := ((S.disjSum (∅ : Finset J') : Finset (J ⊕ J')) : Set (J ⊕ J')))
      (S₁ := (S : Set J)) (S₂ := (∅ : Set J')) (fun j => by simp) fun j => by simp
  let E₂ : ∀ S : Finset J', B₂.Disc S ≃ B.Disc (Finset.univ.disjSum S) := fun S =>
    (Equiv.sumEmpty _ ({j : J // j ∉ (Set.univ : Set J)} × Bool)).symm.trans
      (gridEquivLeft (S := (((Finset.univ : Finset J).disjSum S : Finset (J ⊕ J')) :
        Set (J ⊕ J'))) (S₁ := Set.univ) (S₂ := (S : Set J')) (fun j => by simp) fun j => by simp)
  have hd₁ : ∀ S, B.disc (S.disjSum ∅) ∘ E₁ S = leftBase ∘ B₁.disc S := fun S =>
    funext fun z => by rcases z with (z | z) | z <;> rfl
  have hd₂ : ∀ S, B.disc (Finset.univ.disjSum S) ∘ E₂ S = (leftBase ∘ Sum.inl) ∘ B₂.disc S :=
    fun S => funext fun z => by rcases z with z | z <;> rfl
  have hpre : ∀ (S : Finset J) (S' : Finset J'),
      Sum.inl ⁻¹' ((S.disjSum S' : Finset (J ⊕ J')) : Set (J ⊕ J')) = (S : Set J) ∧
        Sum.inr ⁻¹' ((S.disjSum S' : Finset (J ⊕ J')) : Set (J ⊕ J')) = (S' : Set J') :=
    fun S S' => ⟨by ext j; simp, by ext j; simp⟩
  have hR₁ : ∀ S, IsRelabelling (B₁.closure S) (B.closure (S.disjSum ∅)) (Equiv.refl _) (E₁ S) :=
    fun S => IsRelabelling.of_marked_eq _ _
      (show gridComplex K K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre S ∅).1, (hpre S ∅).2, Finset.coe_empty]
        rfl)
      (show gridOrientation K P K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre S ∅).1, (hpre S ∅).2, Finset.coe_empty]
        rfl) _ (gridMarked_left _ _)
  have hR₂ : ∀ S, IsRelabelling (B₂.closure S) (B.closure (Finset.univ.disjSum S))
      (Equiv.refl _) (E₂ S) := fun S => IsRelabelling.of_marked_eq _ _
      (show gridComplex K K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre _ S).1, (hpre _ S).2, Finset.coe_univ]
        exact (bandComplex_isBanded h₁ h₂ hdisj _).bandComplex_univ.1)
      (show gridOrientation K P K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre _ S).1, (hpre _ S).2, Finset.coe_univ]
        exact (bandComplex_isBanded h₁ h₂ hdisj _).bandComplex_univ.2)
      _ fun a => gridMarked_left (S₁ := (Set.univ : Set J)) (fun j => by simp)
        (fun j => by simp) (Sum.inl a)
  have hC₁ : B₁.complex Finset.univ = bandComplex K K₂ gA' gR' col' (∅ : Set J') := by
    show bandComplex _ _ gA gR col ((Finset.univ : Finset J) : Set J) = _
    rw [Finset.coe_univ, hb.bandComplex_univ.1]
  have hO₁ : B₁.orient Finset.univ = bandOrientation K P K₂ gA' gR' col' (∅ : Set J') := by
    show bandOrientation _ _ _ gA gR col ((Finset.univ : Finset J) : Set J) = _
    rw [Finset.coe_univ, hb.bandComplex_univ.2]
  have hC₂ : B₂.complex Finset.univ = K := by
    show bandComplex K K₂ gA' gR' col' ((Finset.univ : Finset J') : Set J') = _
    rw [Finset.coe_univ, h₂.bandComplex_univ.1]
  have hO₂ : B₂.orient Finset.univ = P := by
    show bandOrientation K P K₂ gA' gR' col' ((Finset.univ : Finset J') : Set J') = _
    rw [Finset.coe_univ, h₂.bandComplex_univ.2]
  let B₁' : BandStages n ((ι ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool) ⊕
      {j : J // j ∉ (∅ : Set J)} × Bool) fun j => (Sum.elim sh sh' (Sum.inl j)).plan := B₁
  let B₂' : BandStages n (ι ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool)
      fun j => (Sum.elim sh sh' (Sum.inr j)).plan := B₂
  have key := BandStages.family_succession (J := J ⊕ J') (J₁ := J) (J₂ := J') k r
    (Pl := fun x => (Sum.elim sh sh' x).plan) (f₁ := Sum.inl) (f₂ := Sum.inr) B B₁' B₂'
    (p₁ := leftBase) (p₂ := leftBase ∘ Sum.inl) (S₁ := Finset.univ) (S₂ := Finset.univ)
    (e₁ := fun S => S.disjSum ∅) (e₂ := fun S => (Finset.univ : Finset J).disjSum S) hdual
    (fun hj => by simpa using hj) (fun hj => by simpa using hj)
    (fun S j => by ext (i | i) <;> simp) (fun S j => by ext (i | i) <;> simp)
    (by ext (i | i) <;> simp) rfl
    (fun j => rfl) (fun j => rfl) (fun j => rfl) (fun j => rfl) (fun j d => rfl) (fun j d => rfl)
    (fun j => rfl) (fun j => rfl) E₁ E₂ hd₁ hd₂ hR₁ hR₂
    (KU := gridComplex K K₁ K₂ gA gR col gA' gR' col' (∅ : Set J) (∅ : Set J'))
    (PU := gridOrientation K P K₁ K₂ gA gR col gA' gR' col' (∅ : Set J) (∅ : Set J'))
    (U := U) (G := Ug) (V := U₂) (T := T)
    ⟨congrArg (bandComplex _ _ gA gR col) Finset.coe_empty,
      congrArg (bandOrientation _ _ _ gA gR col) Finset.coe_empty,
      congrArg₂ (gridComplex K K₁ K₂ gA gR col gA' gR' col') (by simp) (by simp),
      congrArg₂ (gridOrientation K P K₁ K₂ gA gR col gA' gR' col') (by simp) (by simp), rfl, rfl⟩
    ⟨(congrArg (bandComplex K K₂ gA' gR' col') Finset.coe_empty).trans hC₁.symm,
      (congrArg (bandOrientation K P K₂ gA' gR' col') Finset.coe_empty).trans hO₁.symm,
      hC₁.symm, hO₁.symm,
      congrArg₂ (gridComplex K K₁ K₂ gA gR col gA' gR' col') (hpre _ _).1
        ((hpre _ _).2.trans Finset.coe_empty),
      congrArg₂ (gridOrientation K P K₁ K₂ gA gR col gA' gR' col') (hpre _ _).1
        ((hpre _ _).2.trans Finset.coe_empty)⟩
    ⟨(show gridComplex K K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre _ _).1, (hpre _ _).2, Finset.coe_univ, Finset.coe_univ, hC₂,
          (gridComplex_univ h₁ h₂ hdisj).1]),
      (show gridOrientation K P K₁ K₂ gA gR col gA' gR' col' _ _ = _ by
        rw [(hpre _ _).1, (hpre _ _).2, Finset.coe_univ, Finset.coe_univ, hO₂,
          (gridComplex_univ h₁ h₂ hdisj).2]), hC₂.symm, hO₂.symm⟩
    (hb.isRelabelling_empty hmk U₂ U sh o hsh)
    (isRelabelling_grid_empty h₁ h₂ hdisj hmk hmk' T Ug sh sh' o o' hsh hsh') R
    (fun a c e => e.symm) (hb.isRelabelling_univ U₂ _)
    (h₂.isRelabelling_empty hmk' T U₂ sh' o' hsh')
    (fun a c e => by
      rcases a with a | a
      · obtain rfl : a = Equiv.ofBijective _ (h₂.bijective_disc_empty hmk' T sh' o' hsh') c := e
        rfl
      · exact isEmptyElim a)
    (isRelabelling_grid_univ h₁ h₂ hdisj hmk hmk' T sh sh' o o' hsh hsh')
    (h₂.isRelabelling_univ T _) (fun a => by rcases a with a | a <;> [rfl; exact isEmptyElim a])
    Y π (fun j => π (Sum.inl j)) (fun j => π (Sum.inr j))
    (fun j => (Category.id_comp _).symm) (fun j => (Category.id_comp _).symm)
    (ZU := Y ∘ leftBase) (ZG := Y) (ZV := (Y ∘ leftBase) ∘ Sum.inl) (ZT := Y ∘ Sum.inl)
    rfl rfl rfl (hb.colours_univ hmk U₂ sh o hsh (Y ∘ leftBase)) rfl
    (funext fun a => by rcases a with a | a <;> [rfl; exact isEmptyElim a])
    (h₂.colours_univ hmk' T sh' o' hsh' ((Y ∘ leftBase) ∘ Sum.inl)) x
  simp only [gridInsertion, IsBanded.insertion, LinearMap.comp_apply, LinearEquiv.coe_coe]
  -- the stages' maps and the relabellings are compared as they stand
  generalize @BandStages.family.{w, v, u} = fam at key ⊢
  generalize @IsRelabelling.relabel.{w, v, u} = rel at key ⊢
  exact key

end IsBanded

end TuraevViro.Surfaces

end
