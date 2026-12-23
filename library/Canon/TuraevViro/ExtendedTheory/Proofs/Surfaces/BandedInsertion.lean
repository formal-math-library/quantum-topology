/-
The canonical insertion of a banded surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedStages
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.KeptInsertion

/-!
# The canonical insertion of a banded surface

The bands of all circles of a banded surface, put in by the plans of their shapes, in any order,
give the insertion from the part closed by discs to the whole surface.

## Main definitions

* `TuraevViro.Surfaces.IsBanded.insertion`: **the bands of all circles.**

## Main results

* `TuraevViro.Surfaces.IsBanded.isInsertion_insertion`: it is an insertion.
-/

universe s w v u

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open TuraevViro.Excision ShortProofs.TuraevViroExtended.Pieces

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Excision

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}}
  {n₀ n : ℕ} {ι₀ ι Q : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v}
  {A B : Q → ι₀} {j : ι → ι₀}
  {ins : ∀ Y : ι₀ → Center C, (∀ q, Y (B q) ⊗ Y (A q) ⟶ 𝟙_ (Center C)) →
    (U.space k Y →ₗ[k] T.space k (Y ∘ j))}

/-- An insertion along pairs named equally. -/
theorem IsInsertion.congr_pairs (h : IsInsertion.{s} k r U T A B j ins) {A₂ B₂ : Q → ι₀}
    (hA : A = A₂) (hB : B = B₂)
    {ins₂ : ∀ Y : ι₀ → Center C, (∀ q, Y (B₂ q) ⊗ Y (A₂ q) ⟶ 𝟙_ (Center C)) →
      (U.space k Y →ₗ[k] T.space k (Y ∘ j))}
    (hins : ∀ Y π, ins₂ Y π = ins Y fun q =>
      castPairing (congrArg Y (congrFun hA q)) (congrArg Y (congrFun hB q)) (π q)) :
    IsInsertion.{s} k r U T A₂ B₂ j ins₂ := by
  subst hA hB
  obtain rfl : ins₂ = ins := funext fun Y => funext fun π =>
    (hins Y π).trans (congrArg (ins Y) (funext fun q => by simp [castPairing]))
  exact h

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] in
/-- A family of pairings at equal indices. -/
theorem castPairing_of_eq {J : Type} {L R : J → ι₀} {Y : ι₀ → Center C}
    (π : ∀ i, Y (R i) ⊗ Y (L i) ⟶ 𝟙_ (Center C)) {i i' : J} (e : i = i') {y₁ y₂ : Center C}
    (h₁ : y₁ = Y (L i)) (h₂ : y₂ = Y (R i)) :
    castPairing h₁ h₂ (π i) =
      castPairing (h₁.trans (congrArg (fun i => Y (L i)) e))
        (h₂.trans (congrArg (fun i => Y (R i)) e)) (π i') := by
  subst e
  rfl

end TuraevViro.Excision

namespace TuraevViro.Surfaces

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

namespace IsBanded

variable {n N : ℕ} {J ι : Type} [DecidableEq J] [Fintype J]
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (h : IsBanded K P K₀ P₀ gA gR col nxt)
  {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j) (T : DiscClosure K P v)
  (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
    (bandMarked v gA gR mk ∅))
  (sh : J → LadderShape) (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))

omit [Fintype J] in
/-- The discs of the first stage are those of the part. -/
theorem bijective_disc_empty :
    Bijective ((h.stages hmk T sh o hsh).disc ∅) :=
  bijective_circleDisc (ι := ι) ((∅ : Finset J) : Set J) fun j => by simp

omit [Fintype J] in
/-- **The first stage is the part.** -/
theorem isRelabelling_empty :
    IsRelabelling ((h.stages hmk T sh o hsh).closure ∅) U (Equiv.refl _)
      (Equiv.ofBijective _ (h.bijective_disc_empty hmk T sh o hsh)) := by
  refine IsRelabelling.of_marked_eq _ U ?_ ?_ _ fun a => ?_
  · show _ = bandComplex K K₀ gA gR col ((∅ : Finset J) : Set J)
    rw [Finset.coe_empty]
  · show _ = bandOrientation K P K₀ gA gR col ((∅ : Finset J) : Set J)
    rw [Finset.coe_empty]
  · rcases a with a | a <;> rfl

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- The colours of the last stage are those of the discs of the surface. -/
theorem colours_univ (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
    [IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool)] :
    Y ∘ (h.stages hmk T sh o hsh).disc Finset.univ = (Y ∘ Sum.inl) ∘ Equiv.sumEmpty ι _ := by
  funext x
  rcases x with x | x
  exacts [rfl, isEmptyElim x]

/-- **The bands of all circles**, from the part closed by discs to the surface. -/
def insertion (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
    (π : ∀ j : J, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C)) :
    U.space k Y →ₗ[k] T.space k (Y ∘ Sum.inl) :=
  haveI : IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  ((h.isRelabelling_univ T _).relabel k (Y ∘ Sum.inl) r).toLinearMap ∘ₗ
    spaceCast k ((h.stages hmk T sh o hsh).closure Finset.univ)
      (h.colours_univ hmk T sh o hsh Y) ∘ₗ
      (h.stages hmk T sh o hsh).family k r Y π Finset.univ ∘ₗ
        ((h.isRelabelling_empty hmk T U sh o hsh).relabel k Y r).symm.toLinearMap

/-- **The bands of all circles are an insertion.** -/
theorem isInsertion_insertion (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) :
    IsInsertion.{s} k r U T (fun j : J => rimDisc j true) (fun j => rimDisc j false) Sum.inl
      (h.insertion k r hmk T U sh o hsh) := by
  classical
  have : IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  obtain ⟨Q, _, q, A, A', jQ, ins, hA, hA', hj, hq, hqS, hins, hfam⟩ :=
    (h.stages hmk T sh o hsh).exists_isInsertion.{s} k r Finset.univ
  let σ : Q ≃ J := Equiv.ofBijective q ⟨hq, fun x => hqS.symm.subset (by simp)⟩
  have hje : Sum.inl ∘ (Equiv.sumEmpty ι _) =
      Equiv.ofBijective _ (h.bijective_disc_empty hmk T sh o hsh) ∘ jQ := by
    refine (funext fun x => ?_ : Sum.inl ∘ (Equiv.sumEmpty ι _) =
      (h.stages hmk T sh o hsh).disc Finset.univ).trans hj.symm
    rcases x with x | x
    exacts [rfl, (this.false x).elim]
  refine ((hins.relabel k r hdual (h.isRelabelling_empty hmk T U sh o hsh)
    (h.isRelabelling_univ T _) hje).reindex σ.symm).congr_pairs (funext fun i => ?_)
      (funext fun i => ?_) fun Y π => ?_
  · exact (hA (σ.symm i)).trans
      (congrArg (fun i => rimDisc i true) (σ.apply_symm_apply i))
  · exact (hA' (σ.symm i)).trans
      (congrArg (fun i => rimDisc i false) (σ.apply_symm_apply i))
  refine LinearMap.ext fun x => ?_
  simp only [insertion, relabelInsertion, LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine congrArg _ ?_
  rw [hfam Y π]
  refine (spaceCast_spaceCast k _ _ _ _).trans ?_
  refine congrArg _ (congrArg (fun p => ins _ p _) (funext fun y => ?_))
  obtain ⟨i, rfl⟩ := σ.symm.surjective y
  rw [Equiv.piCongrLeft_apply_apply]
  exact castPairing_of_eq π (σ.apply_symm_apply i) _ _

end IsBanded

end TuraevViro.Surfaces
