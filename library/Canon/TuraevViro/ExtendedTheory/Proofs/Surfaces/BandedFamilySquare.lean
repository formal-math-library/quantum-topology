/-
The bands of all circles commute with replacements of the part.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.InsertionReplacement
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandReplacement
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedStages

/-!
# Stages and replacements

Two surfaces banded along one successor, with a replacement under which their parts and rims
agree, have stages by the same shapes.  A replacement of any two stages restricts to the parts,
and the maps of the bands intertwine the maps of the two replacements.

## Main results

* `TuraevViro.Surfaces.IsBandedReplacement.exists_stageBand_square`: one band.
* `TuraevViro.Surfaces.IsBandedReplacement.exists_family_square`: **the bands intertwine the maps.**
-/

universe w v u

open PreAbstractSimplicialComplex Function TuraevViro.Excision
open CategoryTheory MonoidalCategory TensorCat
open ShortProofs.TuraevViroExtended.Pieces

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Surfaces.IsBandedReplacement

variable {n n' nS nS' mW mM N : ℕ} {J ιS ι : Type}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)}
  {vS : ιS → Fin nS} {KS' : PreAbstractSimplicialComplex (Fin nS')}
  {PS' : Set (Fin 3 → Fin nS')} {vS' : ιS → Fin nS'}
  {SS : DiscClosure KS PS vS} {SS' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {W : RelativeComplex SS SS' LW QW}
  {e : Fin nS → Fin n} {e' : Fin nS' → Fin n'} {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
  {g : Fin mW → Fin mM}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)}
  {gA gR : Fin N → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {K₀' : PreAbstractSimplicialComplex (Fin n')}
  {P₀' : Set (Fin 3 → Fin n')} {gA' gR' : Fin N → Fin n'} {col : Fin N → J}
  {nxt : Equiv.Perm (Fin N)} {v : ι → Fin n} {v' : ι → Fin n'} {mk : J → Fin N}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  (hb : IsBandedReplacement KS KS' e e' q q' K P K₀ gA gR K' P' K₀' gA' gR')
  (h : IsBanded K P K₀ P₀ gA gR col nxt) (h' : IsBanded K' P' K₀' P₀' gA' gR' col nxt)
  (hmk : ∀ j, col (mk j) = j)

include hb h h' hmk in
/-- **One band**: any two bands of a circle with one plan and sides at the same places. -/
theorem exists_stageBand_square {S S₁ : Set J} {j : J} (hj : j ∉ S) (hS₁ : S₁ = insert j S)
    {U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S)}
    {U' : DiscClosure (bandComplex K' K₀' gA' gR' col S)
      (bandOrientation K' P' K₀' gA' gR' col S) (bandMarked v' gA' gR' mk S)}
    {T : DiscClosure (bandComplex K K₀ gA gR col S₁) (bandOrientation K P K₀ gA gR col S₁)
      (bandMarked v gA gR mk S₁)}
    {T' : DiscClosure (bandComplex K' K₀' gA' gR' col S₁)
      (bandOrientation K' P' K₀' gA' gR' col S₁) (bandMarked v' gA' gR' mk S₁)}
    {α I : Type} {word : I → List α} {L : List α} {Pl : MergePlan word L}
    {o : α → Fin (N + N) × Fin (N + N)}
    (A : StageBand Pl U T (circleDisc S) (circleDisc S₁)
      (Sum.inr (⟨j, Set.notMem_empty j⟩, true)) (Sum.inr (⟨j, Set.notMem_empty j⟩, false))
      (fun x => ((Fin.addCases gR gA : Fin (N + N) → Fin n) (o x).1,
        (Fin.addCases gR gA : Fin (N + N) → Fin n) (o x).2)) (gA (mk j), gR (mk j)))
    (A' : StageBand Pl U' T' (circleDisc S) (circleDisc S₁)
      (Sum.inr (⟨j, Set.notMem_empty j⟩, true)) (Sum.inr (⟨j, Set.notMem_empty j⟩, false))
      (fun x => ((Fin.addCases gR' gA' : Fin (N + N) → Fin n') (o x).1,
        (Fin.addCases gR' gA' : Fin (N + N) → Fin n') (o x).2)) (gA' (mk j), gR' (mk j)))
    (hs : Pl.spokes ≠ []) {M : PreAbstractSimplicialComplex (Fin mM)}
    (hrep : IsReplacement W T T' M e e' q q' g) :
    ∃ (M₀ : PreAbstractSimplicialComplex (Fin mM))
      (h₀ : IsReplacement W U U' M₀ e e' q q' g),
      ∀ (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
        (π : Y (Sum.inr (⟨j, Set.notMem_empty j⟩, false)) ⊗
          Y (Sum.inr (⟨j, Set.notMem_empty j⟩, true)) ⟶ 𝟙_ (Center C)),
        hrep.partialMap k (Y ∘ circleDisc S₁) r D ∘ₗ A.map k ⟨r.1, r.2.1⟩ hs Y π =
          A'.map k ⟨r.1, r.2.1⟩ hs Y π ∘ₗ h₀.partialMap k (Y ∘ circleDisc S) r D := by
  have hd := injective_circleDisc (ι := ι) S
  obtain ⟨a, b, jD, emb, tri, c, hc, ha, hb', hjD, hside, hcut⟩ := A
  obtain ⟨a', b', jD', emb', tri', c', hc', ha', hb'', hjD', hside', hcut'⟩ := A'
  obtain rfl : a = Sum.inr (⟨j, hj⟩, true) := hd ha
  obtain rfl : b = Sum.inr (⟨j, hj⟩, false) := hd hb'
  obtain rfl : a' = Sum.inr (⟨j, hj⟩, true) := hd ha'
  obtain rfl : b' = Sum.inr (⟨j, hj⟩, false) := hd hb''
  obtain rfl : jD = jD' := funext fun x => hd ((congrFun hjD x).trans (congrFun hjD' x).symm)
  obtain ⟨h₀, hsq⟩ := hb.exists_square k h h' hmk hj hS₁
    (fun y => by rw [hside y, hside' y]; exact ⟨hb.rim_eq _, hb.rim_eq _⟩)
    (by rw [hcut, hcut']; exact ⟨hb.rim_A _, hb.rim_R _⟩) hc hc' hrep hs r D
  refine ⟨_, h₀, fun Y π => LinearMap.ext fun x => ?_⟩
  simp only [StageBand.map, LinearMap.comp_apply]
  refine (hrep.partialMap_spaceCast k r D _ _).trans (congrArg (spaceCast k T' _) ?_)
  exact LinearMap.congr_fun (hsq _ _) x

variable [DecidableEq J] (T : DiscClosure K P v) (T' : DiscClosure K' P' v')
  (sh : J → LadderShape) (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))

include hb in
/-- **The bands intertwine the maps of the replacements.** -/
theorem exists_family_square (S : Finset J) {M : PreAbstractSimplicialComplex (Fin mM)}
    (hrep : IsReplacement W ((h.stages hmk T sh o hsh).closure S)
      ((h'.stages hmk T' sh o hsh).closure S) M e e' q q' g) :
    ∃ (M₀ : PreAbstractSimplicialComplex (Fin mM))
      (h₀ : IsReplacement W ((h.stages hmk T sh o hsh).closure ∅)
        ((h'.stages hmk T' sh o hsh).closure ∅) M₀ e e' q q' g),
      ∀ (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
        (π : ∀ j, Y (Sum.inr (⟨j, Set.notMem_empty j⟩, false)) ⊗
          Y (Sum.inr (⟨j, Set.notMem_empty j⟩, true)) ⟶ 𝟙_ (Center C)),
        hrep.partialMap k (Y ∘ circleDisc (S : Set J)) r D ∘ₗ
            (h.stages hmk T sh o hsh).family k ⟨r.1, r.2.1⟩ Y π S =
          (h'.stages hmk T' sh o hsh).family k ⟨r.1, r.2.1⟩ Y π S ∘ₗ
            h₀.partialMap k (Y ∘ circleDisc ((∅ : Finset J) : Set J)) r D := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    refine ⟨_, hrep, fun Y π => ?_⟩
    have e₁ := ((h.stages hmk T sh o hsh).isStepFamily_family k ⟨r.1, r.2.1⟩ Y π).empty
    have e₂ := ((h'.stages hmk T' sh o hsh).isStepFamily_family k ⟨r.1, r.2.1⟩ Y π).empty
    rw [e₁, e₂]
    rfl
  | insert j S hj ih =>
    obtain ⟨A⟩ := (h.stages hmk T sh o hsh).nonempty_band j hj rfl
    obtain ⟨A'⟩ := (h'.stages hmk T' sh o hsh).nonempty_band j hj rfl
    obtain ⟨M₁, h₁, hsq⟩ := hb.exists_stageBand_square k r D h h' hmk
      (fun hj' => hj (Finset.mem_coe.1 hj')) (Finset.coe_insert j S)
      (o := fun x => (o j x.1.1, o j x.1.2)) A A' ((sh j).plan_spec.2.2.2.1) hrep
    obtain ⟨M₀, h₀, h₀eq⟩ := ih h₁
    refine ⟨M₀, h₀, fun Y π => ?_⟩
    have e₁ := ((h.stages hmk T sh o hsh).isStepFamily_family k ⟨r.1, r.2.1⟩ Y π).step_comp
      j hj rfl
    have e₂ := ((h'.stages hmk T' sh o hsh).isStepFamily_family k ⟨r.1, r.2.1⟩ Y π).step_comp
      j hj rfl
    rw [e₁, e₂, (h.stages hmk T sh o hsh).step_eq k ⟨r.1, r.2.1⟩ Y π j hj rfl A,
      (h'.stages hmk T' sh o hsh).step_eq k ⟨r.1, r.2.1⟩ Y π j hj rfl A']
    exact (congrArg (· ∘ₗ _) (hsq Y (π j))).trans
      (congrArg (fun F => A'.map k ⟨r.1, r.2.1⟩ (sh j).plan_spec.2.2.2.1 Y (π j) ∘ₗ F)
        (h₀eq Y π))

end TuraevViro.Surfaces.IsBandedReplacement
