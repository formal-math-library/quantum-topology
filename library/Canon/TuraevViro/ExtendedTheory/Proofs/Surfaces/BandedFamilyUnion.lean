/-
The bands of a disjoint union of banded surfaces are those of the two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesSum
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandChain
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedStages
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandShape

/-!
# The bands of a disjoint union

When a banded surface is the disjoint union of two banded ones, successors included, the maps of
its bands, of whichever shapes, are the unions of those of the two.

## Main definitions

* `TuraevViro.Surfaces.IsBandedUnion`: the rims and circles of a union.
* `TuraevViro.Surfaces.baseDisc`: the discs of a part among those of the union.

## Main results

* `TuraevViro.Surfaces.IsBandedUnion.family_spaceUnion`: **the bands of a union.**
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open TuraevViro.Excision
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped TensorProduct

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Surfaces

/-- The discs of a part, two for every circle, among those of the union. -/
def baseDisc {ι ι₁ J J₁ : Type} (j : ι₁ → ι) (f : J₁ → J) :
    ι₁ ⊕ {i : J₁ // i ∉ (∅ : Set J₁)} × Bool → ι ⊕ {i : J // i ∉ (∅ : Set J)} × Bool :=
  stageDiscMap j f (S := (∅ : Set J)) (S₁ := (∅ : Set J₁)) fun _ => Iff.rfl

/-- The two rims of a part, mapped into those of the union. -/
theorem addCases_rimsMap {n n₁ N N₁ : ℕ} {gA gR : Fin N → Fin n} {gA₁ gR₁ : Fin N₁ → Fin n₁}
    {F : Fin n₁ → Fin n} {φ : Fin N₁ → Fin N} (hA : ∀ u, gA (φ u) = F (gA₁ u))
    (hR : ∀ u, gR (φ u) = F (gR₁ u)) (z : Fin (N₁ + N₁)) :
    (Fin.addCases gR gA : Fin (N + N) → Fin n) (rimsMap φ z) =
      F ((Fin.addCases gR₁ gA₁ : Fin (N₁ + N₁) → Fin n₁) z) := by
  induction z using Fin.addCases with
  | left u => simp only [rimsMap, Fin.addCases_left, comp_apply, hR]
  | right u => simp only [rimsMap, Fin.addCases_right, comp_apply, hA]

/-- A shape of a band of a union, read on the part. -/
theorem exists_isShapeOf_part {N N₁ : ℕ} {nxt : Equiv.Perm (Fin N)}
    {nxt₁ : Equiv.Perm (Fin N₁)} {φ : Fin N₁ → Fin N} (hφ : StrictMono φ)
    (hnxt : ∀ u, φ (nxt₁ u) = nxt (φ u)) {a : Fin N₁} {a' : Fin N} (ha : a' = φ a)
    {s : LadderShape} {o : Fin (s.period + s.period) → Fin (N + N)}
    (hs : IsShapeOf s (minimalPeriod (⇑nxt) a') (bandX nxt a') (bandY nxt a') (bandTurn nxt a') o) :
    ∃ o₁, IsShapeOf s (minimalPeriod (⇑nxt₁) a) (bandX nxt₁ a) (bandY nxt₁ a) (bandTurn nxt₁ a)
      o₁ ∧ o = rimsMap φ ∘ o₁ := by
  subst ha
  obtain rfl : s = bandShape nxt₁ a := hs.eq (isShapeOf_map hφ hnxt)
  exact ⟨bandOrder nxt₁ a, isShapeOf_bandShape nxt₁ a,
    funext fun i => hs.order_eq (isShapeOf_map hφ hnxt) rfl i⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- The rims and circles `gA`, `gR`, `col`, `mk`, `nxt` of a union, with those of its parts. -/
structure IsBandedUnion {n n₁ n₂ N N₁ N₂ : ℕ} {J J₁ J₂ : Type}
    (K₀ : PreAbstractSimplicialComplex (Fin n)) (gA gR : Fin N → Fin n) (col : Fin N → J)
    (mk : J → Fin N) (nxt : Equiv.Perm (Fin N)) (L₁ : PreAbstractSimplicialComplex (Fin n₁))
    (gA₁ gR₁ : Fin N₁ → Fin n₁) (col₁ : Fin N₁ → J₁) (mk₁ : J₁ → Fin N₁)
    (nxt₁ : Equiv.Perm (Fin N₁)) (L₂ : PreAbstractSimplicialComplex (Fin n₂))
    (gA₂ gR₂ : Fin N₂ → Fin n₂) (col₂ : Fin N₂ → J₂) (mk₂ : J₂ → Fin N₂)
    (nxt₂ : Equiv.Perm (Fin N₂)) (F : Fin n₁ → Fin n) (F' : Fin n₂ → Fin n)
    (φ : Fin N₁ → Fin N) (φ' : Fin N₂ → Fin N) (f : J₁ → J) (f' : J₂ → J) : Prop where
  part : ∀ s, s ∈ K₀.faces ↔
    (∃ a ∈ L₁.faces, a.image F = s) ∨ ∃ b ∈ L₂.faces, b.image F' = s
  cover : ∀ w, (∃ u, φ u = w) ∨ ∃ u, φ' u = w
  strictMono_left : StrictMono φ
  strictMono_right : StrictMono φ'
  gA_left : ∀ u, gA (φ u) = F (gA₁ u)
  gR_left : ∀ u, gR (φ u) = F (gR₁ u)
  gA_right : ∀ u, gA (φ' u) = F' (gA₂ u)
  gR_right : ∀ u, gR (φ' u) = F' (gR₂ u)
  col_left : ∀ u, col (φ u) = f (col₁ u)
  col_right : ∀ u, col (φ' u) = f' (col₂ u)
  nxt_left : ∀ u, φ (nxt₁ u) = nxt (φ u)
  nxt_right : ∀ u, φ' (nxt₂ u) = nxt (φ' u)
  mk_left : ∀ j, mk (f j) = φ (mk₁ j)
  mk_right : ∀ j, mk (f' j) = φ' (mk₂ j)
  circles : Bijective (Sum.elim f f')

namespace IsBandedUnion

variable {n n₁ n₂ N N₁ N₂ : ℕ} {J J₁ J₂ ι ι₁ ι₂ : Type}
  {K K₀ : PreAbstractSimplicialComplex (Fin n)} {P P₀ : Set (Fin 3 → Fin n)}
  {gA gR : Fin N → Fin n} {col : Fin N → J} {mk : J → Fin N} {nxt : Equiv.Perm (Fin N)}
  {K₁ L₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ Q₁ : Set (Fin 3 → Fin n₁)}
  {gA₁ gR₁ : Fin N₁ → Fin n₁} {col₁ : Fin N₁ → J₁} {mk₁ : J₁ → Fin N₁}
  {nxt₁ : Equiv.Perm (Fin N₁)}
  {K₂ L₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ Q₂ : Set (Fin 3 → Fin n₂)}
  {gA₂ gR₂ : Fin N₂ → Fin n₂} {col₂ : Fin N₂ → J₂} {mk₂ : J₂ → Fin N₂}
  {nxt₂ : Equiv.Perm (Fin N₂)} {F : Fin n₁ → Fin n} {F' : Fin n₂ → Fin n}
  {φ : Fin N₁ → Fin N} {φ' : Fin N₂ → Fin N} {f : J₁ → J} {f' : J₂ → J}
  {v : ι → Fin n} {v₁ : ι₁ → Fin n₁} {v₂ : ι₂ → Fin n₂} {jd : ι₁ → ι} {jd' : ι₂ → ι}
  {T : DiscClosure K P v} {T₁ : DiscClosure K₁ P₁ v₁} {T₂ : DiscClosure K₂ P₂ v₂}
  (hu : IsBandedUnion K₀ gA gR col mk nxt L₁ gA₁ gR₁ col₁ mk₁ nxt₁ L₂ gA₂ gR₂ col₂ mk₂ nxt₂
    F F' φ φ' f f')
  (hT : IsDisjointUnion T T₁ T₂ F F' jd jd') (hv : ∀ a, v (jd a) = F (v₁ a))
  (hv' : ∀ a, v (jd' a) = F' (v₂ a))

include hu hT hv hv' in
/-- The intermediate surfaces of the union. -/
theorem isDisjointUnion {S : Set J} {S₁ : Set J₁} {S₂ : Set J₂}
    (U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S))
    (U₁ : DiscClosure (bandComplex K₁ L₁ gA₁ gR₁ col₁ S₁)
      (bandOrientation K₁ P₁ L₁ gA₁ gR₁ col₁ S₁) (bandMarked v₁ gA₁ gR₁ mk₁ S₁))
    (U₂ : DiscClosure (bandComplex K₂ L₂ gA₂ gR₂ col₂ S₂)
      (bandOrientation K₂ P₂ L₂ gA₂ gR₂ col₂ S₂) (bandMarked v₂ gA₂ gR₂ mk₂ S₂))
    (hS : ∀ j, f j ∈ S ↔ j ∈ S₁) (hS' : ∀ j, f' j ∈ S ↔ j ∈ S₂) :
    IsDisjointUnion U U₁ U₂ F F' (stageDiscMap jd f hS) (stageDiscMap jd' f' hS') :=
  isDisjointUnion_bandComplex hT hu.part hv hv' hu.cover hu.gA_left hu.gR_left hu.gA_right
    hu.gR_right hu.col_left hu.col_right hu.mk_left hu.mk_right hu.circles hS hS'

/-- The discs of a part among those of all circles. -/
theorem circleDisc_comp_stageDiscMap {S : Set J} {S₁ : Set J₁} (hS : ∀ j, f j ∈ S ↔ j ∈ S₁) :
    circleDisc S ∘ stageDiscMap jd f hS = baseDisc jd f ∘ circleDisc S₁ :=
  funext fun c => by rcases c with c | ⟨j, b⟩ <;> rfl

variable [DecidableEq J] [DecidableEq J₁] [DecidableEq J₂]
  (h : IsBanded K P K₀ P₀ gA gR col nxt) (hmk : ∀ j, col (mk j) = j)
  (h₁ : IsBanded K₁ P₁ L₁ Q₁ gA₁ gR₁ col₁ nxt₁) (hmk₁ : ∀ j, col₁ (mk₁ j) = j)
  (h₂ : IsBanded K₂ P₂ L₂ Q₂ gA₂ gR₂ col₂ nxt₂) (hmk₂ : ∀ j, col₂ (mk₂ j) = j)
  {sh : J → LadderShape} {o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N)}
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
  {sh₁ : J₁ → LadderShape} {o₁ : ∀ j, Fin ((sh₁ j).period + (sh₁ j).period) → Fin (N₁ + N₁)}
  (hsh₁ : ∀ j, IsShapeOf (sh₁ j) (minimalPeriod (⇑nxt₁) (mk₁ j)) (bandX nxt₁ (mk₁ j))
    (bandY nxt₁ (mk₁ j)) (bandTurn nxt₁ (mk₁ j)) (o₁ j))
  {sh₂ : J₂ → LadderShape} {o₂ : ∀ j, Fin ((sh₂ j).period + (sh₂ j).period) → Fin (N₂ + N₂)}
  (hsh₂ : ∀ j, IsShapeOf (sh₂ j) (minimalPeriod (⇑nxt₂) (mk₂ j)) (bandX nxt₂ (mk₂ j))
    (bandY nxt₂ (mk₂ j)) (bandTurn nxt₂ (mk₂ j)) (o₂ j))
  (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
  (π : ∀ j, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C))

include hu hT hv hv' in
/-- The stages of the union. -/
theorem isDisjointUnion_stages (W : Finset J) (S : Finset J₁) (S' : Finset J₂)
    (hW : ∀ j, f j ∈ (W : Set J) ↔ j ∈ (S : Set J₁))
    (hW' : ∀ j, f' j ∈ (W : Set J) ↔ j ∈ (S' : Set J₂)) :
    IsDisjointUnion ((h.stages hmk T sh o hsh).closure W)
      ((h₁.stages hmk₁ T₁ sh₁ o₁ hsh₁).closure S) ((h₂.stages hmk₂ T₂ sh₂ o₂ hsh₂).closure S')
      F F' (stageDiscMap jd f hW) (stageDiscMap jd' f' hW') :=
  hu.isDisjointUnion hT hv hv' _ _ _ hW hW'

include hu hT hv hv' in
/-- **The bands of a union are those of its parts.** -/
theorem family_spaceUnion (x : (h₁.stages hmk₁ T₁ sh₁ o₁ hsh₁).States k
      (Y ∘ baseDisc jd f) ∅)
    (y : (h₂.stages hmk₂ T₂ sh₂ o₂ hsh₂).States k (Y ∘ baseDisc jd' f') ∅)
    (S : Finset J₁) (S' : Finset J₂) (W : Finset J)
    (hW : ∀ j, f j ∈ (W : Set J) ↔ j ∈ (S : Set J₁))
    (hW' : ∀ j, f' j ∈ (W : Set J) ↔ j ∈ (S' : Set J₂))
    (h₀ : ∀ j, f j ∈ ((∅ : Finset J) : Set J) ↔ j ∈ ((∅ : Finset J₁) : Set J₁))
    (h₀' : ∀ j, f' j ∈ ((∅ : Finset J) : Set J) ↔ j ∈ ((∅ : Finset J₂) : Set J₂)) :
    (h.stages hmk T sh o hsh).family k r Y π W
        ((hu.isDisjointUnion_stages hT hv hv' h hmk h₁ hmk₁ h₂ hmk₂ hsh hsh₁ hsh₂
            ∅ ∅ ∅
            h₀ h₀').spaceUnion k (Y ∘ (h.stages hmk T sh o hsh).disc ∅)
          (spaceCast k _ (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap h₀)).symm x ⊗ₜ
            spaceCast k _ (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap h₀')).symm y)) =
      (hu.isDisjointUnion_stages hT hv hv' h hmk h₁ hmk₁ h₂ hmk₂ hsh hsh₁ hsh₂
            W S S'
          hW hW').spaceUnion k (Y ∘ (h.stages hmk T sh o hsh).disc W)
        (spaceCast k _ (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap hW)).symm
            ((h₁.stages hmk₁ T₁ sh₁ o₁ hsh₁).family k r (Y ∘ baseDisc jd f)
              (fun j => π (f j)) S x) ⊗ₜ
          spaceCast k _ (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap hW')).symm
            ((h₂.stages hmk₂ T₂ sh₂ o₂ hsh₂).family k r (Y ∘ baseDisc jd' f')
              (fun j => π (f' j)) S' y)) := by
  classical
  have hfi : Injective f := fun a b e =>
    Sum.inl_injective (hu.circles.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b) e)
  have hfi' : Injective f' := fun a b e =>
    Sum.inr_injective (hu.circles.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b) e)
  have hne : ∀ a b, f a ≠ f' b := fun a b e =>
    Sum.inl_ne_inr (hu.circles.1 (a₁ := Sum.inl a) (a₂ := Sum.inr b) e)
  choose o₁' hsh₁' ho₁ using fun j =>
    exists_isShapeOf_part hu.strictMono_left hu.nxt_left (hu.mk_left j) (hsh (f j))
  choose o₂' hsh₂' ho₂ using fun j =>
    exists_isShapeOf_part hu.strictMono_right hu.nxt_right (hu.mk_right j) (hsh (f' j))
  obtain rfl : sh₁ = fun j => sh (f j) := funext fun j => (hsh₁ j).eq (hsh₁' j)
  obtain rfl : sh₂ = fun j => sh (f' j) := funext fun j => (hsh₂ j).eq (hsh₂' j)
  obtain rfl : o₁ = o₁' := funext fun j => funext fun i => (hsh₁ j).order_eq (hsh₁' j) rfl i
  obtain rfl : o₂ = o₂' := funext fun j => funext fun i => (hsh₂ j).order_eq (hsh₂' j) rfl i
  have hm₁ : ∀ (A : Finset J₁) (B : Finset J₂) j,
      f j ∈ ((A.image f ∪ B.image f' : Finset J) : Set J) ↔ j ∈ (A : Set J₁) := fun A B j => by
    simp [hfi.eq_iff, fun b => (hne j b).symm]
  have hm₂ : ∀ (A : Finset J₁) (B : Finset J₂) j,
      f' j ∈ ((A.image f ∪ B.image f' : Finset J) : Set J) ↔ j ∈ (B : Set J₂) := fun A B j => by
    simp [hfi'.eq_iff, fun a => hne a j]
  obtain rfl : W = S.image f ∪ S'.image f' := Finset.ext fun j => by
    obtain ⟨a | a, rfl⟩ := hu.circles.2 j
    exacts [(hW a).trans (hm₁ S S' a).symm, (hW' a).trans (hm₂ S S' a).symm]
  refine (BandStages.family_spaceUnion_both k r (Pl := fun j => (sh j).plan)
    (h₁.stages hmk₁ T₁ (fun j => sh (f j)) o₁ hsh₁)
    (h₂.stages hmk₂ T₂ (fun j => sh (f' j)) o₂ hsh₂) (h.stages hmk T sh o hsh) (f₁ := f) (f₂ := f')
    (e := fun A B => A.image f ∪ B.image f') (i₁ := F) (i₂ := F')
    (p₁ := baseDisc jd f) (p₂ := baseDisc jd' f')
    (j₁ := fun A B => stageDiscMap jd f (hm₁ A B)) (j₂ := fun A B => stageDiscMap jd' f' (hm₂ A B))
    (fun {A j} hj hm => hj ((hm₁ A ∅ j).1 hm)) (fun {A B j} hj hm => hj ((hm₂ A B j).1 hm))
    (fun A j => by simp [Finset.image_insert]) (fun A B j => by simp [Finset.image_insert])
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun j z => ?_) (fun j z => ?_)
    (fun A B => circleDisc_comp_stageDiscMap (hm₁ A B))
    (fun A B => circleDisc_comp_stageDiscMap (hm₂ A B)) Y π
    (fun A B => hu.isDisjointUnion_stages hT hv hv' h hmk h₁ hmk₁ h₂ hmk₂ hsh hsh₁ hsh₂
      _ A B (hm₁ A B) (hm₂ A B)) _ x y ?_ S S').symm.trans ?_
  · exact Prod.ext ((congrArg _ (congrFun (ho₁ j) _)).trans
        (addCases_rimsMap hu.gA_left hu.gR_left _))
      ((congrArg _ (congrFun (ho₁ j) _)).trans (addCases_rimsMap hu.gA_left hu.gR_left _))
  · exact Prod.ext ((congrArg _ (congrFun (ho₂ j) _)).trans
        (addCases_rimsMap hu.gA_right hu.gR_right _))
      ((congrArg _ (congrFun (ho₂ j) _)).trans (addCases_rimsMap hu.gA_right hu.gR_right _))
  · have key : ∀ (V : Finset J), V = ∅ → ∀ (g : ∀ j, f j ∈ (V : Set J) ↔ j ∈ ((∅ : Finset J₁) :
        Set J₁)) (g' : ∀ j, f' j ∈ (V : Set J) ↔ j ∈ ((∅ : Finset J₂) : Set J₂)),
        (h.stages hmk T sh o hsh).family k r Y π V
            ((hu.isDisjointUnion_stages hT hv hv' h hmk h₁ hmk₁ h₂ hmk₂ hsh hsh₁ hsh₂
            ∅ ∅ ∅ h₀ h₀').spaceUnion k
                (Y ∘ (h.stages hmk T sh o hsh).disc ∅)
              (spaceCast k _ (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap h₀)).symm x ⊗ₜ
                spaceCast k _ (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap h₀')).symm y)) =
          (hu.isDisjointUnion_stages hT hv hv' h hmk h₁ hmk₁ h₂ hmk₂ hsh hsh₁ hsh₂
            V ∅ ∅ g g').spaceUnion k
                (Y ∘ (h.stages hmk T sh o hsh).disc V)
              (spaceCast k _ (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap g)).symm x ⊗ₜ
                spaceCast k _ (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap g')).symm y) := by
      rintro V rfl g g'
      rw [((h.stages hmk T sh o hsh).isStepFamily_family k r Y π).empty]
      rfl
    exact key _ (by simp) (hm₁ ∅ ∅) (hm₂ ∅ ∅)
  · have e₁ : (fun j => π (f j)) = fun j => castPairing (rfl : Y _ = Y _) (rfl : Y _ = Y _)
        (π (f j)) := funext fun j =>
      ((congrArg (· ≫ π (f j)) (eqToHom_refl _ _)).trans (Category.id_comp _)).symm
    have e₂ : (fun j => π (f' j)) = fun j => castPairing (rfl : Y _ = Y _) (rfl : Y _ = Y _)
        (π (f' j)) := funext fun j =>
      ((congrArg (· ≫ π (f' j)) (eqToHom_refl _ _)).trans (Category.id_comp _)).symm
    rw [e₁, e₂]
    rfl

end IsBandedUnion

end TuraevViro.Surfaces

end
