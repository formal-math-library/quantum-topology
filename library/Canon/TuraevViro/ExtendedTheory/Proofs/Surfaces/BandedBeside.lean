/-
Bands beside a surface without bands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Regroup
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscsTrans
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedInsertionUnion

/-!
# Bands beside a bystander

A banded surface that is the disjoint union of a banded surface and of one without bands has the
insertion of the banded part, united with the identity of the bystander.

## Main results

* `TuraevViro.Surfaces.IsBanded.of_isEmpty`: a surface without bands.
* `TuraevViro.Surfaces.IsBanded.insertion_of_isEmpty`: its insertion renames the discs.
* `TuraevViro.Surfaces.IsBanded.isDisjointUnion_beside`: the part of the whole.
* `TuraevViro.Surfaces.IsBanded.insertion_beside`: **bands beside a bystander.**
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open TuraevViro.Excision ShortProofs.TuraevViroExtended.Pieces
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped TensorProduct

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces

open _root_.TuraevViro in
/-- Renamed discs of an equal surface make one closure a part of the other. -/
theorem IsRelabelling.isPart_of_eq {n : ℕ} {ι ι' : Type}
    {K K' : PreAbstractSimplicialComplex (Fin n)}
    {P P' : Set (Fin 3 → Fin n)} {v : ι → Fin n} {v' : ι' → Fin n} {S : DiscClosure K P v}
    {S' : DiscClosure K' P' v'} {e : ι ≃ ι'} (h : IsRelabelling S S' (Equiv.refl _) e)
    (hK : K' = K) (hP : P' = P) : ShortProofs.TuraevViro.IsPart S' S id e := by
  subst hK hP
  exact h.isPart

end ShortProofs.TuraevViroExtended.Pieces

namespace TuraevViro.Surfaces.IsBanded

variable {n n₁ n₂ N : ℕ} {J ι ι₁ ι₂ : Type}

/-- **A surface without bands.** -/
theorem of_isEmpty {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    (hc : IsCoherent K P) (g : Fin 0 → Fin n) (col : Fin 0 → J) :
    IsBanded K P K P g g col 1 where
  coherent := hc
  coherent₀ := hc
  le _ hs := hs
  orientation _ _ _ hp := hp
  strictMono u := u.elim0
  apart _ _ u := u.elim0
  split _ hs := Or.inl hs
  col_nxt u := u.elim0
  connected u := u.elim0
  free_next u := u.elim0
  edge u := u.elim0
  square u := u.elim0
  square_cases _ _ _ _ _ _ hf hno := absurd hf hno
  free_off _ _ u := u.elim0

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {K K₀ : PreAbstractSimplicialComplex (Fin n)} {P P₀ : Set (Fin 3 → Fin n)}
  {gA gR : Fin N → Fin n} {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} {v : ι → Fin n}
  {mk : J → Fin N} [DecidableEq J] [Fintype J]
  (h : IsBanded K P K₀ P₀ gA gR col nxt) (hmk : ∀ j, col (mk j) = j) {T : DiscClosure K P v}
  (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
    (bandMarked v gA gR mk ∅))
  {sh : J → LadderShape} {o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N)}
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))

set_option maxRecDepth 4096 in
-- the stages are compared up to definitional unfolding
/-- **Without circles the insertion renames the discs.** -/
theorem insertion_of_isEmpty [IsEmpty J] (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {e : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool ≃ ι} (he : ∀ c, e (Sum.inl c) = c)
    (R : IsRelabelling U T (Equiv.refl _) e) (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
    (π : ∀ j, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C))
    (hY : Y = (Y ∘ Sum.inl) ∘ e) (x : U.space k Y) :
    h.insertion k r hmk T U sh o hsh Y π x =
      R.relabel k (Y ∘ Sum.inl) r (spaceCast k U hY x) := by
  classical
  have : IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool) :=
    ⟨fun x => isEmptyElim x.1.1⟩
  have : IsEmpty ({j : J // j ∉ ((∅ : Finset J) : Set J)} × Bool) :=
    ⟨fun x => isEmptyElim x.1.1⟩
  obtain ⟨x, rfl⟩ := ((h.isRelabelling_empty hmk T U sh o hsh).relabel k Y r).surjective x
  obtain ⟨E, hE, Rw⟩ : ∃ E : (h.stages hmk T sh o hsh).Disc Finset.univ ≃ ι,
      (∀ c, E (Sum.inl c) = c) ∧
        IsRelabelling ((h.stages hmk T sh o hsh).closure Finset.univ) T (Equiv.refl _) E :=
    ⟨Equiv.sumEmpty ι _, fun _ => rfl, h.isRelabelling_univ T _⟩
  have hYE : Y ∘ (h.stages hmk T sh o hsh).disc Finset.univ = (Y ∘ Sum.inl) ∘ E :=
    funext fun c => by
      rcases c with c | c
      exacts [congrArg (Y ∘ Sum.inl) (hE c).symm, isEmptyElim c]
  rw [insertion_apply k r h hmk T U sh o hsh Y π _ E hE Rw hYE, LinearEquiv.symm_apply_apply]
  have hfam : ∀ (S : Finset J) (_ : S = ∅) (E : (h.stages hmk T sh o hsh).Disc S ≃ ι)
      (_ : ∀ c, E (Sum.inl c) = c)
      (Rw : IsRelabelling ((h.stages hmk T sh o hsh).closure S) T (Equiv.refl _) E)
      (hYE : Y ∘ (h.stages hmk T sh o hsh).disc S = (Y ∘ Sum.inl) ∘ E),
      Rw.relabel k (Y ∘ Sum.inl) r
          (spaceCast k _ hYE ((h.stages hmk T sh o hsh).family k r Y π S x)) =
        R.relabel k (Y ∘ Sum.inl) r
          (spaceCast k U hY ((h.isRelabelling_empty hmk T U sh o hsh).relabel k Y r x)) := by
    rintro _ rfl E hE Rw hYE
    rw [((h.stages hmk T sh o hsh).isStepFamily_family k r Y π).empty]
    have hK : K = bandComplex K K₀ gA gR col ((∅ : Finset J) : Set J) :=
      h.bandComplex_univ.1.symm.trans (congrArg (bandComplex K K₀ gA gR col)
        ((Set.univ_eq_empty_iff.2 ‹IsEmpty J›).trans Finset.coe_empty.symm))
    have hP : P = bandOrientation K P K₀ gA gR col ((∅ : Finset J) : Set J) :=
      h.bandComplex_univ.2.symm.trans (congrArg (bandOrientation K P K₀ gA gR col)
        ((Set.univ_eq_empty_iff.2 ‹IsEmpty J›).trans Finset.coe_empty.symm))
    have key := IsRelabelling.relabel_cast_trans k (Y ∘ Sum.inl) r hdual
      (congrArg (bandComplex K K₀ gA gR col) Finset.coe_empty).symm
      (congrArg (bandOrientation K P K₀ gA gR col) Finset.coe_empty).symm hK hP
      (h.isRelabelling_empty hmk T U sh o hsh) R Rw
      (fun c => by
        rcases c with c | c
        exacts [(he c).trans (hE c).symm, isEmptyElim c])
      (Y₁ := Y ∘ (h.stages hmk T sh o hsh).disc ∅) rfl hY hYE x
    -- the relabellings are compared as they stand
    generalize @IsRelabelling.relabel.{w, v, u} = rel at key ⊢
    exact key.symm
  exact hfam _ Finset.univ_eq_empty E hE Rw hYE

omit [DecidableEq J] [Fintype J] in
/-- A union with the discs of the first surface renamed. -/
theorem spaceUnion_rename_left (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) {ι₀ κ : Type}
    {L₀ : PreAbstractSimplicialComplex (Fin n)} {Q₀ : Set (Fin 3 → Fin n)} {w : ι₀ → Fin n}
    {W : DiscClosure L₀ Q₀ w} {K₁ K₁' : PreAbstractSimplicialComplex (Fin n₁)}
    {P₁ P₁' : Set (Fin 3 → Fin n₁)} {v₁ : κ → Fin n₁} {v₁' : ι₁ → Fin n₁}
    {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
    {S₁ : DiscClosure K₁ P₁ v₁} {S₁' : DiscClosure K₁' P₁' v₁'} {S₂ : DiscClosure K₂ P₂ v₂}
    {F : Fin n₁ → Fin n} {F' : Fin n₂ → Fin n} {j₁ : κ → ι₀} {j₁' : ι₁ → ι₀} {j₂ j₂' : ι₂ → ι₀}
    (hw : IsDisjointUnion W S₁ S₂ F F' j₁ j₂) (hw' : IsDisjointUnion W S₁' S₂ F F' j₁' j₂')
    {e : κ ≃ ι₁} (R : IsRelabelling S₁ S₁' (Equiv.refl _) e) (hc : ∀ c, j₁ c = j₁' (e c))
    (hd : j₂ = j₂') (Y : ι₀ → Center C) (hY : Y ∘ j₁ = (Y ∘ j₁') ∘ e)
    (x : S₁.space k (Y ∘ j₁)) (y : S₂.space k (Y ∘ j₂')) :
    hw'.spaceUnion k Y (R.relabel k (Y ∘ j₁') r (spaceCast k S₁ hY x) ⊗ₜ y) =
      hw.spaceUnion k Y (x ⊗ₜ spaceCast k S₂ (congrArg (Y ∘ ·) hd).symm y) := by
  subst hd
  have RW : IsRelabelling W W (Equiv.refl _) (Equiv.refl _) :=
    IsRelabelling.of_marked_eq W W rfl rfl _ fun _ => rfl
  have R₂ : IsRelabelling S₂ S₂ (Equiv.refl _) (Equiv.refl _) :=
    IsRelabelling.of_marked_eq S₂ S₂ rfl rfl _ fun _ => rfl
  have key := relabel_spaceCast_spaceUnion k r hw hw' (fun _ => rfl) (fun _ => rfl) hc
    (fun _ => rfl) RW R R₂ hdual Y (Y₀ := Y) rfl (Y₁ := Y ∘ j₁) (Y₂ := Y ∘ j₂) rfl rfl
    (Z₁ := Y ∘ j₁') (Z₂ := Y ∘ j₂) rfl rfl hY rfl x y
  refine Eq.trans ?_ (key.symm.trans (IsRelabelling.relabel_refl_discs k Y r hdual RW _))
  exact congrArg (fun b => hw'.spaceUnion k Y (R.relabel k (Y ∘ j₁') r (spaceCast k S₁ hY x) ⊗ₜ b))
    (IsRelabelling.relabel_refl_discs k (Y ∘ j₂) r hdual R₂ y).symm

/-- A disc of a surface without bands. -/
abbrev bystanderEquiv (ι : Type) : ι ⊕ {j : Empty // j ∉ (∅ : Set Empty)} × Bool ≃ ι :=
  Equiv.sumEmpty ι _

section Beside

variable {KS : PreAbstractSimplicialComplex (Fin n₁)} {PS : Set (Fin 3 → Fin n₁)}
  {vS : ι₁ → Fin n₁} {S : DiscClosure KS PS vS} {K₂ L : PreAbstractSimplicialComplex (Fin n₂)}
  {P₂ Q : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂} {T₂ : DiscClosure K₂ P₂ v₂}
  {F : Fin n₁ → Fin n} {F' : Fin n₂ → Fin n} {jd : ι₁ → ι} {jd' : ι₂ → ι}
  {gA₂ gR₂ : Fin N → Fin n₂} (h₂ : IsBanded K₂ P₂ L Q gA₂ gR₂ col nxt)
  (hK₀ : ∀ s, s ∈ K₀.faces ↔
    (∃ a ∈ KS.faces, a.image F = s) ∨ ∃ b ∈ L.faces, b.image F' = s)
  (hA : ∀ u, gA u = F' (gA₂ u)) (hR : ∀ u, gR u = F' (gR₂ u))
  (hv : ∀ a, v (jd a) = F (vS a)) (hv' : ∀ a, v (jd' a) = F' (v₂ a))
  (U₂ : DiscClosure (bandComplex K₂ L gA₂ gR₂ col ∅) (bandOrientation K₂ P₂ L gA₂ gR₂ col ∅)
    (bandMarked v₂ gA₂ gR₂ mk ∅))

omit [DecidableEq J] [Fintype J] in
include hK₀ hA hR in
/-- The bystander is a part without bands. -/
theorem isBandedUnion_beside (F₀ : Fin 0 → Fin n₁) :
    IsBandedUnion K₀ gA gR col mk nxt KS F₀ F₀ Fin.elim0 Empty.elim 1 L gA₂ gR₂ col mk nxt F F'
      Fin.elim0 id Empty.elim id where
  part := hK₀
  cover w := Or.inr ⟨w, rfl⟩
  strictMono_left u := u.elim0
  strictMono_right := strictMono_id
  gA_left u := u.elim0
  gR_left u := u.elim0
  gA_right := hA
  gR_right := hR
  col_left u := u.elim0
  col_right _ := rfl
  nxt_left u := u.elim0
  nxt_right _ := rfl
  mk_left j := j.elim
  mk_right _ := rfl
  circles := ⟨Injective.sumElim (fun a => a.elim) injective_id fun a => a.elim,
    fun j => ⟨Sum.inr j, rfl⟩⟩

omit [DecidableEq J] [Fintype J] in
include hK₀ hA hR hv hv' in
/-- The part of the whole is the union of the bystander and the part of the banded part. -/
theorem isDisjointUnion_beside (hcS : IsCoherent KS PS)
    (hT : IsDisjointUnion T S T₂ F F' jd jd') :
    IsDisjointUnion U S U₂ F F' (Sum.inl ∘ jd) (Sum.map jd' id) := by
  classical
  let F₀ : Fin 0 → Fin n₁ := Fin.elim0
  have hS := of_isEmpty (J := Empty) hcS F₀ Fin.elim0
  obtain ⟨U₁⟩ := hS.nonempty_discClosure S Empty.elim (fun j => j.elim) ∅
  have hu := (isBandedUnion_beside (col := col) (mk := mk) (nxt := 1) hK₀ hA hR F₀).isDisjointUnion
    hT hv hv' U U₁ U₂ (fun j => j.elim) fun _ => Iff.rfl
  have hK := hS.bandComplex_univ.1.symm.trans (congrArg (bandComplex KS KS F₀ F₀ Fin.elim0)
    (Set.univ_eq_empty_iff.2 inferInstance))
  have hP := hS.bandComplex_univ.2.symm.trans (congrArg (bandOrientation KS PS KS F₀ F₀ Fin.elim0)
    (Set.univ_eq_empty_iff.2 inferInstance))
  have R : IsRelabelling S U₁ (Equiv.refl _) (bystanderEquiv ι₁).symm :=
    IsRelabelling.of_marked_eq S U₁ hK.symm hP.symm _ fun _ => rfl
  have hp : ShortProofs.TuraevViro.IsPart U₁ S id (bystanderEquiv ι₁).symm :=
    R.isPart_of_eq hK.symm hP.symm
  have hd : stageDiscMap jd' id (S := (∅ : Set J)) (S₁ := (∅ : Set J)) (fun _ => Iff.rfl) =
      Sum.map jd' id := funext fun c => by rcases c with c | c <;> rfl
  exact {
    left := hu.left.comp hp
    right := hd ▸ hu.right
    disjoint := hu.disjoint
    cover := fun s hs => (hu.cover s hs).imp_left fun ⟨a, ha, he⟩ =>
      ⟨a, hK.symm ▸ ha, he⟩
    discs := by
      have e : Sum.elim (Sum.inl ∘ jd) (Sum.map jd' id) =
          Sum.elim (stageDiscMap jd Empty.elim (S := (∅ : Set J)) (S₁ := (∅ : Set Empty))
            fun j => j.elim) (stageDiscMap jd' id fun _ => Iff.rfl) ∘
            Sum.map (bystanderEquiv ι₁).symm id := funext fun c => by
        rcases c with c | c
        · rfl
        · exact (congrFun hd c).symm
      rw [e]
      exact hu.discs.comp ((bystanderEquiv ι₁).symm.bijective.sumMap bijective_id) }

include hK₀ hA hR hv hv' in
set_option maxRecDepth 4096 in
-- the colours of the parts are compared disc by disc
/-- **Bands beside a bystander**: the insertion of the whole is that of the banded part, united with
the bystander. -/
theorem insertion_beside (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hcS : IsCoherent KS PS) (hT : IsDisjointUnion T S T₂ F F' jd jd')
    (hU : IsDisjointUnion U S U₂ F F' (Sum.inl ∘ jd) (Sum.map jd' id))
    (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
    (π : ∀ j, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C))
    (x : S.space k (Y ∘ Sum.inl ∘ jd)) (y : U₂.space k (Y ∘ Sum.map jd' id)) :
    h.insertion k r hmk T U sh o hsh Y π (hU.spaceUnion k Y (x ⊗ₜ y)) =
      hT.spaceUnion k (Y ∘ Sum.inl)
        (x ⊗ₜ h₂.insertion k r hmk T₂ U₂ sh o hsh (Y ∘ Sum.map jd' id) π y) := by
  classical
  let F₀ : Fin 0 → Fin n₁ := Fin.elim0
  have hS := of_isEmpty (J := Empty) hcS F₀ Fin.elim0
  obtain ⟨U₁⟩ := hS.nonempty_discClosure S Empty.elim (fun j => j.elim) ∅
  have hu := isBandedUnion_beside (col := col) (mk := mk) (nxt := nxt) hK₀ hA hR F₀
  have hU₁ := hu.isDisjointUnion hT hv hv' U U₁ U₂ (fun j => j.elim) fun _ => Iff.rfl
  have hK := hS.bandComplex_univ.1.symm.trans (congrArg (bandComplex KS KS F₀ F₀ Fin.elim0)
    (Set.univ_eq_empty_iff.2 inferInstance))
  have hP := hS.bandComplex_univ.2.symm.trans (congrArg (bandOrientation KS PS KS F₀ F₀ Fin.elim0)
    (Set.univ_eq_empty_iff.2 inferInstance))
  have R : IsRelabelling U₁ S (Equiv.refl _) (bystanderEquiv ι₁) :=
    IsRelabelling.of_marked_eq U₁ S hK hP _ fun a => by
      rcases a with a | a
      exacts [rfl, isEmptyElim a.1.1]
  have RU : IsRelabelling U U (Equiv.refl _) (Equiv.refl _) :=
    IsRelabelling.of_marked_eq U U rfl rfl _ fun _ => rfl
  have RU₂ : IsRelabelling U₂ U₂ (Equiv.refl _) (Equiv.refl _) :=
    IsRelabelling.of_marked_eq U₂ U₂ rfl rfl _ fun _ => rfl
  have hd : baseDisc jd' (id : J → J) = Sum.map jd' id := funext fun c => by
    rcases c with c | c <;> rfl
  have hc : ∀ c : ι₁ ⊕ {j : Empty // j ∉ (∅ : Set Empty)} × Bool,
      baseDisc jd (Empty.elim : Empty → J) c = (Sum.inl ∘ jd) (bystanderEquiv ι₁ c) := fun c => by
    rcases c with c | c
    exacts [rfl, isEmptyElim c.1.1]
  have hY₁ : Y ∘ baseDisc jd (Empty.elim : Empty → J) = (Y ∘ Sum.inl ∘ jd) ∘ bystanderEquiv ι₁ :=
    funext fun c => congrArg Y (hc c)
  obtain ⟨x', hx'⟩ : ∃ x' : U₁.space k (Y ∘ baseDisc jd (Empty.elim : Empty → J)),
      R.relabel k (Y ∘ Sum.inl ∘ jd) r (spaceCast k U₁ hY₁ x') = x :=
    ⟨spaceCast k U₁ hY₁.symm ((R.relabel k (Y ∘ Sum.inl ∘ jd) r).symm x), by
      rw [spaceCast_spaceCast]; exact (R.relabel k (Y ∘ Sum.inl ∘ jd) r).apply_symm_apply x⟩
  subst hx'
  have e₁ := spaceUnion_rename_left k r hdual hU₁ hU R hc hd Y hY₁ x' y
  generalize hf : h.insertion k r hmk T U sh o hsh Y π = f
  refine (congrArg f e₁).trans ?_
  subst hf
  have step := hu.insertion_spaceUnion k r hT hv hv' h hmk hS (fun j => j.elim) h₂ hmk hsh
    (sh₁ := Empty.elim) (o₁ := fun j => j.elim) (fun j => j.elim) hsh U U₁ U₂ hU₁ Y π hdual x'
    (spaceCast k U₂ (congrArg (Y ∘ ·) hd).symm y)
  generalize h.insertion k r hmk T U sh o hsh Y π = f at step ⊢
  refine step.trans ?_
  clear step
  have hY' : Y ∘ baseDisc jd (Empty.elim : Empty → J) =
      ((Y ∘ baseDisc jd (Empty.elim : Empty → J)) ∘ Sum.inl) ∘ bystanderEquiv ι₁ := hY₁
  have e₂ : ∀ (g : ι₂ ⊕ {j : J // j ∉ (∅ : Set J)} × Bool →
      ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool) (hg : g = Sum.map jd' id)
      (hl : (Y ∘ g) ∘ Sum.inl = (Y ∘ Sum.inl) ∘ jd')
      (π' : ∀ j, (Y ∘ g) (rimDisc j false) ⊗ (Y ∘ g) (rimDisc j true) ⟶ 𝟙_ (Center C))
      (_ : HEq π' π),
      spaceCast k T₂ hl (h₂.insertion k r hmk T₂ U₂ sh o hsh (Y ∘ g) π'
          (spaceCast k U₂ (congrArg (Y ∘ ·) hg).symm y)) =
        h₂.insertion k r hmk T₂ U₂ sh o hsh (Y ∘ Sum.map jd' id) π y := by
    rintro _ rfl hl π' hπ
    obtain rfl : π' = π := eq_of_heq hπ
    rfl
  have key := hS.insertion_of_isEmpty k r (fun j => j.elim) (T := S) U₁ (sh := Empty.elim)
    (o := fun j => j.elim) (fun j => j.elim) hdual (fun _ => rfl) R _ (fun j => π j.elim) hY' x'
  -- the insertions and the relabellings are compared as they stand
  generalize @IsBanded.insertion.{w, v, u} = ins at key e₂ ⊢
  generalize @IsRelabelling.relabel.{w, v, u} = rel at key e₂ ⊢
  exact congrArg₂ (fun a b => hT.spaceUnion k (Y ∘ Sum.inl) (a ⊗ₜ b)) key (e₂ _ hd _ _ HEq.rfl)

end Beside

end TuraevViro.Surfaces.IsBanded

end
