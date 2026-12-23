/-
The canonical insertion of a disjoint union of banded surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedFamilyUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedInsertion

/-!
# The insertion of a disjoint union

When a banded surface is the disjoint union of two banded ones, the insertion of all its bands
takes a union of states to the union of the insertions.

## Main results

* `TuraevViro.Surfaces.IsBandedUnion.insertion_spaceUnion`: **the insertion of a union.**
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open TuraevViro.Excision ShortProofs.TuraevViroExtended.Pieces
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped TensorProduct

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Surfaces

section Relabel

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {n n₁ n₂ n' n₁' n₂' : ℕ} {ι ι₁ ι₂ ι' ι₁' ι₂' : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {K₁' : PreAbstractSimplicialComplex (Fin n₁')} {P₁' : Set (Fin 3 → Fin n₁')}
  {v₁' : ι₁' → Fin n₁'} {K₂' : PreAbstractSimplicialComplex (Fin n₂')}
  {P₂' : Set (Fin 3 → Fin n₂')} {v₂' : ι₂' → Fin n₂'}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {S' : DiscClosure K' P' v'} {S₁' : DiscClosure K₁' P₁' v₁'} {S₂' : DiscClosure K₂' P₂' v₂'}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
  {i₁' : Fin n₁' → Fin n'} {i₂' : Fin n₂' → Fin n'} {j₁' : ι₁' → ι'} {j₂' : ι₂' → ι'}
  (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (h' : IsDisjointUnion S' S₁' S₂' i₁' i₂' j₁' j₂')
  {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'} {σ₁ : Fin n₁ ≃ Fin n₁'} {e₁ : ι₁ ≃ ι₁'}
  {σ₂ : Fin n₂ ≃ Fin n₂'} {e₂ : ι₂ ≃ ι₂'}
  (hσ₁ : ∀ x, σ (i₁ x) = i₁' (σ₁ x)) (hσ₂ : ∀ x, σ (i₂ x) = i₂' (σ₂ x))
  (he₁ : ∀ c, e (j₁ c) = j₁' (e₁ c)) (he₂ : ∀ c, e (j₂ c) = j₂' (e₂ c))
  (R : IsRelabelling S S' σ e) (R₁ : IsRelabelling S₁ S₁' σ₁ e₁)
  (R₂ : IsRelabelling S₂ S₂' σ₂ e₂) (hdual : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)
  (Y : ι' → Center C)

include hσ₁ hσ₂ R hdual in
omit [IsSpherical C] in
/-- A union of states carried back by relabellings. -/
theorem relabel_symm_spaceUnion [IsSpherical C] (x : S₁'.space k (Y ∘ j₁'))
    (y : S₂'.space k (Y ∘ j₂')) :
    (R.relabel k Y r).symm (h'.spaceUnion k Y (x ⊗ₜ y)) =
      h.spaceUnion k (Y ∘ e)
        (spaceCast k S₁ (IsRelabelling.colours_comp_part he₁ Y).symm
            ((R₁.relabel k (Y ∘ j₁') r).symm x) ⊗ₜ
          spaceCast k S₂ (IsRelabelling.colours_comp_part he₂ Y).symm
            ((R₂.relabel k (Y ∘ j₂') r).symm y)) := by
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (LinearMap.congr_fun
    (IsRelabelling.relabel_comp_spaceUnion h h' hσ₁ hσ₂ he₁ he₂ R R₁ R₂ k r Y hdual) _).symm)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    spaceCast_spaceCast]
  exact congrArg₂ (fun a b => h'.spaceUnion k Y (a ⊗ₜ b))
    (((R₁.relabel k (Y ∘ j₁') r).apply_symm_apply x).symm.trans (by rfl))
    (((R₂.relabel k (Y ∘ j₂') r).apply_symm_apply y).symm.trans (by rfl))

include hσ₁ hσ₂ he₁ he₂ hdual in
omit [IsSpherical C] in
/-- A union of states carried by relabellings, at equal colours. -/
theorem relabel_spaceCast_spaceUnion [IsSpherical C] {Y₀ : ι → Center C} (hY : Y₀ = Y ∘ e)
    {Y₁ : ι₁ → Center C} {Y₂ : ι₂ → Center C} (hY₁ : Y₁ = Y₀ ∘ j₁) (hY₂ : Y₂ = Y₀ ∘ j₂)
    {Z₁ : ι₁' → Center C} {Z₂ : ι₂' → Center C} (hZ₁ : Z₁ = Y ∘ j₁') (hZ₂ : Z₂ = Y ∘ j₂')
    (hYZ₁ : Y₁ = Z₁ ∘ e₁) (hYZ₂ : Y₂ = Z₂ ∘ e₂) (a : S₁.space k Y₁) (b : S₂.space k Y₂) :
    R.relabel k Y r (spaceCast k S hY
        (h.spaceUnion k Y₀ (spaceCast k S₁ hY₁ a ⊗ₜ spaceCast k S₂ hY₂ b))) =
      h'.spaceUnion k Y
        (spaceCast k S₁' hZ₁ (R₁.relabel k Z₁ r (spaceCast k S₁ hYZ₁ a)) ⊗ₜ
          spaceCast k S₂' hZ₂ (R₂.relabel k Z₂ r (spaceCast k S₂ hYZ₂ b))) := by
  subst hY hY₁ hY₂ hZ₁ hZ₂
  exact LinearMap.congr_fun
    (IsRelabelling.relabel_comp_spaceUnion h h' hσ₁ hσ₂ he₁ he₂ R R₁ R₂ k r Y hdual) (a ⊗ₜ b)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- Colours equal by reflexivity carry a state to itself. -/
theorem spaceCast_rfl_apply (Y : ι → Center C) (x : S.space k Y) : spaceCast k S rfl x = x :=
  rfl

end Relabel

/-- The insertion on one state, with the bijection of the last stage's discs onto those of the
surface as a variable. -/
theorem IsBanded.insertion_apply (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {n N : ℕ} {J ι : Type} [DecidableEq J] [Fintype J]
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
    {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (h : IsBanded K P K₀ P₀ gA gR col nxt)
    {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j) (T : DiscClosure K P v)
    (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
      (bandMarked v gA gR mk ∅))
    (sh : J → LadderShape) (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
    (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
      (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
    (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
    (π : ∀ j, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C)) (x : U.space k Y)
    (e : (h.stages hmk T sh o hsh).Disc Finset.univ ≃ ι) (he : ∀ c, e (Sum.inl c) = c)
    (R : IsRelabelling ((h.stages hmk T sh o hsh).closure Finset.univ) T (Equiv.refl _) e)
    (hY : Y ∘ (h.stages hmk T sh o hsh).disc Finset.univ = (Y ∘ Sum.inl) ∘ e) :
    h.insertion k r hmk T U sh o hsh Y π x =
      R.relabel k (Y ∘ Sum.inl) r
        (spaceCast k _ hY
          ((h.stages hmk T sh o hsh).family k r Y π Finset.univ
            (((h.isRelabelling_empty hmk T U sh o hsh).relabel k Y r).symm x))) := by
  have : IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  obtain rfl : e = Equiv.sumEmpty ι _ := Equiv.ext fun c => by
    rcases c with c | c
    exacts [he c, isEmptyElim c]
  rfl

namespace IsBandedUnion


variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {n n₁ n₂ N N₁ N₂ : ℕ} {J J₁ J₂ ι ι₁ ι₂ : Type} [DecidableEq J] [DecidableEq J₁] [DecidableEq J₂]
  [Fintype J] [Fintype J₁] [Fintype J₂]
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
  (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
    (bandMarked v gA gR mk ∅))
  (U₁ : DiscClosure (bandComplex K₁ L₁ gA₁ gR₁ col₁ ∅)
    (bandOrientation K₁ P₁ L₁ gA₁ gR₁ col₁ ∅) (bandMarked v₁ gA₁ gR₁ mk₁ ∅))
  (U₂ : DiscClosure (bandComplex K₂ L₂ gA₂ gR₂ col₂ ∅)
    (bandOrientation K₂ P₂ L₂ gA₂ gR₂ col₂ ∅) (bandMarked v₂ gA₂ gR₂ mk₂ ∅))
  (hU : IsDisjointUnion U U₁ U₂ F F' (baseDisc jd f) (baseDisc jd' f'))
  (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
  (π : ∀ j, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C))

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- The colours of the discs of a part of the surface. -/
theorem colours_baseDisc {ι ι₁ J J₁ : Type} (j : ι₁ → ι) (f : J₁ → J)
    (Y : ι ⊕ {i : J // i ∉ (∅ : Set J)} × Bool → Center C) :
    (Y ∘ baseDisc j f) ∘ Sum.inl = (Y ∘ Sum.inl) ∘ j :=
  rfl

include hu hv hv' in
/-- **The insertion of a union** is the union of the insertions. -/
theorem insertion_spaceUnion (hdual : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)
    (x : U₁.space k (Y ∘ baseDisc jd f)) (y : U₂.space k (Y ∘ baseDisc jd' f')) :
    h.insertion k r hmk T U sh o hsh Y π (hU.spaceUnion k Y (x ⊗ₜ y)) =
      hT.spaceUnion k (Y ∘ Sum.inl)
        (spaceCast k T₁ (colours_baseDisc jd f Y)
            (h₁.insertion k r hmk₁ T₁ U₁ sh₁ o₁ hsh₁ (Y ∘ baseDisc jd f) (fun j => π (f j)) x) ⊗ₜ
          spaceCast k T₂ (colours_baseDisc jd' f' Y)
            (h₂.insertion k r hmk₂ T₂ U₂ sh₂ o₂ hsh₂ (Y ∘ baseDisc jd' f') (fun j => π (f' j))
              y)) := by
  classical
  have hW : ∀ j, f j ∈ ((Finset.univ : Finset J) : Set J) ↔ j ∈ ((Finset.univ : Finset J₁) :
      Set J₁) := fun j => by simp
  have hW' : ∀ j, f' j ∈ ((Finset.univ : Finset J) : Set J) ↔ j ∈ ((Finset.univ : Finset J₂) :
      Set J₂) := fun j => by simp
  have h₀ : ∀ j, f j ∈ ((∅ : Finset J) : Set J) ↔ j ∈ ((∅ : Finset J₁) : Set J₁) :=
    fun j => by simp
  have h₀' : ∀ j, f' j ∈ ((∅ : Finset J) : Set J) ↔ j ∈ ((∅ : Finset J₂) : Set J₂) :=
    fun j => by simp
  have hE : IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  have hE₁ : IsEmpty ({j : J₁ // j ∉ ((Finset.univ : Finset J₁) : Set J₁)} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  have hE₂ : IsEmpty ({j : J₂ // j ∉ ((Finset.univ : Finset J₂) : Set J₂)} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  let hS := hu.isDisjointUnion_stages hT hv hv' h hmk h₁ hmk₁ h₂ hmk₂ hsh hsh₁ hsh₂
  have e₀ : ∀ c, Equiv.ofBijective _ (h.bijective_disc_empty hmk T sh o hsh)
      (stageDiscMap jd f h₀ c) = baseDisc jd f
        (Equiv.ofBijective _ (h₁.bijective_disc_empty hmk₁ T₁ sh₁ o₁ hsh₁) c) := fun c => by
    rcases c with c | ⟨j, b⟩ <;> rfl
  have e₀' : ∀ c, Equiv.ofBijective _ (h.bijective_disc_empty hmk T sh o hsh)
      (stageDiscMap jd' f' h₀' c) = baseDisc jd' f'
        (Equiv.ofBijective _ (h₂.bijective_disc_empty hmk₂ T₂ sh₂ o₂ hsh₂) c) := fun c => by
    rcases c with c | ⟨j, b⟩ <;> rfl
  -- the first stage
  have key : ((h.isRelabelling_empty hmk T U sh o hsh).relabel k Y r).symm
      (hU.spaceUnion k Y (x ⊗ₜ y)) =
      (hS ∅ ∅ ∅ h₀ h₀').spaceUnion k (Y ∘ (h.stages hmk T sh o hsh).disc ∅)
        (spaceCast k _ (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap h₀)).symm
            (((h₁.isRelabelling_empty hmk₁ T₁ U₁ sh₁ o₁ hsh₁).relabel k
              (Y ∘ baseDisc jd f) r).symm x) ⊗ₜ
          spaceCast k _ (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap h₀')).symm
            (((h₂.isRelabelling_empty hmk₂ T₂ U₂ sh₂ o₂ hsh₂).relabel k
              (Y ∘ baseDisc jd' f') r).symm y)) :=
    relabel_symm_spaceUnion k r (hS ∅ ∅ ∅ h₀ h₀') hU (fun _ => rfl) (fun _ => rfl) e₀ e₀'
      (h.isRelabelling_empty hmk T U sh o hsh) (h₁.isRelabelling_empty hmk₁ T₁ U₁ sh₁ o₁ hsh₁)
      (h₂.isRelabelling_empty hmk₂ T₂ U₂ sh₂ o₂ hsh₂) hdual Y x y
  obtain ⟨e, he, Rw⟩ : ∃ e : (h.stages hmk T sh o hsh).Disc Finset.univ ≃ ι,
      (∀ c, e (Sum.inl c) = c) ∧
        IsRelabelling ((h.stages hmk T sh o hsh).closure Finset.univ) T (Equiv.refl _) e :=
    ⟨Equiv.sumEmpty ι _, fun _ => rfl, h.isRelabelling_univ T _⟩
  obtain ⟨e₁, he₁, Rw₁⟩ : ∃ e₁ : (h₁.stages hmk₁ T₁ sh₁ o₁ hsh₁).Disc Finset.univ ≃ ι₁,
      (∀ c, e₁ (Sum.inl c) = c) ∧
        IsRelabelling ((h₁.stages hmk₁ T₁ sh₁ o₁ hsh₁).closure Finset.univ) T₁ (Equiv.refl _) e₁ :=
    ⟨Equiv.sumEmpty ι₁ _, fun _ => rfl, h₁.isRelabelling_univ T₁ _⟩
  obtain ⟨e₂, he₂, Rw₂⟩ : ∃ e₂ : (h₂.stages hmk₂ T₂ sh₂ o₂ hsh₂).Disc Finset.univ ≃ ι₂,
      (∀ c, e₂ (Sum.inl c) = c) ∧
        IsRelabelling ((h₂.stages hmk₂ T₂ sh₂ o₂ hsh₂).closure Finset.univ) T₂ (Equiv.refl _) e₂ :=
    ⟨Equiv.sumEmpty ι₂ _, fun _ => rfl, h₂.isRelabelling_univ T₂ _⟩
  have hY : Y ∘ (h.stages hmk T sh o hsh).disc Finset.univ = (Y ∘ Sum.inl) ∘ e := funext fun c => by
    rcases c with c | c
    exacts [congrArg (Y ∘ Sum.inl) (he c).symm, (hE.false c).elim]
  have hY₁ : (Y ∘ baseDisc jd f) ∘ (h₁.stages hmk₁ T₁ sh₁ o₁ hsh₁).disc Finset.univ =
      ((Y ∘ baseDisc jd f) ∘ Sum.inl) ∘ e₁ := funext fun c => by
    rcases c with c | c
    exacts [congrArg ((Y ∘ baseDisc jd f) ∘ Sum.inl) (he₁ c).symm, (hE₁.false c).elim]
  have hY₂ : (Y ∘ baseDisc jd' f') ∘ (h₂.stages hmk₂ T₂ sh₂ o₂ hsh₂).disc Finset.univ =
      ((Y ∘ baseDisc jd' f') ∘ Sum.inl) ∘ e₂ := funext fun c => by
    rcases c with c | c
    exacts [congrArg ((Y ∘ baseDisc jd' f') ∘ Sum.inl) (he₂ c).symm, (hE₂.false c).elim]
  refine (IsBanded.insertion_apply k r h hmk T U sh o hsh Y π _ e he Rw hY).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun a b => hT.spaceUnion k (Y ∘ Sum.inl)
      (spaceCast k T₁ (colours_baseDisc jd f Y) a ⊗ₜ
        spaceCast k T₂ (colours_baseDisc jd' f' Y) b))
    (IsBanded.insertion_apply k r h₁ hmk₁ T₁ U₁ sh₁ o₁ hsh₁ (Y ∘ baseDisc jd f)
      (fun j => π (f j)) x e₁ he₁ Rw₁ hY₁).symm
    (IsBanded.insertion_apply k r h₂ hmk₂ T₂ U₂ sh₂ o₂ hsh₂ (Y ∘ baseDisc jd' f')
      (fun j => π (f' j)) y e₂ he₂ Rw₂ hY₂).symm)
  refine Eq.trans (congrArg _ (congrArg _ (congrArg _ key))) ?_
  refine Eq.trans (congrArg _ (congrArg _ (hu.family_spaceUnion k r hT hv hv' h hmk h₁ hmk₁ h₂
    hmk₂ hsh hsh₁ hsh₂ Y π _ _ Finset.univ Finset.univ Finset.univ hW hW' h₀ h₀'))) ?_
  have hj : ∀ c, e (stageDiscMap jd f hW c) = jd (e₁ c) := fun c => by
    rcases c with c | c
    exacts [(he (jd c)).trans (congrArg jd (he₁ c)).symm, (hE₁.false c).elim]
  have hj' : ∀ c, e (stageDiscMap jd' f' hW' c) = jd' (e₂ c) := fun c => by
    rcases c with c | c
    exacts [(he (jd' c)).trans (congrArg jd' (he₂ c)).symm, (hE₂.false c).elim]
  exact relabel_spaceCast_spaceUnion k r (hS Finset.univ Finset.univ Finset.univ hW hW') hT
    (fun _ => rfl) (fun _ => rfl) hj hj' Rw Rw₁ Rw₂ hdual (Y ∘ Sum.inl) hY
    (Y₁ := (Y ∘ baseDisc jd f) ∘ (h₁.stages hmk₁ T₁ sh₁ o₁ hsh₁).disc Finset.univ)
    (Y₂ := (Y ∘ baseDisc jd' f') ∘ (h₂.stages hmk₂ T₂ sh₂ o₂ hsh₂).disc Finset.univ)
    (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap hW)).symm
    (congrArg (Y ∘ ·) (circleDisc_comp_stageDiscMap hW')).symm
    (colours_baseDisc jd f Y) (colours_baseDisc jd' f' Y) hY₁ hY₂ _ _

include hu hv hv' in
/-- The insertion of a union, at colours and pairings of the parts equal to those of the union. -/
theorem insertion_spaceUnion_of_eq (hdual : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)
    {Y₁ : ι₁ ⊕ {j : J₁ // j ∉ (∅ : Set J₁)} × Bool → Center C}
    {Y₂ : ι₂ ⊕ {j : J₂ // j ∉ (∅ : Set J₂)} × Bool → Center C}
    (hY₁ : Y₁ = Y ∘ baseDisc jd f) (hY₂ : Y₂ = Y ∘ baseDisc jd' f')
    (π₁ : ∀ j, Y₁ (rimDisc j false) ⊗ Y₁ (rimDisc j true) ⟶ 𝟙_ (Center C))
    (π₂ : ∀ j, Y₂ (rimDisc j false) ⊗ Y₂ (rimDisc j true) ⟶ 𝟙_ (Center C))
    (hπ₁ : ∀ j, HEq (π₁ j) (π (f j))) (hπ₂ : ∀ j, HEq (π₂ j) (π (f' j)))
    (c₁ : Y₁ ∘ Sum.inl = (Y ∘ Sum.inl) ∘ jd) (c₂ : Y₂ ∘ Sum.inl = (Y ∘ Sum.inl) ∘ jd')
    (x : U₁.space k Y₁) (y : U₂.space k Y₂) :
    h.insertion k r hmk T U sh o hsh Y π
        (hU.spaceUnion k Y (spaceCast k U₁ hY₁ x ⊗ₜ spaceCast k U₂ hY₂ y)) =
      hT.spaceUnion k (Y ∘ Sum.inl)
        (spaceCast k T₁ c₁ (h₁.insertion k r hmk₁ T₁ U₁ sh₁ o₁ hsh₁ Y₁ π₁ x) ⊗ₜ
          spaceCast k T₂ c₂ (h₂.insertion k r hmk₂ T₂ U₂ sh₂ o₂ hsh₂ Y₂ π₂ y)) := by
  subst hY₁ hY₂
  obtain rfl : π₁ = fun j => π (f j) := funext fun j => eq_of_heq (hπ₁ j)
  obtain rfl : π₂ = fun j => π (f' j) := funext fun j => eq_of_heq (hπ₂ j)
  rw [spaceCast_rfl_apply, spaceCast_rfl_apply]
  exact hu.insertion_spaceUnion k r hT hv hv' h hmk h₁ hmk₁ h₂ hmk₂ hsh hsh₁ hsh₂ U U₁ U₂ hU Y π
    hdual x y

end IsBandedUnion

end TuraevViro.Surfaces

end
