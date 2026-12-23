/-
Bands along two curves between three surfaces, in either order.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Regroup
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandSuccessionComm
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedBeside

/-!
# Bands along two curves between three surfaces

When a surface is banded along two families of circles, and each part is the union of a bystander
with the surface of the bands of the other family between two of three surfaces, the bands of the
first two followed by those to the third agree in both orders.

## Main results

* `TuraevViro.Surfaces.IsBanded.insertion_assoc`: **the two bracketings agree.**
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open TuraevViro.Excision ShortProofs.TuraevViroExtended.Pieces
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped TensorProduct

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace TuraevViro.Surfaces

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

section Unions

variable {n n₁ n₂ n₃ n₄ n₅ : ℕ} {ι ι' ι₁ ι₂ ι₃ ι₄ ι₅ : Type}
  {K K' : PreAbstractSimplicialComplex (Fin n)} {P P' : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {v' : ι' → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
  {K₄ : PreAbstractSimplicialComplex (Fin n₄)} {P₄ : Set (Fin 3 → Fin n₄)} {v₄ : ι₄ → Fin n₄}
  {K₅ : PreAbstractSimplicialComplex (Fin n₅)} {P₅ : Set (Fin 3 → Fin n₅)} {v₅ : ι₅ → Fin n₅}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S₁ : DiscClosure K₁ P₁ v₁}
  {S₂ : DiscClosure K₂ P₂ v₂} {S₃ : DiscClosure K₃ P₃ v₃} {S₄ : DiscClosure K₄ P₄ v₄}
  {S₅ : DiscClosure K₅ P₅ v₅}

/-- A union with the discs of the whole renamed. -/
theorem isDisjointUnion_rename {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι}
    {j₂ : ι₂ → ι} (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) {e : ι ≃ ι'}
    (R : IsRelabelling S S' (Equiv.refl _) e) (hK : K' = K) (hP : P' = P) :
    IsDisjointUnion S' S₁ S₂ i₁ i₂ (e ∘ j₁) (e ∘ j₂) where
  left := (R.isPart_of_eq hK hP).comp h.left
  right := (R.isPart_of_eq hK hP).comp h.right
  disjoint := h.disjoint
  cover s hs := h.cover s (hK ▸ hs)
  discs := by
    have he : Sum.elim (e ∘ j₁) (e ∘ j₂) = e ∘ Sum.elim j₁ j₂ :=
      funext fun c => by rcases c with c | c <;> rfl
    rw [he]
    exact e.bijective.comp h.discs

/-- A union of states with the discs of the whole renamed. -/
theorem relabel_spaceUnion_rename (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
    (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) {e : ι ≃ ι'}
    (R : IsRelabelling S S' (Equiv.refl _) e)
    (h' : IsDisjointUnion S' S₁ S₂ i₁ i₂ (e ∘ j₁) (e ∘ j₂)) (Y : ι' → Center C)
    (x : S₁.space k (Y ∘ e ∘ j₁)) (y : S₂.space k (Y ∘ e ∘ j₂)) :
    R.relabel k Y r (h.spaceUnion k (Y ∘ e) (x ⊗ₜ y)) = h'.spaceUnion k Y (x ⊗ₜ y) := by
  have R₁ : IsRelabelling S₁ S₁ (Equiv.refl _) (Equiv.refl _) :=
    IsRelabelling.of_marked_eq S₁ S₁ rfl rfl _ fun _ => rfl
  have R₂ : IsRelabelling S₂ S₂ (Equiv.refl _) (Equiv.refl _) :=
    IsRelabelling.of_marked_eq S₂ S₂ rfl rfl _ fun _ => rfl
  have key := relabel_spaceCast_spaceUnion k r h h' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) R R₁ R₂ hdual Y (Y₀ := Y ∘ e) rfl (Y₁ := Y ∘ e ∘ j₁) (Y₂ := Y ∘ e ∘ j₂)
    rfl rfl (Z₁ := Y ∘ e ∘ j₁) (Z₂ := Y ∘ e ∘ j₂) rfl rfl rfl rfl x y
  refine key.trans (congrArg₂ (fun a b => h'.spaceUnion k Y (a ⊗ₜ b)) ?_ ?_)
  exacts [IsRelabelling.relabel_refl_discs k (Y ∘ e ∘ j₁) r hdual R₁ x,
    IsRelabelling.relabel_refl_discs k (Y ∘ e ∘ j₂) r hdual R₂ y]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The unions of three states in the two groupings, with the maps of the whole as variables. -/
theorem spaceUnion_regroup {a₁ : Fin n₁ → Fin n₄} {a₂ : Fin n₂ → Fin n₄} {p₁ : ι₁ → ι₄}
    {p₂ : ι₂ → ι₄} (ha : IsDisjointUnion S₄ S₁ S₂ a₁ a₂ p₁ p₂)
    {b₂ : Fin n₂ → Fin n₅} {b₃ : Fin n₃ → Fin n₅} {q₂ : ι₂ → ι₅} {q₃ : ι₃ → ι₅}
    (hb : IsDisjointUnion S₅ S₂ S₃ b₂ b₃ q₂ q₃) {d₁ : Fin n₁ → Fin n} {d₅ : Fin n₅ → Fin n}
    {s₁ : ι₁ → ι} {s₅ : ι₅ → ι} (hd : IsDisjointUnion S S₁ S₅ d₁ d₅ s₁ s₅)
    {c₄ : Fin n₄ → Fin n} {d₃ : Fin n₃ → Fin n} {t₄ : ι₄ → ι} {s₃ : ι₃ → ι}
    (hc : IsDisjointUnion S S₄ S₃ c₄ d₃ t₄ s₃) (h₁ : c₄ ∘ a₁ = d₁) (h₂ : c₄ ∘ a₂ = d₅ ∘ b₂)
    (h₃ : d₃ = d₅ ∘ b₃) (g₁ : t₄ ∘ p₁ = s₁) (g₂ : t₄ ∘ p₂ = s₅ ∘ q₂) (g₃ : s₃ = s₅ ∘ q₃)
    (Y : ι → Center C) (x : S₁.space k (Y ∘ s₁)) (y : S₂.space k ((Y ∘ s₅) ∘ q₂))
    (z : S₃.space k ((Y ∘ s₅) ∘ q₃)) :
    hc.spaceUnion k Y
        (ha.spaceUnion k (Y ∘ t₄)
            (spaceCast k S₁ (congrArg (Y ∘ ·) g₁).symm x ⊗ₜ
              spaceCast k S₂ (congrArg (Y ∘ ·) g₂).symm y) ⊗ₜ
          spaceCast k S₃ (congrArg (Y ∘ ·) g₃).symm z) =
      hd.spaceUnion k Y (x ⊗ₜ hb.spaceUnion k (Y ∘ s₅) (y ⊗ₜ z)) := by
  subst h₃ g₃
  refine (IsDisjointUnion.spaceUnion_assoc ha hb hd h₁ h₂ g₁ g₂ k Y hc _ _ z).trans ?_
  rw [spaceCast_spaceCast, spaceCast_spaceCast]
  rfl

end Unions

variable {n n₁₂ n₂₃ nS nQ nP N N' : ℕ} {J J' ι ι₁₂ ι₂₃ ιS ιQ ιP : Type}
  [DecidableEq J] [Fintype J] [DecidableEq J'] [Fintype J']
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {KE KB : PreAbstractSimplicialComplex (Fin n)} {PE PB : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} {gA gR : Fin N → Fin n} {mk : J → Fin N} {gA' gR' : Fin N' → Fin n}
  {mk' : J' → Fin N'} {col : Fin N → J} {col' : Fin N' → J'} {nxt : Equiv.Perm (Fin N)}
  {nxt' : Equiv.Perm (Fin N')}
  (hE : IsBanded K P KE PE gA gR col nxt) (hB : IsBanded K P KB PB gA' gR' col' nxt')
  (hdisj : ∀ u w, gA u ≠ gA' w ∧ gA u ≠ gR' w ∧ gR u ≠ gA' w ∧ gR u ≠ gR' w)
  (hmk : ∀ j, col (mk j) = j) (hmk' : ∀ j, col' (mk' j) = j) (T : DiscClosure K P v)
  {sh : J → LadderShape} {sh' : J' → LadderShape}
  {o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N)}
  {o' : ∀ j, Fin ((sh' j).period + (sh' j).period) → Fin (N' + N')}
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
  (hsh' : ∀ j, IsShapeOf (sh' j) (minimalPeriod (⇑nxt') (mk' j)) (bandX nxt' (mk' j))
    (bandY nxt' (mk' j)) (bandTurn nxt' (mk' j)) (o' j))
  (U₁ : DiscClosure (bandComplex K KE gA gR col (∅ : Set J))
    (bandOrientation K P KE gA gR col (∅ : Set J)) (bandMarked v gA gR mk (∅ : Set J)))
  (U₂ : DiscClosure (bandComplex K KB gA' gR' col' (∅ : Set J'))
    (bandOrientation K P KB gA' gR' col' (∅ : Set J')) (bandMarked v gA' gR' mk' (∅ : Set J')))
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)} {vS : ιS → Fin nS}
  {SS : DiscClosure KS PS vS}
  {KQ : PreAbstractSimplicialComplex (Fin nQ)} {PQ : Set (Fin 3 → Fin nQ)} {vQ : ιQ → Fin nQ}
  {SQ : DiscClosure KQ PQ vQ}
  {KP : PreAbstractSimplicialComplex (Fin nP)} {PP : Set (Fin 3 → Fin nP)} {vP : ιP → Fin nP}
  {SP : DiscClosure KP PP vP}
  {K₁₂ L₁₂ : PreAbstractSimplicialComplex (Fin n₁₂)} {P₁₂ Q₁₂ : Set (Fin 3 → Fin n₁₂)}
  {v₁₂ : ι₁₂ → Fin n₁₂} {T₁₂ : DiscClosure K₁₂ P₁₂ v₁₂} {gA₁₂ gR₁₂ : Fin N' → Fin n₁₂}
  {h₁₂ : IsBanded K₁₂ P₁₂ L₁₂ Q₁₂ gA₁₂ gR₁₂ col' nxt'}
  {U₁₂ : DiscClosure (bandComplex K₁₂ L₁₂ gA₁₂ gR₁₂ col' (∅ : Set J'))
    (bandOrientation K₁₂ P₁₂ L₁₂ gA₁₂ gR₁₂ col' (∅ : Set J'))
    (bandMarked v₁₂ gA₁₂ gR₁₂ mk' (∅ : Set J'))}
  {K₂₃ L₂₃ : PreAbstractSimplicialComplex (Fin n₂₃)} {P₂₃ Q₂₃ : Set (Fin 3 → Fin n₂₃)}
  {v₂₃ : ι₂₃ → Fin n₂₃} {T₂₃ : DiscClosure K₂₃ P₂₃ v₂₃} {gA₂₃ gR₂₃ : Fin N → Fin n₂₃}
  {h₂₃ : IsBanded K₂₃ P₂₃ L₂₃ Q₂₃ gA₂₃ gR₂₃ col nxt}
  {U₂₃ : DiscClosure (bandComplex K₂₃ L₂₃ gA₂₃ gR₂₃ col (∅ : Set J))
    (bandOrientation K₂₃ P₂₃ L₂₃ gA₂₃ gR₂₃ col (∅ : Set J))
    (bandMarked v₂₃ gA₂₃ gR₂₃ mk (∅ : Set J))}
  {iS : Fin nS → Fin n} {iP : Fin nP → Fin n} {a : Fin n₁₂ → Fin n} {b : Fin n₂₃ → Fin n}
  {q₁₂ : Fin nQ → Fin n₁₂} {p₁₂ : Fin nP → Fin n₁₂} {s₂₃ : Fin nS → Fin n₂₃}
  {q₂₃ : Fin nQ → Fin n₂₃}
  {jS : ιS → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  {j₁₂ : ι₁₂ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  {j₂₃ : ι₂₃ → ι ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool}
  {jP : ιP → ι ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool}
  {x₁₂ : ιQ → ι₁₂ ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool}
  {y₁₂ : ιP → ι₁₂ ⊕ {j : J' // j ∉ (∅ : Set J')} × Bool}
  {x₂₃ : ιS → ι₂₃ ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  {y₂₃ : ιQ → ι₂₃ ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}

include hdisj in
set_option maxRecDepth 4096 in
-- the stages are compared up to definitional unfolding
/-- **The two bracketings of the bands along two curves agree.** -/
theorem IsBanded.insertion_assoc (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hcS : IsCoherent KS PS) (hcP : IsCoherent KP PP)
    (hT₁ : IsDisjointUnion U₁ SS T₁₂ iS a jS j₁₂)
    (hT₂ : IsDisjointUnion U₂ T₂₃ SP b iP j₂₃ jP)
    (hu₁₂ : IsDisjointUnion U₁₂ SQ SP q₁₂ p₁₂ x₁₂ y₁₂)
    (hu₂₃ : IsDisjointUnion U₂₃ SS SQ s₂₃ q₂₃ x₂₃ y₂₃)
    (hK₁ : ∀ s, s ∈ (bandComplex KB KE gA gR col (∅ : Set J)).faces ↔
      (∃ t ∈ KS.faces, t.image iS = s) ∨ ∃ t ∈ L₁₂.faces, t.image a = s)
    (hK₂ : ∀ s, s ∈ (bandComplex KE KB gA' gR' col' (∅ : Set J')).faces ↔
      (∃ t ∈ KP.faces, t.image iP = s) ∨ ∃ t ∈ L₂₃.faces, t.image b = s)
    (hA₁ : ∀ u, gA' u = a (gA₁₂ u)) (hR₁ : ∀ u, gR' u = a (gR₁₂ u))
    (hA₂ : ∀ u, gA u = b (gA₂₃ u)) (hR₂ : ∀ u, gR u = b (gR₂₃ u))
    (hvS : ∀ c, bandMarked v gA gR mk (∅ : Set J) (jS c) = iS (vS c))
    (hv₁₂ : ∀ c, bandMarked v gA gR mk (∅ : Set J) (j₁₂ c) = a (v₁₂ c))
    (hvP : ∀ c, bandMarked v gA' gR' mk' (∅ : Set J') (jP c) = iP (vP c))
    (hv₂₃ : ∀ c, bandMarked v gA' gR' mk' (∅ : Set J') (j₂₃ c) = b (v₂₃ c))
    (hiS : b ∘ s₂₃ = iS) (hiQ : b ∘ q₂₃ = a ∘ q₁₂) (hiP : iP = a ∘ p₁₂)
    (gS : leftBase ∘ Sum.map j₂₃ id ∘ x₂₃ = rightBase (ι := ι) (J' := J') ∘ Sum.inl ∘ jS)
    (gQ : leftBase ∘ Sum.map j₂₃ id ∘ y₂₃ = rightBase (ι := ι) ∘ Sum.map j₁₂ id ∘ x₁₂)
    (gP : leftBase ∘ Sum.inl ∘ jP = rightBase (ι := ι) (J := J) ∘ Sum.map j₁₂ id ∘ y₁₂)
    (Y : ι ⊕ {x : J ⊕ J' // x ∉ (∅ : Set (J ⊕ J'))} × Bool → Center C)
    (π : ∀ x : J ⊕ J', Y (rimDisc x false) ⊗ Y (rimDisc x true) ⟶ 𝟙_ (Center C))
    (z : SS.space k (Y ∘ rightBase ∘ Sum.inl ∘ jS))
    (y : SQ.space k (Y ∘ rightBase ∘ Sum.map j₁₂ id ∘ x₁₂))
    (x : SP.space k (Y ∘ rightBase ∘ Sum.map j₁₂ id ∘ y₁₂)) :
    hE.insertion k r hmk T U₁ sh o hsh ((Y ∘ rightBase) ∘ Sum.inl) (fun j => π (Sum.inl j))
        (hT₁.spaceUnion k ((Y ∘ rightBase) ∘ Sum.inl)
          (z ⊗ₜ h₁₂.insertion k r hmk' T₁₂ U₁₂ sh' o' hsh' ((Y ∘ rightBase) ∘ Sum.map j₁₂ id)
            (fun j => π (Sum.inr j)) (hu₁₂.spaceUnion k _ (y ⊗ₜ x)))) =
      hB.insertion k r hmk' T U₂ sh' o' hsh' ((Y ∘ leftBase) ∘ Sum.inl) (fun j => π (Sum.inr j))
        (hT₂.spaceUnion k ((Y ∘ leftBase) ∘ Sum.inl)
          (h₂₃.insertion k r hmk T₂₃ U₂₃ sh o hsh ((Y ∘ leftBase) ∘ Sum.map j₂₃ id)
              (fun j => π (Sum.inl j))
              (hu₂₃.spaceUnion k _ (spaceCast k SS (congrArg (Y ∘ ·) gS).symm z ⊗ₜ
                spaceCast k SQ (congrArg (Y ∘ ·) gQ).symm y)) ⊗ₜ
            spaceCast k SP (congrArg (Y ∘ ·) gP).symm x)) := by
  classical
  have hdisj' : ∀ w u, gA' w ≠ gA u ∧ gA' w ≠ gR u ∧ gR' w ≠ gA u ∧ gR' w ≠ gR u :=
    fun w u => ⟨(hdisj u w).1.symm, (hdisj u w).2.2.1.symm, (hdisj u w).2.1.symm,
      (hdisj u w).2.2.2.symm⟩
  obtain ⟨Ug⟩ := nonempty_gridClosure (S := (∅ : Set (J ⊕ J'))) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) hE hB hdisj hmk hmk' T
  have hbE := bandComplex_isBanded hE hB hdisj (∅ : Set J')
  have hbB := bandComplex_isBanded hB hE hdisj' (∅ : Set J)
  obtain ⟨U⟩ := hbE.nonempty_discClosure U₂ mk hmk ∅
  obtain ⟨U'⟩ := hbB.nonempty_discClosure U₁ mk' hmk' ∅
  have hU' := IsBanded.isDisjointUnion_beside U' hK₁ hA₁ hR₁ hvS hv₁₂ U₁₂ hcS hT₁
  have hU := IsBanded.isDisjointUnion_beside U hK₂ hA₂ hR₂ hvP hv₂₃ U₂₃ hcP hT₂.symm
  have R : IsRelabelling U Ug (Equiv.refl _)
      (gridEquivLeft (S := (∅ : Set (J ⊕ J'))) (fun _ => Iff.rfl) fun _ => Iff.rfl) :=
    IsRelabelling.of_marked_eq U Ug rfl rfl _ (gridMarked_left _ _)
  have hG := bandComplex_grid (K := K) (P := P) (K₁ := KE) (K₂ := KB) (gA := gA) (gR := gR)
    (col := col) (gA' := gA') (gR' := gR') (col' := col') (∅ : Set J) (∅ : Set J')
  have R' : IsRelabelling U' Ug (Equiv.refl _)
      (gridEquivRight (S := (∅ : Set (J ⊕ J'))) (fun _ => Iff.rfl) fun _ => Iff.rfl) :=
    IsRelabelling.of_marked_eq U' Ug hG.1 hG.2 _ (gridMarked_right _ _)
  have hgU := isDisjointUnion_rename hU R rfl rfl
  have hgU' := isDisjointUnion_rename hU' R' hG.1 hG.2
  have e₁ := IsBanded.insertion_beside k r hbB hmk' U' hsh' h₁₂ hK₁ hA₁ hR₁ hvS hv₁₂ U₁₂ hdual hcS
    hT₁ hU' (Y ∘ rightBase) (fun j => π (Sum.inr j)) z (hu₁₂.spaceUnion k _ (y ⊗ₜ x))
  let w₂₃ := hu₂₃.spaceUnion k ((Y ∘ leftBase) ∘ Sum.map j₂₃ id)
    (spaceCast k SS (congrArg (Y ∘ ·) gS).symm z ⊗ₜ spaceCast k SQ (congrArg (Y ∘ ·) gQ).symm y)
  let x₀ : SP.space k ((Y ∘ leftBase) ∘ Sum.inl ∘ jP) :=
    spaceCast k SP (congrArg (Y ∘ ·) gP).symm x
  have e₂ := IsBanded.insertion_beside k r hbE hmk U hsh h₂₃ hK₂ hA₂ hR₂ hvP hv₂₃ U₂₃ hdual hcP
    hT₂.symm hU (Y ∘ leftBase) (fun j => π (Sum.inl j)) x₀ w₂₃
  have e₂' := e₂.trans (hT₂.spaceUnion_symm k ((Y ∘ leftBase) ∘ Sum.inl) _ x₀)
  have hxx : R.relabel k Y r (hU.spaceUnion k (Y ∘ leftBase) (x₀ ⊗ₜ w₂₃)) =
      R'.relabel k Y r (hU'.spaceUnion k (Y ∘ rightBase)
        (z ⊗ₜ hu₁₂.spaceUnion k _ (y ⊗ₜ x))) := by
    have r₁ := relabel_spaceUnion_rename k r hdual hU R hgU Y x₀ w₂₃
    have r₂ := hgU.symm.spaceUnion_symm k Y w₂₃ x₀
    have r₃ := spaceUnion_regroup k hu₂₃ hu₁₂ hgU' hgU.symm hiS hiQ hiP gS gQ gP Y z y x
    have r₄ := relabel_spaceUnion_rename k r hdual hU' R' hgU' Y z
      (hu₁₂.spaceUnion k _ (y ⊗ₜ x))
    simp only [w₂₃, x₀] at r₁ r₂ ⊢
    -- unions and relabellings are compared as they stand
    generalize @IsRelabelling.relabel.{w, v, u} = rel at r₁ r₄ ⊢
    generalize @IsDisjointUnion.spaceUnion.{w, v, u} = su at r₁ r₂ r₃ r₄ ⊢
    exact r₁.trans ((r₂.trans r₃).trans r₄.symm)
  have key := insertion_comp_comm k r hE hB hdisj hmk hmk' T Ug sh sh' o o' hsh hsh' hdisj' U₁ U'
    U₂ U hdual R R' Y π (hU.spaceUnion k (Y ∘ leftBase) (x₀ ⊗ₜ w₂₃))
    (hU'.spaceUnion k (Y ∘ rightBase) (z ⊗ₜ hu₁₂.spaceUnion k _ (y ⊗ₜ x))) hxx
  simp only [w₂₃, x₀] at e₂' key ⊢
  -- insertions and unions are compared as they stand
  generalize @IsDisjointUnion.spaceUnion.{w, v, u} = su at e₁ e₂' key ⊢
  generalize @IsBanded.insertion.{w, v, u} = ins at e₁ e₂' key ⊢
  generalize ins k r hE hmk T U₁ sh o hsh ((Y ∘ rightBase) ∘ Sum.inl)
    (fun j => π (Sum.inl j)) = fE at key ⊢
  generalize ins k r hB hmk' T U₂ sh' o' hsh' ((Y ∘ leftBase) ∘ Sum.inl)
    (fun j => π (Sum.inr j)) = fB at key ⊢
  exact ((congrArg fE e₁).symm.trans key.symm).trans (congrArg fB e₂')

end TuraevViro.Surfaces

end
