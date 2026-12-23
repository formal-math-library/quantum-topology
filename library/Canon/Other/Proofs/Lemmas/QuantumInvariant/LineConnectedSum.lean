import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ClosedTrace

/-!
# A closed word that meets one strand only

If a word on a line is made of letters among the first strands up to a strand and letters among
that strand and those after it, and the strand has a simple colour, then the trace of the closed
word is the product of the traces of the two closed parts over the dimension of the colour: the
rule of the connected sum.

## Main results

* `Canon.BraidLine.act_shift`
* `Canon.BraidLine.closedTrace_append_mul_qdim`
* `Canon.BraidLine.closedTrace_cancel`
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

open SlicedTangle (swapAt)

universe w v u w'

variable {α : Type w'}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Letters beside further first strands act beside them. -/
theorem act_shift (f : α → C) : ∀ (p L L' : List α) (q : List (ℕ × Bool)) (hL : top L q = L')
    (hp : top (p ++ L) (shift p.length q) = p ++ L'),
    act f (p ++ L) (shift p.length q) ≫ eqToHom (congrArg (tensorList f) hp) ≫
        (tensorListAppendIso f p L').hom =
      (tensorListAppendIso f p L).hom ≫
        tensorList f p ◁ (act f L q ≫ eqToHom (congrArg (tensorList f) hL)) := by
  intro p
  induction p with
  | nil =>
    intro L L' q hL hp
    have : ∀ q' (_ : q' = q) (hp : top L q' = L'),
        act f L q' ≫ eqToHom (congrArg (tensorList f) hp) =
          act f L q ≫ eqToHom (congrArg (tensorList f) hL) := by
      intro q' hq hp'
      subst hq
      rfl
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (this _ (shift_zero q) hp)).trans ?_
    exact leftUnitor_inv_naturality _
  | cons x p ih =>
    intro L L' q hL hp
    subst hL
    have hp' : top (p ++ L) (shift p.length q) = p ++ top L q := top_shift p L q
    have key : ∀ q' (_ : q' = shift 1 (shift p.length q))
        (hp : top (x :: (p ++ L)) q' = x :: (p ++ top L q)),
        act f (x :: (p ++ L)) q' ≫ eqToHom (congrArg (tensorList f) hp) =
          f x ◁ (act f (p ++ L) (shift p.length q) ≫
            eqToHom (congrArg (tensorList f) hp')) := by
      intro q' hq hp
      subst hq
      have step : ∀ {S T : List α} (eS : S = T) {X : C} (a : X ⟶ tensorList f (x :: S))
          (n : X ⟶ f x ⊗ tensorList f S), a = n →
          a ≫ eqToHom (congrArg (fun S => tensorList f (x :: S)) eS) =
            n ≫ f x ◁ eqToHom (congrArg (tensorList f) eS) := by
        intro S T eS X a n hn
        subst eS hn
        simp only [eqToHom_refl, whiskerLeft_id]
        rfl
      rw [whiskerLeft_comp]
      refine Eq.trans ?_ (step hp' _ _ (act_shift_one f x (p ++ L) (shift p.length q)))
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (key _ (by rw [← shift_add, Nat.add_comm]; rfl) hp)).trans ?_
    have e : ∀ {A P Q P₁ P₀ Q₀ : C} (m : P ⟶ Q) (i : P ≅ P₁ ⊗ P₀) (j : Q ≅ P₁ ⊗ Q₀)
        (n : P₀ ⟶ Q₀), m ≫ j.hom = i.hom ≫ P₁ ◁ n →
        A ◁ m ≫ (whiskerLeftIso A j ≪≫ (α_ A P₁ Q₀).symm).hom =
          (whiskerLeftIso A i ≪≫ (α_ A P₁ P₀).symm).hom ≫ (A ⊗ P₁) ◁ n := by
      intro A P Q P₁ P₀ Q₀ m i j n h
      simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
      rw [← whiskerLeft_comp_assoc, h]
      simp
    exact e _ _ _ _ ((Category.assoc _ _ _).trans (ih L _ q rfl hp'))

/-- A letter and its inverse act as nothing. -/
theorem overUnder_comp_overUnder (A B : C) (o : Bool) :
    overUnder A B o ≫ overUnder B A (!o) = 𝟙 _ := by
  cases o <;> simp [overUnder]

theorem cross_comp_cross (f : α → C) : ∀ (L : List α) (i : ℕ) (o : Bool),
    ∃ h : swapAt (swapAt L i) i = L,
      cross f L i o ≫ cross f (swapAt L i) i (!o) ≫ eqToHom (congrArg (tensorList f) h) = 𝟙 _
  | [], i, o => ⟨by cases i <;> rfl, by cases i <;> simp [cross, swapAt]⟩
  | [a], 0, o => ⟨rfl, (Category.id_comp _).trans (Category.id_comp _)⟩
  | a :: b :: L, 0, o => ⟨rfl, by
      have h := congrArg (· ▷ tensorList f L) (overUnder_comp_overUnder (f a) (f b) o)
      show ((α_ _ _ _).inv ≫ overUnder (f a) (f b) o ▷ _ ≫ (α_ _ _ _).hom) ≫
        ((α_ _ _ _).inv ≫ overUnder (f b) (f a) (!o) ▷ _ ≫ (α_ _ _ _).hom) ≫ 𝟙 _ = 𝟙 _
      simp [← comp_whiskerRight_assoc, overUnder_comp_overUnder]⟩
  | a :: L, i + 1, o => by
    obtain ⟨h, hc⟩ := cross_comp_cross f L i o
    refine ⟨congrArg (a :: ·) h, ?_⟩
    have key : ∀ {S : List α} (e : S = L) (m : tensorList f (swapAt L i) ⟶ tensorList f S),
        cross f L i o ≫ m ≫ eqToHom (congrArg (tensorList f) e) = 𝟙 _ →
        f a ◁ cross f L i o ≫ f a ◁ m ≫
          eqToHom (congrArg (fun L => f a ⊗ tensorList f L) e) = 𝟙 _ := by
      intro S e m hm
      subst e
      simp only [eqToHom_refl, Category.comp_id] at hm ⊢
      rw [← whiskerLeft_comp, hm, whiskerLeft_id]
    exact key h _ hc

variable [RightRigidCategory C] [RibbonCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

open StateSum

/-- A letter and its inverse can be taken out of a closed word. -/
theorem closedTrace_cancel (f : α → C) {L : List α} {v : List (ℕ × Bool)} (i : ℕ) (o : Bool)
    (h : top L ((i, o) :: (i, !o) :: v) = L) (h' : top L v = L) :
    closedTrace k f h = closedTrace k f h' := by
  obtain ⟨e, hc⟩ := cross_comp_cross f L i o
  have key : ∀ {S : List α} (eS : S = L) (m : tensorList f (swapAt L i) ⟶ tensorList f S)
      (hS : top S v = L),
      cross f L i o ≫ m ≫ eqToHom (congrArg (tensorList f) eS) = 𝟙 _ →
      (cross f L i o ≫ m ≫ act f S v) ≫ eqToHom (congrArg (tensorList f) hS) =
        act f L v ≫ eqToHom (congrArg (tensorList f) h') := by
    intro S eS m hS hm
    subst eS
    simp only [eqToHom_refl, Category.comp_id] at hm
    simp only [Category.assoc]
    rw [reassoc_of% hm]
  exact congrArg (traceScalar k _) (key e _ h hc)

/-- Two endomorphisms that share one strand with scalar endomorphisms. -/
theorem traceScalar_shared_mul_qdim {P X B : C} [HasScalarEnd_o k X] (A : P ⊗ X ⟶ P ⊗ X)
    (Q : X ⊗ B ⟶ X ⊗ B) :
    traceScalar k _ (A ▷ B ≫ (α_ P X B).hom ≫ P ◁ Q ≫ (α_ P X B).inv) * qdim k X =
      traceScalar k _ A * traceScalar k _ Q := by
  have hQ : rightPartialTrace B Q = endScalar k (rightPartialTrace B Q) • 𝟙 X :=
    (endScalar_smul_id _).symm
  have h₁ : rightPartialTrace B (A ▷ B ≫ (α_ P X B).hom ≫ P ◁ Q ≫ (α_ P X B).inv) =
      endScalar k (rightPartialTrace B Q) • A := by
    have h := rightPartialTrace_naturality A ((α_ P X B).hom ≫ P ◁ Q ≫ (α_ P X B).inv)
      (𝟙 (P ⊗ X))
    simp only [id_whiskerRight, Category.comp_id] at h
    rw [h, rightPartialTrace_whiskerLeft, hQ, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
      Linear.comp_smul, Category.comp_id, ← hQ]
  simp only [traceScalar_apply]
  rw [catTrace_tensor_eq, h₁, catTrace_smul, endScalar_smul, catTrace_tensor_eq Q]
  conv_rhs => rw [hQ, catTrace_smul, endScalar_smul, catTrace_id]
  rw [qdim]
  ring

/-- **The connected sum rule for closed words.** -/
theorem closedTrace_append_mul_qdim (f : α → C) (l B : List α) (x : α) [HasScalarEnd_o k (f x)]
    {v q : List (ℕ × Bool)} (hv : ∀ y ∈ v, y.1 < l.length) (hv' : top (l ++ [x]) v = l ++ [x])
    (hq' : top (x :: B) q = x :: B) (h : top (l ++ x :: B) (v ++ shift l.length q) = l ++ x :: B) :
    closedTrace k f h * qdim k (f x) = closedTrace k f hv' * closedTrace k f hq' := by
  have hlen : ∀ y ∈ v, y.1 + 1 < (l ++ [x]).length := fun y hy => by
    have := hv y hy
    simp
    omega
  have e₀ : l ++ x :: B = (l ++ [x]) ++ B := by simp
  have hA' : top ((l ++ [x]) ++ B) v = (l ++ [x]) ++ B := by
    rw [top_append_right _ _ _ hlen, hv']
  have hA : top (l ++ x :: B) v = l ++ x :: B := by rw [e₀]; exact hA'
  have hQ : top (l ++ x :: B) (shift l.length q) = l ++ x :: B := by rw [top_shift, hq']
  let K := tensorList f B
  let i₂ : tensorList f (l ++ [x]) ≅ tensorList f l ⊗ f x :=
    tensorListAppendIso f l [x] ≪≫ whiskerLeftIso (tensorList f l) (ρ_ (f x))
  let I : tensorList f (l ++ x :: B) ≅ (tensorList f l ⊗ f x) ⊗ K :=
    tensorListAppendIso f l (x :: B) ≪≫ (α_ _ _ _).symm
  have hI : I.hom = eqToHom (congrArg (tensorList f) e₀) ≫
      (tensorListAppendIso f (l ++ [x]) B).hom ≫ i₂.hom ▷ K := by
    have key : ∀ {U U' R R' P X : C} (j : U ≅ P ⊗ X ⊗ K) (p : U = U') (j' : U' ⟶ R ⊗ K)
        (r : R ⟶ P ⊗ X ⊗ 𝟙_ C),
        j' ≫ r ▷ K = eqToHom p.symm ≫ j.hom ≫
          P ◁ (X ◁ (λ_ K).inv ≫ (α_ X (𝟙_ C) K).inv) ≫ (α_ _ _ _).inv →
        (j ≪≫ (α_ P X K).symm).hom = eqToHom p ≫ j' ≫ (r ≫ P ◁ (ρ_ X).hom) ▷ K := by
      intro U U' R R' P X j p j' r h
      rw [comp_whiskerRight, reassoc_of% h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      simp only [Iso.trans_hom, Iso.symm_hom]
      congr 1
      monoidal
    exact key (R' := K) (tensorListAppendIso f l (x :: B)) (congrArg (tensorList f) e₀)
      (tensorListAppendIso f (l ++ [x]) B).hom (tensorListAppendIso f l [x]).hom
      (tensorListAppendIso_assoc f l [x] B)
  set A := i₂.inv ≫ (act f (l ++ [x]) v ≫ eqToHom (congrArg (tensorList f) hv')) ≫ i₂.hom
  let Q : f x ⊗ K ⟶ f x ⊗ K := act f (x :: B) q ≫ eqToHom (congrArg (tensorList f) hq')
  have hactQ : (act f (l ++ x :: B) (shift l.length q) ≫
      eqToHom (congrArg (tensorList f) hQ)) ≫ I.hom =
      I.hom ≫ (α_ _ _ _).hom ≫ tensorList f l ◁ Q ≫ (α_ _ _ _).inv := by
    have key : ∀ {U P X : C} (a : U ⟶ U) (j : U ≅ P ⊗ X ⊗ K) (Q : X ⊗ K ⟶ X ⊗ K),
        a ≫ j.hom = j.hom ≫ P ◁ Q → a ≫ (j ≪≫ (α_ P X K).symm).hom =
          (j ≪≫ (α_ P X K).symm).hom ≫ (α_ _ _ _).hom ≫ P ◁ Q ≫ (α_ _ _ _).inv := by
      intro U P X a j Q h
      simp [reassoc_of% h]
    exact key _ _ _ ((Category.assoc _ _ _).trans (act_shift f l (x :: B) (x :: B) q hq' hQ))
  have hactA : (act f (l ++ x :: B) v ≫ eqToHom (congrArg (tensorList f) hA)) ≫ I.hom =
      I.hom ≫ A ▷ K := by
    have key : ∀ {S T : List α} (eS : l ++ x :: B = S) (eT : T = l ++ [x])
        (e : top S v = T ++ B) (b : tensorList f (l ++ [x]) ⟶ tensorList f T)
        (j : tensorList f S ⟶ tensorList f (l ++ [x]) ⊗ K),
        act f S v ≫ eqToHom (congrArg (tensorList f) e) ≫ (tensorListAppendIso f T B).hom =
          j ≫ b ▷ K →
        (act f (l ++ x :: B) v ≫ eqToHom (congrArg (tensorList f) hA)) ≫
            eqToHom (congrArg (tensorList f) e₀) ≫ (tensorListAppendIso f (l ++ [x]) B).hom =
          eqToHom (congrArg (tensorList f) eS) ≫ j ≫
            (b ≫ eqToHom (congrArg (tensorList f) eT)) ▷ K := by
      intro S T eS eT e b j h
      subst eS eT
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, ← h]
      simp
    have h := key e₀ hv' (top_append_right _ _ _ hlen) _ _ (act_append_right f (l ++ [x]) B v hlen)
    rw [hI]
    simp only [Category.assoc] at h ⊢
    rw [reassoc_of% h]
    simp only [A, comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
  have hprod : act f (l ++ x :: B) (v ++ shift l.length q) ≫
      eqToHom (congrArg (tensorList f) h) =
      (act f (l ++ x :: B) v ≫ eqToHom (congrArg (tensorList f) hA)) ≫
        act f (l ++ x :: B) (shift l.length q) ≫ eqToHom (congrArg (tensorList f) hQ) := by
    have key : ∀ {S : List α} (eS : S = l ++ x :: B)
        (e : top S (shift l.length q) = l ++ x :: B),
        act f S (shift l.length q) ≫ eqToHom (congrArg (tensorList f) e) =
          eqToHom (congrArg (tensorList f) eS) ≫ act f (l ++ x :: B) (shift l.length q) ≫
            eqToHom (congrArg (tensorList f) hQ) := by
      intro S eS e
      subst eS
      simp
    rw [act_append]
    simp only [Category.assoc, eqToHom_trans]
    exact congrArg (_ ≫ ·) (key hA ((top_append _ _ _).symm.trans h))
  have e : act f (l ++ x :: B) (v ++ shift l.length q) ≫
      eqToHom (congrArg (tensorList f) h) =
      I.hom ≫ (A ▷ K ≫ (α_ _ _ _).hom ≫ tensorList f l ◁ Q ≫ (α_ _ _ _).inv) ≫ I.inv := by
    rw [hprod, ← cancel_mono I.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (act f _ (shift l.length q)), hactQ, reassoc_of% hactA]
  have hA₂ : traceScalar k _ A = closedTrace k f hv' := by
    rw [closedTrace, traceScalar_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [closedTrace, e, traceScalar_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    traceScalar_shared_mul_qdim, hA₂]
  rfl

end Canon.BraidLine
