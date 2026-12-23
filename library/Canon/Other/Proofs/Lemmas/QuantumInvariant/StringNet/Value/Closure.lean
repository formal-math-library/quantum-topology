import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.DrawnMap

/-!
# Closed morphisms of lines

An endomorphism of a line that is drawn by blocks has as trace the scalar to which these blocks
contract together with one turn for each place of the line, at which the name of the lower end
meets that of the upper end.

## Main definitions

* `Canon.StringNet.Block.turnBlocks`: the turns.

## Main results

* `Canon.StringNet.Block.IsDrawnBy.evaluates_closed`: the trace of a drawn endomorphism.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe v u x

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- The pivotal evaluation of a dual is the evaluation after the inverse pivotal isomorphism. -/
theorem pivotalEvaluation_rightDual (X : C) :
    pivotalEvaluation (Xᘁ : C) =
      (Xᘁ : C) ◁ (PivotalCategory.pivotalIso X).inv ≫ ε_ X (Xᘁ : C) := by
  rw [pivotalEvaluation, pivotalIso_rightDual, rightAdjointMate_comp_evaluation]

/-- A strand closed on the right by pairs isomorphic to those of its right dual. -/
theorem rightPartialTrace_eq_of_pair {X Y W V : C} (u : (Wᘁ : C) ≅ V) (f : X ⊗ W ⟶ Y ⊗ W) :
    (ρ_ X).inv ≫ X ◁ (η_ W (Wᘁ : C) ≫ W ◁ u.hom) ≫ (α_ X W V).inv ≫ f ▷ V ≫ (α_ Y W V).hom ≫
      Y ◁ (W ◁ u.inv ≫ pivotalEvaluation W) ≫ (ρ_ Y).hom = rightPartialTrace W f := by
  rw [rightPartialTrace, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc Y (W ◁ u.hom), ← MonoidalCategory.whiskerLeft_comp W,
    Iso.hom_inv_id]
  simp

namespace StringNet.Block

variable {κ : Type x} {F : κ → C}

variable (F) in
/-- The line of a word with one more end, as the line and that end. -/
def snocIso (s : List (TangleEnd κ)) (b : TangleEnd κ) :
    endsObject F (s ++ [b]) ≅ endsObject F s ⊗ endObject F b :=
  tensorListAppendIso (endObject F) s [b] ≪≫
    whiskerLeftIso _ (tensorListSingletonIso (endObject F) b)

omit [PivotalCategory C] in
/-- A morphism beside the last two ends, seen on the line with the first of them set apart. -/
theorem snocIso_cast (s : List (TangleEnd κ)) (b c : TangleEnd κ) :
    (tensorListAppendIso (endObject F) (s ++ [b]) [c]).hom ≫
        (snocIso F s b).hom ▷ endsObject F [c] =
      eqToHom (congrArg (endsObject F) (List.append_assoc s [b] [c])) ≫
        (tensorListAppendIso (endObject F) s [b, c]).hom ≫ (α_ _ _ _).inv := by
  have h := tensorListAppendIso_assoc (endObject F) s [b] [c]
  simp only [snocIso, Iso.trans_hom, whiskerLeftIso_hom, comp_whiskerRight, reassoc_of% h]
  congr 2
  simp [endsObject, tensorListSingletonIso]
  monoidal

/-- The end above a place: a name with the direction of the end below it. -/
abbrev upperEnd (q : TangleEnd κ × κ) : TangleEnd κ := (q.2, q.1.2)

omit [PivotalCategory C] in
theorem endObject_upperEnd {q : TangleEnd κ × κ} (h : F q.2 = F q.1.1) :
    endObject F (upperEnd q) = endObject F q.1 := by
  simp [endObject, h]

omit [PivotalCategory C] in
theorem endObject_upperEnd_flip {q : TangleEnd κ × κ} (h : F q.2 = F q.1.1) :
    endObject F (upperEnd q).flip = endObject F q.1.flip := by
  simp [endObject, TangleEnd.flip, h]

/-- The turn at the bottom of a place. -/
def turnBlock (q : TangleEnd κ × κ) (h : F q.2 = F q.1.1) : Block F :=
  ⟨[q.1, (upperEnd q).flip], cupEnd F q.1 ≫ eqToHom (by
    simp only [endsObject, tensorList_cons, tensorList_nil, endObject_upperEnd_flip h])⟩

/-- The turn at a place and the cap that closes it are pairs isomorphic to those of the right
dual. -/
theorem exists_turn_iso (q : TangleEnd κ × κ) (h : F q.2 = F q.1.1) :
    ∃ u : ((endObject F q.1)ᘁ : C) ≅ endsObject F [(upperEnd q).flip],
      (turnBlock q h).vector = η_ (endObject F q.1) ((endObject F q.1)ᘁ : C) ≫
          endObject F q.1 ◁ u.hom ∧
        capEnd F (upperEnd q) = eqToHom (endObject_upperEnd h) ▷ _ ≫
          endObject F q.1 ◁ u.inv ≫ pivotalEvaluation (endObject F q.1) := by
  obtain ⟨⟨e, d⟩, e'⟩ := q
  cases d
  · have key : ∀ {X Y : C} (hYX : Y = X),
        ∃ u : ((Xᘁ : C)ᘁ : C) ≅ Y ⊗ 𝟙_ C,
          (pivotalCoevaluation X ≫ (Xᘁ : C) ◁ (ρ_ X).inv) ≫
              (Xᘁ : C) ◁ eqToHom hYX.symm ▷ 𝟙_ C = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ u.hom ∧
            (Yᘁ : C) ◁ (ρ_ Y).hom ≫ ε_ Y (Yᘁ : C) = eqToHom (by rw [hYX]) ▷ (Y ⊗ 𝟙_ C) ≫
              (Xᘁ : C) ◁ u.inv ≫ pivotalEvaluation (Xᘁ : C) := by
      intro X Y hYX
      subst hYX
      refine ⟨(PivotalCategory.pivotalIso Y).symm ≪≫ (ρ_ Y).symm, ?_, ?_⟩
      · simp [pivotalCoevaluation]
      · simp [pivotalEvaluation_rightDual]
    obtain ⟨u, hu, hu'⟩ := key h
    refine ⟨u, Eq.trans (congrArg (_ ≫ ·) ?_) hu, hu'⟩
    rw [eqToHom_whiskerRight, whiskerLeft_eqToHom]
    rfl
  · have key : ∀ {X Y : C} (hYX : Y = X),
        ∃ u : (Xᘁ : C) ≅ (Yᘁ : C) ⊗ 𝟙_ C,
          (η_ X (Xᘁ : C) ≫ X ◁ (ρ_ (Xᘁ : C)).inv) ≫
              X ◁ eqToHom (by rw [hYX] : (Xᘁ : C) = (Yᘁ : C)) ▷ 𝟙_ C =
                η_ X (Xᘁ : C) ≫ X ◁ u.hom ∧
            Y ◁ (ρ_ (Yᘁ : C)).hom ≫ pivotalEvaluation Y =
              eqToHom hYX ▷ ((Yᘁ : C) ⊗ 𝟙_ C) ≫ X ◁ u.inv ≫ pivotalEvaluation X := by
      intro X Y hYX
      subst hYX
      exact ⟨(ρ_ (Yᘁ : C)).symm, by simp, by simp⟩
    obtain ⟨u, hu, hu'⟩ := key h
    refine ⟨u, Eq.trans (congrArg (_ ≫ ·) ?_) hu, hu'⟩
    rw [eqToHom_whiskerRight, whiskerLeft_eqToHom]
    rfl

/-- A drawn morphism with its last place closed. -/
theorem IsDrawnBy.closeLast {s t : List (TangleEnd κ)} {q : TangleEnd κ × κ}
    (h : F q.2 = F q.1.1)
    {g : endsObject F (s ++ [q.1]) ⟶ endsObject F (t ++ [upperEnd q])} {S : List (Block F)}
    (hg : IsDrawnBy g S) :
    IsDrawnBy (rightPartialTrace (endObject F q.1) ((snocIso F s q.1).inv ≫ g ≫
      (snocIso F t (upperEnd q)).hom ≫ endsObject F t ◁ eqToHom (endObject_upperEnd h)))
      (S ++ [turnBlock q h]) := by
  have e₁ : s = s ++ ([] ++ []) := by simp
  have e₂ : s ++ (([q.1, (upperEnd q).flip]) ++ []) =
      [] ++ ((s ++ [q.1]) ++ [(upperEnd q).flip]) := by simp
  have e₃ : [] ++ ((t ++ [upperEnd q]) ++ [(upperEnd q).flip]) =
      t ++ ([upperEnd q, (upperEnd q).flip] ++ []) := by simp
  have e₄ : t ++ ([] ++ []) = t := by simp
  have hd := (isDrawnBy_eqToHom (F := F) e₁).comp
    (((isDrawnBy_block _ (turnBlock q h).vector).padEnds s []).comp
      ((isDrawnBy_eqToHom (F := F) e₂).comp ((hg.padEnds [] [(upperEnd q).flip]).comp
        ((isDrawnBy_eqToHom (F := F) e₃).comp
          (((isDrawnBy_capEnd (upperEnd q)).padEnds t []).comp (isDrawnBy_eqToHom (F := F) e₄))))))
  have hlist : S ++ [turnBlock q h] =
      (((([] ++ []) ++ []) ++ S) ++ []) ++ [turnBlock q h] ++ [] := by
    simp
  rw [hlist]
  convert hd using 1
  obtain ⟨u, hu, hu'⟩ := exists_turn_iso q h
  have h₁ : eqToHom (congrArg (endsObject F) e₁) ≫ Canon.padEnds F s [] (turnBlock q h).vector =
      (ρ_ (endsObject F s)).inv ≫ endsObject F s ◁ (turnBlock q h).vector ≫
        (tensorListAppendIso (endObject F) s [q.1, (upperEnd q).flip]).inv := by
    refine eq_of_heq ((eqToHom_comp_heq ..).trans
      ((padEnds_nil_right F s (s := []) (turnBlock q h).vector).trans ?_))
    refine HEq.trans (heq_of_eq ?_)
      (eqToHom_comp_heq _ (congrArg (endsObject F) (List.append_nil s)))
    exact (congrArg (· ≫ endsObject F s ◁ (turnBlock q h).vector ≫ _)
      (tensorListAppendIso_nil_right (endObject F) s)).trans (Category.assoc _ _ _)
  have h₃ : Canon.padEnds F t [] (capEnd F (upperEnd q)) ≫ eqToHom (congrArg (endsObject F) e₄) =
      (tensorListAppendIso (endObject F) t [upperEnd q, (upperEnd q).flip]).hom ≫
        endsObject F t ◁ capEnd F (upperEnd q) ≫ (ρ_ (endsObject F t)).hom := by
    refine eq_of_heq ((comp_eqToHom_heq ..).trans
      ((padEnds_nil_right F t (t := []) (capEnd F (upperEnd q))).trans ?_))
    refine HEq.trans (heq_of_eq ?_) (comp_eqToHom_heq _
      (congrArg (endsObject F) (List.append_nil t).symm))
    have hn : (tensorListAppendIso (endObject F) t []).inv = (ρ_ (endsObject F t)).hom ≫
        eqToHom (congrArg (endsObject F) (List.append_nil t).symm) := by
      refine (cancel_epi (tensorListAppendIso (endObject F) t []).hom).1 ?_
      refine (Iso.hom_inv_id _).trans ((congrArg (· ≫ _) (tensorListAppendIso_nil_right _ t)).trans
        ?_).symm
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))).trans
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
    exact (congrArg (fun x => _ ≫ _ ≫ x) hn).trans (by simp only [Category.assoc]; rfl)
  have key : ∀ {S T W W' V G H S₂ T₂ : C} (v : 𝟙_ C ⟶ W ⊗ V) (cp : W ⊗ V ⟶ 𝟙_ C) (w : W' = W)
      (sn : G ≅ S ⊗ W) (tn : H ≅ T ⊗ W') (as : S₂ ≅ S ⊗ W ⊗ V) (at' : T₂ ≅ T ⊗ W' ⊗ V)
      (es : S₂ ⟶ G ⊗ V) (et : H ⊗ V ⟶ T₂)
      (_ : es ≫ sn.hom ▷ V = as.hom ≫ (α_ S W V).inv)
      (_ : et ≫ at'.hom = tn.hom ▷ V ≫ (α_ T W' V).hom) (g₀ : G ⟶ H),
      (ρ_ S).inv ≫ S ◁ v ≫ (α_ S W V).inv ≫ (sn.inv ≫ g₀ ≫ tn.hom ≫ T ◁ eqToHom w) ▷ V ≫
          (α_ T W V).hom ≫ T ◁ cp ≫ (ρ_ T).hom =
        (ρ_ S).inv ≫ S ◁ v ≫ as.inv ≫ es ≫ g₀ ▷ V ≫ et ≫ at'.hom ≫
          T ◁ (eqToHom w ▷ V ≫ cp) ≫ (ρ_ T).hom := by
    intro S T W W' V G H S₂ T₂ v cp w sn tn as at' es et hes het g₀
    subst w
    rw [show es = as.hom ≫ (α_ S W' V).inv ≫ sn.inv ▷ V by
      rw [← cancel_mono (sn.hom ▷ V), hes]; simp, reassoc_of% het]
    simp
  refine Eq.trans (rightPartialTrace_eq_of_pair u _).symm ((key _ _ (endObject_upperEnd h)
    (snocIso F s q.1) (snocIso F t (upperEnd q))
    (tensorListAppendIso (endObject F) s [q.1, (upperEnd q).flip])
    (tensorListAppendIso (endObject F) t [upperEnd q, (upperEnd q).flip])
    (eqToHom (congrArg (endsObject F) e₂) ≫
      (tensorListAppendIso (endObject F) (s ++ [q.1]) [(upperEnd q).flip]).hom)
    ((tensorListAppendIso (endObject F) (t ++ [upperEnd q]) [(upperEnd q).flip]).inv ≫
      eqToHom (congrArg (endsObject F) e₃)) ?_ ?_ g).trans ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (snocIso_cast (F := F) s q.1 (upperEnd q).flip)).trans ((eqToHom_trans_assoc _ _ _).trans
        (Category.id_comp _)))
  · rw [← cancel_epi
        (tensorListAppendIso (endObject F) (t ++ [upperEnd q]) [(upperEnd q).flip]).hom,
      Category.assoc, Iso.hom_inv_id_assoc]
    refine Eq.trans ?_ ((congrArg (· ≫ (α_ _ _ _).hom)
      (snocIso_cast (F := F) t (upperEnd q) (upperEnd q).flip)).symm.trans (Category.assoc _ _ _))
    exact (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      (congrArg (fun x => _ ≫ _ ≫ x) (Iso.inv_hom_id _)))).trans
        (congrArg (_ ≫ ·) (Category.comp_id _))).symm
  · rw [← hu]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [h₁, h₃, padEnds_nil_left, ← hu']
    simp only [Category.assoc]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

omit [PivotalCategory C] in
/-- The lines below and above the places stand for the same object. -/
theorem endsObject_upperLine : ∀ (qs : List (TangleEnd κ × κ)),
    (∀ q ∈ qs, F q.2 = F q.1.1) →
      endsObject F (qs.map upperEnd) = endsObject F (qs.map Prod.fst)
  | [], _ => rfl
  | q :: qs, h => congrArg₂ (· ⊗ ·) (endObject_upperEnd (h q List.mem_cons_self))
      (endsObject_upperLine qs fun p hp => h p (List.mem_cons_of_mem _ hp))

omit [PivotalCategory C] in
/-- Setting the last place apart does not see the names. -/
theorem snocIso_upperLine : ∀ (qs : List (TangleEnd κ × κ)) (q : TangleEnd κ × κ)
    (hqs : ∀ p ∈ qs, F p.2 = F p.1.1) (hq : F q.2 = F q.1.1)
    (e : endsObject F (qs.map upperEnd ++ [upperEnd q]) =
      endsObject F (qs.map Prod.fst ++ [q.1])),
    (snocIso F (qs.map upperEnd) (upperEnd q)).hom ≫
        endsObject F (qs.map upperEnd) ◁ eqToHom (endObject_upperEnd hq) ≫
          eqToHom (endsObject_upperLine qs hqs) ▷ endObject F q.1 =
      eqToHom e ≫ (snocIso F (qs.map Prod.fst) q.1).hom
  | [], q, hqs, hq, e => by
    have key : ∀ {X Y : C} (hXY : X = Y) (e : X ⊗ 𝟙_ C = Y ⊗ 𝟙_ C),
        ((λ_ (X ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ X).hom) ≫ 𝟙_ C ◁ eqToHom hXY ≫
            eqToHom (rfl : 𝟙_ C = 𝟙_ C) ▷ Y =
          eqToHom e ≫ (λ_ (Y ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ Y).hom := by
      intro X Y hXY e
      subst hXY
      simp
    exact key (endObject_upperEnd hq) e
  | p :: qs, q, hqs, hq, e => by
    have ih := snocIso_upperLine qs q (fun p hp => hqs p (List.mem_cons_of_mem _ hp)) hq
    have key : ∀ {A A' L L' T S W W' : C} (hA : A = A') (hT : T = S) (hW : W = W') (hL : L = L')
        (a : L ≅ T ⊗ W) (a' : L' ≅ S ⊗ W') (e : A ⊗ L = A' ⊗ L') (e₀ : A ⊗ T = A' ⊗ S)
        (_ : a.hom ≫ T ◁ eqToHom hW ≫ eqToHom hT ▷ W' = eqToHom hL ≫ a'.hom),
        (A ◁ a.hom ≫ (α_ A T W).inv) ≫ (A ⊗ T) ◁ eqToHom hW ≫ eqToHom e₀ ▷ W' =
          eqToHom e ≫ A' ◁ a'.hom ≫ (α_ A' S W').inv := by
      intro A A' L L' T S W W' hA hT hW hL a a' e e₀ h
      subst hA hT hW hL
      simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp, id_whiskerRight,
        Category.comp_id] at h ⊢
      rw [h]
    have eL : endsObject F (qs.map upperEnd ++ [upperEnd q]) =
        endsObject F (qs.map Prod.fst ++ [q.1]) := by
      simpa using endsObject_upperLine (qs ++ [q]) (by
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hqs _ (List.mem_cons_of_mem _ hp)
        · rwa [List.mem_singleton.1 hp])
    have hc : ∀ (l : List (TangleEnd κ)) (x b : TangleEnd κ),
        (snocIso F (x :: l) b).hom =
          endObject F x ◁ (snocIso F l b).hom ≫ (α_ _ _ _).inv := fun l x b => by
      have key' : ∀ {A L T M M' : C} (a : L ≅ T ⊗ M) (m : M ≅ M'),
          ((whiskerLeftIso A a ≪≫ (α_ A T M).symm) ≪≫ whiskerLeftIso (A ⊗ T) m).hom =
            A ◁ (a ≪≫ whiskerLeftIso T m).hom ≫ (α_ A T M').inv := by
        intro A L T M M' a m
        simp
      exact key' _ _
    show (snocIso F (upperEnd p :: qs.map upperEnd) (upperEnd q)).hom ≫ _ = _ ≫
      (snocIso F (p.1 :: qs.map Prod.fst) q.1).hom
    rw [hc, hc]
    exact key (endObject_upperEnd (hqs p List.mem_cons_self))
      (endsObject_upperLine qs fun p hp => hqs p (List.mem_cons_of_mem _ hp))
      (endObject_upperEnd hq) eL _ _ e _ (ih eL)

/-- The turns at the places. -/
def turnBlocks (qs : List (TangleEnd κ × κ)) (h : ∀ q ∈ qs, F q.2 = F q.1.1) : List (Block F) :=
  qs.pmap turnBlock h

/-- The trace of an endomorphism with its last place set apart. -/
theorem catTrace_rightPartialTrace_snoc {G X W : C} (sn : G ≅ X ⊗ W) (f : G ⟶ G) :
    catTrace f = catTrace (rightPartialTrace W (sn.inv ≫ f ≫ sn.hom)) := by
  rw [← catTrace_tensor_eq, catTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **A drawn endomorphism contracts, with its turns, to its trace.** -/
theorem IsDrawnBy.evaluates_closed (k : Type*) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] :
    ∀ (qs : List (TangleEnd κ × κ)) (h : ∀ q ∈ qs, F q.2 = F q.1.1)
      {g : endsObject F (qs.map Prod.fst) ⟶ endsObject F (qs.map upperEnd)} {S : List (Block F)},
      IsDrawnBy g S →
        Evaluates (S ++ turnBlocks qs h)
          (catTrace (g ≫ eqToHom (endsObject_upperLine qs h))) := by
  intro qs
  induction qs using List.reverseRecOn with
  | nil =>
    intro h g S hg
    have := (hg.drawn).evaluates k
    simp only [turnBlocks, List.pmap_nil, List.append_nil]
    have e : catTrace (g ≫ eqToHom (endsObject_upperLine [] h)) = g :=
      (catTrace_unit (C := C) _).trans (Category.comp_id _)
    rw [e]
    exact this
  | append_singleton qs q ih =>
    intro h g S hg
    have hqs : ∀ p ∈ qs, F p.2 = F p.1.1 := fun p hp => h p (List.mem_append_left _ hp)
    have hq : F q.2 = F q.1.1 := h q (List.mem_append_right _ List.mem_cons_self)
    have e₁ : qs.map Prod.fst ++ [q.1] = (qs ++ [q]).map Prod.fst := by simp
    have e₂ : (qs ++ [q]).map upperEnd = qs.map upperEnd ++ [upperEnd q] := by simp
    set g₀ := eqToHom (congrArg (endsObject F) e₁) ≫ g ≫ eqToHom (congrArg (endsObject F) e₂)
      with hg₀
    have hd : IsDrawnBy g₀ S := by
      simpa using (isDrawnBy_eqToHom e₁).comp (hg.comp (isDrawnBy_eqToHom e₂))
    have hev := ih hqs (hd.closeLast hq)
    refine .similar (Similar.of_perm ?_) ?_ (T := S ++ [turnBlock q hq] ++ turnBlocks qs hqs)
    · simp only [turnBlocks, List.pmap_append, List.pmap_cons, List.pmap_nil, List.append_assoc,
        List.singleton_append]
      exact (List.perm_append_singleton _ _).append_left S
    convert hev using 1
    have e₀ : endsObject F (qs.map upperEnd ++ [upperEnd q]) =
        endsObject F (qs.map Prod.fst ++ [q.1]) := by
      rw [← e₂, e₁]; exact endsObject_upperLine _ h
    have step : catTrace (g ≫ eqToHom (endsObject_upperLine (qs ++ [q]) h)) =
        catTrace (g₀ ≫ eqToHom e₀) := by
      rw [hg₀]
      simp only [Category.assoc, eqToHom_trans]
      rw [catTrace_comp_comm (eqToHom _)]
      simp
    rw [step, catTrace_rightPartialTrace_snoc (snocIso F (qs.map Prod.fst) q.1)]
    refine congrArg catTrace ?_
    refine Eq.trans ?_ (((rightPartialTrace_naturality (W := endObject F q.1) (𝟙 _) _
      (eqToHom (endsObject_upperLine qs hqs))).trans (Category.id_comp _)))
    refine congrArg (rightPartialTrace _) ?_
    rw [id_whiskerRight, Category.id_comp]
    simp only [Category.assoc]
    rw [snocIso_upperLine qs q hqs hq e₀]

end StringNet.Block

end Canon
