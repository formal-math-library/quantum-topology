import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Rotation

/-!
# Bending an edge through a block

An edge is bent through a block to the same morphism from either side, and two blocks are joined
to the same vector whichever of them is bent.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

/-- The turn born with left end `a`. -/
def cupEnd (F : κ → C) (a : TangleEnd κ) : 𝟙_ C ⟶ endsObject F [a, a.flip] :=
  match a with
  | (e, true) => SlicedNet.birthMap (F e, true)
  | (e, false) => SlicedNet.birthMap (F e, false)

open SlicedNet (padEnds_congr padEnds_interchange padEnds_zigzag_left padEnds_zigzag_right)

/-- A turn born to the left of an end and closed with it is straight. -/
theorem cupEnd_capEnd_left : ∀ a : TangleEnd κ,
    padEnds F [] [a] (s := []) (t := [a, a.flip]) (cupEnd F a) ≫
      padEnds F [a] [] (s := [a.flip, a]) (t := [])
        (eqToHom (congrArg (endsObject F) (by simp : [a.flip, a] = [a.flip, a.flip.flip])) ≫
          capEnd F a.flip) = 𝟙 (endsObject F [a])
  | (e, true) => by
    refine Eq.trans ?_ (SlicedNet.zigzag_right_true (F e))
    exact congrArg (fun x => padEnds F [] [(e, true)] (s := [])
      (t := [(e, true), (e, false)]) (cupEnd F (e, true)) ≫ padEnds F [(e, true)] []
        (s := [(e, false), (e, true)]) (t := []) x) (Category.id_comp _)
  | (e, false) => by
    refine Eq.trans ?_ (SlicedNet.zigzag_right_false (F e))
    exact congrArg (fun x => padEnds F [] [(e, false)] (s := [])
      (t := [(e, false), (e, true)]) (cupEnd F (e, false)) ≫ padEnds F [(e, false)] []
        (s := [(e, true), (e, false)]) (t := []) x) (Category.id_comp _)

/-- A turn born to the right of an end and closed with it is straight. -/
theorem cupEnd_capEnd_right : ∀ a : TangleEnd κ,
    padEnds F [a] [] (s := []) (t := [a.flip, a])
        (cupEnd F a.flip ≫
          eqToHom (congrArg (endsObject F) (by simp : [a.flip, a.flip.flip] = [a.flip, a]))) ≫
      padEnds F [] [a] (s := [a, a.flip]) (t := []) (capEnd F a) = 𝟙 (endsObject F [a])
  | (e, true) => by
    refine Eq.trans ?_ (SlicedNet.zigzag_left_true (F e))
    exact congrArg (fun x => padEnds F [(e, true)] [] (s := [])
      (t := [(e, false), (e, true)]) x ≫ padEnds F [] [(e, true)]
        (s := [(e, true), (e, false)]) (t := []) (capEnd F (e, true))) (Category.comp_id _)
  | (e, false) => by
    refine Eq.trans ?_ (SlicedNet.zigzag_left_false (F e))
    exact congrArg (fun x => padEnds F [(e, false)] [] (s := [])
      (t := [(e, true), (e, false)]) x ≫ padEnds F [] [(e, false)]
        (s := [(e, false), (e, true)]) (t := []) (capEnd F (e, false))) (Category.comp_id _)

omit [PivotalCategory C] in
/-- Nothing put on either side changes nothing. -/
theorem padEnds_nil_nil {s t : List (TangleEnd κ)} (f : endsObject F s ⟶ endsObject F t) :
    HEq (padEnds F [] [] f) f := by
  refine (padEnds_nil_right F [] f).trans (endsHom_heq F rfl rfl ?_)
  simp [padLeft]

namespace Block

/-- Bending is natural in the rest of the block. -/
theorem bend_comp (a : TangleEnd κ) {s t : List (TangleEnd κ)}
    (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: s)) (h : endsObject F s ⟶ endsObject F t) :
    bend a t (ψ ≫ padLeft F [a.flip] h) = bend a s ψ ≫ h := by
  have hi := padEnds_interchange (F := F) (s := [a, a.flip]) (t := []) [] [] [] (capEnd F a) h
  have hG : HEq (padEnds F [a] [] (padLeft F [a.flip] h)) (padEnds F [a, a.flip] [] h) :=
    (padEnds_congr rfl rfl (by simp) (by simp) (padEnds_nil_right F [a.flip] h).symm).trans
      ((padEnds_padEnds F [a.flip] [] [a] [] h).trans (padEnds_congr rfl rfl rfl rfl HEq.rfl))
  simp only [bend, Category.assoc]
  erw [padEnds_comp, Category.assoc]
  congr 1
  have hc {r r' : List (TangleEnd κ)} (e : r = r') : HEq
      (padEnds F [] r (s := [a, a.flip]) (t := []) (capEnd F a))
      (padEnds F [] r' (s := [a, a.flip]) (t := []) (capEnd F a)) :=
    padEnds_congr rfl e rfl rfl HEq.rfl
  refine eq_of_heq ?_
  refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
  refine HEq.trans ?_ (endsComp_heq F (by simp) (by simp) (by simp) (hc (by simp))
    (HEq.trans ((eqToHom_comp_heq
      (padEnds F ([] ++ ([] ++ [])) [] h) (congrArg (endsObject F)
        (by simp : [] ++ ([] ++ ([] ++ (s ++ []))) = [] ++ ([] ++ []) ++ (s ++ [])))))
            (padEnds_nil_nil h)))
  refine HEq.trans ?_ (heq_of_eq hi).symm
  refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
  refine endsComp_heq F (by simp) (by simp) (by simp) (hG.trans
      (padEnds_congr rfl rfl rfl rfl HEq.rfl))
    ((eqToHom_comp_heq ..).trans ?_)
  exact HEq.trans (HEq.trans (hc (by simp)) (comp_eqToHom_heq ..).symm) (eqToHom_comp_heq ..).symm

/-- Bending from the other side is natural in the rest of the block. -/
theorem bendLast_comp (a : TangleEnd κ) {s t : List (TangleEnd κ)}
    (ψ : 𝟙_ C ⟶ endsObject F (s ++ [a])) (h : endsObject F s ⟶ endsObject F t) :
    bendLast a t (ψ ≫ padRight F h [a]) = bendLast a s ψ ≫ h := by
  have hi := padEnds_interchange (F := F) (s' := [a, a.flip]) (t' := []) [] [] [] h (capEnd F a)
  have hG : HEq (padEnds F [] [a.flip] (padRight F h [a]))
      (padEnds F [] ([] ++ ([a, a.flip] ++ [])) h) :=
    (padEnds_congr rfl rfl rfl rfl (heq_of_eq (padEnds_nil_left F [a] h).symm)).trans
      ((padEnds_padEnds F [] [a] [] [a.flip] h).trans (padEnds_congr rfl rfl rfl rfl HEq.rfl))
  have hc {l l' : List (TangleEnd κ)} (e : l = l') : HEq
      (padEnds F l [] (s := [a, a.flip]) (t := []) (capEnd F a))
      (padEnds F l' [] (s := [a, a.flip]) (t := []) (capEnd F a)) :=
    padEnds_congr e rfl rfl rfl HEq.rfl
  simp only [bendLast, Category.assoc]
  erw [padEnds_comp, Category.assoc]
  congr 1
  refine eq_of_heq ?_
  refine HEq.trans (endsComp_heq F (g' := eqToHom (congrArg (endsObject F)
    (by simp : [] ++ (t ++ ([] ++ ([a, a.flip] ++ []))) = [] ++ (t ++ []) ++ ([a, a.flip] ++ []))) ≫
      padEnds F ([] ++ (t ++ [])) [] (s := [a, a.flip]) (t := []) (capEnd F a))
    (by simp) (by simp) (by simp) hG
    ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans
      ((hc (by simp : t = [] ++ (t ++ []))).trans (eqToHom_comp_heq ..).symm)))) ?_
  refine (heq_of_eq hi).trans ((eqToHom_comp_heq ..).trans
      (HEq.trans ?_ (eqToHom_comp_heq ..).symm))
  refine endsComp_heq F (by simp) (by simp) (by simp) (hc (by simp)) ?_
  exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans
    ((padEnds_nil_nil h).trans (eqToHom_comp_heq ..).symm))

/-- The turn born with left end `a.flip`, read with `a` on the right. -/
def flipCup (F : κ → C) (a : TangleEnd κ) : 𝟙_ C ⟶ endsObject F [a.flip, a] :=
  cupEnd F a.flip ≫ eqToHom (congrArg (endsObject F)
      (by simp : [a.flip, a.flip.flip] = [a.flip, a]))

/-- A block is a turn with the rest of it bent on. -/
theorem eq_flipCup_comp_bend (a : TangleEnd κ) {w : List (TangleEnd κ)}
    (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: w)) :
    ψ = flipCup F a ≫ padLeft F [a.flip] (bend a w ψ) := by
  have hz := padEnds_zigzag_right (F := F) (a := a.flip) (b := a) [] w (flipCup F a)
      (capEnd F a) (by
    obtain ⟨e, _ | _⟩ := a
    · refine Eq.trans ?_ (cupEnd_capEnd_left (F := F) (e, true))
      exact congrArg₂ (fun x y => padEnds F [] [(e, true)] (s := [])
          (t := [(e, true), (e, false)]) x ≫
        padEnds F [(e, true)] [] (s := [(e, false), (e, true)]) (t := []) y)
        (Category.comp_id _) (Category.id_comp _).symm
    · refine Eq.trans ?_ (cupEnd_capEnd_left (F := F) (e, false))
      exact congrArg₂ (fun x y => padEnds F [] [(e, false)] (s := [])
          (t := [(e, false), (e, true)]) x ≫
        padEnds F [(e, false)] [] (s := [(e, true), (e, false)]) (t := []) y)
        (Category.comp_id _) (Category.id_comp _).symm)
  have hi := padEnds_interchange (F := F) (s := []) (s' := []) [] [] [] (flipCup F a) ψ
  refine eq_of_heq (HEq.symm ?_)
  have h₁ : HEq (padLeft F [a.flip] (padEnds F [a] [] (s := []) (t := a.flip :: w) ψ))
      (padEnds F [a.flip, a] [] (s := []) (t := a.flip :: w) ψ) :=
    (padEnds_nil_right F [a.flip] _).symm.trans ((padEnds_padEnds F (s := []) (t := a.flip :: w) [a]
        [] [a.flip] [] ψ).trans
      (padEnds_congr rfl rfl rfl rfl HEq.rfl))
  have h₂ : HEq (padLeft F [a.flip] (padEnds F [] w (s := [a, a.flip]) (t := []) (capEnd F a)))
      (padEnds F [a.flip] w (s := [a, a.flip]) (t := []) (capEnd F a)) :=
    (padEnds_nil_right F [a.flip] _).symm.trans ((padEnds_padEnds F [] w [a.flip] [] _).trans
      (padEnds_congr rfl (by simp) rfl rfl HEq.rfl))
  rw [bend, padLeft_comp, padLeft_comp]
  have he {x y : List (TangleEnd κ)} (e : x = y) :
      padLeft F [a.flip] (eqToHom (congrArg (endsObject F) e)) =
        eqToHom (congrArg (endsObject F) (congrArg ([a.flip] ++ ·) e)) := by
    subst e; simp [padLeft]; rfl
  rw [he (by simp)]
  -- rearrange to the two slices of the interchange
  refine HEq.trans (endsComp_heq F (s' := [] ++ ([] ++ ([] ++ ([] ++ []))))
    (u' := [a.flip] ++ ([] ++ w))
    (g' := (eqToHom (congrArg (endsObject F) (by simp)) ≫
      padEnds F ([] ++ ([a.flip, a] ++ [])) [] (s := []) (t := a.flip :: w) ψ) ≫
      eqToHom (congrArg (endsObject F) (by simp : [] ++ ([a.flip, a] ++ []) ++ (a.flip :: w ++ []) =
        [a.flip] ++ ([a, a.flip] ++ w))) ≫
      padEnds F [a.flip] w (s := [a, a.flip]) (t := []) (capEnd F a))
    (f' := padEnds F [] ([] ++ ([] ++ [])) (s := []) (t := [a.flip, a]) (flipCup F a))
    rfl rfl (by simp) (padEnds_nil_nil _).symm ?_) ?_
  · exact endsComp_heq F (by simp) (by simp) (by simp) (h₁.trans ((eqToHom_comp_heq ..).symm))
      ((eqToHom_comp_heq ..).trans (h₂.trans (eqToHom_comp_heq ..).symm))
  · simp only [Category.assoc]
    rw [reassoc_of% hi]
    simp only [eqToHom_trans_assoc]
    refine (eqToHom_comp_heq ..).trans ?_
    refine HEq.trans (endsComp_heq F (s' := []) (t' := a.flip :: w)
      (u' := a.flip :: w) (g' := 𝟙 (endsObject F (a.flip :: w)))
      (by simp) (by simp) (by simp) (padEnds_nil_nil (s := []) ψ) ?_)
          (heq_of_eq (Category.comp_id ψ))
    refine (eqToHom_comp_heq ..).trans ?_
    refine HEq.trans (endsComp_heq F
      (f' := padEnds F [] ([a.flip] ++ w) (s := []) (t := [a.flip, a]) (flipCup F a))
      (g' := eqToHom (congrArg (endsObject F)
          (by simp : [] ++ ([a.flip, a] ++ ([a.flip] ++ w)) = ([] ++ [a.flip]) ++ ([a, a.flip] ++ w))) ≫
        padEnds F ([] ++ [a.flip]) w (s := [a, a.flip]) (t := []) (capEnd F a))
      (by simp) (by simp) (by simp)
      (padEnds_congr rfl (by simp) rfl rfl HEq.rfl)
      ((eqToHom_comp_heq ..).trans ((padEnds_congr (by simp) rfl rfl rfl HEq.rfl).trans
        (eqToHom_comp_heq ..).symm))) ?_
    exact (eqToHom_comp_heq ..).symm.trans ((heq_of_eq hz).trans
      (SlicedNet.id_heq_eqToHom (by simp) (by simp) _).symm)

/-- The rotation of a turn is the turn with the other left end. -/
theorem rotateBlock_flipCup : ∀ a : TangleEnd κ,
    rotateBlock (endObject F) [a.flip] [a] (flipCup F a) = cupEnd F a
  | (e, true) => by
    show rotateHom ((SlicedNet.birthMap (F e, false) ≫ 𝟙 _) ≫
        ((tensorListAppendIso (endObject F) [(e, false)] [(e, true)]).hom)) ≫
      (tensorListAppendIso (endObject F) [(e, true)] [(e, false)]).inv = _
    have h : (SlicedNet.birthMap (F e, false) ≫ 𝟙 _) ≫
        (tensorListAppendIso (endObject F) [(e, false)] [(e, true)]).hom =
        pivotalCoevaluation (F e) ≫ ((F e)ᘁ : C) ◁ (ρ_ (F e)).inv ≫
          (ρ_ ((F e)ᘁ : C)).inv ▷ (F e ⊗ 𝟙_ C) := by
      simp [SlicedNet.birthMap, endObject, signedObject]
      monoidal
    have h₂ : rotateHom (pivotalCoevaluation (F e) ≫ ((F e)ᘁ : C) ◁ (ρ_ (F e)).inv ≫
        (ρ_ ((F e)ᘁ : C)).inv ▷ (F e ⊗ 𝟙_ C)) =
        (η_ (F e) (F e)ᘁ ≫ (ρ_ (F e)).inv ▷ ((F e)ᘁ : C)) ≫
          (F e ⊗ 𝟙_ C) ◁ (ρ_ ((F e)ᘁ : C)).inv := by
      rw [← Category.assoc, rotateHom_comp_whiskerRight, rotateHom_comp_whiskerLeft,
        rotateHom_pivotalCoevaluation]
    refine (congrArg (fun x => rotateHom x ≫ _) h).trans ((congrArg (· ≫ _) h₂).trans ?_)
    simp [cupEnd, SlicedNet.birthMap, endObject, signedObject]
    monoidal
  | (e, false) => by
    show rotateHom ((SlicedNet.birthMap (F e, true) ≫ 𝟙 _) ≫
        ((tensorListAppendIso (endObject F) [(e, true)] [(e, false)]).hom)) ≫
      (tensorListAppendIso (endObject F) [(e, false)] [(e, true)]).inv = _
    have h : (SlicedNet.birthMap (F e, true) ≫ 𝟙 _) ≫
        (tensorListAppendIso (endObject F) [(e, true)] [(e, false)]).hom =
        η_ (F e) (F e)ᘁ ≫ F e ◁ (ρ_ ((F e)ᘁ : C)).inv ≫
          (ρ_ (F e)).inv ▷ (((F e)ᘁ : C) ⊗ 𝟙_ C) := by
      simp [SlicedNet.birthMap, endObject, signedObject]
      monoidal
    have h₂ : rotateHom (η_ (F e) (F e)ᘁ ≫ F e ◁ (ρ_ ((F e)ᘁ : C)).inv ≫
        (ρ_ (F e)).inv ▷ (((F e)ᘁ : C) ⊗ 𝟙_ C)) =
        (pivotalCoevaluation (F e) ≫ (ρ_ ((F e)ᘁ : C)).inv ▷ F e) ≫
          (((F e)ᘁ : C) ⊗ 𝟙_ C) ◁ (ρ_ (F e)).inv := by
      rw [← Category.assoc, rotateHom_comp_whiskerRight, rotateHom_comp_whiskerLeft,
        rotateHom_coevaluation]
    refine (congrArg (fun x => rotateHom x ≫ _) h).trans ((congrArg (· ≫ _) h₂).trans ?_)
    simp [cupEnd, SlicedNet.birthMap, endObject, signedObject]
    monoidal

/-- An edge is bent through a block to one morphism from either side. -/
theorem bendLast_rotateBlock (a : TangleEnd κ) {w : List (TangleEnd κ)}
    (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: w)) :
    HEq (bendLast a.flip w (rotateBlock (endObject F) [a.flip] w ψ)) (bend a w ψ) := by
  have hone : HEq (bendLast a.flip [a] (cupEnd F a)) (𝟙 (endsObject F [a])) := by
    obtain ⟨e, _ | _⟩ := a
    · refine HEq.trans ?_ (heq_of_eq (cupEnd_capEnd_left (F := F) (e, false)))
      refine heq_of_eq ?_
      show padEnds F [] [(e, false)] (s := []) (t := [(e, false), (e, true)])
          (cupEnd F (e, false)) ≫
        eqToHom rfl ≫ padEnds F [(e, false)] [] (s := [(e, true), (e, false)]) (t := [])
          (capEnd F (e, true)) ≫ eqToHom rfl = _
      simp only [eqToHom_refl, Category.id_comp]
      exact congrArg₂ (· ≫ ·) rfl ((Category.comp_id _).trans
        (congrArg _ (Category.id_comp _).symm))
    · refine HEq.trans ?_ (heq_of_eq (cupEnd_capEnd_left (F := F) (e, true)))
      refine heq_of_eq ?_
      show padEnds F [] [(e, true)] (s := []) (t := [(e, true), (e, false)]) (cupEnd F (e, true)) ≫
        eqToHom rfl ≫ padEnds F [(e, true)] [] (s := [(e, false), (e, true)]) (t := [])
          (capEnd F (e, false)) ≫ eqToHom rfl = _
      simp only [eqToHom_refl, Category.id_comp]
      exact congrArg₂ (· ≫ ·) rfl ((Category.comp_id _).trans
        (congrArg _ (Category.id_comp _).symm))
  conv_lhs => rw [eq_flipCup_comp_bend a ψ]
  erw [rotateBlock_comp_padLeft]
  erw [rotateBlock_flipCup, bendLast_comp (s := [a])]
  exact (endsComp_heq F (by simp) rfl rfl hone HEq.rfl).trans (heq_of_eq (Category.id_comp _))

/-- Two blocks are joined to one vector whichever of them is bent through the other. -/
theorem comp_bend_eq_comp_bendLast (a : TangleEnd κ) {u w : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (u ++ [a])) (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: w)) :
    HEq (φ ≫ padLeft F u (bend a w ψ)) (ψ ≫ padRight F (bendLast a u φ) w) := by
  have hi := padEnds_interchange (F := F) (s := []) (s' := []) [] [] [] φ ψ
  let P := padEnds F u w (s := [a, a.flip]) (t := []) (capEnd F a)
  have hl : HEq (φ ≫ padLeft F u (bend a w ψ))
      (φ ≫ eqToHom (congrArg (endsObject F) (by simp : u ++ [a] = u ++ [a] ++ ([] ++ []))) ≫
        padEnds F (u ++ [a]) [] (s := []) (t := a.flip :: w) ψ ≫
        eqToHom (congrArg (endsObject F)
          (by simp : u ++ [a] ++ (a.flip :: w ++ []) = u ++ ([a, a.flip] ++ w))) ≫ P) := by
    refine endsComp_heq F (s := []) (s' := []) rfl rfl (by simp) HEq.rfl ?_
    refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
    refine (padEnds_nil_right F u (bend a w ψ)).symm.trans ?_
    simp only [bend]
    erw [padEnds_comp, padEnds_comp]
    refine endsComp_heq F (by simp) (by simp) (by simp)
      ((padEnds_padEnds F (s := []) (t := a.flip :: w) [a] [] u [] ψ).trans
        (padEnds_congr rfl rfl rfl rfl HEq.rfl)) ?_
    erw [padEnds_eqToHom F u [] (s := [a] ++ (a.flip :: w ++ [])) (t := [] ++ ([a, a.flip] ++ w))
      (by simp)]
    exact (eqToHom_comp_heq ..).trans (((padEnds_padEnds F [] w u [] _).trans
      (padEnds_congr (by simp) (by simp) rfl rfl HEq.rfl)).trans (eqToHom_comp_heq ..).symm)
  have hr : HEq (ψ ≫ padRight F (bendLast a u φ) w)
      (ψ ≫ eqToHom (congrArg (endsObject F) (by simp : a.flip :: w = [] ++ ([] ++ (a.flip :: w)))) ≫
        padEnds F [] (a.flip :: w) (s := []) (t := u ++ [a]) φ ≫
        eqToHom (congrArg (endsObject F)
          (by simp : [] ++ (u ++ [a] ++ a.flip :: w) = u ++ ([a, a.flip] ++ w))) ≫ P) := by
    refine endsComp_heq F (s := []) (s' := []) rfl rfl (by simp) HEq.rfl ?_
    refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
    refine (heq_of_eq (padEnds_nil_left F w (bendLast a u φ)).symm).trans ?_
    simp only [bendLast]
    erw [padEnds_comp, padEnds_comp, padEnds_comp]
    refine endsComp_heq F (by simp) (by simp) (by simp)
      ((padEnds_padEnds F (s := []) (t := u ++ [a]) [] [a.flip] [] w φ).trans
        (padEnds_congr rfl rfl rfl rfl HEq.rfl)) ?_
    erw [padEnds_eqToHom F [] w (s := [] ++ (u ++ [a] ++ [a.flip]))
        (t := u ++ ([a, a.flip] ++ [])) (by simp),
      padEnds_eqToHom F [] w (s := u ++ ([] ++ [])) (t := u) (by simp)]
    exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans
      (((padEnds_padEnds F u [] [] w _).trans
        (padEnds_congr (by simp) (by simp) rfl rfl HEq.rfl)).trans (eqToHom_comp_heq ..).symm))
  refine hl.trans (HEq.trans ?_ hr.symm)
  simp only [← Category.assoc]
  refine endsComp_heq F (s := []) (s' := []) rfl rfl rfl ?_ HEq.rfl
  simp only [Category.assoc]
  refine HEq.trans (endsComp_heq F (s := []) (t := u ++ [a]) (s' := [] ++
      ([] ++ ([] ++ ([] ++ []))))
      (t' := [] ++ (u ++ [a] ++ ([] ++ ([] ++ []))))
      (f' := padEnds F [] ([] ++ ([] ++ [])) (s := []) (t := u ++ [a]) φ)
      (g' := eqToHom (congrArg (endsObject F) (by simp : [] ++ (u ++ [a] ++ ([] ++ ([] ++ []))) =
          [] ++ (u ++ [a] ++ []) ++ ([] ++ []))) ≫
        padEnds F ([] ++ (u ++ [a] ++ [])) [] (s := []) (t := a.flip :: w) ψ)
      (u' := [] ++ (u ++ [a] ++ []) ++ (a.flip :: w ++ []))
      (by simp) (by simp) (by simp) (padEnds_nil_nil (s := []) φ).symm
      ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans
        ((padEnds_congr (by simp) rfl rfl rfl HEq.rfl).trans (eqToHom_comp_heq ..).symm)))) ?_
  refine (heq_of_eq hi).trans ((eqToHom_comp_heq ..).trans ?_)
  refine endsComp_heq F (s' := []) (t' := a.flip :: w) (u' := u ++ ([a, a.flip] ++ w))
    (by simp) (by simp) (by simp) (padEnds_nil_nil (s := []) ψ) ?_
  refine (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans ?_)
  exact (padEnds_congr rfl (by simp : [] ++ (a.flip :: w ++ []) = a.flip :: w) rfl rfl
    HEq.rfl).trans ((comp_eqToHom_heq ..).symm.trans (eqToHom_comp_heq ..).symm)

end Block

end Canon.StringNet
