import Canon.Other.Proofs.Lemmas.Category.Pivotal.PairingRotation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Bend

/-!
# Closing edges in two orders

In a spherical category a block of two opposite half-edges is closed to one scalar on either side,
and two nested edges to one morphism in either order.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

open SlicedNet (padEnds_congr padEnds_interchange)

/-- The scalar of a state of an object and its dual, with the unit factors of a line of ends. -/
theorem rotateHom_unitor_evaluation [IsSpherical C] (X : C)
    (φ : 𝟙_ C ⟶ X ⊗ (Xᘁ : C) ⊗ 𝟙_ C) :
    φ ≫ X ◁ (ρ_ (Xᘁ : C)).hom ≫ pivotalEvaluation X =
      rotateHom (φ ≫ (ρ_ X).inv ▷ ((Xᘁ : C) ⊗ 𝟙_ C)) ≫
        ((ρ_ (Xᘁ : C)).hom ⊗ₘ (ρ_ X).hom) ≫ ExactPairing.evaluation X (Xᘁ : C) := by
  rw [← Category.assoc φ, ← rotateHom_comp_evaluation, rotateHom_comp_whiskerRight,
    rotateHom_comp_whiskerLeft]
  simp [tensorHom_def]

/-- The scalar of a state of a dual and its object, with the unit factors of a line of ends. -/
theorem rotateHom_unitor_pivotalEvaluation [IsSpherical C] (X : C)
    (φ : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X ⊗ 𝟙_ C) :
    φ ≫ (Xᘁ : C) ◁ (ρ_ X).hom ≫ ExactPairing.evaluation X (Xᘁ : C) =
      rotateHom (φ ≫ (ρ_ (Xᘁ : C)).inv ▷ (X ⊗ 𝟙_ C)) ≫
        ((ρ_ X).hom ⊗ₘ (ρ_ (Xᘁ : C)).hom) ≫ pivotalEvaluation X := by
  have h := rotateHom_comp_evaluation (rotateHom (φ ≫ (Xᘁ : C) ◁ (ρ_ X).hom))
  rw [rotateHom_rotateHom] at h
  rw [← Category.assoc φ, h, rotateHom_comp_whiskerRight, rotateHom_comp_whiskerLeft]
  simp [tensorHom_def]

namespace Block

/-- A block of two opposite half-edges is closed to the same scalar on either side. -/
theorem capEnd_rotateBlock [IsSpherical C] : ∀ (a : TangleEnd κ)
    (φ : 𝟙_ C ⟶ endsObject F [a, a.flip]),
    φ ≫ capEnd F a = (rotateBlock (endObject F) [a] [a.flip] φ ≫
      eqToHom (congrArg (endsObject F) (by simp : [a.flip, a] = [a.flip, a.flip.flip]))) ≫
        capEnd F a.flip
  | (e, true), φ => by
    refine (rotateHom_unitor_evaluation (F e) φ).trans ?_
    have h₁ : φ ≫ (ρ_ (F e)).inv ▷ (((F e)ᘁ : C) ⊗ 𝟙_ C) =
        φ ≫ (tensorListAppendIso (endObject F) [(e, true)] [(e, false)]).hom := by
      simp [endObject, signedObject]
    refine (congrArg (fun x => rotateHom x ≫ _) h₁).trans ?_
    show _ = ((rotateHom (φ ≫
      (tensorListAppendIso (endObject F) [(e, true)] [(e, false)]).hom) ≫
      (tensorListAppendIso (endObject F) [(e, false)] [(e, true)]).inv) ≫ 𝟙 _) ≫
        SlicedNet.deathMap (F e, false)
    simp [SlicedNet.deathMap, endObject, signedObject, tensorHom_def]
    monoidal
  | (e, false), φ => by
    refine (rotateHom_unitor_pivotalEvaluation (F e) φ).trans ?_
    have h₁ : φ ≫ (ρ_ ((F e)ᘁ : C)).inv ▷ (F e ⊗ 𝟙_ C) =
        φ ≫ (tensorListAppendIso (endObject F) [(e, false)] [(e, true)]).hom := by
      simp [endObject, signedObject]
    refine (congrArg (fun x => rotateHom x ≫ _) h₁).trans ?_
    show _ = ((rotateHom (φ ≫
      (tensorListAppendIso (endObject F) [(e, false)] [(e, true)]).hom) ≫
      (tensorListAppendIso (endObject F) [(e, true)] [(e, false)]).inv) ≫ 𝟙 _) ≫
        SlicedNet.deathMap (F e, true)
    simp [SlicedNet.deathMap, endObject, signedObject, tensorHom_def]
    monoidal

/-- An edge bent through a block and then closed with the next one: the order does not matter. -/
theorem bend_capEnd_comm (c d : TangleEnd κ) (m : List (TangleEnd κ))
    (φ : 𝟙_ C ⟶ endsObject F (c.flip :: (m ++ [d]))) :
    padEnds F [] [d.flip] (bend c (m ++ [d]) φ) ≫
        eqToHom (congrArg (endsObject F) (by simp : [] ++ ((m ++ [d]) ++ [d.flip]) =
          m ++ ([d, d.flip] ++ []))) ≫
        padEnds F m [] (s := [d, d.flip]) (t := []) (capEnd F d) =
      eqToHom (congrArg (endsObject F)
        (by simp : [] ++ ([c] ++ [d.flip]) = [c] ++ ([d.flip] ++ []))) ≫
        padEnds F [c] [] (bendLast d (c.flip :: m) φ) ≫
        eqToHom (congrArg (endsObject F) (by simp : [c] ++ (c.flip :: m ++ []) =
          [] ++ ([c, c.flip] ++ m))) ≫
        padEnds F [] m (s := [c, c.flip]) (t := []) (capEnd F c) ≫
        eqToHom (congrArg (endsObject F) (by simp : [] ++ ([] ++ m) = m ++ ([] ++ []))) := by
  let X := padEnds F [c] [d.flip] (s := []) (t := c.flip :: (m ++ [d])) φ
  let Pc := padEnds F [] (m ++ ([d, d.flip] ++ [])) (s := [c, c.flip]) (t := []) (capEnd F c)
  let Pd := padEnds F ([] ++ ([] ++ m)) [] (s := [d, d.flip]) (t := []) (capEnd F d)
  let Qd := padEnds F ([] ++ ([c, c.flip] ++ m)) [] (s := [d, d.flip]) (t := []) (capEnd F d)
  let Qc := padEnds F [] (m ++ ([] ++ [])) (s := [c, c.flip]) (t := []) (capEnd F c)
  have hi : Pc ≫ eqToHom (congrArg (endsObject F) (by simp)) ≫ Pd =
      eqToHom (congrArg (endsObject F) (by simp)) ≫ Qd ≫
        eqToHom (congrArg (endsObject F) (by simp)) ≫ Qc ≫
          eqToHom (congrArg (endsObject F) (by simp)) :=
    padEnds_interchange (s := [c, c.flip]) (t := []) (s' := [d, d.flip]) (t' := [])
      [] m [] (capEnd F c) (capEnd F d)
  have hl : HEq (padEnds F [] [d.flip] (bend c (m ++ [d]) φ) ≫
        eqToHom (congrArg (endsObject F) (by simp : [] ++ ((m ++ [d]) ++ [d.flip]) =
          m ++ ([d, d.flip] ++ []))) ≫
        padEnds F m [] (s := [d, d.flip]) (t := []) (capEnd F d))
      (X ≫ eqToHom (congrArg (endsObject F) (by simp)) ≫ Pc ≫
        eqToHom (congrArg (endsObject F) (by simp)) ≫ Pd) := by
    rw [← Category.assoc X, ← Category.assoc (X ≫ _)]
    refine endsComp_heq F (by simp) (by simp) (by simp) ?_
      ((eqToHom_comp_heq ..).trans ((padEnds_congr (by simp) rfl rfl rfl HEq.rfl).trans
        (eqToHom_comp_heq ..).symm))
    simp only [bend]
    erw [padEnds_comp, padEnds_comp]
    simp only [Category.assoc]
    refine endsComp_heq F (by simp) (by simp) (by simp)
      ((padEnds_padEnds F (s := []) (t := c.flip :: (m ++ [d])) [c] [] [] [d.flip] φ).trans
        (padEnds_congr rfl (List.nil_append _) rfl rfl HEq.rfl)) ?_
    erw [padEnds_eqToHom F [] [d.flip] (s := [c] ++ (c.flip :: (m ++ [d]) ++ []))
      (t := [] ++ ([c, c.flip] ++ (m ++ [d]))) (by simp)]
    exact (eqToHom_comp_heq ..).trans (((padEnds_padEnds F [] (m ++ [d]) [] [d.flip] _).trans
      (padEnds_congr rfl (by simp) rfl rfl HEq.rfl)).trans (eqToHom_comp_heq ..).symm)
  have hr : HEq (padEnds F [c] [] (bendLast d (c.flip :: m) φ) ≫
        eqToHom (congrArg (endsObject F) (by simp : [c] ++ (c.flip :: m ++ []) =
          [] ++ ([c, c.flip] ++ m))) ≫
        padEnds F [] m (s := [c, c.flip]) (t := []) (capEnd F c))
      (X ≫ eqToHom (congrArg (endsObject F) (by simp)) ≫ Qd ≫
        eqToHom (congrArg (endsObject F) (by simp)) ≫ Qc) := by
    rw [← Category.assoc X, ← Category.assoc (X ≫ _)]
    refine endsComp_heq F (by simp) (by simp) (by simp) ?_
      ((eqToHom_comp_heq ..).trans ((padEnds_congr rfl (by simp) rfl rfl HEq.rfl).trans
        (eqToHom_comp_heq ..).symm))
    simp only [bendLast]
    erw [padEnds_comp, padEnds_comp, padEnds_comp]
    simp only [Category.assoc]
    refine endsComp_heq F (by simp) (by simp) (by simp)
      ((padEnds_padEnds F (s := []) (t := (c.flip :: m) ++ [d]) [] [d.flip] [c] [] φ).trans
        (padEnds_congr rfl rfl rfl rfl HEq.rfl)) ?_
    erw [padEnds_eqToHom F [c] [] (s := [] ++ ((c.flip :: m) ++ [d] ++ [d.flip]))
        (t := (c.flip :: m) ++ ([d, d.flip] ++ [])) (by simp),
      padEnds_eqToHom F [c] [] (s := (c.flip :: m) ++ ([] ++ [])) (t := c.flip :: m) (by simp)]
    exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans
      (((padEnds_padEnds F (c.flip :: m) [] [c] [] _).trans
        (padEnds_congr (by simp) rfl rfl rfl HEq.rfl)).trans (eqToHom_comp_heq ..).symm))
  rw [hi] at hl
  refine eq_of_heq (hl.trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm))
  refine HEq.trans ?_ (HEq.trans hr.symm ?_)
  · simp only [eqToHom_trans_assoc]
    simp only [← Category.assoc]
    exact comp_eqToHom_heq ..
  · simp only [← Category.assoc]
    exact (comp_eqToHom_heq ..).symm

end Block

end Canon.StringNet
