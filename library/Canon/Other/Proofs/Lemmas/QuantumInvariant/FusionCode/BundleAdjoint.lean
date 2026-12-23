import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Circle.BlockBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.NestedPairing

/-!
# A morphism between bundles and its transpose under the pairing of states

A morphism `B` between two bundles is the vector of a block with two bundles of legs. Bending one
bundle through this block gives the transpose of `B`, and applying the transpose to a state is
adjoint to applying `B` to the paired state.

## Main results

* `Canon.StringNet.statePairing_bendBundle`: the adjunction.
* `Canon.StringNet.Block.Fills.apply_bendBundle`: the block joined along a segment applies the
  transpose to it.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.StringNet

universe w v u t

open TuraevViro (reverseEnds endsPairing)
open TuraevViro.SphereFlattening (reverseEnds_append)
open SlicedNet (padEnds_congr padEnds_interchange)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type t} {F : κ → C}

/-- The transpose slides over the nested caps. -/
theorem padRight_bendBundle_comp_capBundle (s w : List (TangleEnd κ))
    (B : endsObject F (reverseEnds w) ⟶ endsObject F (reverseEnds s)) :
    padRight F (bendBundle F s w (bundleVector F w (reverseEnds s) B)) (reverseEnds w) ≫
        capBundle F w =
      padLeft F s B ≫ capBundle F s := by
  let _ := endsPairing F s
  let _ := endsPairing F w
  rw [bendBundle_eq, capBundle, capBundle]
  simp only [bundleVector, padRight, padLeft, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  let S := endsObject F s
  let W := endsObject F w
  let S' := endsObject F (reverseEnds s)
  let W' := endsObject F (reverseEnds w)
  congr 1
  calc
    _ = 𝟙 _ ⊗≫ S ◁ η_ W' W ▷ W' ⊗≫ S ◁ B ▷ W ▷ W' ⊗≫
        ((ε_ S' S) ▷ (W ⊗ W') ≫ 𝟙_ C ◁ ε_ W' W) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ S ◁ η_ W' W ▷ W' ⊗≫ S ◁ (B ▷ (W ⊗ W') ≫ S' ◁ ε_ W' W) ⊗≫
        ε_ S' S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ (η_ W' W ▷ W' ⊗≫ W' ◁ ε_ W' W) ⊗≫ S ◁ B ⊗≫ ε_ S' S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The transpose slides over the nested caps, a word standing inside. -/
theorem padEnds_comp_capBundle_append (s w v : List (TangleEnd κ))
    (B : endsObject F (reverseEnds w) ⟶ endsObject F (reverseEnds s)) :
    HEq (padEnds F (s ++ (v ++ reverseEnds v)) [] B ≫ eqToHom (congrArg (endsObject F)
          (by simp [reverseEnds_append] : (s ++ (v ++ reverseEnds v)) ++ (reverseEnds s ++ []) =
            (s ++ v) ++ reverseEnds (s ++ v))) ≫ capBundle F (s ++ v))
      (padEnds F [] ((v ++ reverseEnds v) ++ reverseEnds w)
          (bendBundle F s w (bundleVector F w (reverseEnds s) B)) ≫
        eqToHom (congrArg (endsObject F) (by simp [reverseEnds_append] :
          [] ++ (w ++ ((v ++ reverseEnds v) ++ reverseEnds w)) =
            (w ++ v) ++ reverseEnds (w ++ v))) ≫ capBundle F (w ++ v)) := by
  set g := bendBundle F s w (bundleVector F w (reverseEnds s) B)
  have hc : ∀ x : List (TangleEnd κ), HEq (capBundle F (x ++ v))
      (padEnds F x (reverseEnds x) (t := []) (capBundle F v) ≫ capBundle F x) := fun x =>
    TuraevViro.capBundle_append F x v
  have hcore : HEq (padEnds F s [] B ≫ eqToHom (congrArg (endsObject F)
        (by simp : s ++ (reverseEnds s ++ []) = s ++ reverseEnds s)) ≫ capBundle F s)
      (padEnds F [] (reverseEnds w) g ≫ capBundle F w) := by
    refine HEq.trans (endsComp_heq F (u := []) (u' := []) (by simp) (by simp) rfl
      (padEnds_nil_right F s B) (eqToHom_comp_heq ..)) ?_
    refine (heq_of_eq (padRight_bendBundle_comp_capBundle s w B).symm).trans ?_
    rw [padEnds_nil_left]
  -- move the inner caps before the morphisms
  have hs := padEnds_interchange (F := F) (s := v ++ reverseEnds v) (t := [])
    (s' := reverseEnds w) (t' := reverseEnds s) s [] [] (capBundle F v) B
  have hw := padEnds_interchange (F := F) (s := s) (t := w)
    (s' := v ++ reverseEnds v) (t' := []) [] [] (reverseEnds w) g (capBundle F v)
  refine HEq.trans (b := padEnds F s (reverseEnds w) (t := []) (capBundle F v) ≫
    eqToHom (congrArg (endsObject F) (by simp : s ++ ([] ++ reverseEnds w) =
      s ++ (reverseEnds w ++ []))) ≫ padEnds F s [] B ≫ eqToHom (congrArg (endsObject F)
        (by simp : s ++ (reverseEnds s ++ []) = s ++ reverseEnds s)) ≫ capBundle F s) ?_ ?_
  · refine HEq.trans (endsComp_heq F (u := []) (u' := []) rfl (by simp) rfl
      (g' := padEnds F s (reverseEnds s) (t := []) (capBundle F v) ≫ capBundle F s)
      (f' := padEnds F (s ++ (v ++ reverseEnds v)) [] B ≫ eqToHom (congrArg (endsObject F)
        (by simp : (s ++ (v ++ reverseEnds v)) ++ (reverseEnds s ++ []) =
          s ++ ((v ++ reverseEnds v) ++ reverseEnds s))))
      (comp_eqToHom_heq ..).symm ((eqToHom_comp_heq ..).trans (hc s))) ?_
    erw [← Category.assoc, ← Category.assoc (padEnds F s (reverseEnds w) _),
      ← Category.assoc (padEnds F s (reverseEnds w) _ ≫ _)]
    refine endsComp_heq F (u := []) (u' := []) (by simp) (by simp) rfl ?_ (eqToHom_comp_heq ..).symm
    refine HEq.trans ?_ ((eqToHom_comp_heq ..).symm.trans ((heq_of_eq hs.symm).trans ?_))
    · refine (heq_of_eq (Category.assoc ..)).trans ?_
      refine endsComp_heq F (by simp) (by simp) (by simp)
        (padEnds_congr (by simp) rfl rfl rfl HEq.rfl) ?_
      refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
      exact (padEnds_congr rfl (by simp) rfl rfl HEq.rfl).trans (comp_eqToHom_heq ..).symm
    · refine HEq.trans ?_ (heq_of_eq (Category.assoc ..).symm)
      refine endsComp_heq F (by simp) (by simp) (by simp)
        (padEnds_congr rfl (by simp) rfl rfl HEq.rfl) ?_
      exact (eqToHom_comp_heq ..).trans ((padEnds_congr (by simp) rfl rfl rfl HEq.rfl).trans
        (eqToHom_comp_heq ..).symm)
  · refine HEq.trans (endsComp_heq F (u := []) (u' := []) rfl rfl rfl HEq.rfl
      ((eqToHom_comp_heq ..).trans hcore)) ?_
    refine HEq.trans ?_ (endsComp_heq F (u := []) (u' := []) rfl rfl rfl HEq.rfl
      ((eqToHom_comp_heq ..).trans (hc w))).symm
    refine ((heq_of_eq (Category.assoc ..).symm).trans ?_).trans (heq_of_eq (Category.assoc ..))
    refine endsComp_heq F (u := []) (u' := []) (by simp) (by simp) rfl ?_ HEq.rfl
    refine HEq.trans ?_ ((eqToHom_comp_heq ..).symm.trans ((heq_of_eq hw.symm).trans ?_))
    · refine endsComp_heq F (by simp) (by simp) (by simp)
        (padEnds_congr (by simp) rfl rfl rfl HEq.rfl) ?_
      refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
      exact HEq.trans (padEnds_congr rfl (by simp) rfl rfl HEq.rfl) (comp_eqToHom_heq ..).symm
    · refine endsComp_heq F (by simp) (by simp) (by simp)
        (padEnds_congr rfl (by simp) rfl rfl HEq.rfl) ?_
      exact (eqToHom_comp_heq ..).trans (padEnds_congr (by simp) rfl rfl rfl HEq.rfl)

/-- An event inside a joined word and its reverse, with the first part outside. -/
theorem padEnds_comp_capBundle_outer (A M p q : List (TangleEnd κ)) {x y : List (TangleEnd κ)}
    (f : endsObject F x ⟶ endsObject F y) (h : p ++ (y ++ q) = M ++ reverseEnds M) :
    HEq (padEnds F (A ++ p) (q ++ reverseEnds A) f ≫ eqToHom (congrArg (endsObject F)
        (by rw [reverseEnds_append, List.append_assoc A M, ← List.append_assoc M, ← h]; simp :
          (A ++ p) ++ (y ++ (q ++ reverseEnds A)) = (A ++ M) ++ reverseEnds (A ++ M))) ≫
        capBundle F (A ++ M))
      (padEnds F A (reverseEnds A) (t := [])
          (padEnds F p q f ≫ eqToHom (congrArg (endsObject F) h) ≫ capBundle F M) ≫
        capBundle F A) := by
  erw [padEnds_comp, padEnds_comp,
    padEnds_eqToHom F A (reverseEnds A) (s := p ++ (y ++ q)) (t := M ++ reverseEnds M) h]
  simp only [Category.assoc]
  refine endsComp_heq F (u := []) (u' := []) (by simp) (by simp) rfl
    ((padEnds_padEnds F p q A (reverseEnds A) f).symm) ?_
  exact (eqToHom_comp_heq ..).trans
    ((TuraevViro.capBundle_append F A M).trans (eqToHom_comp_heq ..).symm)

namespace Block

/-- A block joined along a segment to the block of a morphism applies the transpose to it. -/
theorem Fills.apply_bendBundle {s : List (TangleEnd κ)} (hs : s ≠ [])
    (w u v : List (TangleEnd κ)) (χ : 𝟙_ C ⟶ endsObject F (reverseEnds s ++ w))
    (φ : 𝟙_ C ⟶ endsObject F (u ++ (s ++ v))) :
    Fills [⟨_, φ⟩, ⟨_, χ⟩] (Block.apply u v φ (bendBundle F s w χ)) := by
  let φ₀ : 𝟙_ C ⟶ endsObject F (s ++ (v ++ u)) :=
    rotateBlock (endObject F) u (s ++ v) φ ≫ eqToHom (congrArg (endsObject F)
      (List.append_assoc s v u))
  let φ' : 𝟙_ C ⟶ endsObject F ((v ++ u) ++ (s ++ [])) :=
    rotateBlock (endObject F) s (v ++ u) φ₀ ≫ eqToHom (congrArg (endsObject F) (by simp))
  have hφ : IsRotation (⟨_, φ⟩ : Block F) ⟨_, φ'⟩ := by
    refine .trans (.rotate u (s ++ v) φ) ?_
    convert IsRotation.rotate (F := F) s (v ++ u) φ₀ using 1
    · exact ext' (List.append_assoc s v u) (comp_eqToHom_heq ..).symm
    · exact ext' (by simp) (comp_eqToHom_heq ..)
  have h₂ : Block.apply [] ([] ++ (v ++ u)) (rotateBlock (endObject F) (v ++ u) (s ++ []) φ' ≫
      eqToHom (congrArg (endsObject F)
        (by simp : (s ++ []) ++ (v ++ u) = [] ++ (s ++ ([] ++ (v ++ u))))))
          (bendBundle F s w χ) =
      Block.apply [] (v ++ u) (rotateBlock (endObject F) u (s ++ v) φ ≫ eqToHom
        (congrArg (endsObject F) (by simp : (s ++ v) ++ u = [] ++ (s ++ (v ++ u)))))
          (bendBundle F s w χ) := by
    simp only [φ', φ₀]
    refine ext' (by simp [Block.apply]) ?_
    refine endsComp_heq F (s := []) (s' := []) rfl (by simp) (by simp) ?_
      (padEnds_congr rfl (by simp) rfl rfl HEq.rfl)
    refine (comp_eqToHom_heq ..).trans (HEq.trans ?_ (comp_eqToHom_heq ..).symm)
    refine (rotateBlock_congr F rfl (List.append_nil s) (comp_eqToHom_heq ..)).trans ?_
    exact (heq_of_eq (rotateBlock_rotateBlock (endObject F) s (v ++ u) _)).trans
      (comp_eqToHom_heq ..)
  refine .of_similar ⟨_, .cons hφ (.cons (.refl _) .nil), .refl _⟩
    (.rotate ?_ (join_bundle (v ++ u) hs w φ' χ))
  exact ((apply_front u v φ (bendBundle F s w χ)).trans
    (h₂ ▸ (apply_front (v ++ u) [] φ' (bendBundle F s w χ)).symm)).symm

end Block

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- Applying a morphism to a segment of a state is adjoint to applying its transpose to the
reversed segment of the paired state. -/
theorem statePairing_bendBundle (u s w v : List (TangleEnd κ))
    (B : endsObject F (reverseEnds w) ⟶ endsObject F (reverseEnds s))
    (φ : 𝟙_ C ⟶ endsObject F (u ++ (s ++ v)))
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds v ++ (reverseEnds w ++ reverseEnds u))) :
    TuraevViro.statePairing F k (u ++ (s ++ v)) φ
        ((ψ ≫ padEnds F (reverseEnds v) (reverseEnds u) B) ≫
          eqToHom (congrArg (endsObject F) (by simp [reverseEnds_append] :
            reverseEnds v ++ (reverseEnds s ++ reverseEnds u) = reverseEnds (u ++ (s ++ v))))) =
      TuraevViro.statePairing F k (u ++ (w ++ v))
        (φ ≫ padEnds F u v (bendBundle F s w (bundleVector F w (reverseEnds s) B)))
        (ψ ≫ eqToHom (congrArg (endsObject F) (by simp [reverseEnds_append] :
          reverseEnds v ++ (reverseEnds w ++ reverseEnds u) = reverseEnds (u ++ (w ++ v))))) := by
  set g := bendBundle F s w (bundleVector F w (reverseEnds s) B)
  let L := u ++ (s ++ v)
  let L' := u ++ (w ++ v)
  let R := reverseEnds v ++ (reverseEnds w ++ reverseEnds u)
  rw [TuraevViro.statePairing_eq, TuraevViro.statePairing_eq]
  simp only [TuraevViro.sideBySide, Category.assoc]
  refine congrArg (fun z => endScalar k (φ ≫ z)) (eq_of_heq ?_)
  -- both morphisms slide to the same place on the caps
  let P := padEnds F (L ++ []) [] (s := []) (t := R) ψ
  have hinner := padEnds_comp_capBundle_append s w v B
  have hl := padEnds_comp_capBundle_outer u (s ++ v) (s ++ (v ++ reverseEnds v)) [] B
    (by simp [reverseEnds_append])
  have hr := padEnds_comp_capBundle_outer u (w ++ v) [] ((v ++ reverseEnds v) ++ reverseEnds w) g
    (by simp [reverseEnds_append])
  have hg : HEq (padEnds F u (v ++ R) g ≫ eqToHom (congrArg (endsObject F)
        (by simp [L', R, reverseEnds_append] : u ++ (w ++ (v ++ R)) = L' ++ reverseEnds L')) ≫
        capBundle F L')
      (padEnds F (L ++ reverseEnds v) (reverseEnds u) B ≫ eqToHom (congrArg (endsObject F)
        (by simp [L, reverseEnds_append] :
          (L ++ reverseEnds v) ++ (reverseEnds s ++ reverseEnds u) =
          L ++ reverseEnds L)) ≫ capBundle F L) := by
    have hm := endsComp_heq F (u := []) (u' := []) (by simp) rfl rfl
      (padEnds_congr (l := u) (l' := u) (r := reverseEnds u) (r' := reverseEnds u) (t := [])
        (t' := []) rfl rfl (by simp) rfl hinner.symm) (HEq.refl (capBundle F u))
    refine HEq.trans ?_ ((hr.trans hm).trans (hl.symm.trans ?_))
    · refine endsComp_heq F (u := []) (u' := []) (by simp [R]) (by simp [R]) rfl
        (padEnds_congr (by simp) (by simp [R]) rfl rfl HEq.rfl) ?_
      exact (eqToHom_comp_heq ..).trans (eqToHom_comp_heq ..).symm
    · refine endsComp_heq F (u := []) (u' := []) (by simp [L]) (by simp [L]) rfl
        (padEnds_congr (by simp [L]) (by simp) rfl rfl HEq.rfl) ?_
      exact (eqToHom_comp_heq ..).trans (eqToHom_comp_heq ..).symm
  have hi := padEnds_interchange (F := F) (s := s) (t := w) (s' := []) (t' := R) u v [] g ψ
  refine HEq.trans (b := P ≫ eqToHom (congrArg (endsObject F) (by simp [L, R] :
      (L ++ []) ++ (R ++ []) = (L ++ reverseEnds v) ++ (reverseEnds w ++ reverseEnds u))) ≫
    padEnds F (L ++ reverseEnds v) (reverseEnds u) B ≫ eqToHom (congrArg (endsObject F)
      (by simp [L, reverseEnds_append] : (L ++ reverseEnds v) ++ (reverseEnds s ++ reverseEnds u) =
        L ++ reverseEnds L)) ≫ capBundle F L) ?_ ?_
  · refine (eqToHom_comp_heq ..).trans ?_
    erw [padEnds_comp, padEnds_comp, padEnds_eqToHom F L [] (s := reverseEnds v ++
      (reverseEnds s ++ reverseEnds u)) (t := reverseEnds L) (by simp [L, reverseEnds_append])]
    simp only [Category.assoc]
    refine endsComp_heq F (u := []) (u' := []) (by simp [L]) (by simp [L, R]) rfl
      (padEnds_congr (by simp [L]) rfl rfl rfl HEq.rfl) ?_
    refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
    refine endsComp_heq F (u := []) (u' := []) (by simp [L]) (by simp [L]) rfl
      ((padEnds_padEnds F (reverseEnds v) (reverseEnds u) L [] B).trans
        (padEnds_congr rfl (by simp) rfl rfl HEq.rfl)) ?_
    exact (eqToHom_comp_heq ..).trans ((eqToHom_comp_heq ..).trans (eqToHom_comp_heq ..).symm)
  · refine HEq.trans (b := P ≫ eqToHom (congrArg (endsObject F) (by simp [L] :
      (L ++ []) ++ (R ++ []) = u ++ (s ++ (v ++ R)))) ≫ padEnds F u (v ++ R) g ≫
      eqToHom (congrArg (endsObject F) (by simp [L', R, reverseEnds_append] :
        u ++ (w ++ (v ++ R)) = L' ++ reverseEnds L')) ≫ capBundle F L') ?_ ?_
    · exact endsComp_heq F (u := []) (u' := []) rfl rfl rfl HEq.rfl
        (((eqToHom_comp_heq ..).trans hg.symm).trans (eqToHom_comp_heq ..).symm)
    rw [← Category.assoc (eqToHom _) (padEnds F u (v ++ R) g), ← Category.assoc P]
    rw [← Category.assoc (padEnds F u v g), ← Category.assoc (padEnds F u v g ≫ _)]
    refine endsComp_heq F (u := []) (u' := []) (by simp [L])
      (by simp [R, reverseEnds_append]) rfl ?_ ?_
    · refine HEq.trans ?_ ((eqToHom_comp_heq ..).symm.trans ((heq_of_eq hi.symm).trans ?_))
      · refine endsComp_heq F (by simp [L]) (by simp [L, R]) (by simp [R])
          (padEnds_congr (by simp [L]) rfl rfl rfl HEq.rfl) ?_
        refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
        exact (padEnds_congr rfl (by simp [R]) rfl rfl HEq.rfl).trans (comp_eqToHom_heq ..).symm
      · refine HEq.trans ?_ (heq_of_eq (Category.assoc ..).symm)
        refine endsComp_heq F (by simp) (by simp) (by simp [R, reverseEnds_append])
          (padEnds_congr rfl (by simp) rfl rfl HEq.rfl) ?_
        refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
        exact padEnds_congr rfl rfl rfl (by simp [R, reverseEnds_append])
          (comp_eqToHom_heq ..).symm
    · exact (eqToHom_comp_heq ..).trans (eqToHom_comp_heq ..).symm

end Canon.StringNet
