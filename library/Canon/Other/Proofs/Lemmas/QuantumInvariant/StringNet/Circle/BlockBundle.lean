import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Circle.LoopColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.Fills
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Apply
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Closing

/-!
# Blocks joined along a bundle of edges

Two blocks joined along all edges of a bundle, or one block closed on a bundle, fill the block got
by the nested evaluation of the bundle. So the block of a morphism, joined to a segment of another
block, applies that morphism to the segment.

## Main definitions

* `Canon.StringNet.capBundle`: the nested evaluation of a bundle beside the reversed bundle.
* `Canon.StringNet.bendBundle`: a bundle bent through the block that ends it.
* `Canon.StringNet.bundleVector`: a morphism as the vector of a line followed by a bundle.

## Main results

* `Canon.StringNet.Block.Fills.join_bundle`: two blocks are joined along a bundle.
* `Canon.StringNet.Block.Fills.apply_bundleVector`: the block of a morphism applies it to a segment.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.StringNet

universe v u w

open TuraevViro

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} (F : κ → C)

/-- The nested evaluation of a bundle beside the reversed bundle. -/
def capBundle (s : List (TangleEnd κ)) : endsObject F (s ++ reverseEnds s) ⟶ 𝟙_ C :=
  letI := endsPairing F s
  (tensorListAppendIso (endObject F) s (reverseEnds s)).hom ≫
    ε_ (endsObject F (reverseEnds s)) (endsObject F s)

/-- The empty bundle is closed by nothing. -/
theorem capBundle_nil : capBundle F ([] : List (TangleEnd κ)) = 𝟙 (𝟙_ C) := by
  show (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
  monoidal

/-- The evaluation of an end beside its opposite. -/
theorem capEnd_eq : ∀ a : TangleEnd κ, capEnd F a =
    letI := endPairing F a
    endObject F a ◁ (ρ_ (endObject F a.flip)).hom ≫ ε_ (endObject F a.flip) (endObject F a)
  | (_, true) => rfl
  | (_, false) => rfl

/-- The outer pair of a bundle is closed last. -/
theorem capBundle_cons (a : TangleEnd κ) (s : List (TangleEnd κ)) :
    capBundle F (a :: s) =
      eqToHom (congrArg (endsObject F) (by simp [reverseEnds] :
        (a :: s) ++ reverseEnds (a :: s) = [a] ++ ((s ++ reverseEnds s) ++ [a.flip]))) ≫
        padEnds F [a] [a.flip] (s := s ++ reverseEnds s) (t := []) (capBundle F s) ≫
          capEnd F a := by
  let := endPairing F a
  let := endsPairing F s
  set e := eqToHom (congrArg (endsObject F)
    ((List.append_assoc s (reverseEnds s) [a.flip]).symm))
  have he : eqToHom (congrArg (endsObject F) (by simp [reverseEnds] :
      (a :: s) ++ reverseEnds (a :: s) = [a] ++ ((s ++ reverseEnds s) ++ [a.flip]))) =
        endObject F a ◁ e := by
    rw [whiskerLeft_eqToHom]; rfl
  have hassoc : (tensorListAppendIso (endObject F) s (reverseEnds s ++ [a.flip])).hom ≫
      endsObject F s ◁ (tensorListAppendIso (endObject F) (reverseEnds s) [a.flip]).hom =
      e ≫ (tensorListAppendIso (endObject F) (s ++ reverseEnds s) [a.flip]).hom ≫
        (tensorListAppendIso (endObject F) s (reverseEnds s)).hom ▷ endsObject F [a.flip] ≫
          (α_ _ _ _).hom := by
    rw [← Category.assoc (tensorListAppendIso (endObject F) (s ++ reverseEnds s) [a.flip]).hom,
      tensorListAppendIso_assoc]
    simp [e]
  rw [capEnd_eq, he]
  let := @ExactPairing.tensor C _ _ (endsObject F (reverseEnds s)) (endObject F a.flip)
    (endsObject F s) (endObject F a) _ _
  show (tensorListAppendIso (endObject F) (a :: s) (reverseEnds s ++ [a.flip])).hom ≫
    (endObject F a ⊗ endsObject F s) ◁
      ((tensorListAppendIso (endObject F) (reverseEnds s) [a.flip]).hom ≫
        endsObject F (reverseEnds s) ◁ (ρ_ (endObject F a.flip)).hom) ≫
      ε_ (endsObject F (reverseEnds s) ⊗ endObject F a.flip) (endObject F a ⊗ endsObject F s) = _
  rw [ExactPairing.tensor_evaluation]
  simp only [padEnds, capBundle, tensorListAppendIso_cons, tensorListAppendIso_nil,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, tensorList_nil, tensorList_cons, endsObject, List.cons_append,
    List.nil_append]
  simp only [tensorList_cons, tensorList_nil, endsObject] at hassoc
  calc
    _ = 𝟙 (endObject F a ⊗ tensorList (endObject F) (s ++ (reverseEnds s ++ [a.flip]))) ⊗≫
        endObject F a ◁
          ((tensorListAppendIso (endObject F) s (reverseEnds s ++ [a.flip])).hom ≫
            tensorList (endObject F) s ◁
              (tensorListAppendIso (endObject F) (reverseEnds s) [a.flip]).hom ≫
            𝟙 (tensorList (endObject F) s ⊗
              (tensorList (endObject F) (reverseEnds s) ⊗ (endObject F a.flip ⊗ 𝟙_ C)))) ⊗≫
        endObject F a ◁ ε_ (tensorList (endObject F) (reverseEnds s))
          (tensorList (endObject F) s) ▷ endObject F a.flip ⊗≫
          ε_ (endObject F a.flip) (endObject F a) ⊗≫ 𝟙 (𝟙_ C) := by
      simp only [tensorList_cons, tensorList_nil]
      monoidal
    _ = _ := by
      erw [reassoc_of% hassoc]
      monoidal

omit [PivotalCategory C] in
/-- A bundle with one more edge is reversed with that edge first. -/
theorem reverseEnds_concat (s : List (TangleEnd κ)) (b : TangleEnd κ) :
    reverseEnds (s ++ [b]) = b.flip :: reverseEnds s := by
  simp [reverseEnds_eq_reverse_map]

/-- The inner pair of a bundle is closed first. -/
theorem capBundle_concat : ∀ (s : List (TangleEnd κ)) (b : TangleEnd κ),
    capBundle F (s ++ [b]) =
      eqToHom (congrArg (endsObject F) (by simp [reverseEnds_concat] :
        (s ++ [b]) ++ reverseEnds (s ++ [b]) = s ++ ([b, b.flip] ++ reverseEnds s))) ≫
        padEnds F s (reverseEnds s) (t := []) (capEnd F b) ≫ capBundle F s
  | [], b => by
    refine eq_of_heq ?_
    refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
    refine (heq_of_eq (capBundle_cons F b [])).trans ?_
    refine (eqToHom_comp_heq ..).trans ?_
    rw [capBundle_nil]
    erw [padEnds_eqToHom F [b] [b.flip] (s := []) (t := []) rfl]
    refine (eqToHom_comp_heq ..).trans ?_
    refine HEq.trans ?_ (heq_of_eq (Category.comp_id _).symm)
    exact (padEnds_nil_nil (s := [b, b.flip]) (t := []) (capEnd F b)).symm
  | a :: s, b => by
    refine eq_of_heq ?_
    refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
    refine (heq_of_eq (capBundle_cons F a (s ++ [b]))).trans ?_
    refine (eqToHom_comp_heq ..).trans ?_
    rw [capBundle_concat s b]
    erw [padEnds_comp, padEnds_comp]
    erw [padEnds_eqToHom F [a] [a.flip] (s := (s ++ [b]) ++ reverseEnds (s ++ [b]))
      (t := s ++ ([b, b.flip] ++ reverseEnds s)) (by simp [reverseEnds_concat])]
    simp only [Category.assoc]
    refine (eqToHom_comp_heq ..).trans ?_
    rw [capBundle_cons F a s]
    have hp : HEq (padEnds F [a] [a.flip] (padEnds F s (reverseEnds s) (t := []) (capEnd F b)))
        (padEnds F (a :: s) (reverseEnds (a :: s)) (t := []) (capEnd F b)) :=
      padEnds_padEnds F (t := []) s (reverseEnds s) [a] [a.flip] (capEnd F b)
    refine endsComp_heq F (u := []) (u' := []) (by simp [reverseEnds]) (by simp [reverseEnds]) rfl
      hp ?_
    exact (eqToHom_comp_heq ..).symm

/-- A bundle bent through the block that ends it. -/
def bendBundle (s w : List (TangleEnd κ)) (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds s ++ w)) :
    endsObject F s ⟶ endsObject F w :=
  eqToHom (congrArg (endsObject F) (by simp : s = s ++ ([] ++ []))) ≫
    padEnds F s [] (s := []) (t := reverseEnds s ++ w) ψ ≫
    eqToHom (congrArg (endsObject F) (by simp :
      s ++ (reverseEnds s ++ w ++ []) = [] ++ ((s ++ reverseEnds s) ++ w))) ≫
      padEnds F [] w (t := []) (capBundle F s)


/-- The last edge of a bundle is bent first. -/
theorem bendBundle_concat (s : List (TangleEnd κ)) (b : TangleEnd κ) (w : List (TangleEnd κ))
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds (s ++ [b]) ++ w)) :
    bendBundle F (s ++ [b]) w ψ =
      eqToHom (congrArg (endsObject F) (by simp : s ++ [b] = s ++ ([b] ++ []))) ≫
        padEnds F s [] (Block.bend b (reverseEnds s ++ w) (ψ ≫ eqToHom (congrArg (endsObject F)
          (by simp [reverseEnds_concat] : reverseEnds (s ++ [b]) ++ w =
            b.flip :: (reverseEnds s ++ w))))) ≫
          eqToHom (congrArg (endsObject F) (by simp :
            s ++ (reverseEnds s ++ w ++ []) = [] ++ ((s ++ reverseEnds s) ++ w))) ≫
            padEnds F [] w (t := []) (capBundle F s) := by
  refine eq_of_heq ?_
  rw [bendBundle, capBundle_concat, Block.bend]
  erw [padEnds_comp F [] w, padEnds_comp F [] w, padEnds_comp F s [], padEnds_comp F s []]
  simp only [Category.assoc]
  refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
  have hψ : HEq (padEnds F (s ++ [b]) [] (s := []) (t := reverseEnds (s ++ [b]) ++ w) ψ)
      (padEnds F s [] (padEnds F [b] [] (s := []) (t := b.flip :: (reverseEnds s ++ w))
        (ψ ≫ eqToHom (congrArg (endsObject F) (by simp [reverseEnds_concat]))))) :=
    ((padEnds_padEnds F (s := []) (t := b.flip :: (reverseEnds s ++ w)) [b] [] s [] _).trans
      (SlicedNet.padEnds_congr rfl rfl rfl (by simp [reverseEnds_concat])
        (comp_eqToHom_heq ..))).symm
  have hc : HEq (padEnds F [] w (padEnds F s (reverseEnds s) (t := []) (capEnd F b)))
      (padEnds F s [] (padEnds F [] (reverseEnds s ++ w) (t := []) (capEnd F b))) :=
    (padEnds_padEnds F (t := []) s (reverseEnds s) [] w _).trans
      ((SlicedNet.padEnds_congr (by simp) (by simp) rfl rfl HEq.rfl).trans
        (padEnds_padEnds F (t := []) [] (reverseEnds s ++ w) s [] _).symm)
  erw [padEnds_eqToHom F [] w (s := (s ++ [b]) ++ reverseEnds (s ++ [b]))
      (t := s ++ ([b, b.flip] ++ reverseEnds s)) (by simp [reverseEnds_concat]),
    padEnds_eqToHom F s [] (s := [b] ++ (b.flip :: (reverseEnds s ++ w) ++ []))
      (t := [] ++ ([b, b.flip] ++ (reverseEnds s ++ w))) (by simp)]
  refine endsComp_heq F (by simp) (by simp [reverseEnds_concat]) rfl hψ ?_
  refine (eqToHom_comp_heq ..).trans ((eqToHom_comp_heq ..).trans ?_)
  refine HEq.trans ?_ (eqToHom_comp_heq ..).symm
  refine endsComp_heq F (by simp) (by simp) rfl hc ?_
  exact (eqToHom_comp_heq ..).symm


/-- Bending a bundle, written in the tensor products. -/
theorem bendBundle_eq (r w : List (TangleEnd κ))
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds r ++ w)) :
    letI := endsPairing F r
    bendBundle F r w ψ = (ρ_ (endsObject F r)).inv ≫
      endsObject F r ◁ (ψ ≫ (tensorListAppendIso (endObject F) (reverseEnds r) w).hom) ≫
        (α_ _ _ _).inv ≫ ε_ (endsObject F (reverseEnds r)) (endsObject F r) ▷ endsObject F w ≫
          (λ_ _).hom := by
  let := endsPairing F r
  have h₁ : eqToHom (congrArg (endsObject F) (by simp : r = r ++ ([] ++ []))) ≫
      padEnds F r [] (s := []) (t := reverseEnds r ++ w) ψ ≫
        eqToHom (congrArg (endsObject F) (by simp : r ++ (reverseEnds r ++ w ++ []) =
          r ++ (reverseEnds r ++ w))) =
      (ρ_ (endsObject F r)).inv ≫ endsObject F r ◁ ψ ≫
        (tensorListAppendIso (endObject F) r (reverseEnds r ++ w)).inv := by
    refine eq_of_heq ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans ?_))
    refine (padEnds_nil_right F r (s := []) (t := reverseEnds r ++ w) ψ).trans ?_
    have h₀ : (tensorListAppendIso (endObject F) r []).hom =
        eqToHom (congrArg (endsObject F) (List.append_nil r)) ≫ (ρ_ (endsObject F r)).inv :=
      tensorListAppendIso_nil_right (endObject F) r
    show HEq ((tensorListAppendIso (endObject F) r []).hom ≫ _) _
    rw [h₀]
    erw [Category.assoc]
    exact eqToHom_comp_heq ..
  have h₂ : bendBundle F r w ψ =
      (eqToHom (congrArg (endsObject F) (by simp : r = r ++ ([] ++ []))) ≫
      padEnds F r [] (s := []) (t := reverseEnds r ++ w) ψ ≫
        eqToHom (congrArg (endsObject F) (by simp : r ++ (reverseEnds r ++ w ++ []) =
          r ++ (reverseEnds r ++ w)))) ≫
      eqToHom (congrArg (endsObject F) (List.append_assoc r (reverseEnds r) w).symm) ≫
        padRight F (t := []) (capBundle F r) w := by
    rw [bendBundle]
    erw [padEnds_nil_left]
    simp only [Category.assoc]
    erw [eqToHom_trans_assoc]
  rw [h₂, h₁]
  have ha := tensorListAppendIso_assoc (endObject F) r (reverseEnds r) w
  simp only [padRight, capBundle, tensorListAppendIso_nil, tensorList_nil, Category.assoc,
    Iso.symm_inv, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  erw [reassoc_of% ha]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc]

/-- A morphism as the vector of a line followed by a bundle. -/
def bundleVector (r t : List (TangleEnd κ))
    (g : endsObject F (reverseEnds r) ⟶ endsObject F t) : 𝟙_ C ⟶ endsObject F (t ++ r) :=
  letI := endsPairing F r
  η_ (endsObject F (reverseEnds r)) (endsObject F r) ≫ g ▷ endsObject F r ≫
    (tensorListAppendIso (endObject F) t r).inv

/-- Bending a bundle through a block applies the morphism of the line. -/
theorem bundleVector_comp_bendBundle (r t w : List (TangleEnd κ))
    (g : endsObject F (reverseEnds r) ⟶ endsObject F t)
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds r ++ w)) :
    bundleVector F r t g ≫ padLeft F t (bendBundle F r w ψ) = ψ ≫ padRight F g w := by
  let := endsPairing F r
  rw [bendBundle_eq]
  simp only [bundleVector, padLeft, padRight, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ψ (tensorListAppendIso (endObject F) (reverseEnds r) w).hom]
  set χ := ψ ≫ (tensorListAppendIso (endObject F) (reverseEnds r) w).hom
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  let R := endsObject F (reverseEnds r)
  calc
    _ = η_ R (endsObject F r) ⊗≫ (g ▷ endsObject F r ▷ 𝟙_ C ≫
        (endsObject F t ⊗ endsObject F r) ◁ χ) ⊗≫
          endsObject F t ◁ ε_ R (endsObject F r) ▷ endsObject F w ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 (𝟙_ C) ⊗≫ (η_ R (endsObject F r) ▷ 𝟙_ C ≫ (R ⊗ endsObject F r) ◁ χ) ⊗≫
        (g ▷ (endsObject F r ⊗ R ⊗ endsObject F w) ≫
          endsObject F t ◁ ((α_ _ _ _).inv ≫ ε_ R (endsObject F r) ▷ endsObject F w)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = χ ⊗≫ (η_ R (endsObject F r) ▷ R ⊗≫ R ◁ ε_ R (endsObject F r)) ▷ endsObject F w ⊗≫
        g ▷ endsObject F w := by
      rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

namespace Block

variable {F}

/-- Two opposite neighbours anywhere in a word are closed. -/
theorem Fills.close_between (u w : List (TangleEnd κ)) (a : TangleEnd κ)
    (φ : 𝟙_ C ⟶ endsObject F (u ++ ([a, a.flip] ++ w))) :
    Fills [⟨_, φ⟩] (Block.apply u w (t := []) φ (capEnd F a)) := by
  let φ₀ : 𝟙_ C ⟶ endsObject F ([a, a.flip] ++ (w ++ u)) :=
    rotateBlock (endObject F) u ([a, a.flip] ++ w) φ ≫ eqToHom (congrArg (endsObject F)
      (List.append_assoc _ w u))
  let φ₁ : 𝟙_ C ⟶ endsObject F ((w ++ u) ++ ([a, a.flip] ++ [])) :=
    rotateBlock (endObject F) [a, a.flip] (w ++ u) φ₀
  have h₁ : IsRotation (⟨_, φ⟩ : Block F) ⟨_, φ₁⟩ := by
    refine .trans (.rotate u ([a, a.flip] ++ w) φ) ?_
    convert IsRotation.rotate (F := F) [a, a.flip] (w ++ u) φ₀ using 1
    · exact ext' (List.append_assoc _ w u) (comp_eqToHom_heq ..).symm
    · rfl
  have h₂ : Block.apply [] ([] ++ (w ++ u)) (t := [])
      (rotateBlock (endObject F) (w ++ u) ([a, a.flip] ++ []) φ₁ ≫ eqToHom (congrArg (endsObject F)
        (by simp : ([a, a.flip] ++ []) ++ (w ++ u) = [] ++ ([a, a.flip] ++ ([] ++ (w ++ u))))))
          (capEnd F a) =
      Block.apply [] (w ++ u) (t := [])
        (rotateBlock (endObject F) u ([a, a.flip] ++ w) φ ≫ eqToHom (congrArg (endsObject F)
          (by simp : ([a, a.flip] ++ w) ++ u = [] ++ ([a, a.flip] ++ (w ++ u))))) (capEnd F a) := by
    simp only [φ₁, φ₀]
    erw [rotateBlock_rotateBlock, Category.assoc, eqToHom_trans]
    rfl
  refine .of_similar (Similar.of_isRotation h₁ []) (.of_step (.close (w ++ u) a φ₁ [])
    (.rotate ?_ (.refl _)))
  exact ((apply_front u w (t := []) φ (capEnd F a)).trans
    (h₂ ▸ (apply_front (w ++ u) [] (t := []) φ₁ (capEnd F a)).symm)).symm

/-- A bundle and its reversal standing together in a word are closed by the nested evaluation. -/
theorem Fills.close_bundle : ∀ (s u w : List (TangleEnd κ))
    (φ : 𝟙_ C ⟶ endsObject F (u ++ ((s ++ reverseEnds s) ++ w))),
    Fills [⟨_, φ⟩] (Block.apply u w (t := []) φ (capBundle F s))
  | [], u, w, φ => by
    have h : Block.apply u w (t := []) φ (capBundle F ([] : List (TangleEnd κ))) = ⟨_, φ⟩ := by
      refine ext' rfl (heq_of_eq ?_)
      simp only [Block.apply, capBundle_nil]
      refine (congrArg (φ ≫ ·) ?_).trans (Category.comp_id φ)
      exact (padEnds_eqToHom F u w (s := []) (t := []) rfl)
    rw [h]; exact .refl _
  | a :: s, u, w, φ => by
    let φ' : 𝟙_ C ⟶ endsObject F ((u ++ [a]) ++ ((s ++ reverseEnds s) ++ ([a.flip] ++ w))) :=
      φ ≫ eqToHom (congrArg (endsObject F) (by simp [reverseEnds]))
    let M := Block.apply (u ++ [a]) ([a.flip] ++ w) (t := []) φ' (capBundle F s)
    let ψ : 𝟙_ C ⟶ endsObject F (u ++ ([a, a.flip] ++ w)) :=
      M.vector ≫ eqToHom (congrArg (endsObject F) (by simp [M, Block.apply]))
    have hM : M = ⟨_, ψ⟩ := ext' (by simp [M, Block.apply]) (comp_eqToHom_heq ..).symm
    have hφ : (⟨_, φ'⟩ : Block F) = ⟨_, φ⟩ :=
      ext' (by simp [reverseEnds]) (comp_eqToHom_heq ..)
    have ih : Fills [(⟨_, φ⟩ : Block F)] ⟨_, ψ⟩ := hM ▸ hφ ▸ close_bundle s _ _ φ'
    have hA : Block.apply u w (t := []) ψ (capEnd F a) =
        Block.apply u w (t := []) φ (capBundle F (a :: s)) := by
      refine ext' rfl (heq_of_eq ?_)
      simp only [Block.apply, ψ, M, φ']
      rw [capBundle_cons]
      erw [padEnds_comp, padEnds_comp, padEnds_eqToHom F u w (s := (a :: s) ++ reverseEnds (a :: s))
        (t := [a] ++ ((s ++ reverseEnds s) ++ [a.flip])) (by simp [reverseEnds])]
      simp only [Category.assoc]
      refine congrArg (φ ≫ ·) (eq_of_heq ?_)
      refine endsComp_heq F rfl (by simp) rfl
        ((eqToHom_heq_id_dom _ _ _).trans (eqToHom_heq_id_dom _ _ _).symm) ?_
      refine endsComp_heq F (by simp) (by simp) rfl ?_ (eqToHom_comp_heq ..)
      exact ((padEnds_padEnds F (s := s ++ reverseEnds s) (t := []) [a] [a.flip] u w _)).symm
    rw [← hA]
    exact Fills.trans (S := []) (S' := []) ih (close_between u w a ψ)

/-- Two blocks are joined along a whole bundle. -/
theorem Fills.join_bundle (u : List (TangleEnd κ)) {s : List (TangleEnd κ)} (hs : s ≠ [])
    (w : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F (u ++ (s ++ [])))
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds s ++ w)) :
    Fills [⟨_, φ⟩, ⟨_, ψ⟩] (Block.apply u [] φ (bendBundle F s w ψ)) := by
  obtain ⟨s, b, rfl⟩ := (List.eq_nil_or_concat' s).resolve_left hs
  let φ₁ : 𝟙_ C ⟶ endsObject F ((u ++ s) ++ ([b] ++ [])) :=
    φ ≫ eqToHom (congrArg (endsObject F) (by simp))
  let ψ₁ : 𝟙_ C ⟶ endsObject F (b.flip :: (reverseEnds s ++ w)) :=
    ψ ≫ eqToHom (congrArg (endsObject F) (by simp [reverseEnds_concat]))
  let M := Block.apply (u ++ s) [] φ₁ (bend b (reverseEnds s ++ w) ψ₁)
  let χ : 𝟙_ C ⟶ endsObject F (u ++ ((s ++ reverseEnds s) ++ w)) :=
    M.vector ≫ eqToHom (congrArg (endsObject F) (by simp [M, Block.apply]))
  have hM : M = ⟨_, χ⟩ := ext' (by simp [M, Block.apply]) (comp_eqToHom_heq ..).symm
  have hφ : (⟨_, φ⟩ : Block F) = ⟨_, φ₁⟩ := ext' (by simp) (comp_eqToHom_heq ..).symm
  have hψ : (⟨_, ψ⟩ : Block F) = ⟨_, ψ₁⟩ :=
    ext' (by simp [reverseEnds_concat]) (comp_eqToHom_heq ..).symm
  have hj : Fills [(⟨_, φ⟩ : Block F), ⟨_, ψ⟩] ⟨_, χ⟩ := by
    rw [hφ, hψ, ← hM]
    exact .of_step (.join (u ++ s) b _ φ₁ ψ₁ []) (.refl _)
  have hA : Block.apply u w (t := []) χ (capBundle F s) =
      Block.apply u [] φ (bendBundle F (s ++ [b]) w ψ) := by
    refine ext' (by simp [Block.apply]) ?_
    simp only [Block.apply, bendBundle_concat]
    erw [padEnds_comp F u [], padEnds_comp F u [], padEnds_comp F u [],
      padEnds_eqToHom F u [] (s := s ++ [b]) (t := s ++ ([b] ++ [])) (by simp),
      padEnds_eqToHom F u [] (s := s ++ (reverseEnds s ++ w ++ []))
        (t := [] ++ ((s ++ reverseEnds s) ++ w)) (by simp)]
    simp only [χ, M, Block.apply, φ₁, ψ₁, Category.assoc]
    refine endsComp_heq F (s := []) (s' := []) rfl rfl (by simp) HEq.rfl ?_
    refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
    refine endsComp_heq F (by simp) (by simp) (by simp)
      ((padEnds_padEnds F s [] u [] _).trans (SlicedNet.padEnds_congr rfl rfl rfl rfl HEq.rfl)).symm
      ?_
    refine (eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm)
    exact ((padEnds_padEnds F (t := []) [] w u [] _).trans
      (SlicedNet.padEnds_congr (by simp) (by simp) rfl rfl HEq.rfl)).symm
  rw [← hA]
  exact Fills.trans (S := []) (S' := []) hj (close_bundle s u w χ)

/-- The block of a morphism joined to a segment of a block applies the morphism to the segment. -/
theorem Fills.apply_bundleVector {r : List (TangleEnd κ)} (hr : r ≠ []) (t u w : List (TangleEnd κ))
    (g : endsObject F (reverseEnds r) ⟶ endsObject F t)
    (φ : 𝟙_ C ⟶ endsObject F (u ++ (reverseEnds r ++ w))) :
    Fills [⟨_, bundleVector F r t g⟩, ⟨_, φ⟩] (Block.apply u w φ g) := by
  let φ' : 𝟙_ C ⟶ endsObject F (reverseEnds r ++ (w ++ u)) :=
    rotateBlock (endObject F) u (reverseEnds r ++ w) φ ≫
      eqToHom (congrArg (endsObject F) (List.append_assoc _ w u))
  let γ : 𝟙_ C ⟶ endsObject F (t ++ (r ++ [])) :=
    bundleVector F r t g ≫ eqToHom (congrArg (endsObject F) (by simp))
  have hφ : IsRotation (⟨_, φ⟩ : Block F) ⟨_, φ'⟩ := by
    convert IsRotation.rotate (F := F) u (reverseEnds r ++ w) φ using 1
    exact ext' (List.append_assoc _ w u).symm (comp_eqToHom_heq ..)
  have hγ : (⟨_, bundleVector F r t g⟩ : Block F) = ⟨_, γ⟩ :=
    ext' (by simp) (comp_eqToHom_heq ..).symm
  have hA : Block.apply t [] γ (bendBundle F r (w ++ u) φ') =
      Block.apply [] (w ++ u) (rotateBlock (endObject F) u (reverseEnds r ++ w) φ ≫
        eqToHom (congrArg (endsObject F)
          (by simp : (reverseEnds r ++ w) ++ u = [] ++ (reverseEnds r ++ (w ++ u))))) g := by
    refine ext' (by simp [Block.apply]) ?_
    simp only [Block.apply, γ]
    rw [padEnds_nil_left]
    refine HEq.trans ?_ (heq_of_eq (bundleVector_comp_bendBundle F r t (w ++ u) g φ'))
    refine endsComp_heq F (s := []) (s' := []) rfl (by simp) (by simp) (comp_eqToHom_heq ..) ?_
    exact padEnds_nil_right F t _
  have h := join_bundle t hr (w ++ u) γ φ'
  rw [hA] at h
  rw [hγ]
  exact .of_similar ⟨_, .cons (.refl _) (.cons hφ .nil), .refl _⟩
    (.rotate (apply_front u w φ g).symm h)

end Block

end Canon.StringNet
