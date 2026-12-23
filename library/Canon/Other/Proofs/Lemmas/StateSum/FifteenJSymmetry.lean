import Canon.Other.Proofs.Lemmas.Category.Ribbon.StrandRotation
import Canon.Other.Proofs.QuantumInvariant.StateSum.CraneYetter

/-!
# The 4-simplex networks under transpositions of consecutive vertices

Exchanging two consecutive vertices of a labelled 4-simplex reverses its orientation, dualises
the labels of the three triangles through both vertices and turns the maps of the three
tetrahedra through both; the value of the network is unchanged.
-/

open CategoryTheory MonoidalCategory

namespace Canon

namespace StateSum

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]
  {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}
  {n012 n013 n014 n023 n034 n123 n124 n134 n234 : C}

open TraceDualPair

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [RibbonCategory C] in
/-- A strand pulled through a map. -/
theorem braiding_passage {A B A' B' : C} (g : A ⊗ B ⟶ A' ⊗ B') (Z : C) :
    𝟙 ((A ⊗ Z) ⊗ B) ⊗≫ (β_ A Z).hom ▷ B ⊗≫ Z ◁ g ⊗≫ (β_ A' Z).inv ▷ B' ⊗≫
        𝟙 ((A' ⊗ Z) ⊗ B') =
      𝟙 ((A ⊗ Z) ⊗ B) ⊗≫ A ◁ (β_ B Z).inv ⊗≫ g ▷ Z ⊗≫ A' ◁ (β_ B' Z).hom ⊗≫
        𝟙 ((A' ⊗ Z) ⊗ B') := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (β_ B Z).inv ⊗≫ g ▷ Z ⊗≫ A' ◁ (β_ B' Z).hom ⊗≫
          ((β_ A' Z).hom ≫ (β_ A' Z).inv) ▷ B' ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ B Z).inv ⊗≫ (g ▷ Z ≫ (β_ (A' ⊗ B') Z).hom) ⊗≫
          (β_ A' Z).inv ▷ B' ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((β_ B Z).inv ≫ (β_ B Z).hom) ⊗≫ (β_ A Z).hom ▷ B ⊗≫ Z ◁ g ⊗≫
          (β_ A' Z).inv ▷ B' ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

section Pos

variable (g0123 : a023 ⊗ a012 ⟶ a123 ⊗ a013) (g0134 : a034 ⊗ a013 ⟶ a134 ⊗ a014)
  (g1234 : a134 ⊗ a123 ⟶ a234 ⊗ a124) (f0124 : a124 ⊗ a014 ⟶ a024 ⊗ a012)
  (f0234 : a234 ⊗ a024 ⟶ a034 ⊗ a023)

/-- The positive network after the first two vertices are exchanged. -/
theorem fifteenJPos_swap01 (p012 : TraceDualPair a012 n012) (p013 : TraceDualPair a013 n013)
    (p014 : TraceDualPair a014 n014) :
    fifteenJPos k g0123 g0134 g1234 f0124 f0234 =
      fifteenJNeg k g1234 (crossRight p014 p012 f0124) f0234 (crossRight' p013 p014 g0134)
        (crossRight' p012 p013 g0123) := by
  unfold fifteenJPos fifteenJNeg
  congr 1
  set Φ : (a134 ⊗ a123) ⊗ a014 ⟶ (a034 ⊗ a023) ⊗ a012 := g1234 ▷ a014 ≫
    (𝟙 ((a234 ⊗ a124) ⊗ a014) ⊗≫ a234 ◁ f0124 ⊗≫ 𝟙 ((a234 ⊗ a024) ⊗ a012)) ≫ f0234 ▷ a012
    with hΦ
  set G : (a034 ⊗ a023) ⊗ a012 ⟶ (a134 ⊗ a123) ⊗ a014 := 𝟙 ((a034 ⊗ a023) ⊗ a012) ⊗≫
    a034 ◁ g0123 ⊗≫ (β_ a034 a123).hom ▷ a013 ⊗≫ a123 ◁ g0134 ⊗≫
      (β_ a134 a123).inv ▷ a014 ⊗≫ 𝟙 ((a134 ⊗ a123) ⊗ a014) with hG
  set G' : (a034 ⊗ a023) ⊗ n014 ⟶ (a134 ⊗ a123) ⊗ n012 := 𝟙 ((a034 ⊗ a023) ⊗ n014) ⊗≫
    (β_ a034 a023).hom ▷ n014 ⊗≫ a023 ◁ crossRight' p013 p014 g0134 ⊗≫
      (β_ a134 a023).inv ▷ n013 ⊗≫ a134 ◁ crossRight' p012 p013 g0123 ⊗≫
        𝟙 ((a134 ⊗ a123) ⊗ n012) with hG'
  have hRG : crossRight p014.symm p012.symm G' = G := by
    rw [hG', crossRight_passage p014.symm p013.symm p012.symm, crossRight_crossRight',
      crossRight_crossRight']
  have hRΦ : crossRight p014 p012 Φ = g1234 ▷ n012 ≫ (𝟙 ((a234 ⊗ a124) ⊗ n012) ⊗≫
      a234 ◁ crossRight p014 p012 f0124 ⊗≫ 𝟙 ((a234 ⊗ a024) ⊗ n014)) ≫ f0234 ▷ n014 := by
    rw [hΦ, crossRight_whiskerRight_comp, crossRight_comp_whiskerRight, crossRight_whiskerLeft]
  trans catTrace (G ≫ Φ)
  · trans catTrace (((α_ a034 a023 a012).inv ≫ G) ≫ Φ ≫ (α_ a034 a023 a012).hom)
    · congr 1; simp only [hG, hΦ]; monoidal
    · rw [catTrace_comp_comm, Category.assoc, Iso.hom_inv_id_assoc, catTrace_comp_comm]
  rw [← hRG, catTrace_crossRight_comp, hRΦ]
  symm
  rw [catTrace_comp_comm G']
  trans catTrace (((α_ a134 a123 n012).inv ≫ g1234 ▷ n012 ≫ (𝟙 ((a234 ⊗ a124) ⊗ n012) ⊗≫
      a234 ◁ crossRight p014 p012 f0124 ⊗≫ 𝟙 ((a234 ⊗ a024) ⊗ n014)) ≫ f0234 ▷ n014) ≫
        G' ≫ (α_ a134 a123 n012).hom)
  · congr 1; simp only [hG']; monoidal
  · rw [catTrace_comp_comm, Category.assoc, Iso.hom_inv_id_assoc, catTrace_comp_comm]

/-- The positive network after the second and third vertices are exchanged. -/
theorem fifteenJPos_swap12 (p012 : TraceDualPair a012 n012) (p123 : TraceDualPair a123 n123)
    (p124 : TraceDualPair a124 n124) :
    fifteenJPos k g0123 g0134 g1234 f0124 f0234 =
      fifteenJNeg k g0134 (unrotate p012.symm p124.symm f0124) (crossRight' p123 p124 g1234) f0234
        (rotate p012 p123 g0123) := by
  unfold fifteenJPos fifteenJNeg
  congr 1
  set h := g0123 ≫ (β_ a013 a123).inv with hh
  set W : (a034 ⊗ a023) ⊗ a012 ⟶ (a034 ⊗ a013) ⊗ a123 :=
    𝟙 ((a034 ⊗ a023) ⊗ a012) ⊗≫ a034 ◁ h ⊗≫ 𝟙 ((a034 ⊗ a013) ⊗ a123) with hW
  set A : (a134 ⊗ a014) ⊗ a123 ⟶ (a234 ⊗ a024) ⊗ a012 := 𝟙 ((a134 ⊗ a014) ⊗ a123) ⊗≫
    a134 ◁ (β_ a014 a123).hom ⊗≫ g1234 ▷ a014 ⊗≫ a234 ◁ f0124 ⊗≫
      𝟙 ((a234 ⊗ a024) ⊗ a012) with hA
  set A' : (a134 ⊗ a014) ⊗ n012 ⟶ (a234 ⊗ a024) ⊗ n123 := 𝟙 ((a134 ⊗ a014) ⊗ n012) ⊗≫
    a134 ◁ unrotate p012.symm p124.symm f0124 ⊗≫ crossRight' p123 p124 g1234 ▷ a024 ⊗≫
      a234 ◁ (β_ a024 n123).inv ⊗≫ 𝟙 ((a234 ⊗ a024) ⊗ n123) with hA'
  have hRA : crossRight p012.symm p123.symm A' = A := by
    have e : A' ≫ (β_ (a234 ⊗ a024) n123).hom = 𝟙 ((a134 ⊗ a014) ⊗ n012) ⊗≫
        a134 ◁ unrotate p012.symm p124.symm f0124 ⊗≫
          (crossRight' p123 p124 g1234 ≫ (β_ a234 n123).hom) ▷ a024 ⊗≫
            𝟙 (n123 ⊗ a234 ⊗ a024) := by
      rw [BraidedCategory.braiding_tensor_left_hom, hA']
      calc
        _ = 𝟙 _ ⊗≫ a134 ◁ unrotate p012.symm p124.symm f0124 ⊗≫
              crossRight' p123 p124 g1234 ▷ a024 ⊗≫
                a234 ◁ ((β_ a024 n123).inv ≫ (β_ a024 n123).hom) ⊗≫
                  (β_ a234 n123).hom ▷ a024 ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [Iso.inv_hom_id]; monoidal
    rw [crossRight, e, rotate_row p012.symm p124.symm p123.symm, rotate_unrotate, hA]
    calc
      _ = 𝟙 _ ⊗≫ a134 ◁ (β_ a014 a123).hom ⊗≫
            crossRight p124.symm p123.symm (crossRight' p123 p124 g1234) ▷ a014 ⊗≫
              a234 ◁ f0124 ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_hom, crossRight]; monoidal
      _ = _ := by rw [crossRight_crossRight']
  have hRh : crossRight p012 p123 h = (β_ a023 n123).hom ≫ rotate p012 p123 g0123 := by
    simp [crossRight, hh]
  trans catTrace (A ≫ f0234 ▷ a012 ≫ W ≫ g0134 ▷ a123)
  · trans catTrace (((α_ a034 a023 a012).inv ≫ W ≫ g0134 ▷ a123) ≫
      A ≫ f0234 ▷ a012 ≫ (α_ a034 a023 a012).hom)
    · congr 1
      calc
        _ = 𝟙 _ ⊗≫ a034 ◁ g0123 ⊗≫ (𝟙 ((a034 ⊗ a123) ⊗ a013) ⊗≫ (β_ a034 a123).hom ▷ a013 ⊗≫
              a123 ◁ g0134 ⊗≫ (β_ a134 a123).inv ▷ a014 ⊗≫ 𝟙 ((a134 ⊗ a123) ⊗ a014)) ⊗≫
                g1234 ▷ a014 ⊗≫ a234 ◁ f0124 ⊗≫ f0234 ▷ a012 ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [braiding_passage]; simp only [hW, hA, hh]; monoidal
    · rw [catTrace_comp_comm]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← hRA, catTrace_crossRight_comp, crossRight_whiskerRight_comp,
    crossRight_comp_whiskerRight, hW, crossRight_whiskerLeft, hRh]
  symm
  trans catTrace (((α_ a034 a013 n012).inv ≫ g0134 ▷ n012) ≫ A' ≫ f0234 ▷ n123 ≫
    (𝟙 ((a034 ⊗ a023) ⊗ n123) ⊗≫ a034 ◁ ((β_ a023 n123).hom ≫ rotate p012 p123 g0123) ⊗≫
      𝟙 ((a034 ⊗ a013) ⊗ n012)) ≫ (α_ a034 a013 n012).hom)
  · congr 1
    calc
      _ = 𝟙 _ ⊗≫ g0134 ▷ n012 ⊗≫ a134 ◁ unrotate p012.symm p124.symm f0124 ⊗≫
            crossRight' p123 p124 g1234 ▷ a024 ⊗≫ (𝟙 ((a234 ⊗ n123) ⊗ a024) ⊗≫
              (β_ a234 n123).hom ▷ a024 ⊗≫ n123 ◁ f0234 ⊗≫ (β_ a034 n123).inv ▷ a023 ⊗≫
                𝟙 ((a034 ⊗ n123) ⊗ a023)) ⊗≫ a034 ◁ rotate p012 p123 g0123 ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [braiding_passage]; simp only [hA']; monoidal
  · rw [catTrace_comp_comm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The positive network after the third and fourth vertices are exchanged. -/
theorem fifteenJPos_swap23 (p023 : TraceDualPair a023 n023) (p123 : TraceDualPair a123 n123)
    (p234 : TraceDualPair a234 n234) :
    fifteenJPos k g0123 g0134 g1234 f0124 f0234 =
      fifteenJNeg k (unrotate p023.symm p234.symm f0234) g0134 (rotate p123 p234 g1234) f0124
        (crossLeft p023 p123 g0123) := by
  unfold fifteenJPos fifteenJNeg
  congr 1
  set h := g0123 ≫ (β_ a013 a123).inv with hh
  set S := unrotate p123.symm p023.symm h with hS
  set g5 := unrotate p023.symm p234.symm f0234 with hg5
  set H : (a134 ⊗ a014) ⊗ a123 ⟶ a234 ⊗ (a024 ⊗ a012) :=
    (𝟙 ((a134 ⊗ a014) ⊗ a123) ⊗≫ a134 ◁ (β_ a014 a123).hom ⊗≫ g1234 ▷ a014 ⊗≫
      𝟙 (a234 ⊗ (a124 ⊗ a014))) ≫ a234 ◁ f0124 with hH
  set F : (a024 ⊗ a012) ⊗ n123 ⟶ n234 ⊗ (a134 ⊗ a014) :=
    (𝟙 ((a024 ⊗ a012) ⊗ n123) ⊗≫ a024 ◁ S ⊗≫ g5 ▷ a013 ⊗≫ 𝟙 (n234 ⊗ (a034 ⊗ a013))) ≫
      n234 ◁ g0134 with hF
  have hβ : rotate p123 p123 (β_ a014 a123).hom = (β_ a014 n123).inv := by
    rw [← cancel_epi (β_ a014 n123).hom, rotate_braiding, Iso.hom_inv_id]
  have hRH : rotate p123 p234 H = (𝟙 (n234 ⊗ (a134 ⊗ a014)) ⊗≫ rotate p123 p234 g1234 ▷ a014 ⊗≫
      a124 ◁ (β_ a014 n123).inv ⊗≫ 𝟙 ((a124 ⊗ a014) ⊗ n123)) ≫ f0124 ▷ n123 := by
    rw [hH, rotate_comp_whiskerLeft, rotate_row p123 p123 p234, hβ]
  have hRF : rotate p123.symm p234.symm F = (𝟙 (a234 ⊗ (a024 ⊗ a012)) ⊗≫ f0234 ▷ a012 ⊗≫
      a034 ◁ h ⊗≫ 𝟙 ((a034 ⊗ a013) ⊗ a123)) ≫ g0134 ▷ a123 := by
    rw [hF, rotate_comp_whiskerLeft, rotate_row p123.symm p023.symm p234.symm, hS, hg5,
      rotate_unrotate, rotate_unrotate]
  trans catTrace (rotate p123.symm p234.symm F ≫ H)
  · rw [hRF]
    trans catTrace ((𝟙 (a034 ⊗ a023 ⊗ a012) ⊗≫ a034 ◁ h ⊗≫ g0134 ▷ a123) ≫ H ≫
      (𝟙 (a234 ⊗ (a024 ⊗ a012)) ⊗≫ f0234 ▷ a012 ⊗≫ 𝟙 (a034 ⊗ a023 ⊗ a012)))
    · congr 1
      calc
        _ = 𝟙 _ ⊗≫ a034 ◁ g0123 ⊗≫ (𝟙 ((a034 ⊗ a123) ⊗ a013) ⊗≫ (β_ a034 a123).hom ▷ a013 ⊗≫
              a123 ◁ g0134 ⊗≫ (β_ a134 a123).inv ▷ a014 ⊗≫ 𝟙 ((a134 ⊗ a123) ⊗ a014)) ⊗≫
                g1234 ▷ a014 ⊗≫ a234 ◁ f0124 ⊗≫ f0234 ▷ a012 ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [braiding_passage]; simp only [hH, hh]; monoidal
    · rw [← Category.assoc, catTrace_comp_comm, catTrace_comp_comm _ H]
      conv_rhs => rw [catTrace_comp_comm]
      congr 1
      monoidal
  rw [catTrace_rotate_symm_comp]
  symm
  trans catTrace ((𝟙 (a024 ⊗ n023 ⊗ a013) ⊗≫ g5 ▷ a013 ⊗≫ n234 ◁ g0134) ≫
    rotate p123 p234 H ≫ (𝟙 ((a024 ⊗ a012) ⊗ n123) ⊗≫ a024 ◁ S ⊗≫ 𝟙 (a024 ⊗ n023 ⊗ a013)))
  · congr 1
    rw [hRH]
    calc
      _ = 𝟙 _ ⊗≫ g5 ▷ a013 ⊗≫ n234 ◁ g0134 ⊗≫ rotate p123 p234 g1234 ▷ a014 ⊗≫
            (𝟙 ((a124 ⊗ n123) ⊗ a014) ⊗≫ (β_ a124 n123).hom ▷ a014 ⊗≫ n123 ◁ f0124 ⊗≫
              (β_ a024 n123).inv ▷ a012 ⊗≫ 𝟙 ((a024 ⊗ n123) ⊗ a012)) ⊗≫
                a024 ◁ crossLeft p023 p123 g0123 ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ g5 ▷ a013 ⊗≫ n234 ◁ g0134 ⊗≫ rotate p123 p234 g1234 ▷ a014 ⊗≫
            a124 ◁ (β_ a014 n123).inv ⊗≫ f0124 ▷ n123 ⊗≫
              a024 ◁ ((β_ a012 n123).hom ≫ (β_ a012 n123).inv) ⊗≫ a024 ◁ S ⊗≫ 𝟙 _ := by
        rw [braiding_passage]; simp only [crossLeft, hS, hh]; monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  · rw [← Category.assoc, catTrace_comp_comm, ← Category.assoc]
    congr 1
    simp only [hF]
    monoidal

/-- The positive network after the last two vertices are exchanged. -/
theorem fifteenJPos_swap34 (p034 : TraceDualPair a034 n034) (p134 : TraceDualPair a134 n134)
    (p234 : TraceDualPair a234 n234) :
    fifteenJPos k g0123 g0134 g1234 f0124 f0234 =
      fifteenJNeg k (crossLeft' p234 p034 f0234) g0123 (crossLeft p134 p234 g1234)
        (crossLeft p034 p134 g0134) f0124 := by
  unfold fifteenJPos fifteenJNeg
  congr 1
  set g5 := crossLeft' p234 p034 f0234 with hg5
  set U : a034 ⊗ (a023 ⊗ a012) ⟶ a234 ⊗ (a024 ⊗ a012) := a034 ◁ g0123 ≫
    (𝟙 (a034 ⊗ (a123 ⊗ a013)) ⊗≫ (β_ a034 a123).hom ▷ a013 ⊗≫ a123 ◁ g0134 ⊗≫
      (β_ a134 a123).inv ▷ a014 ⊗≫ g1234 ▷ a014 ⊗≫ 𝟙 (a234 ⊗ (a124 ⊗ a014))) ≫
        a234 ◁ f0124 with hU
  set F : n034 ⊗ (a024 ⊗ a012) ⟶ n234 ⊗ (a023 ⊗ a012) :=
    𝟙 (n034 ⊗ (a024 ⊗ a012)) ⊗≫ g5 ▷ a012 ⊗≫ 𝟙 (n234 ⊗ (a023 ⊗ a012)) with hF
  trans catTrace (crossLeft p034.symm p234.symm F ≫ U)
  · rw [hF, crossLeft_whiskerRight, hg5, crossLeft_crossLeft', catTrace_comp_comm _ U]
    congr 1
    simp only [hU]
    monoidal
  rw [catTrace_crossLeft_comp, hU, crossLeft_whiskerLeft_comp, crossLeft_comp_whiskerLeft,
    crossLeft_passage p034 p134 p234]
  congr 1
  simp only [hF]
  monoidal

end Pos

section Neg

variable (g0234 : a034 ⊗ a023 ⟶ a234 ⊗ a024) (g0124 : a024 ⊗ a012 ⟶ a124 ⊗ a014)
  (f1234 : a234 ⊗ a124 ⟶ a134 ⊗ a123) (f0134 : a134 ⊗ a014 ⟶ a034 ⊗ a013)
  (f0123 : a123 ⊗ a013 ⟶ a023 ⊗ a012)

/-- The negative network after the first two vertices are exchanged. -/
theorem fifteenJNeg_swap01 (p012 : TraceDualPair a012 n012) (p013 : TraceDualPair a013 n013)
    (p014 : TraceDualPair a014 n014) :
    fifteenJNeg k g0234 g0124 f1234 f0134 f0123 =
      fifteenJPos k (crossRight p013 p012 f0123) (crossRight p014 p013 f0134) g0234
        (crossRight' p012 p014 g0124) f1234 := by
  rw [fifteenJPos_swap01 _ _ _ _ _ p012.symm p013.symm p014.symm]
  simp

/-- The negative network after the second and third vertices are exchanged. -/
theorem fifteenJNeg_swap12 (p012 : TraceDualPair a012 n012) (p123 : TraceDualPair a123 n123)
    (p124 : TraceDualPair a124 n124) :
    fifteenJNeg k g0234 g0124 f1234 f0134 f0123 =
      fifteenJPos k (unrotate p012.symm p123.symm f0123) g0234 (crossRight p124 p123 f1234)
        (rotate p012 p124 g0124) f0134 := by
  rw [fifteenJPos_swap12 _ _ _ _ _ p012.symm p123.symm p124.symm]
  simp

/-- The negative network after the third and fourth vertices are exchanged. -/
theorem fifteenJNeg_swap23 (p023 : TraceDualPair a023 n023) (p123 : TraceDualPair a123 n123)
    (p234 : TraceDualPair a234 n234) :
    fifteenJNeg k g0234 g0124 f1234 f0134 f0123 =
      fifteenJPos k (crossLeft' p123 p023 f0123) g0124 (unrotate p123.symm p234.symm f1234) f0134
        (rotate p023 p234 g0234) := by
  rw [fifteenJPos_swap23 _ _ _ _ _ p023.symm p123.symm p234.symm]
  simp

/-- The negative network after the last two vertices are exchanged. -/
theorem fifteenJNeg_swap34 (p034 : TraceDualPair a034 n034) (p134 : TraceDualPair a134 n134)
    (p234 : TraceDualPair a234 n234) :
    fifteenJNeg k g0234 g0124 f1234 f0134 f0123 =
      fifteenJPos k g0124 (crossLeft' p134 p034 f0134) (crossLeft' p234 p134 f1234) f0123
        (crossLeft p034 p234 g0234) := by
  rw [fifteenJPos_swap34 _ _ _ _ _ p034.symm p134.symm p234.symm]
  simp

end Neg

end StateSum

end Canon
