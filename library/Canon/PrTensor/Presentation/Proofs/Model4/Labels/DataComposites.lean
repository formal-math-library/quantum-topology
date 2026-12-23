import Canon.PrTensor.Presentation.Proofs.Model4.Labels.DataCells

/-!
# Composites of cell data among the constant vertices of strings of grids

The composites of cell data in a diagram of categories of strings become composites of the strict
cells: triangles and prisms are chains of length zero, composable transformations chains of length
two and horizontal composites of transformations chains of length one.

## Main definitions

* `BraidedDualizability.BrTensModel.CellLabels4.Composites.cells`: the composites of strict cells.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor GridDiagram

/-- Composites of 4-morphisms in a space of 2- to 4-morphisms are detected by an injective map
on the 1-simplices of the space of arrows. -/
theorem isComposite_four_of_injective {X : MultiSimplicialSpace.{u} 2} {a b : X.Object}
    {x y z : (Hom a b).Object} {f : (Hom x y).Object} {g : (Hom y z).Object}
    {h : (Hom x z).Object} {σ : (Hom a b).Simplices 2} {T : Type u}
    {v : (Hom a b).Simplices 1 → T} (hv : Function.Injective v) (h₂ : v (face 2 σ) = v f.1)
    (h₀ : v (face 0 σ) = v g.1) (h₁ : v (face 1 σ) = v h.1) : IsComposite f g h σ :=
  ⟨hv h₂, hv h₀, hv h₁⟩

/-- Composites of 3-morphisms in a space of 1- to 4-morphisms are detected by an injective map on
the 1-simplices of the space of arrows. -/
theorem isComposite_three_of_injective {X : MultiSimplicialSpace.{u} 3} {a b : X.Object}
    {x y z : (Hom a b).Object} {f : (Hom x y).Object} {g : (Hom y z).Object}
    {h : (Hom x z).Object} {σ : (Hom a b).Simplices 2} {T : Type u}
    {v : (Hom a b).Simplices 1 → T} (hv : Function.Injective v) (h₂ : v (face 2 σ) = v f.1)
    (h₀ : v (face 0 σ) = v g.1) (h₁ : v (face 1 σ) = v h.1) : IsComposite f g h σ :=
  ⟨hv h₂, hv h₀, hv h₁⟩

namespace GridDiagram

/-- A point of a string of length two lies on its first or its last edge. -/
theorem exists_edge_point (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋2⦌) :
    ∃ θ' : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌,
      θ = θ' ≫ SimplexCategory.δ 2 ∨ θ = θ' ≫ SimplexCategory.δ 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, θ = SimplexCategory.const ⦋0⦌ ⦋2⦌ a :=
    ⟨θ.toOrderHom 0, SimplexCategory.eq_const_of_zero θ⟩
  fin_cases a
  · exact ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, Or.inl (by ext i; fin_cases i; rfl)⟩
  · exact ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, Or.inl (by ext i; fin_cases i; rfl)⟩
  · exact ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, Or.inr (by ext i; fin_cases i; rfl)⟩

variable {G : GridDiagram.{u}} {m p q : ℕ}

/-- A morphism of strings whose restriction to an edge fixes the ends is an identity at the points
of that edge. -/
theorem FixesS.exists_eqToHom_edge {l : ℕ} {x y : G.cat m p q l} {v : x ⟶ y}
    (d : (⦋1⦌ : SimplexCategory) ⟶ ⦋l⦌) {a b : G.cat m p q 1} {w : a ⟶ b} (hw : FixesS w)
    (ha : (G.restrS m p q d).obj x = a) (hb : (G.restrS m p q d).obj y = b)
    (h : HEq ((G.restrS m p q d).map v) w) (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    ∃ e, (G.restrS m p q (θ ≫ d)).map v = eqToHom e := by
  subst ha hb
  cases eq_of_heq h
  obtain ⟨e, he⟩ := hw.exists_eqToHom θ
  have key : ∀ {F F' : G.cat m p q l ⥤ G.cat m p q 0}, F' = F →
      (∃ e, F.map v = eqToHom e) → ∃ e, F'.map v = eqToHom e := by
    rintro F _ rfl h
    exact h
  refine key (Eq.symm ((restr_comp _ _ _ _ _ _ _ _).trans ?_))
    (F := G.restrS m p q d ⋙ G.restrS m p q θ) ⟨e, he⟩
  rw [Category.id_comp]
  exact restr_congr _ (Category.id_comp _) (Category.id_comp _) rfl

end GridDiagram

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}}

namespace CellLabels4

variable (L : CellLabels4 S G)

/-- The identity transformation is the identity 4-morphism. -/
theorem fourCell_id {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N) :
    MultiSimplicialSpace.identity (L.threeCell F) = L.fourCell (𝟙 F.1) :=
  (Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
    ((arrowChain_congr rfl rfl (heq_of_eq (L.four_id F))).trans
      (((coreNerve_map_objChain_degenerate _ _ _).trans (congrArg (fun x ↦ arrowChain (𝟙 x))
        (Functor.congr_obj restr_id _))).symm))))))).symm

/-- The chain of two composable transformations. -/
def pairCell {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F F' F'' : S.Three M N}
    (η : F.1 ⟶ F'.1) (θ : F'.1 ⟶ F''.1) : (Hom (L.twoCell M) (L.twoCell N)).Simplices 2 :=
  ⟨⟨⟨⟨pairChain (L.four η) (L.four θ), isConstantAlong_chainVertex _ fun τ {_ _} f ↦
          mk₂_map_eqToHom _ _ _ ((L.four_fixesEnds η).2.2.exists_eqToHom τ)
            ((L.four_fixesEnds θ).2.2.exists_eqToHom τ) f⟩,
        (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext ((coreNerve_map_pairChain _ _ _).trans
            ((pairChain_eq_id
              ((L.three_faces F'').2.2.2.2.1.trans ((restr_restr_obj _ rfl rfl rfl _).trans
                (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                  (Subsingleton.elim _ _) _)))
              ((L.four_fixesEnds η).1 1) ((L.four_fixesEnds θ).1 1)).trans
                (coreNerve_map_objChain_pair _ _ _).symm)),
          Subtype.ext ((coreNerve_map_pairChain _ _ _).trans
            ((pairChain_eq_id
              ((L.three_faces F'').2.2.2.2.2.trans ((restr_restr_obj _ rfl rfl rfl _).trans
                (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                  (Subsingleton.elim _ _) _)))
              ((L.four_fixesEnds η).1 0) ((L.four_fixesEnds θ).1 0)).trans
                (coreNerve_map_objChain_pair _ _ _).symm))⟩⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext (Subtype.ext ((coreNerve_map_pairChain _ _ _).trans
            ((pairChain_eq_id
              ((L.three_faces F'').2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))
              ((L.four_fixesEnds η).2.1 1) ((L.four_fixesEnds θ).2.1 1)).trans
                (coreNerve_map_objChain_pair _ _ _).symm))),
          Subtype.ext (Subtype.ext ((coreNerve_map_pairChain _ _ _).trans
            ((pairChain_eq_id
              ((L.three_faces F'').2.2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))
              ((L.four_fixesEnds η).2.1 0) ((L.four_fixesEnds θ).2.1 0)).trans
                (coreNerve_map_objChain_pair _ _ _).symm)))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_pairChain _ _ _).trans
          ((pairChain_eq_id
            ((L.three_faces F'').1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            ((L.four_fixesEnds η).2.2 1) ((L.four_fixesEnds θ).2.2 1)).trans
              (coreNerve_map_objChain_pair _ _ _).symm)))),
        Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_pairChain _ _ _).trans
          ((pairChain_eq_id
            ((L.three_faces F'').2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            ((L.four_fixesEnds η).2.2 0) ((L.four_fixesEnds θ).2.2 0)).trans
              (coreNerve_map_objChain_pair _ _ _).symm))))⟩⟩

/-- Transformations compose among the constant vertices. -/
theorem exists_fourCell_comp {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    {F F' F'' : S.Three M N} (η : F.1 ⟶ F'.1) (θ : F'.1 ⟶ F''.1) :
    ∃ σ, IsComposite (L.fourCell η) (L.fourCell θ) (L.fourCell (η ≫ θ)) σ := by
  refine ⟨L.pairCell η θ, isComposite_four_of_injective (v := fun t ↦ t.1.1.1.1)
    (fun _ _ e ↦ Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext e)))) ?_ ?_ ?_⟩
  · exact (coreNerve_map_pairChain_face _ _ _).1.trans
      (arrowChain_congr (Functor.congr_obj restr_id _) (Functor.congr_obj restr_id _)
        (Functor.hcongr_hom restr_id _))
  · exact (coreNerve_map_pairChain_face _ _ _).2.1.trans
      (arrowChain_congr (Functor.congr_obj restr_id _) (Functor.congr_obj restr_id _)
        (Functor.hcongr_hom restr_id _))
  · exact (coreNerve_map_pairChain_face _ _ _).2.2.trans
      (arrowChain_congr (Functor.congr_obj restr_id _) (Functor.congr_obj restr_id _)
        ((Functor.hcongr_hom restr_id _).trans (heq_of_eq (L.four_comp η θ).symm)))

namespace Composites

variable {L} (K : L.Composites)

/-- The triangle of a composite of central algebras. -/
def oneCompCell {X Y Z : S.Obj} {C : S.One X Y} {D : S.One Y Z} {E : S.One X Z}
    (c : CentralAlg.Composite C.1 D.1 E.1) : (G.constantPoints.level 1).Simplices 2 :=
  ⟨objChain (K.oneComp c), isConstantAlong_length_zero _ rfl⟩

/-- The prism of a composite of bimodule categories along an object. -/
def twoHCompCell {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z} {CC DD : S.One X Z}
    {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1} {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1}
    {M : S.Two C₁ D₁} {N : S.Two C₂ D₂} {Q : S.Two CC DD}
    (c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1) :
    (Hom (K.oneCompCell cC) (K.oneCompCell cD)).Object :=
  ⟨⟨objChain (K.twoHComp c), isConstantAlong_length_zero _ rfl⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        ((congrArg objChain ((K.twoHComp_faces c).2.2.2.1.trans
          (restr_self_obj rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _).symm)).trans
        (coreNerve_map_objChain _ _ _).symm)),
      Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        ((congrArg objChain ((K.twoHComp_faces c).2.2.2.2.trans
          (restr_self_obj rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _).symm)).trans
        (coreNerve_map_objChain _ _ _).symm))⟩⟩

-- Nested spaces of morphisms make the unifications long.
set_option maxHeartbeats 1600000 in
/-- Diagrams induced along an object give prisms of 3- and 4-morphisms. -/
theorem exists_threeHCompCell {X Y Z : S.Obj} {C₁ D₁ : S.One X Y} {C₂ D₂ : S.One Y Z}
    {CC DD : S.One X Z} {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1}
    {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1} {M M' : S.Two C₁ D₁} {N N' : S.Two C₂ D₂}
    {Q Q' : S.Two CC DD} {c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1}
    {c' : CenteredBimod.HComposite M'.1 N'.1 cC cD Q'.1} {J : Type (u + 1)}
    [Category.{u + 1} J] {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)}
    {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)} (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j)) (h : CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃) :
    ∃ x : J → (Hom (K.twoHCompCell c) (K.twoHCompCell c')).Object,
      (∀ j, mapCell₂ (faceMap _ 2) (cell (x j)) = cell₃ (L.threeCell ⟨Φ₁.obj j, h₁ j⟩) ∧
        mapCell₂ (faceMap _ 0) (cell (x j)) = cell₃ (L.threeCell ⟨Φ₂.obj j, h₂ j⟩) ∧
        mapCell₂ (faceMap _ 1) (cell (x j)) = cell₃ (L.threeCell ⟨Φ₃.obj j, h₃ j⟩)) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ ω : (Hom (x i) (x j)).Object,
        mapCell₃ (faceMap _ 2) (cell₃ ω) =
            cell₄ (L.fourCell (F := ⟨Φ₁.obj i, h₁ i⟩) (F' := ⟨Φ₁.obj j, h₁ j⟩) (Φ₁.map s)) ∧
          mapCell₃ (faceMap _ 0) (cell₃ ω) =
            cell₄ (L.fourCell (F := ⟨Φ₂.obj i, h₂ i⟩) (F' := ⟨Φ₂.obj j, h₂ j⟩) (Φ₂.map s)) ∧
          mapCell₃ (faceMap _ 1) (cell₃ ω) =
            cell₄ (L.fourCell (F := ⟨Φ₃.obj i, h₃ i⟩) (F' := ⟨Φ₃.obj j, h₃ j⟩) (Φ₃.map s)) := by
  refine (K.exists_threeHComp h₁ h₂ h₃ h).elim fun x hxs ↦ ?_
  have hx := hxs.1
  have hs := fun {i j : J} (s : i ⟶ j) ↦ hxs.2 s
  refine ⟨fun j ↦ ⟨⟨⟨objChain (x j), isConstantAlong_length_zero _ rfl⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((hx j).2.2.2.2.2.1.trans (restr_obj_congr _ rfl
            (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
          (coreNerve_map_objChain _ _ _).symm)),
        Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((hx j).2.2.2.2.2.2.trans (restr_obj_congr _ rfl
            (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
          (coreNerve_map_objChain _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((hx j).2.2.2.1.trans
            (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)).trans
          (coreNerve_map_objChain _ _ _).symm))),
        Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((hx j).2.2.2.2.1.trans
            (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)).trans
          (coreNerve_map_objChain _ _ _).symm)))⟩⟩, fun j ↦ ⟨?_, ?_, ?_⟩, fun {i j} s ↦ ?_⟩
  · exact Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (hx j).1))
  · exact Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (hx j).2.1))
  · exact Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (hx j).2.2.1))
  refine (hs s).elim fun v hv ↦ ?_
  have hQ := hv.1
  have hS := hv.2.1
  have e₂ := hv.2.2.1
  have e₀ := hv.2.2.2.1
  have e₁ := hv.2.2.2.2
  refine ⟨⟨⟨⟨⟨arrowChain v, isConstantAlong_chainVertex _ fun θ {_ _} f ↦
        mk₁_map_eqToHom _ _ (hS.exists_eqToHom θ) f⟩, (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((hx i).2.2.2.2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) _))
            ((hx j).2.2.2.2.2.1.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) _)) (hQ 1)).trans
            (coreNerve_map_objChain_degenerate _ _ _).symm)),
        Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((hx i).2.2.2.2.2.2.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) _))
            ((hx j).2.2.2.2.2.2.trans (restr_obj_congr _ rfl (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) _)) (hQ 0)).trans
            (coreNerve_map_objChain_degenerate _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((hx i).2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            ((hx j).2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            (hS 1)).trans (coreNerve_map_objChain_degenerate _ _ _).symm))),
        Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((hx i).2.2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            ((hx j).2.2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            (hS 0)).trans (coreNerve_map_objChain_degenerate _ _ _).symm)))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans
            (congrArg objChain
              ((restr_self_obj rfl rfl rfl _).trans (restr_self_obj rfl rfl rfl _).symm))))))),
        Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans
            (congrArg objChain
              ((restr_self_obj rfl rfl rfl _).trans (restr_self_obj rfl rfl rfl _).symm)))))))⟩⟩,
    ?_, ?_, ?_⟩
  · exact Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr (hx i).1 (hx j).1 e₂))
  · exact Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr (hx i).2.1 (hx j).2.1 e₀))
  · exact Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr (hx i).2.2.1 (hx j).2.2.1 e₁))

/-- The triangle of a composite of bimodule categories along a 1-morphism. -/
def twoCompCell {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D} {N : S.Two D E}
    {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    (Hom (L.objCell X) (L.objCell Y)).Simplices 2 :=
  ⟨⟨objChain (K.twoComp c), isConstantAlong_length_zero _ rfl⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        ((congrArg objChain ((K.twoComp_faces c).2.2.2.1.trans (restr_obj_congr _
          (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
        (coreNerve_map_objChain _ _ _).symm)),
      Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        ((congrArg objChain ((K.twoComp_faces c).2.2.2.2.trans (restr_obj_congr _
          (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
        (coreNerve_map_objChain _ _ _).symm))⟩⟩

-- Nested spaces of morphisms make the unifications long.
set_option maxHeartbeats 800000 in
/-- Diagrams induced along a 1-morphism give prisms of 3- and 4-morphisms. -/
theorem exists_threeCompCell {X Y : S.Obj} {C D E : S.One X Y} {M M' : S.Two C D}
    {N N' : S.Two D E} {Q Q' : S.Two C E} {c : CenteredBimod.Composite M.1 N.1 Q.1}
    {c' : CenteredBimod.Composite M'.1 N'.1 Q'.1} {J : Type (u + 1)} [Category.{u + 1} J]
    {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)} {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)}
    (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j))
    (h : BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
      (Φ₁ ⋙ CenteredBimod.toHomFunctor M.1 M'.1) (Φ₂ ⋙ CenteredBimod.toHomFunctor N.1 N'.1)
      (Φ₃ ⋙ CenteredBimod.toHomFunctor Q.1 Q'.1)) :
    ∃ x : J → (Hom (K.twoCompCell c) (K.twoCompCell c')).Object,
      (∀ j, mapCell₁ (faceMap _ 2) (x j).1 = cell (L.threeCell ⟨Φ₁.obj j, h₁ j⟩) ∧
        mapCell₁ (faceMap _ 0) (x j).1 = cell (L.threeCell ⟨Φ₂.obj j, h₂ j⟩) ∧
        mapCell₁ (faceMap _ 1) (x j).1 = cell (L.threeCell ⟨Φ₃.obj j, h₃ j⟩)) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ ω : (Hom (x i) (x j)).Object,
        mapCell₂ (faceMap _ 2) (cell ω) =
            cell₃ (L.fourCell (F := ⟨Φ₁.obj i, h₁ i⟩) (F' := ⟨Φ₁.obj j, h₁ j⟩) (Φ₁.map s)) ∧
          mapCell₂ (faceMap _ 0) (cell ω) =
            cell₃ (L.fourCell (F := ⟨Φ₂.obj i, h₂ i⟩) (F' := ⟨Φ₂.obj j, h₂ j⟩) (Φ₂.map s)) ∧
          mapCell₂ (faceMap _ 1) (cell ω) =
            cell₃ (L.fourCell (F := ⟨Φ₃.obj i, h₃ i⟩) (F' := ⟨Φ₃.obj j, h₃ j⟩) (Φ₃.map s)) := by
  refine (K.exists_threeComp h₁ h₂ h₃ h).elim fun x hxs ↦ ?_
  have hx := hxs.1
  have hs := fun {i j : J} (s : i ⟶ j) ↦ hxs.2 s
  refine ⟨fun j ↦ ⟨⟨⟨objChain (x j), isConstantAlong_length_zero _ rfl⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((hx j).2.2.2.2.2.1.trans ((restr_restr_obj _ rfl rfl rfl _).trans
            (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) _)))).trans
          (coreNerve_map_objChain _ _ _).symm)),
        Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((hx j).2.2.2.2.2.2.trans ((restr_restr_obj _ rfl rfl rfl _).trans
            (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) _)))).trans
          (coreNerve_map_objChain _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((hx j).2.2.2.1.trans
            (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)).trans
          (coreNerve_map_objChain _ _ _).symm))),
        Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((hx j).2.2.2.2.1.trans
            (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)).trans
          (coreNerve_map_objChain _ _ _).symm)))⟩⟩, fun j ↦ ⟨?_, ?_, ?_⟩, fun {i j} s ↦ ?_⟩
  · exact Subtype.ext (Subtype.ext
      ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (hx j).1)))
  · exact Subtype.ext (Subtype.ext
      ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (hx j).2.1)))
  · exact Subtype.ext (Subtype.ext
      ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (hx j).2.2.1)))
  refine (hs s).elim fun v hv ↦ ?_
  have hP := hv.1
  have hS := hv.2.1
  have e₂ := hv.2.2.1
  have e₀ := hv.2.2.2.1
  have e₁ := hv.2.2.2.2
  refine ⟨⟨⟨⟨⟨arrowChain v, isConstantAlong_chainVertex _ fun θ {_ _} f ↦
        mk₁_map_eqToHom _ _ (hS.exists_eqToHom θ) f⟩, (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((hx i).2.2.2.2.2.1.trans ((restr_restr_obj _ rfl rfl rfl _).trans
              (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _)))
            ((hx j).2.2.2.2.2.1.trans ((restr_restr_obj _ rfl rfl rfl _).trans
              (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))) (hP 1)).trans
            (coreNerve_map_objChain_degenerate _ _ _).symm)),
        Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((hx i).2.2.2.2.2.2.trans ((restr_restr_obj _ rfl rfl rfl _).trans
              (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _)))
            ((hx j).2.2.2.2.2.2.trans ((restr_restr_obj _ rfl rfl rfl _).trans
              (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _))) (hP 0)).trans
            (coreNerve_map_objChain_degenerate _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((hx i).2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            ((hx j).2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            (hS 1)).trans (coreNerve_map_objChain_degenerate _ _ _).symm))),
        Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((hx i).2.2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            ((hx j).2.2.2.2.1.trans (restr_self_obj rfl rfl (Subsingleton.elim _ _) _).symm)
            (hS 0)).trans (coreNerve_map_objChain_degenerate _ _ _).symm)))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans
            (congrArg objChain
              ((restr_self_obj rfl rfl rfl _).trans (restr_self_obj rfl rfl rfl _).symm))))))),
        Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans
            (congrArg objChain
              ((restr_self_obj rfl rfl rfl _).trans (restr_self_obj rfl rfl rfl _).symm)))))))⟩⟩,
    ?_, ?_, ?_⟩
  · exact Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr (hx i).1 (hx j).1 e₂)))
  · exact Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr (hx i).2.1 (hx j).2.1 e₀)))
  · exact Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr (hx i).2.2.1 (hx j).2.2.1 e₁)))

/-- The triangle of the composite of two functors. -/
def threeComposeCell {X Y : S.Obj} {C D : S.One X Y} {M N Q : S.Two C D} (F : S.Three M N)
    (F' : S.Three N Q) : (Hom (L.oneCell C) (L.oneCell D)).Simplices 2 :=
  ⟨⟨⟨objChain (K.threeCompose F F'), isConstantAlong_length_zero _ rfl⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((K.threeCompose_faces F F').2.2.2.2.2.1.trans
            ((restr_restr_obj _ rfl rfl rfl _).trans (restr_obj_congr _ (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)))).trans
          (coreNerve_map_objChain _ _ _).symm)),
        Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((K.threeCompose_faces F F').2.2.2.2.2.2.trans
            ((restr_restr_obj _ rfl rfl rfl _).trans (restr_obj_congr _ (Subsingleton.elim _ _)
              (Subsingleton.elim _ _) (Subsingleton.elim _ _) _)))).trans
          (coreNerve_map_objChain _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((K.threeCompose_faces F F').2.2.2.1.trans
            (restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
          (coreNerve_map_objChain _ _ _).symm))),
        Subtype.ext (Subtype.ext ((coreNerve_map_objChain _ _ _).trans
          ((congrArg objChain ((K.threeCompose_faces F F').2.2.2.2.1.trans
            (restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))).trans
          (coreNerve_map_objChain _ _ _).symm)))⟩⟩

-- Nested spaces of morphisms make the unifications long.
set_option maxHeartbeats 800000 in
/-- Transformations compose horizontally along a 2-morphism. -/
theorem exists_whiskerCell {X Y : S.Obj} {C D : S.One X Y} {M N Q : S.Two C D}
    {F F₁ : S.Three M N} {F' F'₁ : S.Three N Q} (η : F.1 ⟶ F₁.1) (θ : F'.1 ⟶ F'₁.1) :
    ∃ ω : (Hom (K.threeComposeCell F F') (K.threeComposeCell F₁ F'₁)).Object,
      mapCell₁ (faceMap _ 2) ω.1 = cell (L.fourCell η) ∧
        mapCell₁ (faceMap _ 0) ω.1 = cell (L.fourCell θ) ∧
        mapCell₁ (faceMap _ 1) ω.1 =
          cell (L.fourCell (F := ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩)
            (F' := ⟨F₁.1 ≫ F'₁.1, S.three_comp F₁.2 F'₁.2⟩)
            (Bicategory.whiskerRight η F'.1 ≫ Bicategory.whiskerLeft F₁.1 θ)) := by
  refine (K.exists_whisker η θ).elim fun v hv ↦ ?_
  have hP := hv.1
  have hQ := hv.2.1
  have e₂ := hv.2.2.1
  have e₀ := hv.2.2.2.1
  have e₁ := hv.2.2.2.2
  refine ⟨⟨⟨⟨⟨arrowChain v, isConstantAlong_chainVertex _ fun τ {_ _} f ↦
        mk₁_map_eqToHom _ _ (by
          obtain ⟨τ', rfl | rfl⟩ := exists_edge_point τ
          · exact (L.four_fixesEnds η).2.2.exists_eqToHom_edge _ (K.threeCompose_faces F F').1
              (K.threeCompose_faces F₁ F'₁).1 e₂ τ'
          · exact (L.four_fixesEnds θ).2.2.exists_eqToHom_edge _ (K.threeCompose_faces F F').2.1
              (K.threeCompose_faces F₁ F'₁).2.1 e₀ τ') f⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((K.threeCompose_faces F F').2.2.2.2.2.1.trans ((restr_restr_obj _ rfl rfl rfl _).trans
              (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _)))
            ((K.threeCompose_faces F₁ F'₁).2.2.2.2.2.1.trans
              ((restr_restr_obj _ rfl rfl rfl _).trans (restr_obj_congr _ (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))) (hP 1)).trans
            (coreNerve_map_objChain_degenerate _ _ _).symm)),
        Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((K.threeCompose_faces F F').2.2.2.2.2.2.trans ((restr_restr_obj _ rfl rfl rfl _).trans
              (restr_obj_congr _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) _)))
            ((K.threeCompose_faces F₁ F'₁).2.2.2.2.2.2.trans
              ((restr_restr_obj _ rfl rfl rfl _).trans (restr_obj_congr _ (Subsingleton.elim _ _)
                (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))) (hP 0)).trans
            (coreNerve_map_objChain_degenerate _ _ _).symm))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((K.threeCompose_faces F F').2.2.2.1.trans
              (restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))
            ((K.threeCompose_faces F₁ F'₁).2.2.2.1.trans
              (restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))
            (hQ 1)).trans (coreNerve_map_objChain_degenerate _ _ _).symm))),
        Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
          ((arrowChain_eq_id
            ((K.threeCompose_faces F F').2.2.2.2.1.trans
              (restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))
            ((K.threeCompose_faces F₁ F'₁).2.2.2.2.1.trans
              (restr_obj_congr _ rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) _))
            (hQ 0)).trans (coreNerve_map_objChain_degenerate _ _ _).symm)))⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain_end _ 1 _).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans
            (congrArg objChain
              ((restr_self_obj rfl rfl rfl _).trans (restr_self_obj rfl rfl rfl _).symm))))))),
        Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain_end _ 0 _).trans
          (Eq.symm ((coreNerve_map_objChain _ _ _).trans
            (congrArg objChain
              ((restr_self_obj rfl rfl rfl _).trans (restr_self_obj rfl rfl rfl _).symm)))))))⟩⟩,
    ?_, ?_, ?_⟩
  · exact Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr (K.threeCompose_faces F F').1 (K.threeCompose_faces F₁ F'₁).1 e₂))))
  · exact Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr (K.threeCompose_faces F F').2.1 (K.threeCompose_faces F₁ F'₁).2.1 e₀))))
  · exact Subtype.ext (Subtype.ext (Subtype.ext ((coreNerve_map_arrowChain _ _ rfl _).trans
      (arrowChain_congr (K.threeCompose_faces F F').2.2.1 (K.threeCompose_faces F₁ F'₁).2.2.1
        e₁))))

/-- The triangle of the composite of two functors has them as faces. -/
theorem isComposite_threeComposeCell {X Y : S.Obj} {C D : S.One X Y} {M N Q : S.Two C D}
    (F : S.Three M N) (F' : S.Three N Q) :
    IsComposite (L.threeCell F) (L.threeCell F')
      (L.threeCell ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩) (K.threeComposeCell F F') :=
  isComposite_three_of_injective (v := fun t ↦ t.1.1.1)
    (fun _ _ e ↦ Subtype.ext (Subtype.ext (Subtype.ext e)))
    ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (K.threeCompose_faces F F').1))
    ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (K.threeCompose_faces F F').2.1))
    ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (K.threeCompose_faces F F').2.2.1))

/-- The triangle of a composite of bimodule categories has them as faces. -/
theorem isComposite_twoCompCell {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D} {N : S.Two D E}
    {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    IsComposite (L.twoCell M) (L.twoCell N) (L.twoCell Q) (K.twoCompCell c) :=
  ⟨Subtype.ext (Subtype.ext
      ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (K.twoComp_faces c).1))),
    Subtype.ext (Subtype.ext
      ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (K.twoComp_faces c).2.1))),
    Subtype.ext (Subtype.ext
      ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (K.twoComp_faces c).2.2.1)))⟩

/-- The composites of the strict cells of cell data. -/
def cells : L.cells.Composites where
  identity_three := L.fourCell_id
  exists_fourComp := L.exists_fourCell_comp
  oneComp := K.oneCompCell
  isComposite_oneComp c :=
    ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (K.oneComp_faces c).1)),
      Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        (congrArg objChain (K.oneComp_faces c).2.1)),
      Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        (congrArg objChain (K.oneComp_faces c).2.2))⟩
  twoHComp := K.twoHCompCell
  faces_twoHComp c :=
    ⟨Subtype.ext ((coreNerve_map_objChain _ _ _).trans (congrArg objChain (K.twoHComp_faces c).1)),
      Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        (congrArg objChain (K.twoHComp_faces c).2.1)),
      Subtype.ext ((coreNerve_map_objChain _ _ _).trans
        (congrArg objChain (K.twoHComp_faces c).2.2.1))⟩
  exists_threeHComp := K.exists_threeHCompCell
  twoComp := K.twoCompCell
  isComposite_twoComp := K.isComposite_twoCompCell
  exists_threeComp := K.exists_threeCompCell
  threeCompose := K.threeComposeCell
  isComposite_threeCompose := K.isComposite_threeComposeCell
  exists_whisker := K.exists_whiskerCell

end Composites

end CellLabels4

end BraidedDualizability.BrTensModel

end
