import Canon.TangleGeneral.Glued.Proofs.SingularOver

/-!
# Maps out of members, transposed along an adjunction

Let a natural map send the images of the members of one family of diagrams under a left adjoint to
the members of another.  Precomposition with it and transposition carry the maps out of the second
family to those out of the first, over the simplices of the base and compatibly with the values at
parts and with the sections of maps out of receivers.

## Main definitions

* `TangleGeneral.Glued.singTranspose adj ψ Z`: the same for cosimplicial diagrams.
* `TangleGeneral.Glued.singOverTranspose adj φ Z`: the map over the simplices.

## Main results

* `TangleGeneral.Glued.singOverTranspose_value`, `fibreSection_fibreTranspose`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits
open TangleGeneral.Local (Diagram sing)

noncomputable section

namespace TangleGeneral.Glued

variable {N M : ℕ} {L : Diagram M ⥤ Diagram N} {R : Diagram N ⥤ Diagram M} (adj : L ⊣ R)
  {T : SSet.{0}} {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N}
  {P' : (Functor.Elements T)ᵒᵖ ⥤ Diagram M}
  {G : SimplexCategory ⥤ Diagram N} {G' : SimplexCategory ⥤ Diagram M}

/-- Maps out of the degrees of a cosimplicial diagram, transposed. -/
def singTranspose (ψ : G' ⋙ L ⟶ G) (Z : Diagram N) : sing G Z ⟶ sing G' (R.obj Z) where
  app l := ↾fun φ ↦ adj.homEquiv _ _ (ψ.app l.unop ≫ φ)
  naturality l l' θ := by
    ext φ
    exact (congrArg (adj.homEquiv _ _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ) (ψ.naturality θ.unop).symm).trans (Category.assoc _ _ _)))).trans
        (adj.homEquiv_naturality_left _ _)

/-- **Maps out of the members, transposed.** -/
def singOverTranspose (φ : P' ⋙ L ⟶ P) (Z : Diagram N) :
    singOver P Z ⟶ singOver P' (R.obj Z) where
  app _ := ↾fun x ↦ ⟨x.base, adj.homEquiv _ _ (φ.app _ ≫ x.map)⟩
  naturality l l' θ := by
    ext x
    refine OverSimplex.ext' rfl ((OverSimplex.read_id (⟨T.map θ x.base,
      adj.homEquiv _ _ (φ.app _ ≫ x.read θ rfl)⟩ : OverSimplex P' (R.obj Z) l')
      (T.map_id_apply l' _)).trans ?_)
    exact (congrArg (adj.homEquiv _ _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x.map) (φ.naturality (elementMap θ rfl)).symm).trans
        (Category.assoc _ _ _)))).trans (adj.homEquiv_naturality_left _ _)

variable {φ : P' ⋙ L ⟶ P} {ψ : G' ⋙ L ⟶ G} (Z : Diagram N)

/-- **It carries values at parts to transposed values.** -/
theorem singOverTranspose_value (α : elementDegree T ⋙ G ⟶ P)
    (α' : elementDegree T ⋙ G' ⟶ P')
    (h : ∀ e, L.map (α'.app e) ≫ φ.app e = ψ.app ((elementDegree T).obj e) ≫ α.app e) :
    singOverTranspose adj φ Z ≫ singOverValue (R.obj Z) α' =
      singOverValue Z α ≫ singTranspose adj ψ Z := by
  ext l x
  exact ((adj.homEquiv_naturality_left _ _).symm.trans (congrArg (adj.homEquiv _ _)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.map) (h (element x.base))).trans
      (Category.assoc _ _ _)))) :)

/-- It carries members of maps out of receivers to those of their transposes. -/
theorem singOverMember_singOverTranspose (f : P ⟶ elementDegree T ⋙ G)
    (f' : P' ⟶ elementDegree T ⋙ G')
    (h : ∀ e, L.map (f'.app e) ≫ ψ.app ((elementDegree T).obj e) = φ.app e ≫ f.app e) :
    singOverMember Z f ≫ singOverTranspose adj φ Z =
      T ◁ singTranspose adj ψ Z ≫ singOverMember (R.obj Z) f' := by
  ext l z
  refine OverSimplex.ext' rfl ((OverSimplex.read_id (⟨z.1, adj.homEquiv _ _
    (φ.app _ ≫ f.app (element z.1) ≫ z.2)⟩ : OverSimplex P' (R.obj Z) l)
    (T.map_id_apply l _)).trans ?_)
  exact (congrArg (adj.homEquiv _ _) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ z.2) (h (element z.1)).symm).trans (Category.assoc _ _ _)))).trans
      (adj.homEquiv_naturality_left _ _)

variable {K : SSet.{0}} {G₀ : SimplexCategory ⥤ Diagram N}
  {G₀' : SimplexCategory ⥤ Diagram M} {ψ₀ : G₀' ⋙ L ⟶ G₀}
  {g : G₀ ⟶ G} {g' : G₀' ⟶ G'}

/-- Transposition in the fibres over values at a part. -/
abbrev fibreTranspose (α : elementDegree T ⋙ G₀ ⟶ P) (α' : elementDegree T ⋙ G₀' ⟶ P')
    (h : ∀ e, L.map (α'.app e) ≫ φ.app e = ψ₀.app ((elementDegree T).obj e) ≫ α.app e)
    (c : K ⟶ sing G₀ Z) (c' : K ⟶ sing G₀' (R.obj Z)) (hc : c ≫ singTranspose adj ψ₀ Z = c') :
    pullback (singOverValue Z α) c ⟶ pullback (singOverValue (R.obj Z) α') c' :=
  pullback.map _ _ _ _ (singOverTranspose adj φ Z) (𝟙 K) (singTranspose adj ψ₀ Z)
    (singOverTranspose_value adj Z α α' h).symm (hc.trans (Category.id_comp _).symm)

/-- It lies over the simplices. -/
theorem fibreTranspose_label (α : elementDegree T ⋙ G₀ ⟶ P) (α' : elementDegree T ⋙ G₀' ⟶ P')
    (h : ∀ e, L.map (α'.app e) ≫ φ.app e = ψ₀.app ((elementDegree T).obj e) ≫ α.app e)
    (c : K ⟶ sing G₀ Z) (c' : K ⟶ sing G₀' (R.obj Z)) (hc : c ≫ singTranspose adj ψ₀ Z = c') :
    fibreTranspose adj Z α α' h c c' hc ≫ pullback.fst _ _ ≫ singOverLabel P' (R.obj Z) =
      pullback.fst _ _ ≫ singOverLabel P Z :=
  pullback.lift_fst_assoc _ _ _ _

/-- **It carries the sections in the fibres to those of transposes.** -/
theorem fibreSection_fibreTranspose (α : elementDegree T ⋙ G₀ ⟶ P)
    (α' : elementDegree T ⋙ G₀' ⟶ P')
    (h : ∀ e, L.map (α'.app e) ≫ φ.app e = ψ₀.app ((elementDegree T).obj e) ≫ α.app e)
    (c : K ⟶ sing G₀ Z) (c' : K ⟶ sing G₀' (R.obj Z)) (hc : c ≫ singTranspose adj ψ₀ Z = c')
    (f : P ⟶ elementDegree T ⋙ G) (f' : P' ⟶ elementDegree T ⋙ G')
    (hf : ∀ e, L.map (f'.app e) ≫ ψ.app ((elementDegree T).obj e) = φ.app e ≫ f.app e)
    (hg : α ≫ f = Functor.whiskerLeft (elementDegree T) g)
    (hg' : α' ≫ f' = Functor.whiskerLeft (elementDegree T) g')
    (hw : Local.singMap g Z ≫ singTranspose adj ψ₀ Z =
      singTranspose adj ψ Z ≫ Local.singMap g' (R.obj Z)) :
    fibreSection Z f α hg c ≫ sectionSpaceMap (fibreTranspose adj Z α α' h c c' hc)
        (fibreTranspose_label adj Z α α' h c c' hc) =
      pullback.map _ _ _ _ (singTranspose adj ψ Z) (𝟙 K) (singTranspose adj ψ₀ Z) hw
          (hc.trans (Category.id_comp _).symm) ≫
        fibreSection (R.obj Z) f' α' hg' c' := by
  refine pullback.hom_ext ?_ (toUnit_unique _ _)
  simp only [Category.assoc, sectionSpaceMap_ι, fibreSection, pullback.lift_fst,
    pullback.lift_fst_assoc]
  rw [← curry_natural_right, ← curry_natural_left]
  refine congrArg curry (pullback.hom_ext ?_ ?_)
  · simp only [fibreMember, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [singOverMember_singOverTranspose adj Z f f' hf, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc, pullback.lift_fst]
  · simp only [fibreMember, fibreTranspose, Category.assoc, pullback.lift_snd,
      Category.comp_id, whiskerLeft_snd_assoc]

end TangleGeneral.Glued
