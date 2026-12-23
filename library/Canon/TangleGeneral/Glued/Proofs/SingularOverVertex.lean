import Canon.TangleGeneral.Glued.Proofs.SingularOver

/-!
# Maps out of the members over one vertex

Over a vertex of the base the members form a cosimplicial diagram, and the maps out of the
members which lie over the vertex are the maps out of this diagram.

## Main definitions

* `TangleGeneral.Glued.vertexElement t`: the degenerate simplices at a vertex.
* `TangleGeneral.Glued.singVertex P Z t`: maps out of their members, among those out of all.

## Main results

* `TangleGeneral.Glued.isPullback_singVertex`: they are the fibre over the vertex.
-/

open CategoryTheory CartesianMonoidalCategory Simplicial Opposite Limits
open TangleGeneral.Local (Diagram sing singMap)

noncomputable section

namespace TangleGeneral.Glued

variable {N : ℕ} {T : SSet.{0}}

/-- The simplices of a vertex. -/
abbrev vertexSimplex (t : T _⦋0⦌) (L : SimplexCategoryᵒᵖ) : T.obj L :=
  T.map (L.unop.const ⦋0⦌ 0).op t

/-- They are carried to each other by the operators. -/
theorem vertexSimplex_map (t : T _⦋0⦌) {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') :
    T.map θ (vertexSimplex t L) = vertexSimplex t L' :=
  (T.map_comp_apply (L.unop.const ⦋0⦌ 0).op θ t).symm

/-- The degenerate simplices at a vertex, as elements. -/
def vertexElement (t : T _⦋0⦌) : SimplexCategory ⥤ (Functor.Elements T)ᵒᵖ where
  obj m := element (vertexSimplex t (op m))
  map f := elementMap f.op (vertexSimplex_map t f.op)

variable {P : (Functor.Elements T)ᵒᵖ ⥤ Diagram N} (Z : Diagram N) {G : SimplexCategory ⥤ Diagram N}

variable (P) in
/-- The maps out of the members over a vertex, among those out of all members. -/
def singVertex (t : T _⦋0⦌) : sing (vertexElement t ⋙ P) Z ⟶ singOver P Z where
  app L := ↾fun φ ↦ ⟨vertexSimplex t L, φ⟩
  naturality L L' θ := by
    ext φ
    refine OverSimplex.ext' (vertexSimplex_map t θ).symm ?_
    let x : OverSimplex P Z L := ⟨vertexSimplex t L, φ⟩
    have e : T.map (θ ≫ 𝟙 L') x.base = T.map θ x.base := by rw [Category.comp_id]
    refine (x.map_read θ (𝟙 L') (vertexSimplex_map t θ) _ e).trans ?_
    congr 1
    exact Category.comp_id θ

variable (P) in
/-- They lie over the vertex. -/
theorem singVertex_label (t : T _⦋0⦌) :
    singVertex P Z t ≫ singOverLabel P Z =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) t :=
  rfl

variable (P) in
/-- **The maps out of the members over a vertex are the fibre over it.** -/
theorem isPullback_singVertex (t : T _⦋0⦌) :
    IsPullback (singVertex P Z t) (SSet.stdSimplex.isTerminalObj₀.from _) (singOverLabel P Z)
      (SSet.const (X := Δ[0]) t) := by
  have : Mono (SSet.const (X := Δ[0]) t) :=
    ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let u : sing (vertexElement t ⋙ P) Z ⟶
      pullback (singOverLabel P Z) (SSet.const (X := Δ[0]) t) :=
    pullback.lift (singVertex P Z t) (SSet.stdSimplex.isTerminalObj₀.from _)
      (singVertex_label P Z t)
  suffices IsIso u from IsPullback.of_iso (IsPullback.of_hasPullback _ _) (asIso u).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [u]; exact pullback.lift_fst _ _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) (by simp)
  have : ∀ L, IsIso (u.app L) := fun L ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun φ ψ h ↦ ?_, fun z ↦ ?_⟩
    · have h' := congrArg ((pullback.fst (singOverLabel P Z) (SSet.const (X := Δ[0]) t)).app L) h
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_fst] at h'
      exact eq_of_heq (OverSimplex.mk.inj (h' :)).2
    · let x := (pullback.fst (singOverLabel P Z) (SSet.const (X := Δ[0]) t)).app L z
      have hx : x.base = vertexSimplex t L := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
          (f := singOverLabel P Z) (g := SSet.const (X := Δ[0]) t)) L) z
        rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
        exact h
      refine ⟨x.read (𝟙 L) ((T.map_id_apply L _).trans hx), ?_⟩
      refine (mono_iff_injective _).1 (inferInstance : Mono
        ((pullback.fst (singOverLabel P Z) (SSet.const (X := Δ[0]) t)).app L)) ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst _ _ (singVertex_label P Z t)) L)
          (x.read (𝟙 L) ((T.map_id_apply L _).trans hx))).trans ?_
      exact (OverSimplex.ext' hx rfl).symm
  exact NatIso.isIso_of_isIso_app u

/-- A map into the members, at a vertex. -/
def vertexPart (α : elementDegree T ⋙ G ⟶ P) (t : T _⦋0⦌) : G ⟶ vertexElement t ⋙ P where
  app m := α.app (element (vertexSimplex t (op m)))
  naturality _ _ f := α.naturality (elementMap f.op (vertexSimplex_map t f.op))

/-- The values at a part are restriction to the part at the vertex. -/
theorem singVertex_value (α : elementDegree T ⋙ G ⟶ P) (t : T _⦋0⦌) :
    singVertex P Z t ≫ singOverValue Z α = singMap (vertexPart α t) Z :=
  rfl

end TangleGeneral.Glued
