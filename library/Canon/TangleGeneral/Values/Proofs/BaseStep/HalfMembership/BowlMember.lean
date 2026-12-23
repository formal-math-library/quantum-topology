import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.Bowl
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.ShapeMember

/-!
# Bowls over the faces of a multi-index

Windows for the directions of a cube over a plane index select windows at each of its faces.  Where
a bowl is clear of them it is a tangle of the lower half, naturally in the faces.  So a diagram
over the corepresented one with clear faces maps, with the parameters, to these tangles read in
the plane, and the two ends of a family of bowls lie in one component.

## Main definitions

* `TangleGeneral.Values.halfPlane c m`: the tangles of the lower half of the sphere with `m`
  coordinates before the plane, read in the plane.
* `TangleGeneral.Values.Bowl.tangle`, `Bowl.family`, `Bowl.member`: the maps of bowls.

## Main results

* `TangleGeneral.Values.Bowl.π₀_mk_member`: **the ends of a family lie in one component.**
* `TangleGeneral.Values.Bowl.π₀_mk_tangle`: the same at one face.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle TangleGeneral.Labels

noncomputable section

namespace TangleGeneral.Values

/-- The multi-indices of the cubes over the plane of the last two directions of the sphere, with
`n` coordinates before it. -/
abbrev halfIndex (c : ℕ) : (n : ℕ) →
    (Fin 2 → SimplexCategory) ⥤ (Fin (c + 1 + (n + 1)) → SimplexCategory)
  | 0 => planeIndex c
  | n + 1 => planeIndex (c + 1 + n)

/-- The tangles of the lower half read in the plane of their last two directions, with `m`
coordinates before it. -/
abbrev halfPlane (c m : ℕ) : Local.Diagram 2 :=
  (halfIndex c m).op ⋙ (halfSub c (m + 1) (southPole (m + 1))).toDiagram

variable {c m l n : ℕ} {K K' K'' : Fin 2 → SimplexCategory}

/-- Windows in every direction of the cube over a plane index. -/
abbrev CubeWindows (c m : ℕ) (K : Fin 2 → SimplexCategory) (l : ℕ) : Type :=
  ∀ i : Fin (c + 1 + (m + 1)), IntSimplex ((halfIndex c m).obj K i).len l

/-- The windows selected by a face. -/
abbrev CubeWindows.face (I : CubeWindows c m K l) (θ : K' ⟶ K) : CubeWindows c m K' l :=
  fun i ↦ (I i).reindex ((halfIndex c m).map θ i).toOrderHom

/-- A face of a face. -/
theorem CubeWindows.face_comp (I : CubeWindows c m K l) (θ : K' ⟶ K) (θ' : K'' ⟶ K') :
    (I.face θ).face θ' = I.face (θ' ≫ θ) := by
  funext i
  simp only [CubeWindows.face, Functor.map_comp, Pi.comp_apply, SimplexCategory.comp_toOrderHom]
  rfl

namespace Bowl

variable {B : Bowl l} {I : CubeWindows c m K l} {θ : K' ⟶ K}

variable (B I θ) in
/-- A bowl is clear of the windows selected by a face. -/
abbrev IsClearAt : Prop :=
  B.IsClear (c := c) (m := m) (I.face θ)

/-- **The tangle of a bowl at a face of whose windows it is clear.** -/
def tangle (h : B.IsClearAt I θ) : ((halfPlane c m).obj (op K')) _⦋l⦌ :=
  ⟨B.simplex _ h,
    simplex_mem_halfSub (K := op ((halfIndex c m).obj K')) (L := op ⦋l⦌) h⟩

/-- **Naturality in the faces.** -/
theorem map_tangle (h : B.IsClearAt I θ) (θ' : K'' ⟶ K') (h' : B.IsClearAt I (θ' ≫ θ)) :
    ((halfPlane c m).map θ'.op).app (op ⦋l⦌) (tangle h) = tangle h' := by
  refine Subtype.ext ((reindex_simplex h _).trans ?_)
  have key : ∀ {J J' : CubeWindows c m K'' l} (_ : J = J') (hJ : B.IsClear J) (hJ' : B.IsClear J'),
      B.simplex J hJ = B.simplex J' hJ' := by
    rintro _ _ rfl _ _
    rfl
  exact key (I.face_comp θ θ') _ _

variable {l' : ℕ}

/-- **Pullbacks with equal profiles, gains and windows are equal.** -/
theorem map_tangle_congr {I' : CubeWindows c m K l'} {B' : Bowl l'} (h : B.IsClearAt I θ)
    (h' : B'.IsClearAt I' θ) (f : ⦋n⦌ ⟶ ⦋l⦌) (f' : ⦋n⦌ ⟶ ⦋l'⦌)
    (eI : ∀ i, (I i).spatial f.toOrderHom = (I' i).spatial f'.toOrderHom)
    (eP : ∀ p (s : ExtSimplex n), B.profile (p, (ExtSimplex.map f.toOrderHom s).1) =
      B'.profile (p, (ExtSimplex.map f'.toOrderHom s).1))
    (eG : ∀ s : ExtSimplex n, B.gain (ExtSimplex.map f.toOrderHom s).1 =
      B'.gain (ExtSimplex.map f'.toOrderHom s).1) :
    ((halfPlane c m).obj (op K')).map f.op (tangle h) =
      ((halfPlane c m).obj (op K')).map f'.op (tangle h') :=
  Subtype.ext (spatial_simplex_congr h h' _ _
    (fun i ↦ congrArg (fun J : IntSimplex ((halfIndex c m).obj K i).len n ↦
      J.reindex ((halfIndex c m).map θ i).toOrderHom) (eI i)) eP eG)

variable (B I)

/-- **The maps of a bowl over the faces of a multi-index, with parameters.** -/
def family {X : Local.Diagram 2} (ρ : X ⟶ Canon.mapSpace.corep (op K))
    (hρ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {a : SimplexCategoryᵒᵖ} (x : (X.obj J).obj a),
      B.IsClearAt I ((ρ.app J).app a x : op K ⟶ J).unop) :
    X ⋙ MonoidalCategory.tensorRight (Δ[l] : SSet.{0}) ⟶ halfPlane c m where
  app J :=
    { app := fun a ↦ ↾fun y ↦
        ((halfPlane c m).obj J).map (SSet.stdSimplex.objEquiv y.2).op (tangle (hρ y.1))
      naturality := fun a a' u ↦ by
        ext y
        have e : (ρ.app J).app a' ((X.obj J).map u y.1) = (ρ.app J).app a y.1 :=
          NatTrans.naturality_apply (ρ.app J) u y.1
        have key : ∀ (z : op K ⟶ J) (hz : B.IsClearAt I z.unop) {b : SimplexCategory}
            (g : b ⟶ ⦋l⦌), z = (ρ.app J).app a y.1 →
              ((halfPlane c m).obj J).map g.op (tangle hz) =
                ((halfPlane c m).obj J).map g.op (tangle (hρ y.1)) := by
          rintro z hz b g rfl
          rfl
        exact (key _ _ _ e).trans
          ((congrArg (fun v ↦ ((halfPlane c m).obj J).map v (tangle (hρ y.1))) rfl).trans
            (ConcreteCategory.congr_hom (((halfPlane c m).obj J).map_comp
              (SSet.stdSimplex.objEquiv y.2).op u) (tangle (hρ y.1)))) }
  naturality J J' u := by
    ext a y
    have e : ((ρ.app J').app a ((X.map u).app a y.1) : op K ⟶ J') = (ρ.app J).app a y.1 ≫ u :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ρ.naturality u) a) y.1
    have key : ∀ (z : op K ⟶ J') (hz : B.IsClearAt I z.unop) (g : a.unop ⟶ ⦋l⦌),
        z = (ρ.app J).app a y.1 ≫ u →
          ((halfPlane c m).obj J').map g.op (tangle hz) =
            ((halfPlane c m).map u).app a (((halfPlane c m).obj J).map g.op (tangle (hρ y.1))) := by
      rintro z hz g rfl
      rw [← map_tangle (hρ y.1) u.unop hz]
      exact (NatTrans.naturality_apply ((halfPlane c m).map u) g.op _).symm
    exact key _ _ _ e

variable {B I}

/-- The value of a family at a vertex is the bowl there over the windows there. -/
theorem map_tangle_vertex {B₀ : Bowl 0} {I₀ : CubeWindows c m K 0} (h : B.IsClearAt I θ)
    (h₀ : B₀.IsClearAt I₀ θ) (v : Fin (l + 1))
    (eI : ∀ i x, (I i).a x (ExtSimplex.vertex v) = (I₀ i).a x (ExtSimplex.vertex 0) ∧
      (I i).b x (ExtSimplex.vertex v) = (I₀ i).b x (ExtSimplex.vertex 0))
    (eP : ∀ p, B.profile (p, (ExtSimplex.vertex v).1) = B₀.profile (p, (ExtSimplex.vertex 0).1))
    (eG : B.gain (ExtSimplex.vertex v).1 = B₀.gain (ExtSimplex.vertex 0).1)
    {f : ⦋n⦌ ⟶ ⦋l⦌} (hf : ∀ q, f.toOrderHom q = v) (f' : ⦋n⦌ ⟶ ⦋0⦌) :
    ((halfPlane c m).obj (op K')).map f.op (tangle h) =
      ((halfPlane c m).obj (op K')).map f'.op (tangle h₀) := by
  have hv : ∀ s : ExtSimplex n, ExtSimplex.map f.toOrderHom s = ExtSimplex.vertex v := fun s ↦ by
    rw [funext hf]
    exact map_const_eq_vertex v s
  have h0 : ∀ s : ExtSimplex n, ExtSimplex.map f'.toOrderHom s = ExtSimplex.vertex 0 := fun s ↦ by
    rw [show ⇑f'.toOrderHom = fun _ ↦ (0 : Fin 1) from
      funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _]
    exact map_const_eq_vertex 0 s
  refine map_tangle_congr h h₀ f f' (fun i ↦ IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_)
    (funext fun x ↦ funext fun s ↦ ?_)) (fun p s ↦ ?_) fun s ↦ ?_
  · exact ((congrArg ((I i).a x) (hv s)).trans (eI i x).1).trans (congrArg _ (h0 s).symm)
  · exact ((congrArg ((I i).b x) (hv s)).trans (eI i x).2).trans (congrArg _ (h0 s).symm)
  · rw [hv, h0, eP]
  · rw [hv, h0, eG]

variable {B₁ : Bowl 1} {J : CubeWindows c m K 1} {B₀ B₂ : Bowl 0}
  {I₀ I₂ : CubeWindows c m K 0}
  (a₀ : ∀ i x, (J i).a x (ExtSimplex.vertex 0) = (I₀ i).a x (ExtSimplex.vertex 0) ∧
    (J i).b x (ExtSimplex.vertex 0) = (I₀ i).b x (ExtSimplex.vertex 0))
  (a₁ : ∀ i x, (J i).a x (ExtSimplex.vertex 1) = (I₂ i).a x (ExtSimplex.vertex 0) ∧
    (J i).b x (ExtSimplex.vertex 1) = (I₂ i).b x (ExtSimplex.vertex 0))
  (p₀ : ∀ p, B₁.profile (p, (ExtSimplex.vertex 0).1) = B₀.profile (p, (ExtSimplex.vertex 0).1))
  (p₁ : ∀ p, B₁.profile (p, (ExtSimplex.vertex 1).1) = B₂.profile (p, (ExtSimplex.vertex 0).1))
  (g₀ : B₁.gain (ExtSimplex.vertex 0).1 = B₀.gain (ExtSimplex.vertex 0).1)
  (g₁ : B₁.gain (ExtSimplex.vertex 1).1 = B₂.gain (ExtSimplex.vertex 0).1)

include a₀ a₁ p₀ p₁ g₀ g₁ in
/-- **The ends of a family at a face lie in one component.** -/
theorem π₀_mk_tangle (h : B₁.IsClearAt J θ) (h₀ : B₀.IsClearAt I₀ θ)
    (h₂ : B₂.IsClearAt I₂ θ) :
    SSet.π₀.mk (tangle h₀) = SSet.π₀.mk (tangle h₂) := by
  have e₀ : ((halfPlane c m).obj (op K')).δ 1 (tangle h) = tangle h₀ :=
    (map_tangle_vertex h h₀ 0 a₀ p₀ g₀ (f := SimplexCategory.δ 1) (by decide) (𝟙 _)).trans
      (by simp)
  have e₂ : ((halfPlane c m).obj (op K')).δ 0 (tangle h) = tangle h₂ :=
    (map_tangle_vertex h h₂ 1 a₁ p₁ g₁ (f := SimplexCategory.δ 0) (by decide) (𝟙 _)).trans
      (by simp)
  rw [← e₀, ← e₂]
  exact SSet.π₀.sound (SSet.Edge.mk' (tangle h))

variable {X : Local.Diagram 2} (ρ : X ⟶ Canon.mapSpace.corep (op K))

variable (B₀ I₀) in
/-- **The map of one bowl over the faces of a multi-index.** -/
def member
    (hρ : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {a : SimplexCategoryᵒᵖ} (x : (X.obj J).obj a),
      B₀.IsClearAt I₀ ((ρ.app J).app a x : op K ⟶ J).unop) :
    X ⟶ halfPlane c m :=
  { app := fun J ↦
      { app := fun _ ↦ ↾fun x ↦ (x, SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const _ ⦋0⦌ 0))
        naturality := fun a b u ↦ by
          ext x
          exact Prod.ext rfl ((SSet.stdSimplex.objEquiv (n := ⦋0⦌) (m := b)).injective
            (SimplexCategory.isTerminalZero.hom_ext _ _)) }
    naturality := fun _ _ _ ↦ rfl } ≫ family B₀ I₀ ρ hρ

include a₀ a₁ p₀ p₁ g₀ g₁ in
/-- **The ends of a family lie in one component.** -/
theorem π₀_mk_member
    (hρ : ∀ {J' : (Fin 2 → SimplexCategory)ᵒᵖ} {a : SimplexCategoryᵒᵖ} (x : (X.obj J').obj a),
      B₁.IsClearAt J ((ρ.app J').app a x : op K ⟶ J').unop)
    (hρ₀ : ∀ {J' : (Fin 2 → SimplexCategory)ᵒᵖ} {a : SimplexCategoryᵒᵖ} (x : (X.obj J').obj a),
      B₀.IsClearAt I₀ ((ρ.app J').app a x : op K ⟶ J').unop)
    (hρ₂ : ∀ {J' : (Fin 2 → SimplexCategory)ᵒᵖ} {a : SimplexCategoryᵒᵖ} (x : (X.obj J').obj a),
      B₂.IsClearAt I₂ ((ρ.app J').app a x : op K ⟶ J').unop) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (member B₀ I₀ ρ hρ₀)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (member B₂ I₂ ρ hρ₂)) := by
  refine Canon.mapSpace.π₀_mk_ofHom_of_homotopy (family B₁ J ρ hρ) (fun J' ↦ ?_) fun J' ↦ ?_
  all_goals refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  · exact map_tangle_vertex _ _ 0 a₀ p₀ g₀ (fun _ ↦ rfl) _
  · exact map_tangle_vertex _ _ 1 a₁ p₁ g₁ (fun _ ↦ rfl) _

end Bowl

end TangleGeneral.Values

end
