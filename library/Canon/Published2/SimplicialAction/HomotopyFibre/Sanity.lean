import Canon.Lemmas.HigherCat.PathArrow
import Canon.Published2.SimplicialAction.HomotopyFibre

/-!
# Tests for the action on the homotopy fibre

* The projection to the source is equivariant, the paths are translated point by point, and the
  action is the only one with these two properties.
* There is such an action over a vertex with a non-empty homotopy fibre only if the vertex is fixed.
* The fixed points of the homotopy fibre are the homotopy fibre of the fixed points.
* Every simplicial set with an action is the homotopy fibre of its map to a point.
-/

namespace Published2.SimplicialAction.HomotopyFibreSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopyFixedPoints

variable {G X Z : SSet.{u}} [GrpObj G] [ModObj G X] [ModObj G Z] {f : X ⟶ Z} [IsModHom G f]
  {z : Z _⦋0⦌} {n c : SimplexCategoryᵒᵖ}

/-- The projection of the homotopy fibre to `X` is equivariant. -/
theorem isModHom_ι (hz : z ∈ (fixedPoints G Z).obj (op ⦋0⦌)) :
    letI := homotopyFibreAction f hz
    IsModHom G (hoFiber.ι f z) :=
  letI := homotopyFibreAction f hz
  { smul_hom := hoPullback.mk_fst _ _ _ _ _ }

/-- The path in the homotopy fibre is translated point by point by the action on `Z`. -/
theorem path_app_smulApp (hz : z ∈ (fixedPoints G Z).obj (op ⦋0⦌)) (g : G.obj n)
    (x : (hoFiber f z).obj n) (b : n ⟶ c) (t : (Δ[1] : SSet.{u}).obj c) :
    letI := homotopyFibreAction f hz
    ((hoPullback.path f _).app n (smulApp G (hoFiber f z) g x)).app c b t =
      smulApp G Z (G.map b g) (((hoPullback.path f _).app n x).app c b t) := by
  let := homotopyFibreAction f hz
  let := ModObj.trivialAction G (Δ[1] : SSet.{u})
  let := CobordismLurie.mappingSpaceModObj G Δ[1] Z
  let p : hoFiber f z ⟶ pathSpace Z := hoPullback.path f _
  have h : IsModHom G p := { smul_hom := hoPullback.mk_path _ _ _ _ _ }
  exact congrArg (fun q : (pathSpace Z).obj n => q.app c b t)
    ((isModHom_iff_smulApp G _ _ p).1 h n g x)

/-- It is the only action on the homotopy fibre with these two properties. -/
theorem eq_homotopyFibreAction (hz : z ∈ (fixedPoints G Z).obj (op ⦋0⦌))
    (a : ModObj G (hoFiber f z)) (h₁ : IsModHom G (hoFiber.ι f z))
    (h₂ : ∀ (n c : SimplexCategoryᵒᵖ) (g : G.obj n) (x : (hoFiber f z).obj n) (b : n ⟶ c)
      (t : (Δ[1] : SSet.{u}).obj c),
      ((hoPullback.path f _).app n (smulApp G (hoFiber f z) g x)).app c b t =
        smulApp G Z (G.map b g) (((hoPullback.path f _).app n x).app c b t)) :
    a = homotopyFibreAction f hz := by
  refine ModObj.ext _ _ (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    hoFiber_ext ?_ (Functor.HomObj.ext (funext fun c => funext fun b => ?_))))
  · exact ((isModHom_iff_smulApp G _ _ _).1 h₁ n x.1 x.2).trans
      ((@isModHom_iff_smulApp G _ _ _ (homotopyFibreAction f hz) _ _).1
        (isModHom_ι hz) n x.1 x.2).symm
  · ext t
    exact (h₂ n c x.1 x.2 b t).trans (path_app_smulApp hz x.1 x.2 b t).symm

omit [ModObj G X] [IsModHom G f] in
/-- If a group acts on a non-empty homotopy fibre by translating the paths point by point, then it
fixes the vertex at which the paths end. -/
theorem mem_fixedPoints_of_action [ModObj G (hoFiber f z)] (x : (hoFiber f z) _⦋0⦌)
    (h : ∀ (n c : SimplexCategoryᵒᵖ) (g : G.obj n) (x : (hoFiber f z).obj n) (b : n ⟶ c)
      (t : (Δ[1] : SSet.{u}).obj c),
      ((hoPullback.path f _).app n (smulApp G (hoFiber f z) g x)).app c b t =
        smulApp G Z (G.map b g) (((hoPullback.path f _).app n x).app c b t)) :
    z ∈ (fixedPoints G Z).obj (op ⦋0⦌) := by
  intro c b g
  obtain rfl : b = (SimplexCategory.const c.unop ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  let x' := (hoFiber f z).map (SimplexCategory.const c.unop ⦋0⦌ 0).op x
  have e (y : (hoFiber f z).obj c) := ConcreteCategory.congr_hom (NatTrans.congr_app
    (hoPullback.condition₁ f (SSet.const z : Δ[0] ⟶ Z)) c) y
  have e' := h c c g x' (𝟙 c) ((Δ[1] : SSet.{u}).map (SimplexCategory.const c.unop ⦋0⦌ 0).op
    (SSet.stdSimplex.obj₀Equiv.symm 1))
  rw [Functor.map_id_apply] at e'
  exact (congrArg (smulApp G Z g) (e x')).trans (e'.symm.trans (e (smulApp G _ g x')).symm)

/-- The fixed points of the homotopy fibre are the points of the homotopy fibre of the fixed points:
the points and paths that are fixed. -/
theorem mem_fixedPoints_hoFiber_iff (hz : z ∈ (fixedPoints G Z).obj (op ⦋0⦌))
    (x : (hoFiber f z).obj n) :
    letI := homotopyFibreAction f hz
    x ∈ (fixedPoints G (hoFiber f z)).obj n ↔ (hoFiber.ι f z).app n x ∈ (fixedPoints G X).obj n ∧
      ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (t : (Δ[1] : SSet.{u}).obj c),
        ((hoPullback.path f _).app n x).app c b t ∈ (fixedPoints G Z).obj c := by
  let := homotopyFibreAction f hz
  have hι (c : SimplexCategoryᵒᵖ) (g : G.obj c) (y : (hoFiber f z).obj c) :
      (hoFiber.ι f z).app c (smulApp G (hoFiber f z) g y) =
        smulApp G X g ((hoFiber.ι f z).app c y) :=
    (isModHom_iff_smulApp G _ _ _).1 (isModHom_ι hz) c g y
  have hι' {c : SimplexCategoryᵒᵖ} (b : n ⟶ c) : (hoFiber.ι f z).app c ((hoFiber f z).map b x) =
      X.map b ((hoFiber.ι f z).app n x) := (hoFiber.ι f z).naturality_apply b x
  let p : hoFiber f z ⟶ pathSpace Z := hoPullback.path f _
  have hp {c d : SimplexCategoryᵒᵖ} (b : n ⟶ c) (b' : c ⟶ d) (t : (Δ[1] : SSet.{u}).obj d) :
      (p.app c ((hoFiber f z).map b x)).app d b' t = (p.app n x).app d (b ≫ b') t :=
    congrArg (fun q : (pathSpace Z).obj c => q.app d b' t) (p.naturality_apply b x)
  refine ⟨fun h => ⟨fun c b g => ?_, fun c b t d b' g => ?_⟩, fun h c b g => hoFiber_ext ?_ ?_⟩
  · rw [← hι', ← hι, h]
  · have e := ihom_app_map (p.app n x) b b' t
    have := path_app_smulApp hz g ((hoFiber f z).map (b ≫ b') x) (𝟙 d) ((Δ[1] : SSet.{u}).map b' t)
    rw [h d (b ≫ b') g, Functor.map_id_apply] at this
    have e' := (hp (b ≫ b') (𝟙 d) ((Δ[1] : SSet.{u}).map b' t)).trans
      ((congrArg (fun b => (p.app n x).app d b ((Δ[1] : SSet.{u}).map b' t))
        (Category.comp_id (b ≫ b'))).trans e)
    exact (congrArg (smulApp G Z g) e').symm.trans (this.symm.trans e')
  · exact (hι c g _).trans ((congrArg (smulApp G X g) (hι' b)).trans
      ((h.1 c b g).trans (hι' b).symm))
  · refine Functor.HomObj.ext (funext fun d => funext fun b' => ?_)
    ext t
    refine (path_app_smulApp hz g ((hoFiber f z).map b x) b' t).trans ?_
    have := h.2 d (b ≫ b') t d (𝟙 d) (G.map b' g)
    rw [Functor.map_id_apply] at this
    exact (congrArg (smulApp G Z (G.map b' g)) (hp b b' t)).trans (this.trans (hp b b' t).symm)

/-- The homotopy fibre of the map to a point is the simplicial set with the given action. -/
theorem isIso_ι_of_subsingleton (hZ : ∀ n, Subsingleton (Z.obj n)) : IsIso (hoFiber.ι f z) :=
  hoPullback.isIso_fst_of_subsingleton hZ f _

/-- A simplicial group acts freely on the homotopy fibre of the map from its universal space to a
simplicial set on which it acts, over any fixed vertex. -/
theorem eq_one_of_smulApp_eq {f : homotopyFixedPoints.universalSpace G ⟶ Z} [IsModHom G f]
    (hz : z ∈ (fixedPoints G Z).obj (op ⦋0⦌)) (g : G.obj n) (x : (hoFiber f z).obj n)
    (h : letI := homotopyFibreAction f hz; smulApp G (hoFiber f z) g x = x) : g = oneApp G n := by
  let := homotopyFibreAction f hz
  refine universalSpace_free G g ((hoFiber.ι f z).app n x) ?_
  exact ((isModHom_iff_smulApp G _ _ _).1 (isModHom_ι hz) n g x).symm.trans
    (congrArg ((hoFiber.ι f z).app n) h)

end Published2.SimplicialAction.HomotopyFibreSanity
