/-
Cells in powers of the paths of pinned edges.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PowerEval

/-!
# The monodromy of a path of pinned edges

A family over the interval of pinned edges with fixed marks is an edge of the pinned power. The
family of a path is joined to the constant family of its start by the cell of the paths from the
start along it; the evaluations of this cell are the identity and the cell of the path. Hence a
pointing of the family has at the end the pointing at the start moved along the cell of the path.

## Main definitions and results

* `BraidedDualizability.FFT.pathTranspose`: families of pinned simplices as simplices of the
  pinned power.
* `BraidedDualizability.FFT.pathPoint`: the point of the power of a path of pinned simplices.
* `BraidedDualizability.FFT.exists_cell_of_path`: the cell.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {K W W' : SSet.{u}} {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- Families of paths as paths of families. -/
def pathSwap {Z : SSet.{u}} (γ : K ⊗ W ⟶ pathSpace Z) : W ⟶ pathSpace ((ihom K).obj Z) :=
  MonoidalClosed.curry (MonoidalClosed.curry
    (lift (snd K _ ≫ fst Δ[1] W) (lift (fst K _) (snd K _ ≫ snd Δ[1] W)) ≫
      MonoidalClosed.uncurry γ))

/-- Paths of families are natural in the parameters. -/
theorem comp_pathSwap {Z : SSet.{u}} (u : W' ⟶ W) (γ : K ⊗ W ⟶ pathSpace Z) :
    u ≫ pathSwap γ = pathSwap (K ◁ u ≫ γ) := by
  rw [pathSwap, pathSwap, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_natural_left]
  simp only [← Category.assoc]
  refine congrArg (fun t => MonoidalClosed.curry (MonoidalClosed.curry (t ≫ _))) ?_
  ext : 1
  · simp
  · ext : 1 <;> simp

/-- The ends of a path of families are the families of ends. -/
theorem pathSwap_ev {Z : SSet.{u}} (γ : K ⊗ W ⟶ pathSpace Z) (t : Fin 2) :
    pathSwap γ ≫ pathSpace.ev _ t = MonoidalClosed.curry (γ ≫ pathSpace.ev Z t) := by
  rw [pathSpace.comp_ev, pathSwap, MonoidalClosed.uncurry_curry,
    ← MonoidalClosed.curry_natural_left, pathSpace.comp_ev]
  simp only [← Category.assoc]
  refine congrArg (fun t => MonoidalClosed.curry (t ≫ _)) ?_
  ext : 1
  · simp [pathSpace.incl, SSet.comp_const]
  · ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]

/-- A family evaluated at a point is its value there. -/
theorem curry_evalAt {X Z : SSet.{u}} (f : K ⊗ X ⟶ Z) (v : K _⦋0⦌) :
    MonoidalClosed.curry f ≫ (evalAt v).app Z = lift (SSet.const v) (𝟙 X) ≫ f := by
  have h : MonoidalClosed.curry f ≫ lift (SSet.const v) (𝟙 _) =
      lift (SSet.const v) (𝟙 X) ≫ K ◁ MonoidalClosed.curry f := by
    rw [comp_lift, SSet.comp_const]
    simp
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  rw [Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

/-- A path of families evaluated at a point is the path of values there. -/
theorem pathSwap_evalAt {Z : SSet.{u}} (γ : K ⊗ W ⟶ pathSpace Z) (v : K _⦋0⦌) :
    pathSwap γ ≫ (ihom Δ[1]).map ((evalAt v).app Z) = lift (SSet.const v) (𝟙 W) ≫ γ := by
  refine MonoidalClosed.uncurry_injective ?_
  refine (MonoidalClosed.uncurry_natural_right _ _).trans ?_
  rw [pathSwap, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
  refine (curry_evalAt _ v).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine congrArg (· ≫ MonoidalClosed.uncurry γ) ?_
  ext : 1
  · simp
  · ext : 1 <;> simp

/-- A family with a constant value. -/
theorem curry_const {Z : SSet.{u}} (z : Z _⦋0⦌) :
    MonoidalClosed.curry (SSet.const z : K ⊗ W ⟶ Z) =
      SSet.const ((constFamily K Z).app (op ⦋0⦌) z) := by
  refine Eq.trans ?_ (SSet.const_comp z (constFamily K Z))
  rw [← MonoidalClosed.curry_natural_left, whiskerLeft_snd, SSet.comp_const]

variable {a : ℕ} (L : K ⊗ W ⟶ ((pinned Y) _⦋a⦌) _⦋0⦌) (m : Fin (a + 1) → levelPoint Y 0)

/-- The marks of a family with constant marks. -/
abbrev transposeMarks : W ⟶ (vertexPower.obj (op ⦋a⦌)).obj
    (discrete.obj (levelPoint (powerSpace K Y) 0)) :=
  vertexPower.lift _ fun v => SSet.const (mapPoint (powerConst K Y) (m v))

/-- The pins of a family. -/
abbrev transposePins : W ⟶ pathSpace ((vertexPower.obj (op ⦋a⦌)).obj
    ((ihom K).obj ((Y _⦋0⦌) _⦋0⦌))) :=
  MonoidalClosed.curry (vertexPower.lift _ fun v => MonoidalClosed.uncurry
    (pathSwap (L ≫ pinsApp (op ⦋a⦌) (op ⦋0⦌) ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v))))

/-- The pins of a family at a vertex. -/
theorem transposePins_π (v : Fin (a + 1)) :
    transposePins L ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v) =
      pathSwap (L ≫ pinsApp (op ⦋a⦌) (op ⦋0⦌) ≫
        (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v)) := by
  rw [← MonoidalClosed.curry_natural_right, vertexPower.lift_π, MonoidalClosed.curry_uncurry]

/-- The ends of the pins of a family at a vertex. -/
theorem transposePins_ev (t : Fin 2) (v : Fin (a + 1)) :
    (transposePins L ≫ pathSpace.ev _ t) ≫ vertexPower.π (op ⦋a⦌) _ v =
      MonoidalClosed.curry ((L ≫ pinsApp (op ⦋a⦌) (op ⦋0⦌) ≫ pathSpace.ev _ t) ≫
        vertexPower.π (op ⦋a⦌) _ v) := by
  refine (Category.assoc _ _ _).trans ((congrArg (transposePins L ≫ ·)
    (pathSpace.map_ev (vertexPower.π (op ⦋a⦌) _ v) t).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pathSpace.ev _ t)
        (transposePins_π L v)).trans ((pathSwap_ev _ t).trans
          (congrArg MonoidalClosed.curry ?_)))))
  simp only [Category.assoc, pathSpace.map_ev]

variable (hm : ∀ v, L ≫ marksApp (op ⦋a⦌) (op ⦋0⦌) ≫ vertexPower.π (op ⦋a⦌) _ v =
  (SSet.const (m v) : K ⊗ W ⟶ discrete.obj (levelPoint Y 0)))

/-- **A family of pinned simplices with constant marks as a simplex of the pinned power.** -/
def pathTranspose : W ⟶ ((pinned (powerSpace K Y)) _⦋a⦌) _⦋0⦌ :=
  hoPullback.mk (f := ((vertexLeg (powerSpace K Y)).app (op ⦋a⦌)).app (op ⦋0⦌))
    (g := ((markLeg (powerSpace K Y)).app (op ⦋a⦌)).app (op ⦋0⦌))
    (MonoidalClosed.curry (L ≫ ((pinnedι Y).app (op ⦋a⦌)).app (op ⦋0⦌)))
    (transposeMarks m) (transposePins L)
    (by
      refine vertexPower.hom_ext fun v ↦ ?_
      refine Eq.trans ?_ (transposePins_ev L 0 v).symm
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (vertexPower.lift_π _ v))).trans ?_
      refine (MonoidalClosed.curry_natural_right _ _).symm.trans
        (congrArg MonoidalClosed.curry ?_)
      rw [pinsApp_ev_zero]
      simp only [Category.assoc]
      refine congrArg (fun t => L ≫ _ ≫ t) ?_
      exact (vertexPower.lift_π (fun v => (Y.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app
        (op ⦋0⦌)) v).symm)
    (by
      refine vertexPower.hom_ext fun v ↦ ?_
      refine Eq.trans ?_ (transposePins_ev L 1 v).symm
      refine ((Category.assoc _ _ _).trans ((congrArg (transposeMarks m ≫ ·)
        (vertexPower.map_π _ _)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (vertexPower.lift_π _ v))))).trans ?_
      refine ((SSet.const_comp _ _).trans (congrArg SSet.const (pointsMap_app_zero _ _))).trans
        ((curry_const (m v)).symm.trans (congrArg MonoidalClosed.curry ?_))
      rw [pinsApp_ev_one]
      simp only [Category.assoc]
      refine Eq.trans ?_ (congrArg (fun t => L ≫ marksApp _ _ ≫ t) (vertexPower.map_π _ _)).symm
      refine Eq.trans ?_ ((congrArg (L ≫ ·) (Category.assoc _ _ _)).symm.trans
        (Category.assoc _ _ _).symm).symm
      refine Eq.trans ?_ (congrArg (· ≫ _) (hm v)).symm
      exact (congrArg SSet.const (pointsMap_app_zero _ _).symm).trans (SSet.const_comp _ _).symm)

/-- Forgetting marks and pins of a family of pinned simplices gives the family of simplices. -/
theorem pathTranspose_ι :
    pathTranspose L m hm ≫ ((pinnedι (powerSpace K Y)).app (op ⦋a⦌)).app (op ⦋0⦌) =
      MonoidalClosed.curry (L ≫ ((pinnedι Y).app (op ⦋a⦌)).app (op ⦋0⦌)) :=
  hoPullback.mk_fst _ _ _ _ _

/-- The marks of a family of pinned simplices. -/
theorem pathTranspose_marks :
    pathTranspose L m hm ≫ marksApp (op ⦋a⦌) (op ⦋0⦌) = transposeMarks m :=
  hoPullback.mk_snd _ _ _ _ _

/-- The pins of a family of pinned simplices. -/
theorem pathTranspose_pins :
    pathTranspose L m hm ≫ pinsApp (op ⦋a⦌) (op ⦋0⦌) = transposePins L :=
  hoPullback.mk_path _ _ _ _ _

omit hm in
/-- Maps into paths of families of vertices agree when they do at each vertex. -/
theorem pathSpace_vertexPower_ext {X Z : SSet.{u}} {f g : X ⟶ pathSpace ((vertexPower.obj
      (op ⦋a⦌)).obj Z)}
    (h : ∀ v, f ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) Z v) =
      g ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) Z v)) : f = g :=
  MonoidalClosed.uncurry_injective (vertexPower.hom_ext fun v => by
    simpa only [MonoidalClosed.uncurry_natural_right] using
      congrArg MonoidalClosed.uncurry (h v))

/-- **Evaluating a family of pinned simplices at a point gives its value there.** -/
theorem pathTranspose_eval (v : K _⦋0⦌) :
    pathTranspose L m hm ≫ ((pinnedMap (powerEval Y v)).app (op ⦋a⦌)).app (op ⦋0⦌) =
      lift (SSet.const v) (𝟙 W) ≫ L := by
  refine pinned_hom_ext_components ?_ ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg
      (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌)) (pinnedMap_comp_pinnedι (powerEval Y v))))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pathTranspose_ι L m hm))).trans ?_
    exact (curry_evalAt _ v).trans (Category.assoc _ _ _).symm
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hoPullback.map_snd _ _ _
      (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌)) (vertexLeg_naturality (powerEval Y v)))
      (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
        (markLeg_naturality (powerEval Y v)))))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pathTranspose_marks L m hm))).trans ?_
    refine vertexPower.hom_ext fun w ↦ ?_
    refine ((Category.assoc _ _ _).trans ((congrArg (transposeMarks m ≫ ·)
      (vertexPower.map_π _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (vertexPower.lift_π _ w))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (lift (SSet.const v) (𝟙 W) ≫ ·) (hm w)))).symm
    rw [SSet.comp_const]
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    exact congrArg (fun t => mapPoint t (m w)) (powerConst_comp_powerEval v)
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hoPullback.map_path _ _ _
      (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌)) (vertexLeg_naturality (powerEval Y v)))
      (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
        (markLeg_naturality (powerEval Y v)))))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pathTranspose_pins L m hm))).trans ?_
    refine pathSpace_vertexPower_ext fun w ↦ ?_
    refine ((Category.assoc _ _ _).trans (congrArg (transposePins L ≫ ·)
      (((ihom Δ[1]).map_comp _ _).symm.trans ((congrArg (ihom Δ[1]).map
        (vertexPower.map_π _ _)).trans ((ihom Δ[1]).map_comp _ _))))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (transposePins_π L w))).trans ?_
    refine (pathSwap_evalAt _ v).trans ?_
    simp only [Category.assoc]

/-- Families of pinned simplices are natural in the parameters. -/
theorem comp_pathTranspose (u : W' ⟶ W)
    (hm' : ∀ v, (K ◁ u ≫ L) ≫ marksApp (op ⦋a⦌) (op ⦋0⦌) ≫ vertexPower.π (op ⦋a⦌) _ v =
      (SSet.const (m v) : K ⊗ W' ⟶ discrete.obj (levelPoint Y 0))) :
    u ≫ pathTranspose L m hm = pathTranspose (K ◁ u ≫ L) m hm' := by
  refine pinned_hom_ext_components ?_ ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) (pathTranspose_ι L m hm))).trans
      (Eq.trans ?_ (pathTranspose_ι _ m hm').symm)
    exact (MonoidalClosed.curry_natural_left _ _).symm.trans
      (congrArg MonoidalClosed.curry (Category.assoc _ _ _).symm)
  · rw [Category.assoc, pathTranspose_marks, pathTranspose_marks]
    refine vertexPower.hom_ext fun w ↦ ?_
    rw [Category.assoc, vertexPower.lift_π, vertexPower.lift_π, SSet.comp_const]
  · rw [Category.assoc, pathTranspose_pins, pathTranspose_pins]
    refine pathSpace_vertexPower_ext fun w ↦ ?_
    refine ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) (transposePins_π L w))).trans
      (Eq.trans ?_ (transposePins_π _ w).symm)
    exact (comp_pathSwap u _).trans (congrArg pathSwap (Category.assoc _ _ _).symm)

omit hm in
/-- A constant path of families is a family of constant paths. -/
theorem pathSwap_snd {Z : SSet.{u}} (γ : W ⟶ pathSpace Z) :
    pathSwap (snd K W ≫ γ) = γ ≫ (ihom Δ[1]).map (constFamily K Z) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [pathSwap, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_right,
    ← MonoidalClosed.curry_natural_left, whiskerLeft_snd, MonoidalClosed.uncurry_natural_left,
    ← Category.assoc]
  refine congrArg (fun t => MonoidalClosed.curry (t ≫ _)) ?_
  ext : 1 <;> simp

omit hm in
/-- **A constant family of pinned simplices is the family of a constant.** -/
theorem pathTranspose_snd (G : W ⟶ ((pinned Y) _⦋a⦌) _⦋0⦌)
    (hG : ∀ v, G ≫ marksApp (op ⦋a⦌) (op ⦋0⦌) ≫ vertexPower.π (op ⦋a⦌) _ v =
      (SSet.const (m v) : W ⟶ discrete.obj (levelPoint Y 0)))
    (hm' : ∀ v, (snd K W ≫ G) ≫ marksApp (op ⦋a⦌) (op ⦋0⦌) ≫ vertexPower.π (op ⦋a⦌) _ v =
      (SSet.const (m v) : K ⊗ W ⟶ discrete.obj (levelPoint Y 0))) :
    pathTranspose (snd K W ≫ G) m hm' =
      G ≫ ((pinnedMap (powerConst K Y)).app (op ⦋a⦌)).app (op ⦋0⦌) := by
  refine pinned_hom_ext_components ?_ ?_ ?_
  · refine (pathTranspose_ι _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (G ≫ ·) (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
        (pinnedMap_comp_pinnedι (powerConst K Y))))).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (MonoidalClosed.curry_natural_left _ _)
    rw [whiskerLeft_snd]
    simp only [Category.assoc]
    rfl
  · refine (pathTranspose_marks _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (G ≫ ·) (hoPullback.map_snd _ _ _
        (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
          (vertexLeg_naturality (powerConst K Y)))
        (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
          (markLeg_naturality (powerConst K Y)))))).symm)
    refine vertexPower.hom_ext fun w ↦ ?_
    refine (vertexPower.lift_π _ w).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (G ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (marksApp _ _ ≫ ·)
        (vertexPower.map_π _ _))))).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((Category.assoc _ _ _).trans (hG w))))).symm
    refine Eq.trans ?_ (SSet.const_comp _ _).symm
    rfl
  · refine (pathTranspose_pins _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (G ≫ ·) (hoPullback.map_path _ _ _
        (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
          (vertexLeg_naturality (powerConst K Y)))
        (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
          (markLeg_naturality (powerConst K Y)))))).symm)
    refine pathSpace_vertexPower_ext fun w ↦ ?_
    refine (transposePins_π _ w).trans ?_
    refine (congrArg pathSwap (Category.assoc _ _ _)).trans ((pathSwap_snd _).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (G ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (pinsApp _ _ ≫ ·)
        (((ihom Δ[1]).map_comp _ _).symm.trans
        ((congrArg (ihom Δ[1]).map (vertexPower.map_π _ _)).trans
          ((ihom Δ[1]).map_comp _ _))))))).symm
    simp only [Category.assoc]
    rfl

/-- A path of families over a point is the path of the family. -/
theorem pathSwap_fst {V : SSet.{u}} {Z : SSet.{u}} (γ : V ⟶ pathSpace Z) :
    pathSwap (fst V Δ[0] ≫ γ) = pathSpace.ofHom (swapPath γ) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [pathSwap, MonoidalClosed.uncurry_curry, pathSpace.ofHom, MonoidalClosed.uncurry_curry,
    swapPath, ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_natural_left,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (fun t => MonoidalClosed.curry (t ≫ _)) ?_
  ext : 1 <;> simp

/-- A map of the interval into a discrete space is constant. -/
theorem interval_discrete_eq_const {S : Type u} (f : (Δ[1] : SSet.{u}) ⟶ discrete.obj S) :
    f = SSet.const (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  refine discreteHomEquiv.injective (funext fun c => ?_)
  induction c with | _ x => ?_
  rw [discreteHomEquiv_mk, discreteHomEquiv_mk]
  rw [const_app_vertex]
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  exact (discrete_app_edge f
    ((stdSimplex_nonempty_edge_iff (0 : Fin 2) i).2 (Fin.zero_le _)).some).symm

section Path

variable (R : (Δ[1] : SSet.{u}) ⟶ ((pinned Y) _⦋a⦌) _⦋0⦌)

/-- The marks of the start of a path of pinned simplices. -/
abbrev pathMarks (v : Fin (a + 1)) : levelPoint Y 0 :=
  marksOf (R.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) v

/-- The marks along a path of pinned simplices are constant. -/
theorem comp_marksApp_eq_const {V : SSet.{u}} (κ : V ⟶ Δ[1]) (v : Fin (a + 1)) :
    (κ ≫ R) ≫ marksApp (op ⦋a⦌) (op ⦋0⦌) ≫ vertexPower.π (op ⦋a⦌) _ v =
      (SSet.const (pathMarks R v) : V ⟶ discrete.obj (levelPoint Y 0)) := by
  have h : R ≫ marksApp (op ⦋a⦌) (op ⦋0⦌) ≫ vertexPower.π (op ⦋a⦌) _ v =
      (SSet.const (pathMarks R v) : (Δ[1] : SSet.{u}) ⟶ discrete.obj (levelPoint Y 0)) :=
    interval_discrete_eq_const _
  exact (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) h).trans (SSet.comp_const _ _))

/-- **The point of the pinned power of a path of pinned simplices.** -/
def pathPoint : levelPoint (pinned (powerSpace Δ[1] Y)) a :=
  SSet.yonedaEquiv (pathTranspose (fst (Δ[1] : SSet.{u}) Δ[0] ≫ R) (pathMarks R)
    fun v => comp_marksApp_eq_const R _ v)

/-- The point of a path at a vertex of the interval is the value of the path. -/
theorem mapPoint_powerEval_pathPoint (i : Fin 2) :
    mapPoint (pinnedMap (powerEval Y (SSet.stdSimplex.obj₀Equiv.symm i))) (pathPoint R) =
      pathEnd R i :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    ((pathTranspose_eval _ _ _ _).trans (lift_fst_assoc _ _ _)))

/-- The point of a path is the point of the family of its components. -/
theorem pathPoint_eq_pinnedPowerPoint
    (h₀ : ∀ v, (R ≫ ((pinnedι Y).app (op ⦋a⦌)).app (op ⦋0⦌)) ≫ vertexMap Y v =
      (R ≫ pinsApp (op ⦋a⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v)) ≫
        pathSpace.ev _ 0)
    (h₁ : ∀ v, (SSet.const (pathMarks R v) : Δ[1] ⟶ (Y _⦋0⦌) _⦋0⦌) =
      (R ≫ pinsApp (op ⦋a⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v)) ≫
        pathSpace.ev _ 1) :
    pathPoint R = pinnedPowerPoint (R ≫ ((pinnedι Y).app (op ⦋a⦌)).app (op ⦋0⦌))
      (fun v => SSet.const (pathMarks R v))
      (fun v => R ≫ pinsApp (op ⦋a⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v))
      h₀ h₁ := by
  refine congrArg SSet.yonedaEquiv (pinned_hom_ext_components ?_ ?_ ?_)
  · exact (pathTranspose_ι _ _ _).trans ((congrArg MonoidalClosed.curry
      (Category.assoc _ _ _)).trans (hoPullback.mk_fst _ _ _ _ _).symm)
  · refine (pathTranspose_marks _ _ _).trans
      (Eq.trans ?_ (hoPullback.mk_snd _ _ _ _ _).symm)
    refine congrArg (vertexPower.lift _) (funext fun v => congrArg SSet.const ?_)
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv
      ((congrArg MonoidalClosed.curry (SSet.comp_const (fst (Δ[1] : SSet.{u}) Δ[0]) _)).trans
        (curry_const _))).symm
    exact (SSet.yonedaEquiv_const _).symm
  · refine (pathTranspose_pins _ _ _).trans (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm)
    refine pathSpace_vertexPower_ext fun v ↦ ?_
    refine (transposePins_π _ v).trans (Eq.trans ?_ (pathSpace.ofHom_map
      (vertexPower.lift _ fun w => swapPath
        (R ≫ pinsApp (op ⦋a⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ w)))
      (vertexPower.π (op ⦋a⦌) _ v)).symm)
    rw [vertexPower.lift_π]
    exact (congrArg pathSwap (Category.assoc _ _ _)).trans (pathSwap_fst _)

end Path

/-- The first vertex of the interval with any parameter is at the start. -/
theorem whiskerLeft_intervalVertex_zero_intervalMin :
    (Δ[1] : SSet.{u}) ◁ intervalVertex 0 ≫ intervalMin =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  have h : (Δ[1] : SSet.{u}) ◁ intervalVertex 0 =
      fst _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    ext : 1 <;> simp [SSet.comp_const]
  rw [h, Category.assoc, lift_id_const_zero_intervalMin, SSet.comp_const]

/-- The last vertex of the interval with a parameter is the parameter. -/
theorem whiskerLeft_intervalVertex_one_intervalMin :
    (Δ[1] : SSet.{u}) ◁ intervalVertex 1 ≫ intervalMin = fst _ _ := by
  have h : (Δ[1] : SSet.{u}) ◁ intervalVertex 1 =
      fst _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
    ext : 1 <;> simp [SSet.comp_const]
  rw [h, Category.assoc, lift_id_const_one_intervalMin, Category.comp_id]

variable {hY : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- **The monodromy of a path of pinned edges.** The point of a path of pinned edges is joined to
the constant family of its start by an invertible cell whose values at the ends are the identity
and the cell of the path. -/
theorem exists_cell_of_path {x y : MarkedBicat (isMarked_pinned hY hc)}
    (g : MarkedArr (isMarked_pinned hY hc) x y)
    (R : (Δ[1] : SSet.{u}) ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌)
    (hR : intervalVertex 0 ≫ R = SSet.const g.edge) :
    ∃ k : MarkedArr (isMarked_pinned_powerSpace hY hc 1)
        ((constMarkMap hY hc 1).obj x) ((constMarkMap hY hc 1).obj y),
      k.edge = pathPoint R ∧
      ∃ η : ((constMarkMap hY hc 1).arr g).point ≅ k.point,
        HoPoint.arrow ((evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 0)).cell η.hom) =
            HoArrow.id g.edge ∧
          HoPoint.arrow ((evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 1)).cell η.hom) =
            (pathArrow R).map (constMap ((pinned Y) _⦋1⦌)) := by
  have hP' : ∀ v, (intervalMin ≫ R) ≫ marksApp (op ⦋1⦌) (op ⦋0⦌) ≫ vertexPower.π (op ⦋1⦌) _ v =
      (SSet.const (pathMarks R v) : _ ⟶ discrete.obj (levelPoint Y 0)) :=
    fun v => comp_marksApp_eq_const R _ v
  let P := pathTranspose (intervalMin ≫ R) (pathMarks R) hP'
  have hvert : ∀ (i : Fin 2) (κ : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ Δ[1]),
      (Δ[1] : SSet.{u}) ◁ intervalVertex i ≫ intervalMin = κ →
        intervalVertex i ≫ P = pathTranspose (κ ≫ R) (pathMarks R)
          (fun v => comp_marksApp_eq_const R κ v) := by
    rintro i κ rfl
    refine (comp_pathTranspose _ _ _ _ (fun v => ?_)).trans ?_
    · exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans (comp_marksApp_eq_const R _ v)
    · simp only [Category.assoc]
  have e₁ : pathEnd P 1 = pathPoint R :=
    congrArg SSet.yonedaEquiv (hvert 1 _ whiskerLeft_intervalVertex_one_intervalMin)
  have hstart : R.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = g.edge :=
    ((congrArg (R.app (op ⦋0⦌)) (SSet.yonedaEquiv_const _)).symm.trans
      (SSet.yonedaEquiv_comp _ _).symm).trans
        ((congrArg SSet.yonedaEquiv hR).trans (SSet.yonedaEquiv_const _))
  have hconst : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :
      (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ Δ[1]) ≫ R = snd _ _ ≫ SSet.const g.edge := by
    rw [SSet.const_comp, hstart, SSet.comp_const]
  have e₀ : pathEnd P 0 = ((constMarkMap hY hc 1).arr g).edge := by
    refine (congrArg SSet.yonedaEquiv
      ((hvert 0 _ whiskerLeft_intervalVertex_zero_intervalMin).trans ?_)).trans
        ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv_const g.edge)))
    simp only [hconst]
    refine pathTranspose_snd (pathMarks R) (SSet.const g.edge : Δ[0] ⟶ _) (fun v => ?_) _
    rw [SSet.const_comp, ← hstart]
    rfl
  obtain ⟨η, hη, hpath⟩ := HoPoint.exists_isPath
    (hZ := (isMarked_pinned_powerSpace hY hc 1).isPinned.segal 1) (pathArrow P)
    (p := ((constMarkMap hY hc 1).arr g).point) (q := ⟨pathPoint R⟩) e₀ e₁
  have hmarks := markOf_eq_of_cell (h := isMarked_pinned_powerSpace hY hc 1) η
  have : IsIso η := hpath.isIso
  let k : MarkedArr (isMarked_pinned_powerSpace hY hc 1)
      ((constMarkMap hY hc 1).obj x) ((constMarkMap hY hc 1).obj y) :=
    ⟨pathPoint R, hmarks.1.symm.trans ((constMarkMap hY hc 1).arr g).start_eq,
      hmarks.2.symm.trans ((constMarkMap hY hc 1).arr g).end_eq⟩
  have himage : ∀ (i : Fin 2),
      HoPoint.arrow ((evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm i)).cell
        (f := (constMarkMap hY hc 1).arr g) (g := k) η) =
        (pathArrow (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
          intervalMin ≫ R)).map (constMap ((pinned Y) _⦋1⦌)) := by
    intro i
    refine (IsPinned.arrow_mapCell _ _ _ η).trans ?_
    rw [hη, HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map]
    exact congrArg (fun t => (pathArrow t).map _) (pathTranspose_eval _ _ _ _)
  refine ⟨k, rfl, asIso η, ?_, ?_⟩
  · refine (himage 0).trans ?_
    rw [reassoc_of% lift_const_zero_id_intervalMin, SSet.const_comp, hstart, pathArrow_const,
      HoArrow.map_id_arrow, constMap_app_zero_apply]
  · refine (himage 1).trans ?_
    rw [reassoc_of% lift_const_one_id_intervalMin]

end BraidedDualizability.FFT
