/-
Pinned points of powers of bisimplicial spaces.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairModel
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedFull

/-!
# Pinned points of powers

The power of a bisimplicial space by a simplicial set `K` has the internal homs out of `K` as
levels. A family over `K` of points of a level, with paths of their vertices to families of
points of the objects, is a point of the pinned space of the power, naturally in the space, in
`K` and in the level.

## Main definitions and results

* `BraidedDualizability.FFT.powerSpace`, `powerMap`, `powerRestrict`
* `BraidedDualizability.FFT.swapPath`, `pinnedPowerPoint`
* `BraidedDualizability.FFT.markOf_levelMap_pinnedPowerPoint`
* `BraidedDualizability.FFT.mapPoint_powerMap_pinnedPowerPoint`
* `BraidedDualizability.FFT.mapPoint_powerRestrict_pinnedPowerPoint`
* `BraidedDualizability.FFT.levelMap_pinnedPowerPoint`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge

namespace BraidedDualizability.FFT

/-- The power of a bisimplicial space by a simplicial set. -/
abbrev powerSpace (K : SSet.{u}) (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    SimplicialObject (SimplicialObject SSet.{u}) :=
  Y ⋙ (SimplicialObject.whiskering _ _).obj (ihom K)

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {K K' : SSet.{u}}

/-- The map of powers induced by a map of bisimplicial spaces. -/
abbrev powerMap (K : SSet.{u}) (φ : Y ⟶ Y') : powerSpace K Y ⟶ powerSpace K Y' :=
  Functor.whiskerRight φ _

/-- The restriction of powers along a map of simplicial sets. -/
abbrev powerRestrict (κ : K' ⟶ K) (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    powerSpace K Y ⟶ powerSpace K' Y :=
  Functor.whiskerLeft Y ((SimplicialObject.whiskering _ _).map (MonoidalClosed.pre κ))

/-- A family of points as a point of the internal hom. -/
noncomputable abbrev familyPoint {Z : SSet.{u}} (z : K ⟶ Z) : ((ihom K).obj Z) _⦋0⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry (fst K Δ[0] ≫ z))

/-- A family of paths as a path of families. -/
noncomputable def swapPath {Z : SSet.{u}} (γ : K ⟶ pathSpace Z) : Δ[1] ⟶ (ihom K).obj Z :=
  MonoidalClosed.curry (lift (snd K Δ[1]) (fst K Δ[1]) ≫ MonoidalClosed.uncurry γ)

/-- The map of `Δ[0]` on a family of points. -/
theorem curry_fst_comp {Z Z' : SSet.{u}} (z : K ⟶ Z) (f : Z ⟶ Z') :
    MonoidalClosed.curry (fst K Δ[0] ≫ z) ≫ (ihom K).map f =
      MonoidalClosed.curry (fst K Δ[0] ≫ z ≫ f) := by
  rw [← MonoidalClosed.curry_natural_right, Category.assoc]

/-- Paths of families are natural in the values. -/
theorem swapPath_comp {Z Z' : SSet.{u}} (γ : K ⟶ pathSpace Z) (f : Z ⟶ Z') :
    swapPath γ ≫ (ihom K).map f = swapPath (γ ≫ (ihom Δ[1]).map f) := by
  rw [swapPath, swapPath, ← MonoidalClosed.curry_natural_right,
    MonoidalClosed.uncurry_natural_right,
    Category.assoc]

/-- The ends of a path of families are the families of ends. -/
theorem swapPath_end {Z : SSet.{u}} (γ : K ⟶ pathSpace Z) (t : Fin 2) :
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm t) ≫ swapPath γ =
      MonoidalClosed.curry (fst K Δ[0] ≫ γ ≫ pathSpace.ev Z t) := by
  rw [swapPath, ← MonoidalClosed.curry_natural_left, pathSpace.comp_ev]
  refine congrArg MonoidalClosed.curry ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]

/-- The vertices of a level. -/
abbrev vertexMap (Y : SimplicialObject (SimplicialObject SSet.{u})) {a : ℕ} (v : Fin (a + 1)) :
    (Y _⦋a⦌) _⦋0⦌ ⟶ (Y _⦋0⦌) _⦋0⦌ :=
  (Y.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app (op ⦋0⦌)

variable {a : ℕ} (z : K ⟶ (Y _⦋a⦌) _⦋0⦌) (q : Fin (a + 1) → (K ⟶ (Y _⦋0⦌) _⦋0⦌))
  (γ : Fin (a + 1) → (K ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌)))

/-- The marks of a family. -/
noncomputable abbrev familyMarks :
    Δ[0] ⟶ (vertexPower.obj (op ⦋a⦌)).obj (discrete.obj (levelPoint (powerSpace K Y) 0)) :=
  vertexPower.lift _ fun v ↦ SSet.const (familyPoint (q v))

/-- The paths of a family. -/
noncomputable abbrev familyPaths :
    Δ[0] ⟶ pathSpace ((vertexPower.obj (op ⦋a⦌)).obj ((ihom K).obj ((Y _⦋0⦌) _⦋0⦌))) :=
  pathSpace.ofHom (vertexPower.lift _ fun v ↦ swapPath (γ v))

/-- The ends of the paths of a family. -/
theorem familyPaths_ev (t : Fin 2) :
    familyPaths γ ≫ pathSpace.ev _ t = vertexPower.lift _ fun v ↦
      MonoidalClosed.curry (fst K Δ[0] ≫ γ v ≫ pathSpace.ev _ t) := by
  refine vertexPower.hom_ext fun v ↦ ?_
  rw [vertexPower.lift_π, ← swapPath_end, pathSpace.ofHom_ev, Category.assoc, vertexPower.lift_π]

variable (h₀ : ∀ v, z ≫ vertexMap Y v = γ v ≫ pathSpace.ev _ 0)
  (h₁ : ∀ v, q v = γ v ≫ pathSpace.ev _ 1)

/-- The point of the pinned power of a family. -/
noncomputable def pinnedPowerPoint : levelPoint (pinned (powerSpace K Y)) a :=
  SSet.yonedaEquiv (hoPullback.mk
    (f := ((vertexLeg (powerSpace K Y)).app (op ⦋a⦌)).app (op ⦋0⦌))
    (g := ((markLeg (powerSpace K Y)).app (op ⦋a⦌)).app (op ⦋0⦌))
    (MonoidalClosed.curry (fst K Δ[0] ≫ z)) (familyMarks q) (familyPaths γ)
    (by
      refine Eq.trans (vertexPower.hom_ext fun v ↦ ?_) (familyPaths_ev γ 0).symm
      refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
      rw [← h₀]
      refine Eq.trans ?_ (curry_fst_comp z (vertexMap Y v))
      exact congrArg (MonoidalClosed.curry (fst K Δ[0] ≫ z) ≫ ·) (vertexPower.lift_π _ _))
    (by
      refine Eq.trans (vertexPower.hom_ext fun v ↦ ?_) (familyPaths_ev γ 1).symm
      refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
      rw [← h₁]
      refine Eq.trans ((Category.assoc _ _ _).trans
        (congrArg (familyMarks q ≫ ·) (vertexPower.map_π _ _))) ?_
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (vertexPower.lift_π _ _))).trans ?_
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      exact (congrArg _ (SSet.yonedaEquiv_const _)).trans (pointsMap_app_zero _ _)))

/-- The image of a point of a homotopy fibre product given by its components. -/
theorem mk_comp_map {W X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} {a : W ⟶ X} {b : W ⟶ Y} {p : W ⟶ pathSpace Z}
    {h₀ : a ≫ f = p ≫ pathSpace.ev Z 0} {h₁ : b ≫ g = p ≫ pathSpace.ev Z 1} (α : X ⟶ X')
    (β : Y ⟶ Y') (γ : Z ⟶ Z') {hf : f ≫ γ = α ≫ f'} {hg : g ≫ γ = β ≫ g'} {a' : W ⟶ X'}
    {b' : W ⟶ Y'} {p' : W ⟶ pathSpace Z'} {h₀' : a' ≫ f' = p' ≫ pathSpace.ev Z' 0}
    {h₁' : b' ≫ g' = p' ≫ pathSpace.ev Z' 1} (ea : a ≫ α = a') (eb : b ≫ β = b')
    (ep : p ≫ (ihom Δ[1]).map γ = p') :
    hoPullback.mk a b p h₀ h₁ ≫ hoPullback.map α β γ hf hg =
      hoPullback.mk a' b' p' h₀' h₁' :=
  hoPullback.hom_ext (by simp [← ea]) (by simp [← eb]) (by simp [← ep])

/-- Families of points are natural in the values. -/
theorem familyPoint_comp {Z Z' : SSet.{u}} (z : K ⟶ Z) (f : Z ⟶ Z') :
    ((ihom K).map f).app (op ⦋0⦌) (familyPoint z) = familyPoint (z ≫ f) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (curry_fst_comp z f))

/-- Families of points are natural in the parameter. -/
theorem familyPoint_pre {Z : SSet.{u}} (κ : K' ⟶ K) (z : K ⟶ Z) :
    ((MonoidalClosed.pre κ).app Z).app (op ⦋0⦌) (familyPoint z) = familyPoint (κ ≫ z) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [MonoidalClosed.curry_pre_app, whiskerRight_fst_assoc]

/-- A coordinate of a family of constant points. -/
theorem π_app_yonedaEquiv_lift_const (b : SimplexCategoryᵒᵖ) {B : SSet.{u}}
    (g : Fin (b.unop.len + 1) → B _⦋0⦌) (v : Fin (b.unop.len + 1)) :
    (vertexPower.π b B v).app (op ⦋0⦌)
      (SSet.yonedaEquiv (vertexPower.lift b fun w ↦ (SSet.const (g w) : Δ[0] ⟶ B))) = g v :=
  ((SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (vertexPower.lift_π _ v))).trans (SSet.yonedaEquiv_const _)

/-- The marks of the vertices of the point of a family are the families of their marks. -/
theorem marksOf_pinnedPowerPoint (v : Fin (a + 1)) :
    marksOf (pinnedPowerPoint z q γ h₀ h₁) v = familyPoint (q v) := by
  change (vertexPower.π (op ⦋a⦌) (discrete.obj (levelPoint (powerSpace K Y) 0)) v).app (op ⦋0⦌)
    ((hoPullback.snd (((vertexLeg (powerSpace K Y)).app (op ⦋a⦌)).app (op ⦋0⦌))
      (((markLeg (powerSpace K Y)).app (op ⦋a⦌)).app (op ⦋0⦌))).app (op ⦋0⦌) _) = _
  refine (congrArg ((vertexPower.π (op ⦋a⦌) _ v).app (op ⦋0⦌))
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _)))).trans ?_
  exact π_app_yonedaEquiv_lift_const (op ⦋a⦌) (fun w ↦ familyPoint (q w)) v

/-- The mark of a vertex of the point of a family. -/
theorem markOf_levelMap_pinnedPowerPoint (v : Fin (a + 1)) :
    markOf (pinnedMark (powerSpace K Y))
        (levelMap (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (pinnedPowerPoint z q γ h₀ h₁)) =
      familyPoint (q v) :=
  (Eq.trans (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋a⦌ v)
    (pinnedPowerPoint z q γ h₀ h₁) 0) (marksOf_pinnedPowerPoint z q γ h₀ h₁ v))

/-- The point of a family is natural in the space. -/
theorem mapPoint_powerMap_pinnedPowerPoint (φ : Y ⟶ Y') {z' : K ⟶ (Y' _⦋a⦌) _⦋0⦌}
    {q' : Fin (a + 1) → (K ⟶ (Y' _⦋0⦌) _⦋0⦌)}
    {γ' : Fin (a + 1) → (K ⟶ pathSpace ((Y' _⦋0⦌) _⦋0⦌))}
    (ez : z ≫ (φ.app (op ⦋a⦌)).app (op ⦋0⦌) = z')
    (eq : ∀ v, q v ≫ (φ.app (op ⦋0⦌)).app (op ⦋0⦌) = q' v)
    (eγ : ∀ v, γ v ≫ (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) = γ' v)
    (h₀' : ∀ v, z' ≫ vertexMap Y' v = γ' v ≫ pathSpace.ev _ 0)
    (h₁' : ∀ v, q' v = γ' v ≫ pathSpace.ev _ 1) :
    mapPoint (pinnedMap (powerMap K φ)) (pinnedPowerPoint z q γ h₀ h₁) =
      pinnedPowerPoint z' q' γ' h₀' h₁' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine mk_comp_map
    (hf := congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌)) (vertexLeg_naturality (powerMap K φ)))
    (hg := congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
      (markLeg_naturality (powerMap K φ))) _ _ _ ?_ ?_ ?_
  · exact (curry_fst_comp z _).trans (by rw [ez])
  · refine vertexPower.hom_ext fun v ↦ ?_
    refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
    refine Eq.trans ((Category.assoc _ _ _).trans
      (congrArg (familyMarks q ≫ ·) (vertexPower.map_π _ _))) ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (vertexPower.lift_π _ _))).trans ?_
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (SSet.yonedaEquiv_const _)).trans
      (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm))
    exact (familyPoint_comp (q v) _).trans (by rw [eq])
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    refine vertexPower.hom_ext fun v ↦ ?_
    refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (vertexPower.map_π _ _))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (vertexPower.lift_π _ _))).trans ?_
    exact (swapPath_comp (γ v) _).trans (congrArg swapPath (eγ v))

/-- Paths of families are natural in the parameter. -/
theorem swapPath_pre {Z : SSet.{u}} (κ : K' ⟶ K) (δ : K ⟶ pathSpace Z) :
    swapPath δ ≫ (MonoidalClosed.pre κ).app Z = swapPath (κ ≫ δ) := by
  rw [swapPath, swapPath, MonoidalClosed.curry_pre_app, MonoidalClosed.uncurry_natural_left,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (fun t ↦ MonoidalClosed.curry (t ≫ _)) ?_
  ext : 1 <;> simp

/-- The point of a family is natural in the parameter. -/
theorem mapPoint_powerRestrict_pinnedPowerPoint (κ : K' ⟶ K) {z' : K' ⟶ (Y _⦋a⦌) _⦋0⦌}
    {q' : Fin (a + 1) → (K' ⟶ (Y _⦋0⦌) _⦋0⦌)}
    {γ' : Fin (a + 1) → (K' ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌))} (ez : κ ≫ z = z')
    (eq : ∀ v, κ ≫ q v = q' v) (eγ : ∀ v, κ ≫ γ v = γ' v)
    (h₀' : ∀ v, z' ≫ vertexMap Y v = γ' v ≫ pathSpace.ev _ 0)
    (h₁' : ∀ v, q' v = γ' v ≫ pathSpace.ev _ 1) :
    mapPoint (pinnedMap (powerRestrict κ Y)) (pinnedPowerPoint z q γ h₀ h₁) =
      pinnedPowerPoint z' q' γ' h₀' h₁' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine mk_comp_map
    (hf := congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
      (vertexLeg_naturality (powerRestrict κ Y)))
    (hg := congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌))
      (markLeg_naturality (powerRestrict κ Y))) _ _ _ ?_ ?_ ?_
  · exact (MonoidalClosed.curry_pre_app _ _).trans
      (congrArg MonoidalClosed.curry ((whiskerRight_fst_assoc _ _ _).trans (by rw [ez])))
  · refine vertexPower.hom_ext fun v ↦ ?_
    refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
    refine Eq.trans ((Category.assoc _ _ _).trans
      (congrArg (familyMarks q ≫ ·) (vertexPower.map_π _ _))) ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (vertexPower.lift_π _ _))).trans ?_
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (SSet.yonedaEquiv_const _)).trans
      (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm))
    exact (familyPoint_pre κ (q v)).trans (by rw [eq])
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    refine vertexPower.hom_ext fun v ↦ ?_
    refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (vertexPower.map_π _ _))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (vertexPower.lift_π _ _))).trans ?_
    exact (swapPath_pre κ (γ v)).trans (congrArg swapPath (eγ v))

/-- The point of a family is natural in the level. -/
theorem levelMap_pinnedPowerPoint {c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {z' : K ⟶ (Y _⦋c⦌) _⦋0⦌}
    {q' : Fin (c + 1) → (K ⟶ (Y _⦋0⦌) _⦋0⦌)}
    {γ' : Fin (c + 1) → (K ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌))}
    (ez : z ≫ (Y.map θ.op).app (op ⦋0⦌) = z') (eq : ∀ v, q (θ.toOrderHom v) = q' v)
    (eγ : ∀ v, γ (θ.toOrderHom v) = γ' v)
    (h₀' : ∀ v, z' ≫ vertexMap Y v = γ' v ≫ pathSpace.ev _ 0)
    (h₁' : ∀ v, q' v = γ' v ≫ pathSpace.ev _ 1) :
    levelMap θ (pinnedPowerPoint z q γ h₀ h₁) = pinnedPowerPoint z' q' γ' h₀' h₁' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine mk_comp_map
    (hf := (congrArg (fun t => t.app (op ⦋0⦌)) ((vertexLeg (powerSpace K Y)).naturality θ.op)).symm)
    (hg := (congrArg (fun t => t.app (op ⦋0⦌)) ((markLeg (powerSpace K Y)).naturality θ.op)).symm)
    _ _ _ ?_ ?_ ?_
  · exact (curry_fst_comp z _).trans (by rw [ez])
  · refine vertexPower.hom_ext fun v ↦ ?_
    refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
    refine ((Category.assoc _ _ _).trans (congrArg (familyMarks q ≫ ·)
      (vertexPower.flip_obj_map_π _ θ.op v))).trans ?_
    exact (vertexPower.lift_π _ _).trans (congrArg (fun t ↦ (SSet.const (familyPoint t) :
      Δ[0] ⟶ discrete.obj (levelPoint (powerSpace K Y) 0))) (eq v))
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    refine vertexPower.hom_ext fun v ↦ ?_
    refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
    refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (vertexPower.flip_obj_map_π _ θ.op v))).trans ?_
    exact (vertexPower.lift_π _ _).trans (congrArg swapPath (eγ v))

end BraidedDualizability.FFT
