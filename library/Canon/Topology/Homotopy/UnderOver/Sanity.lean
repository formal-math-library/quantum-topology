import Canon.Topology.Homotopy.UnderOver
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

universe u

open CategoryTheory unitInterval

namespace HomotopyUnderOver.Sanity

/-- `S⁰ = (Bool, false)`. -/
abbrev S0 : PointedTopCat.{0} := PointedTopCat.of Bool false

/-- `(ℝ, 0)`. -/
abbrev R0 : PointedTopCat.{0} := PointedTopCat.of ℝ 0

/-- The one-point based space. -/
abbrev P0 : PointedTopCat.{0} := PointedTopCat.of PUnit PUnit.unit

/-- The based map constant at the basepoint. -/
def constMap (X Y : PointedTopCat.{u}) : X ⟶ Y :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const X.right Y.pt)) (by ext; rfl)

/-- The straight-line contraction of `ℝ` to `0`, `(t, x) ↦ (1 - t) x`. -/
def realShrink : ContinuousMap.Homotopy (ContinuousMap.id ℝ) (ContinuousMap.const ℝ (0 : ℝ)) where
  toFun p := (1 - (p.1 : ℝ)) * p.2
  continuous_toFun := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    continuous_snd
  map_zero_left _ := by simp
  map_one_left _ := by simp

/-- The fibrewise contraction of `ℝ × ℝ` onto `ℝ × 0`, `(t, (x, y)) ↦ (x, t y)`. -/
def fiberShrink : ContinuousMap.Homotopy
    (⟨fun p : ℝ × ℝ ↦ (p.1, 0), by fun_prop⟩ : C(ℝ × ℝ, ℝ × ℝ)) (ContinuousMap.id _) where
  toFun q := (q.2.1, (q.1 : ℝ) * q.2.2)
  continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
  map_zero_left _ := by simp
  map_one_left _ := by simp

/-- A morphism of based spaces carries basepoint to basepoint. -/
theorem hom_right_pt {X Y : PointedTopCat.{u}} (f : X ⟶ Y) : f.right.hom X.pt = Y.pt := by
  simp only [PointedTopCat.pt, ← Under.w f]
  rfl

/-- Based homotopy is a congruence on `T`. -/
instance congruence_homotopic : Congruence PointedTopCat.homotopic.{u} :=
  { equivalence := ⟨fun _ ↦ ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_singleton.mpr
        (hom_right_pt _)), fun h ↦ ContinuousMap.HomotopicWith.symm h,
      fun h h' ↦ ContinuousMap.HomotopicWith.trans h h'⟩
    comp_left := fun f _ _ ⟨F⟩ ↦ ⟨⟨F.toHomotopy.compContinuousMap f.right.hom,
      fun t _ hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        exact (F.prop t) (by simpa using hom_right_pt f)⟩⟩
    comp_right := fun g ⟨F⟩ ↦ ⟨⟨(ContinuousMap.Homotopy.refl g.right.hom).comp F.toHomotopy,
      fun t _ hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        simpa using (congrArg g.right ((F.prop t) rfl)).trans (hom_right_pt g)⟩⟩ }

/-- Characterisation: two based maps have the same class in `[X, Y]` iff they are homotopic
through basepoint-preserving maps. Catches `[X, Y]` formed with free homotopies, with equality,
or with the total relation. Catalogue: ht-not-based-homotopy-classes-of-maps. -/
theorem homotopyClasses_mk_eq_iff {X Y : PointedTopCat.{u}} (f g : X ⟶ Y) :
    (Quot.mk _ f : (PointedTopCat.homotopyClasses X Y).X) = Quot.mk _ g ↔
      ContinuousMap.BasedHomotopic f.right.hom g.right.hom X.pt Y.pt :=
  Quotient.functor_map_eq_iff PointedTopCat.homotopic f g

/-- Non-degeneracy: in `[S⁰, S⁰]` the class of the identity is not the basepoint. Catches a
quotient by a relation identifying all based maps, and a basepoint taken to be the identity
class. Catalogue: ht-not-based-homotopy-classes-of-maps. -/
theorem homotopyClasses_bool_id_ne_point :
    (Quot.mk _ (𝟙 S0) : (PointedTopCat.homotopyClasses S0 S0).X) ≠
      (PointedTopCat.homotopyClasses S0 S0).point := by
  intro h
  obtain ⟨F⟩ := (Quotient.functor_map_eq_iff PointedTopCat.homotopic (𝟙 S0)
    (constMap S0 S0)).mp h
  have : DiscreteTopology S0.right := inferInstanceAs (DiscreteTopology Bool)
  have hc : Continuous fun t : I ↦ F (t, true) := by fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  exact Bool.noConfusion
    (((F.apply_zero true).symm.trans this).trans (F.apply_one true) : true = false)

/-- `(ℝ, 0)` contracts to its basepoint, so in `[(ℝ, 0), (ℝ, 0)]` the class of the
identity is the basepoint. Catches `[X, Y]` taken to be the set of based maps (no quotient).
Catalogue: ht-not-based-homotopy-classes-of-maps. -/
theorem homotopyClasses_real_id_eq_point :
    (Quot.mk _ (𝟙 R0) : (PointedTopCat.homotopyClasses R0 R0).X) =
      (PointedTopCat.homotopyClasses R0 R0).point :=
  CategoryTheory.Quotient.sound PointedTopCat.homotopic (f₁ := 𝟙 R0) (f₂ := constMap R0 R0)
    ⟨⟨realShrink, fun t x hx ↦ by
      rw [Set.mem_singleton_iff] at hx ⊢
      subst hx
      exact mul_zero (1 - (t : ℝ))⟩⟩

/-- Degenerate case, one-point target: `[X, *]` has a single element. Catches a quotient that
distinguishes maps by more than their values (e.g. by a chosen homotopy or by the source).
Catalogue: ht-not-based-homotopy-classes-of-maps. -/
theorem homotopyClasses_to_point_subsingleton (X : PointedTopCat.{u}) :
    Subsingleton (PointedTopCat.homotopyClasses X (PointedTopCat.of PUnit PUnit.unit)).X := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨f, rfl⟩ := Quot.exists_rep a
  obtain ⟨g, rfl⟩ := Quot.exists_rep b
  congr 1
  ext x
  rfl

/-- Degenerate case, one-point source: `[*, Y]` has a single element, since a based map out of
the point is the basepoint of `Y`. Catches `[X, Y]` formed from unbased maps.
Catalogue: ht-not-based-homotopy-classes-of-maps. -/
theorem homotopyClasses_from_point_subsingleton (Y : PointedTopCat.{u}) :
    Subsingleton (PointedTopCat.homotopyClasses (PointedTopCat.of PUnit PUnit.unit) Y).X := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨f, rfl⟩ := Quot.exists_rep a
  obtain ⟨g, rfl⟩ := Quot.exists_rep b
  congr 1
  ext x
  exact (congrArg (fun k ↦ k.hom x) (Under.w f)).trans
    (congrArg (fun k ↦ k.hom x) (Under.w g)).symm

/-- As spaces under the point, the identity of `ℝ` and the constant map at `0` are
homotopic under the point. Catches homotopy under `A` demanding the homotopy be stationary on all
of `X` (equality) rather than on the image of `A`.
Catalogue: ht-def-cofiber-homotopy-equivalence. -/
theorem homotopicUnder_real_id_const :
    TopCat.homotopicUnder _ (𝟙 R0) (constMap R0 R0) :=
  ⟨{ toHomotopy := realShrink
     prop' := by
       rintro t x ⟨⟨⟩, rfl⟩
       exact mul_zero (1 - (t : ℝ)) }⟩

/-- Agreement: for spaces under the point (based spaces), homotopy under the point is based
homotopy. Catches homotopy under `A` with the condition on `A` imposed only at the ends (free
homotopy). Catalogue: ht-def-cofiber-homotopy-equivalence. -/
theorem homotopicUnder_point_iff {X Y : PointedTopCat.{u}} (f g : X ⟶ Y) :
    TopCat.homotopicUnder _ f g ↔ PointedTopCat.homotopic f g := by
  constructor
  · rintro ⟨F⟩
    exact ⟨{ toHomotopy := F.toHomotopy
             prop' := fun t x hx ↦ by
               rw [Set.mem_singleton_iff] at hx ⊢
               subst hx
               exact (F.prop t X.pt ⟨PUnit.unit, rfl⟩).trans (hom_right_pt f) }⟩
  · rintro ⟨F⟩
    exact ⟨{ toHomotopy := F.toHomotopy
             prop' := by
               rintro t x ⟨⟨⟩, rfl⟩
               exact (F.prop t (Set.mem_singleton X.pt)).trans (hom_right_pt f).symm }⟩

/-- `(ℝ, 0) → *` is a cofiber homotopy equivalence under the point, with inverse the
inclusion of `0`. Catches a definition demanding a strict inverse (an isomorphism under `A`).
Catalogue: ht-def-cofiber-homotopy-equivalence. -/
theorem isCofiberHomotopyEquiv_real_point :
    TopCat.IsCofiberHomotopyEquiv (constMap R0 P0) := by
  refine ⟨constMap P0 R0, ⟨{ toHomotopy := realShrink.symm, prop' := ?_ }⟩,
    ContinuousMap.HomotopicRel.refl _⟩
  rintro t x ⟨⟨⟩, rfl⟩
  exact mul_zero (1 - (σ t : ℝ))

/-- Non-instance: the inclusion `* → S⁰` of the basepoint is not a cofiber homotopy equivalence,
although it has a left inverse under the point. Catches a definition asking only `g ∘ f ≃ 1`.
Catalogue: ht-def-cofiber-homotopy-equivalence. -/
theorem not_isCofiberHomotopyEquiv_point_bool :
    ¬ TopCat.IsCofiberHomotopyEquiv (constMap P0 S0) := by
  rintro ⟨g, -, ⟨F⟩⟩
  have : DiscreteTopology S0.right := inferInstanceAs (DiscreteTopology Bool)
  have hc : Continuous fun t : I ↦ F (t, true) := by fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  exact Bool.noConfusion
    (((F.apply_zero true).symm.trans this).trans (F.apply_one true) : false = true)

/-- Degenerate case `A = ∅`: a map of spaces under the empty space is a cofiber homotopy
equivalence iff it is a homotopy equivalence. Catches homotopies under `A` that are not
homotopies, or an inverse required to be strict.
Catalogue: ht-def-cofiber-homotopy-equivalence. -/
theorem isCofiberHomotopyEquiv_empty_iff {X Y : Under (TopCat.of PEmpty.{u + 1})}
    (f : X ⟶ Y) : TopCat.IsCofiberHomotopyEquiv f ↔ f.right.hom.IsHomotopyEquiv := by
  have hS : ∀ Z : Under (TopCat.of PEmpty.{u + 1}), Set.range Z.hom.hom = ∅ :=
    fun Z ↦ Set.range_eq_empty_iff.mpr ⟨fun x ↦ PEmpty.elim x⟩
  constructor
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨g.right.hom, ContinuousMap.HomotopicRel.homotopic h₁,
      ContinuousMap.HomotopicRel.homotopic h₂⟩
  · rintro ⟨g, h₁, h₂⟩
    refine ⟨Under.homMk (TopCat.ofHom g) (by ext x; exact PEmpty.elim x), ?_, ?_⟩
    · show ContinuousMap.HomotopicRel _ _ (Set.range X.hom.hom)
      rw [hS X, ContinuousMap.homotopicRel_empty]
      exact h₁
    · show ContinuousMap.HomotopicRel _ _ (Set.range Y.hom.hom)
      rw [hS Y, ContinuousMap.homotopicRel_empty]
      exact h₂

/-- `ℝ` over `ℝ` by squaring. -/
abbrev sqOver : Over (TopCat.of ℝ) :=
  Over.mk (TopCat.ofHom ⟨fun x : ℝ ↦ x ^ 2, by fun_prop⟩)

/-- The point over `1 ∈ ℝ`. -/
abbrev oneOver : Over (TopCat.of ℝ) :=
  Over.mk (TopCat.ofHom (ContinuousMap.const PUnit.{1} (1 : ℝ)))

/-- The point `c` of the fibre `{±1}` of squaring over `1`, as a map over `ℝ`. -/
def ptOver (c : ℝ) (hc : c ^ 2 = 1) : oneOver ⟶ sqOver :=
  Over.homMk (TopCat.ofHom (ContinuousMap.const PUnit c)) (by ext; exact hc)

/-- Non-instance: the points `1` and `-1` of the fibre of `x ↦ x²` over `1` are not homotopic
over `ℝ` (the fibre `{±1}` is disconnected), though they are homotopic in `ℝ`. Catches homotopy
over `B` in which the stages `h_t` need not be maps over `B`. Catalogue: ht-def-homotopy-over-b. -/
theorem not_homotopicOver_sq :
    ¬ TopCat.homotopicOver _ (ptOver 1 (by norm_num)) (ptOver (-1) (by norm_num)) := by
  rintro ⟨F⟩
  let γ : I → ℝ := fun t ↦ F (t, PUnit.unit)
  have hc : Continuous γ := F.continuous.comp (continuous_id.prodMk continuous_const)
  have h₀ : γ 0 = 1 := F.apply_zero _
  have h₁ : γ 1 = -1 := F.apply_one _
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hc
    (show (0 : ℝ) ∈ Set.Icc (γ 1) (γ 0) from ⟨by norm_num [h₁], by norm_num [h₀]⟩)
  have h₂ : γ t ^ 2 = 1 := ContinuousMap.congr_fun (F.prop t) PUnit.unit
  rw [ht] at h₂
  norm_num at h₂

/-- Degenerate case `B = *`: homotopy over the point is homotopy. Catches homotopy over `B`
demanding more than the maps over `B` condition (e.g. equality of the maps).
Catalogue: ht-def-homotopy-over-b. -/
theorem homotopicOver_point_iff {D E : Over (TopCat.of PUnit.{u + 1})} (f g : D ⟶ E) :
    TopCat.homotopicOver _ f g ↔ f.left.hom.Homotopic g.left.hom :=
  ⟨fun ⟨F⟩ ↦ ⟨F.toHomotopy⟩,
    fun ⟨F⟩ ↦ ⟨{ toHomotopy := F, prop' := fun _ ↦ ContinuousMap.ext fun _ ↦ rfl }⟩⟩

/-- `ℝ × ℝ` over `ℝ` by the first projection. -/
abbrev planeOver : Over (TopCat.of ℝ) :=
  Over.mk (TopCat.ofHom (ContinuousMap.fst : C(ℝ × ℝ, ℝ)))

/-- `ℝ` over itself. -/
abbrev lineOver : Over (TopCat.of ℝ) := Over.mk (𝟙 (TopCat.of ℝ))

/-- The projection `ℝ × ℝ → ℝ`, as a map over `ℝ`. -/
def projOver : planeOver ⟶ lineOver :=
  Over.homMk (TopCat.ofHom (ContinuousMap.fst : C(ℝ × ℝ, ℝ))) (by ext; rfl)

/-- The zero section `ℝ → ℝ × ℝ`, as a map over `ℝ`. -/
def zeroSection : lineOver ⟶ planeOver :=
  Over.homMk (TopCat.ofHom ⟨fun x : ℝ ↦ (x, 0), by fun_prop⟩) (by ext; rfl)

/-- Catches a definition demanding a strict inverse over `B`.
Catalogue: ht-def-homotopy-over-b. -/
theorem isHomotopyEquivOver_proj : TopCat.IsHomotopyEquivOver projOver :=
  ⟨zeroSection, ⟨{ toHomotopy := fiberShrink, prop' := fun _ ↦ ContinuousMap.ext fun _ ↦ rfl }⟩,
    ContinuousMap.HomotopicWith.refl _ (ContinuousMap.ext fun _ ↦ rfl)⟩

/-- The point over the point. -/
abbrev ptOverPt : Over (TopCat.of PUnit.{1}) := Over.mk (𝟙 (TopCat.of PUnit.{1}))

/-- `Bool` over the point. -/
abbrev boolOverPt : Over (TopCat.of PUnit.{1}) :=
  Over.mk (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit))

/-- Non-instance: the inclusion of `false` into `Bool`, over the point, is not a homotopy
equivalence over the point, though it has a left inverse. Catches a definition asking only
`g ∘ f ≃ 1`. Catalogue: ht-def-homotopy-over-b. -/
theorem not_isHomotopyEquivOver_point_bool :
    ¬ TopCat.IsHomotopyEquivOver
      (Over.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{1} false)) (by ext) :
        ptOverPt ⟶ boolOverPt) := by
  rintro ⟨g, -, ⟨F⟩⟩
  have : DiscreteTopology boolOverPt.left := inferInstanceAs (DiscreteTopology Bool)
  have hc : Continuous fun t : I ↦ F (t, true) := by fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  exact Bool.noConfusion
    (((F.apply_zero true).symm.trans this).trans (F.apply_one true) : false = true)

end HomotopyUnderOver.Sanity
