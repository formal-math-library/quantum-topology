import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Published2.LocalCoefficients.LocalSystem
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Tests for systems of local coefficients

* first properties: every path acts bijectively, so that a family of modules concentrated in one
  point is no system;
* the system of a covering space, spanned by the points of the fibres;
* the values of the pullback, the constant system, the dual system and the systems of rank one;
* the systems of rank one are the characters of the fundamental group, and every system whose
  fibres are free of rank one is of this kind;
* the systems on the circle with a given unit as monodromy.
-/

namespace Published2.LocalCoefficients.Tests

universe u u' u'' v w

open CategoryTheory

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

section System

/-- The systems are the local systems of the library with values in the category of modules. -/
theorem localSystem_eq :
    LocalSystem.{u, v, w} R X = GroupoidRing.LocalSystem (ModuleCat.{w} R) X :=
  rfl

/-- Every homotopy class of paths acts by a bijection. -/
theorem map_bijective (L : LocalSystem.{u, v, w} R X) {x y : FundamentalGroupoid X} (γ : x ⟶ y) :
    Function.Bijective (L.map γ) :=
  ConcreteCategory.bijective_of_isIso (L.map γ)

/-- Non-example: on a path-connected space no system of local coefficients has the zero module at
one point and a non-zero module at another. -/
theorem nontrivial_obj [PathConnectedSpace X] (L : LocalSystem.{u, v, w} R X) (x y : X)
    [Nontrivial (L.obj ⟨x⟩)] : Nontrivial (L.obj ⟨y⟩) :=
  (map_bijective L (FundamentalGroupoid.fromPath
    (.mk (PathConnectedSpace.somePath x y)))).injective.nontrivial

variable (R) in
/-- The system of a covering map `p : E → X`.  Its fibre over `x` is the free module on the points
of `E` over `x`, and a path carries a point to the end of the lifted path. -/
noncomputable def coveringSystem {E : Type w} [TopologicalSpace E] {p : E → X} (hp : IsCoveringMap p) :
    LocalSystem.{u, v, max v w} R X where
  obj x := ModuleCat.of R (p ⁻¹' {x.as} →₀ R)
  map γ := ModuleCat.ofHom (Finsupp.lmapDomain R R (hp.monodromy γ))
  map_id x := ModuleCat.hom_ext <| by
    rw [show (𝟙 x : x ⟶ x) = Path.Homotopic.Quotient.refl x.as from rfl, hp.monodromy_refl]
    exact Finsupp.lmapDomain_id R R
  map_comp γ δ := ModuleCat.hom_ext <| by
    rw [show hp.monodromy (γ ≫ δ) = hp.monodromy δ ∘ hp.monodromy γ from
      funext (hp.monodromy_trans_apply γ δ)]
    exact Finsupp.lmapDomain_comp R R _ _

/-- In the system of a covering map a lifted path carries its beginning to its end. -/
theorem coveringSystem_map {E : Type w} [TopologicalSpace E] {p : E → X} (hp : IsCoveringMap p)
    {a b : E} (Γ : Path a b) :
    (coveringSystem R hp).map (FundamentalGroupoid.fromPath (.mk (Γ.map hp.continuous)))
      (Finsupp.single ⟨a, rfl⟩ 1) = Finsupp.single ⟨b, rfl⟩ 1 :=
  Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · 1) (hp.monodromy_map (.mk Γ)))

end System

section Pullback

variable {Y : Type u'} [TopologicalSpace Y] {Z : Type u''} [TopologicalSpace Z]

/-- The fibre of the pullback over `x` is the fibre over `f x`. -/
theorem pullback_obj (f : C(X, Y)) (L : LocalSystem.{u', v, w} R Y) (x : X) :
    (pullback f L).obj ⟨x⟩ = L.obj ⟨f x⟩ :=
  rfl

/-- A path `γ` acts on the pullback in the way the path `f ∘ γ` does. -/
theorem pullback_map (f : C(X, Y)) (L : LocalSystem.{u', v, w} R Y) {x x' : X} (γ : Path x x') :
    (pullback f L).map (FundamentalGroupoid.fromPath (.mk γ)) =
      L.map (FundamentalGroupoid.fromPath (.mk (γ.map f.continuous))) :=
  rfl

/-- The pullback along the identity is the system itself. -/
theorem pullback_id (L : LocalSystem.{u, v, w} R X) : pullback (.id X) L = L := by
  rw [pullback, FundamentalGroupoid.map_id, Functor.id_comp]

/-- The pullback along a composite is the pullback of the pullback. -/
theorem pullback_comp (g : C(Y, Z)) (f : C(X, Y)) (L : LocalSystem.{u'', v, w} R Z) :
    pullback (g.comp f) L = pullback f (pullback g L) := by
  rw [pullback, FundamentalGroupoid.map_comp, Functor.assoc]
  rfl

/-- The pullback of a constant system is constant. -/
theorem pullback_constant (f : C(X, Y)) (A : ModuleCat.{w} R) :
    pullback f (constant Y A) = constant X A :=
  rfl

end Pullback

section Constant

/-- Every fibre of the constant system is its value, and every path acts by the identity. -/
theorem constant_map (A : ModuleCat.{w} R) {x y : FundamentalGroupoid X} (γ : x ⟶ y) (a : A) :
    (constant X A : LocalSystem.{u, v, w} R X).map γ a = a :=
  rfl

/-- On a simply connected space every system is isomorphic to a constant one. -/
theorem nonempty_iso_constant [SimplyConnectedSpace X] (L : LocalSystem.{u, v, w} R X) (x : X) :
    Nonempty (L ≅ constant X (L.obj ⟨x⟩)) := by
  let p (y : FundamentalGroupoid X) : FundamentalGroupoid.mk x ⟶ y :=
    FundamentalGroupoid.fromPath (.mk (PathConnectedSpace.somePath x y.as))
  have h {y z : FundamentalGroupoid X} (γ : y ⟶ z) : p y ≫ γ = p z :=
    Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _
  let e (y : FundamentalGroupoid X) : L.obj ⟨x⟩ ≅ L.obj y := asIso (L.map (p y))
  exact ⟨(NatIso.ofComponents (F := constant X (L.obj ⟨x⟩)) e fun {y z} γ =>
    (Category.id_comp _).trans ((congrArg L.map (h γ)).symm.trans (L.map_comp (p y) γ))).symm⟩

end Constant

section Dual

/-- The action of a path on the dual system respects the values of linear forms. -/
theorem dual_map_apply (L : LocalSystem.{u, v, w} R X) {x y : FundamentalGroupoid X} (γ : x ⟶ y)
    (φ : Module.Dual R (L.obj x)) (a : L.obj x) :
    (show Module.Dual R (L.obj y) from (dual L).map γ φ) (L.map γ a) = φ a := by
  change φ (L.map (Groupoid.inv γ) (L.map γ a)) = φ a
  rw [← ConcreteCategory.comp_apply, ← L.map_comp, Groupoid.comp_inv, L.map_id]
  rfl

end Dual

section Units

/-- A path acts on the system of rank one by the multiplication by its unit. -/
theorem ofUnits_map (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ) {x y : FundamentalGroupoid X}
    (γ : x ⟶ y) (a : R) :
    ((ofUnits χ).map γ (a : (ofUnits χ).obj x) : R) = Units.val (χ.map γ) * a :=
  rfl

/-- If the unit of a path from `x` to `y` is `u y / u x`, then the values of the function `u` are
carried to each other by all paths. -/
theorem ofUnits_map_section {χ : FundamentalGroupoid X ⥤ SingleObj Rˣ} (u : X → Rˣ)
    (h : ∀ {x y : FundamentalGroupoid X} (γ : x ⟶ y),
      Units.val (χ.map γ) * (u x.as : R) = u y.as) {x y : FundamentalGroupoid X} (γ : x ⟶ y) :
    ((ofUnits χ).map γ ((u x.as : R) : (ofUnits χ).obj x) : R) = (u y.as : R) :=
  h γ

/-- The dual of a system of rank one is the system of the inverse units. -/
theorem nonempty_dual_ofUnits_iso {χ χ' : FundamentalGroupoid X ⥤ SingleObj Rˣ}
    (h : ∀ {x y : FundamentalGroupoid X} (γ : x ⟶ y),
      Units.val (χ'.map γ) * Units.val (χ.map γ) = 1) :
    Nonempty (dual (ofUnits χ) ≅ ofUnits χ') := by
  refine ⟨NatIso.ofComponents (fun x => (LinearMap.ringLmapEquivSelf R R R).toModuleIso)
    fun {x y} γ => ModuleCat.hom_ext (LinearMap.ext fun φ : Module.Dual R R => ?_)⟩
  have h' : Units.val (χ.map γ) * Units.val (χ.map (Groupoid.inv γ)) = 1 := by
    rw [← Units.val_mul, ← SingleObj.comp_as_mul, ← χ.map_comp, Groupoid.inv_comp, χ.map_id]
    rfl
  refine (map_smul φ (Units.val (χ.map (Groupoid.inv γ))) (1 : R)).trans
    (congrArg (· * φ (1 : R)) ?_)
  rw [← one_mul (Units.val (χ.map (Groupoid.inv γ))), ← h γ, mul_assoc, h', mul_one]

/-- Every system whose fibres are free of rank one is given by units. -/
theorem exists_iso_ofUnits (L : LocalSystem.{u, v, v} R X) (e : ∀ x, L.obj x ≃ₗ[R] R) :
    ∃ χ : FundamentalGroupoid X ⥤ SingleObj Rˣ, Nonempty (L ≅ ofUnits χ) := by
  have h {x y : FundamentalGroupoid X} (γ : x ⟶ y) (a : L.obj x) :
      e y (L.map γ a) = e y (L.map γ ((e x).symm 1)) * e x a := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
      LinearEquiv.symm_apply_apply]
  have h' {x y : FundamentalGroupoid X} (γ : x ⟶ y) (δ : y ⟶ x) (hγ : γ ≫ δ = 𝟙 x) :
      e x (L.map δ ((e y).symm 1)) * e y (L.map γ ((e x).symm 1)) = 1 := by
    rw [← h, ← ConcreteCategory.comp_apply, ← L.map_comp, hγ, L.map_id]
    exact (e x).apply_symm_apply 1
  let u {x y : FundamentalGroupoid X} (γ : x ⟶ y) : Rˣ :=
    { val := e y (L.map γ ((e x).symm 1))
      inv := e x (L.map (Groupoid.inv γ) ((e y).symm 1))
      val_inv := h' (Groupoid.inv γ) γ (Groupoid.inv_comp γ)
      inv_val := h' γ (Groupoid.inv γ) (Groupoid.comp_inv γ) }
  refine ⟨{ obj := fun _ => SingleObj.star _
            map := u
            map_id := fun x => Units.ext ?_
            map_comp := fun {x y z} γ δ => Units.ext ?_ },
    ⟨NatIso.ofComponents (fun x => (e x).toModuleIso) fun {x y} γ => ?_⟩⟩
  · change e x (L.map (𝟙 x) ((e x).symm 1)) = 1
    rw [L.map_id]
    exact (e x).apply_symm_apply 1
  · change e z (L.map (γ ≫ δ) ((e x).symm 1)) = e z (L.map δ ((e y).symm 1)) * _
    rw [L.map_comp, ConcreteCategory.comp_apply, h]
  · exact ModuleCat.hom_ext (LinearMap.ext (h γ))

/-- The characters of the fundamental group of a path-connected space are the monodromies of the
systems of rank one. -/
theorem exists_map_eq [PathConnectedSpace X] (x : X) (ρ : FundamentalGroup X x →* Rˣ) :
    ∃ χ : FundamentalGroupoid X ⥤ SingleObj Rˣ, ∀ γ : FundamentalGroup X x, χ.map γ = ρ γ := by
  let p (y : FundamentalGroupoid X) : FundamentalGroupoid.mk x ⟶ y :=
    FundamentalGroupoid.fromPath (.mk (PathConnectedSpace.somePath x y.as))
  let q {y z : FundamentalGroupoid X} (γ : y ⟶ z) : FundamentalGroup X x :=
    p y ≫ γ ≫ Groupoid.inv (p z)
  have h {y z w : FundamentalGroupoid X} (γ : y ⟶ z) (δ : z ⟶ w) : q (γ ≫ δ) = q δ * q γ := by
    rw [End.mul_def]
    simp [q]
  have h' (y : FundamentalGroupoid X) : q (𝟙 y) = 1 :=
    (congrArg (p y ≫ ·) (Category.id_comp _)).trans (Groupoid.comp_inv (p y))
  refine ⟨{ obj := fun _ => SingleObj.star _
            map := fun γ => ρ (q γ)
            map_id := fun y => (congrArg ρ (h' y)).trans (map_one ρ)
            map_comp := fun γ δ => (congrArg ρ (h γ δ)).trans (map_mul ρ _ _) }, fun γ => ?_⟩
  let r : FundamentalGroup X x := p ⟨x⟩
  have hr : q γ = r⁻¹ * γ * r := rfl
  change ρ (q γ) = ρ γ
  rw [hr, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]

/-- For each unit `u` there is a functor to the units on the circle whose value on the loop running
`k` times around the circle is `u ^ k`. -/
theorem exists_circle (u : Rˣ) : ∃ χ : FundamentalGroupoid Circle ⥤ SingleObj Rˣ, ∀ k : ℤ,
    χ.map (FundamentalGroupoid.fromPath (.mk (Circle.loop 0 k))) = u ^ k := by
  obtain ⟨χ, hχ⟩ := exists_map_eq (Circle.exp 0)
    ((zpowersHom Rˣ u).comp (Circle.fundamentalGroupEquiv (Circle.exp 0)).toMonoidHom)
  refine ⟨χ, fun k => (hχ _).trans ?_⟩
  change zpowersHom Rˣ u (Circle.fundamentalGroupEquiv _ _) = u ^ k
  rw [Circle.fundamentalGroupEquiv_loop]
  rfl

/-- For each unit `u` there is a system of rank one on the circle on which the loop running `k`
times around the circle acts by the multiplication by `u ^ k`. -/
theorem exists_circle_ofUnits (u : Rˣ) : ∃ χ : FundamentalGroupoid Circle ⥤ SingleObj Rˣ,
    ∀ (k : ℤ) (a : R), ((ofUnits χ).map (FundamentalGroupoid.fromPath (.mk (Circle.loop 0 k)))
      (a : (ofUnits χ).obj ⟨Circle.exp 0⟩) : R) = Units.val (u ^ k) * a :=
  (exists_circle u).imp fun _ hχ k a => congrArg (fun v : Rˣ => (v : R) * a) (hχ k)

/-- A system of rank one on which some loop acts by a unit other than `1` is not isomorphic to a
constant system. -/
theorem isEmpty_iso_constant (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ) {x : FundamentalGroupoid X}
    (γ : x ⟶ x) (hγ : Units.val (χ.map γ) ≠ 1) (A : ModuleCat.{v} R) :
    IsEmpty (ofUnits χ ≅ constant X A) := by
  refine ⟨fun e => hγ ?_⟩
  have h := e.hom.naturality γ
  have h' : (ofUnits χ).map γ = 𝟙 _ := by
    rw [← cancel_mono (e.hom.app x), h, Category.id_comp]
    exact Category.comp_id _
  have := congrArg (fun f => f.hom (1 : R)) h'
  exact (mul_one _).symm.trans this

end Units

end Published2.LocalCoefficients.Tests
