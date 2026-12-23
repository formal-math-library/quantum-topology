/-
Tests for the holonomy functor.
-/
import Canon.FiniteGauge.Holonomy.Sanity
import Canon.FiniteGauge.PrincipalBundle.Sanity
import Canon.Lemmas.Covering.SemilocalBridge
import Canon.Published2.FiniteGauge.HolonomyFunctor

/-!
# Tests for the holonomy functor

* The objects and the arrows: the end of the lift of a loop, and the element that carries the
  chosen point of the target to the image of the chosen point of the source.
* Other points in the fibres give an isomorphic functor, by the elements that move the points.
* Over a path-connected space the functor is faithful; over a locally path-connected one it is
  full as well; over a semilocally simply connected one it is an equivalence, for example over
  the circle.  So isomorphism classes of bundles are homomorphisms up to conjugation.
* Over two points it is not faithful.
* The trivial bundle, its automorphisms, and the connected double cover of the circle.
-/

namespace Published2.FiniteGaugeTests

universe u v

open CategoryTheory MulOpposite

open Published2.FiniteGauge _root_.FiniteGauge _root_.FiniteGauge.PrincipalBundleB

section General

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] (x : X)
  (e : ∀ P : PrincipalBundleB Γ X, P.proj ⁻¹' {x})

/-- The homomorphism of a bundle sends a class of loops to the element that moves the chosen
point to the end of the lift of a loop. -/
theorem op_holonomyFunctor_obj_smul (P : PrincipalBundleB Γ X) (γ : FundamentalGroup X x) :
    op (HomGroupoid.toMonoidHom ((holonomyFunctor x e).obj P) γ) •
        (e P : P.TotalSpace) =
      P.isQuotientCoveringMap.isCoveringMap.monodromy γ (e P) :=
  P.op_holonomy_smul (e P) γ

/-- The arrow of a morphism is labelled by the element that moves the chosen point of the target
to the image of the chosen point of the source. -/
theorem op_label_holonomyFunctor_map_smul {P Q : PrincipalBundleB Γ X} (φ : P ⟶ Q) :
    op (HomGroupoid.label ((holonomyFunctor x e).map φ)) •
      (e Q : Q.TotalSpace) = Hom.toFun φ (e P) :=
  Q.isQuotientCoveringMap.fiberEquivGroup_smul_self (e Q)

/-- The label of an arrow is determined by the point to which it moves a point. -/
theorem eq_of_op_smul_eq {Q : PrincipalBundleB Γ X} (q : Q.TotalSpace) {g h : Γ}
    (hgh : op g • q = op h • q) : g = h :=
  have := Q.isQuotientCoveringMap.isCancelSMul
  op_injective (IsCancelSMul.right_cancel _ _ q hgh)

/-- The arrows of the action groupoid with one label are equal. -/
theorem hom_ext {H : Type*} [Group H] {ρ ρ' : HomGroupoid H Γ} {a b : ρ ⟶ ρ'}
    (h : HomGroupoid.label a = HomGroupoid.label b) : a = b :=
  Subtype.ext h

/-- The holonomies of a bundle at two points of one fibre are joined by the arrow that is labelled
by the element which moves the second point to the first. -/
theorem exists_arrow (P : PrincipalBundleB Γ X) {x : X} (p q : P.proj ⁻¹' {x}) :
    ∃ a : HomGroupoid.of (P.holonomy p) ⟶ HomGroupoid.of (P.holonomy q),
      op (HomGroupoid.label a) • (q : P.TotalSpace) = p := by
  obtain ⟨c, hc⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp (p.2.trans q.2.symm)
  refine ⟨⟨unop c, MonoidHom.ext fun γ => ?_⟩, hc⟩
  have h := P.holonomy_smul q (unop c) γ
  rw [show (⟨op (unop c) • (q : P.TotalSpace),
    (P.isQuotientCoveringMap.map_smul (op (unop c))).trans q.2⟩ : P.proj ⁻¹' {x}) = p from
      Subtype.ext hc] at h
  change unop c * P.holonomy p γ * (unop c)⁻¹ = P.holonomy q γ
  rw [h]
  group

/-- **The points in the fibres do not matter**: for other points the functor is isomorphic, and
the isomorphism at a bundle `P` is labelled by the element that moves the second point of `P` to
the first. -/
theorem exists_iso_holonomyFunctor (e' : ∀ P : PrincipalBundleB Γ X, P.proj ⁻¹' {x}) :
    ∃ η : holonomyFunctor x e ≅ holonomyFunctor x e',
      ∀ P, op (HomGroupoid.label (η.hom.app P)) • (e' P : P.TotalSpace) = e P := by
  choose a ha using fun P : PrincipalBundleB Γ X => exists_arrow P (e P) (e' P)
  refine ⟨NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm (a P)) fun {P Q} φ => ?_,
    ha⟩
  refine hom_ext (eq_of_op_smul_eq (e' Q : Q.TotalSpace) ?_)
  change op (HomGroupoid.label (a Q) * HomGroupoid.label ((holonomyFunctor x e).map φ)) •
      (e' Q : Q.TotalSpace) =
    op (HomGroupoid.label ((holonomyFunctor x e').map φ) * HomGroupoid.label (a P)) •
      (e' Q : Q.TotalSpace)
  rw [op_mul, op_mul, mul_smul, mul_smul, ha, op_label_holonomyFunctor_map_smul,
    op_label_holonomyFunctor_map_smul, ← Hom.map_smul', ha]

/-- **Faithful** over a path-connected space: two morphisms that agree at one point are equal. -/
theorem faithful_holonomyFunctor [PathConnectedSpace X] : (holonomyFunctor x e).Faithful where
  map_injective {P Q φ ψ} h := by
    have h' : Hom.toFun φ (e P) = Hom.toFun ψ (e P) := by
      rw [← op_label_holonomyFunctor_map_smul x e φ, h, op_label_holonomyFunctor_map_smul]
    exact Hom.ext (P.isQuotientCoveringMap.eq_of_equivariant Q.isQuotientCoveringMap
      φ.continuous_toFun ψ.continuous_toFun φ.proj_toFun ψ.proj_toFun φ.map_smul' ψ.map_smul' h')

/-- **Full** over a path-connected and locally path-connected space: an element of `Γ` that
conjugates the holonomy of one bundle into that of another comes from a morphism. -/
theorem full_holonomyFunctor [PathConnectedSpace X] [LocallyPathConnectedSpace X] :
    (holonomyFunctor x e).Full where
  map_surjective {P Q} a := by
    let q : Q.proj ⁻¹' {x} := ⟨op (HomGroupoid.label a) • (e Q : Q.TotalSpace),
      (Q.isQuotientCoveringMap.map_smul _).trans (e Q).2⟩
    have hq : P.holonomy (e P) = Q.holonomy q := by
      refine MonoidHom.ext fun γ => ?_
      have h₁ : HomGroupoid.label a * P.holonomy (e P) γ * (HomGroupoid.label a)⁻¹ =
          Q.holonomy (e Q) γ := DFunLike.congr_fun (show (_ : FundamentalGroup X x →* Γ) = _ from a.2) γ
      rw [Q.holonomy_smul, ← h₁]
      group
    obtain ⟨φ, hφ, hφp, hφG, hφe⟩ := P.isQuotientCoveringMap.exists_equivariant_map
      Q.isQuotientCoveringMap (e P) q (MonoidHom.ext fun γ => by
        rw [← op_op_holonomy, ← op_op_holonomy, hq])
    refine ⟨⟨φ, hφ, hφG, hφp⟩, hom_ext (eq_of_op_smul_eq (e Q : Q.TotalSpace) ?_)⟩
    rw [op_label_holonomyFunctor_map_smul]
    exact hφe

/-- **An equivalence** over a path-connected, locally path-connected and semilocally simply
connected space: every homomorphism is the holonomy of a bundle. -/
theorem isEquivalence_holonomyFunctor [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) : (holonomyFunctor x e).IsEquivalence where
  faithful := faithful_holonomyFunctor x e
  full := full_holonomyFunctor x e
  essSurj := ⟨fun β => by
    obtain ⟨P, p, hp⟩ := exists_holonomy_eq hX (HomGroupoid.toMonoidHom β)
    obtain ⟨a, -⟩ := exists_arrow P (e P) p
    rw [hp] at a
    exact ⟨P, ⟨(Groupoid.isoEquivHom _ _).symm a⟩⟩⟩

end General

section Values

variable {Γ : Type v} [Group Γ]

/-- Over the circle the functor is an equivalence, for every group. -/
theorem isEquivalence_holonomyFunctor_circle
    (e : ∀ P : PrincipalBundleB Γ Circle, P.proj ⁻¹' {1}) :
    (holonomyFunctor (1 : Circle) e).IsEquivalence := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have := Circle.semilocallySimplyConnectedSpace
  exact isEquivalence_holonomyFunctor 1 e
    SemilocallySimplyConnectedSpace.semilocallySimplyConnected

/-- The trivial bundle has trivial holonomy. -/
theorem holonomyFunctor_obj_trivial {X : Type u} [TopologicalSpace X] (x : X)
    (e : ∀ P : PrincipalBundleB Γ X, P.proj ⁻¹' {x}) :
    (holonomyFunctor x e).obj (trivial Γ X) = HomGroupoid.of 1 :=
  congrArg HomGroupoid.of (holonomy_trivial _)

/-- Left multiplication by `g` is an automorphism of the trivial bundle.  With the point `(x, 1)`
in the fibre its arrow is labelled by `g`. -/
theorem label_holonomyFunctor_map_trivialLeftMul {X : Type u} [TopologicalSpace X] (x : X)
    (e : ∀ P : PrincipalBundleB Γ X, P.proj ⁻¹' {x})
    (he : (e (trivial Γ X) : (trivial Γ X).TotalSpace) = ((x, 1) : X × Γ)) (g : Γ) :
    HomGroupoid.label ((holonomyFunctor x e).map (trivialLeftMul (X := X) g)) = g := by
  refine eq_of_op_smul_eq (e (trivial Γ X) : (trivial Γ X).TotalSpace) ?_
  rw [op_label_holonomyFunctor_map_smul, he]
  exact Prod.ext rfl ((mul_one g).trans (one_mul g).symm)

/-- The connected double cover of the circle is sent to a non-trivial homomorphism. -/
theorem holonomyFunctor_obj_circleDoubleCover_ne
    (e : ∀ P : FiniteGauge.PrincipalBundleB CircleTwoTorsion (AddCircle (1 : ℝ)),
      P.proj ⁻¹' {((0 : ℝ) : AddCircle (1 : ℝ))}) :
    HomGroupoid.toMonoidHom ((holonomyFunctor _ e).obj circleDoubleCover) ≠ 1 :=
  holonomy_circleDoubleCover_ne_one _

/-- **Not faithful over two points**: the automorphism of the trivial bundle that is the identity
over the base point and the multiplication by `g` over the other point has the arrow of the
identity. -/
theorem not_faithful_holonomyFunctor_bool [Nontrivial Γ]
    (e : ∀ P : PrincipalBundleB Γ Bool, P.proj ⁻¹' {true}) :
    ¬ (holonomyFunctor true e).Faithful := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  let φ : trivial Γ Bool ⟶ trivial Γ Bool :=
    { toFun := fun p : Bool × Γ => ((p.1, if p.1 then p.2 else g * p.2) : Bool × Γ)
      continuous_toFun := by
        let _ : TopologicalSpace Γ := ⊥
        have : DiscreteTopology Γ := ⟨rfl⟩
        exact continuous_of_discreteTopology (α := Bool × Γ)
      map_smul' := fun a (p : Bool × Γ) => Prod.ext rfl <| by
        change (if p.1 then p.2 * a.unop else g * (p.2 * a.unop)) =
          (if p.1 then p.2 else g * p.2) * a.unop
        split_ifs
        · rfl
        · exact (mul_assoc _ _ _).symm
      proj_toFun := fun _ => rfl }
  have h' : (holonomyFunctor true e).map φ = (holonomyFunctor true e).map (𝟙 _) := by
    refine hom_ext (eq_of_op_smul_eq (e (trivial Γ Bool) : (trivial Γ Bool).TotalSpace) ?_)
    rw [op_label_holonomyFunctor_map_smul, op_label_holonomyFunctor_map_smul]
    have h₁ : (show Bool × Γ from (e (trivial Γ Bool)).1).1 = true := (e (trivial Γ Bool)).2
    exact Prod.ext rfl (if_pos h₁)
  have h₂ : g * 1 = 1 := congrArg (fun p : Bool × Γ => p.2)
    (congrFun (congrArg Hom.toFun (h.map_injective h')) ((false, 1) : Bool × Γ))
  exact hg (by rwa [mul_one] at h₂)

end Values

end Published2.FiniteGaugeTests
