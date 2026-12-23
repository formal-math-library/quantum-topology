/-
Tests for the isomorphism of two principal bundles with chosen points and the same holonomy.
-/
import Canon.FiniteGauge.BasedBundle
import Canon.Published2.FiniteGauge.HolonomyIso

/-!
# Tests for `Published2.FiniteGauge.isoOfHolonomyEq`

* It carries the chosen point to the chosen point and is the only morphism that does; such a
  morphism exists exactly when the holonomies agree.
* The construction: it carries the end of the lift of a path that starts at the one chosen point to
  the end of the lift of the path that starts at the other.
* It is the unique isomorphism of the based bundles.
* For equal points it is the identity, and three bundles give a composite.
* Values: for two points of one fibre of a trivial bundle it is the left multiplication of the
  group.
-/

namespace Published2.FiniteGauge.HolonomyIsoSanity

universe u v

open CategoryTheory FiniteGauge.PrincipalBundleB MulOpposite
open _root_.FiniteGauge

section General

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] {x : X} {P Q R : PrincipalBundleB Γ X} {e : P.proj ⁻¹' {x}}
  {e' : Q.proj ⁻¹' {x}} {e'' : R.proj ⁻¹' {x}}

/-- The isomorphism carries the chosen point to the chosen point. -/
theorem isoOfHolonomyEq_apply (h : P.holonomy e = Q.holonomy e') :
    (isoOfHolonomyEq h).hom.toFun e = e' :=
  (existsUnique_iso_apply_eq h).choose_spec.1

/-- A morphism of bundles that carries the chosen point to the chosen point is the isomorphism. -/
theorem eq_isoOfHolonomyEq (h : P.holonomy e = Q.holonomy e') (φ : P ⟶ Q)
    (hφ : φ.toFun e = e') : φ = (isoOfHolonomyEq h).hom :=
  hom_ext_of_apply_eq _ _ e (hφ.trans (isoOfHolonomyEq_apply h).symm)

/-- The hypothesis is necessary: a morphism of bundles that carries the chosen point to the chosen
point exists exactly when the holonomies at the chosen points are equal. -/
theorem exists_hom_iff : (∃ φ : P ⟶ Q, φ.toFun e = e') ↔ P.holonomy e = Q.holonomy e' := by
  constructor
  · rintro ⟨φ, hφ⟩
    rw [← holonomy_eq_of_hom φ e]
    exact congrArg Q.holonomy (Subtype.ext hφ)
  · exact fun h => ⟨_, isoOfHolonomyEq_apply h⟩

/-- The construction of the isomorphism: if two paths in the total spaces start at the chosen points
and lie over the same path of the base, the isomorphism carries the one to the other. -/
theorem isoOfHolonomyEq_apply_path (h : P.holonomy e = Q.holonomy e')
    (c : C(unitInterval, P.TotalSpace)) (c' : C(unitInterval, Q.TotalSpace)) (hc : c 0 = e)
    (hc' : c' 0 = e') (hcc' : ∀ t, P.proj (c t) = Q.proj (c' t)) (t : unitInterval) :
    (isoOfHolonomyEq h).hom.toFun (c t) = c' t := by
  refine congrFun (Q.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq
    ((isoOfHolonomyEq h).hom.continuous_toFun.comp c.continuous) c'.continuous
    (funext fun s => ((isoOfHolonomyEq h).hom.proj_toFun _).trans (hcc' s)) 0 ?_) t
  exact (congrArg _ hc).trans ((isoOfHolonomyEq_apply h).trans hc'.symm)

/-- For a bundle with one chosen point it is the identity. -/
theorem isoOfHolonomyEq_rfl : isoOfHolonomyEq (rfl : P.holonomy e = P.holonomy e) = Iso.refl P :=
  Iso.ext (eq_isoOfHolonomyEq rfl (𝟙 P) rfl).symm

/-- For three bundles the isomorphisms compose. -/
theorem isoOfHolonomyEq_trans (h : P.holonomy e = Q.holonomy e')
    (h' : Q.holonomy e' = R.holonomy e'') :
    isoOfHolonomyEq h ≪≫ isoOfHolonomyEq h' = isoOfHolonomyEq (h.trans h') :=
  Iso.ext (eq_isoOfHolonomyEq _ _
    ((congrArg _ (isoOfHolonomyEq_apply h)).trans (isoOfHolonomyEq_apply h')))

/-- It is the underlying isomorphism of the unique morphism of two based bundles with the same
holonomy. -/
theorem existsUnique_basedBundle_hom {B B' : BasedBundle Γ fun _ : Unit => x}
    (h : B.bundle.holonomy ⟨B.point (), B.proj_point ()⟩ =
      B'.bundle.holonomy ⟨B'.point (), B'.proj_point ()⟩) :
    ∃ f : B ⟶ B', f.hom = (isoOfHolonomyEq h).hom ∧ ∀ g : B ⟶ B', g = f :=
  ⟨⟨(isoOfHolonomyEq h).hom, fun _ => isoOfHolonomyEq_apply h⟩, rfl, fun g =>
    BasedBundle.Hom.ext (eq_isoOfHolonomyEq h g.hom (g.map_point ()))⟩

/-- A computed value.  In the trivial bundle `X × Γ` any two points `(x, a)` and `(x, b)` have the
same holonomy, and the isomorphism is the multiplication by `b * a⁻¹` from the left. -/
theorem exists_isoOfHolonomyEq_trivial (a b : Γ) :
    ∃ T : PrincipalBundleB Γ X, ∃ k : T.TotalSpace ≃ X × Γ, (∀ p, (k p).1 = T.proj p) ∧
      (∀ g p, k (op g • p) = ((k p).1, (k p).2 * g)) ∧
      ∃ (s s' : T.proj ⁻¹' {x}) (h : T.holonomy s = T.holonomy s'), k s = (x, a) ∧ k s' = (x, b) ∧
        ∀ p, k ((isoOfHolonomyEq h).hom.toFun p) = ((k p).1, b * a⁻¹ * (k p).2) := by
  let T : PrincipalBundleB Γ X := @PrincipalBundleB.mk Γ _ X _ (X × Γ)
    (@instTopologicalSpaceProd X Γ _ ⊥) (IsQuotientCoveringMap.prodRightMulAction X Γ) Prod.fst
    (IsQuotientCoveringMap.fst_prodRightMulAction X Γ)
  let φ : T ⟶ T :=
    { toFun := fun p : X × Γ => (p.1, b * a⁻¹ * p.2)
      continuous_toFun := by
        let _ : TopologicalSpace Γ := ⊥
        have : DiscreteTopology Γ := ⟨rfl⟩
        exact continuous_id.prodMap continuous_of_discreteTopology
      map_smul' := fun g p => Prod.ext rfl (mul_assoc _ _ _).symm
      proj_toFun := fun _ => rfl }
  have hφ : φ.toFun (x, a) = (x, b) := Prod.ext rfl (inv_mul_cancel_right b a)
  have h : T.holonomy (⟨(x, a), rfl⟩ : T.proj ⁻¹' {x}) =
      T.holonomy (⟨(x, b), rfl⟩ : T.proj ⁻¹' {x}) := exists_hom_iff.1 ⟨φ, hφ⟩
  refine ⟨T, Equiv.refl _, fun _ => rfl, fun _ _ => rfl, _, _, h, rfl, rfl, fun p => ?_⟩
  exact congrArg (fun k : T ⟶ T => k.toFun p) (eq_isoOfHolonomyEq h φ hφ).symm

end General

end Published2.FiniteGauge.HolonomyIsoSanity
