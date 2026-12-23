/-
Tests for the Hurewicz isomorphism in degree one.
-/
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Published2.Homology.Hurewicz.Sanity
import Canon.Published2.Homology.HurewiczIso

/-!
# Tests for the Hurewicz isomorphism in degree one

* The class of an element of the fundamental group is sent to its image under the Hurewicz map.
* The circle: the class of a loop is sent to its winding number.
* The Poincaré sphere has a fundamental group of order 120 and no first homology, real projective
  three-space has a first homology group of order 2.
* The isomorphism is natural in the space.
* On a space with two components, each a circle, the Hurewicz map is not surjective.
-/

namespace Published2.Homology.HurewiczIsoSanity

universe u

open AlgebraicTopology CategoryTheory Manifold3

/-- The isomorphism is induced by the Hurewicz map. -/
theorem hurewiczIso_of {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (p : FundamentalGroup X x) : hurewiczIso x (Abelianization.of p) = hurewiczMap x p :=
  rfl

/-- **Naturality.** For a continuous map `f : X → Y` of path-connected spaces the isomorphisms carry
the map of abelianised fundamental groups to the map of homology groups. -/
theorem hurewiczIso_map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) (x : X)
    (a : Abelianization (FundamentalGroup X x)) :
    (hurewiczIso (f x) (Abelianization.map (FundamentalGroup.map f x) a)).toAdd =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom f)).hom (hurewiczIso x a).toAdd := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
  exact HurewiczSanity.hurewiczMap_map f x p

/-- **The circle.** A loop in the circle `ℝ / ℤ` that lifts to a path `σ` in the line with
`σ 1 = σ 0 + k` corresponds to the class of number `k` in `H₁(S¹; ℤ) = ℤ`. -/
theorem hurewiczIso_symm_circle (σ : C(unitInterval, ℝ)) (k : ℤ) (h : σ 1 = σ 0 + k)
    {x : UnitAddCircle} (γ : Path x x) (hγ : ∀ t, (σ t : UnitAddCircle) = γ t) :
    (hurewiczIso x).symm (Multiplicative.ofAdd (UnitAddCircle.homologyOneEquiv.symm k)) =
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  rw [MulEquiv.symm_apply_eq, hurewiczIso_of,
    ← HurewiczSanity.homologyOneEquiv_hurewiczMap σ k h γ hγ, LinearEquiv.symm_apply_apply]
  rfl

/-- For a finite group `G` of unit quaternions, the first homology group of the orbit space `S³ / G`
has as many elements as the abelianisation of `G`. -/
theorem card_homology_sphereQuotient (G : Subgroup (Metric.sphere (0 : Quaternion ℝ) 1))
    [Finite G] :
    Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (SphereQuotient G))) =
        Nat.card (Abelianization G) := by
  obtain ⟨e⟩ := SphereQuotient.nonempty_fundamentalGroup_mulEquiv G (SphereQuotient.mk G 1)
  exact Nat.card_congr (((hurewiczIso (SphereQuotient.mk G 1)).symm.trans
    e.abelianizationCongr).toEquiv)

/-- **The Poincaré sphere**, the quotient of the three-sphere by the binary icosahedral group: its
fundamental group has 120 elements and its first homology group one. -/
theorem card_homology_poincareSphere (P : SphereQuotient Quaternion.binaryIcosahedral) :
    Nat.card (FundamentalGroup _ P) = 120 ∧
      Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.binaryIcosahedral))) = 1 := by
  refine ⟨(SphereQuotient.card_fundamentalGroup _ P).trans Quaternion.card_binaryIcosahedral, ?_⟩
  rw [card_homology_sphereQuotient]
  exact Nat.card_unique

/-- **Real projective three-space**, the quotient of the three-sphere by the group `{1, -1}`: its
first homology group has two elements. -/
theorem card_homology_projectiveSpace :
    Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))) = 2 := by
  let _ : CommGroup Quaternion.signSubgroup :=
    { (inferInstance : Group Quaternion.signSubgroup) with
      mul_comm := (Subgroup.zpowers_isMulCommutative (-1)).is_comm.comm }
  rw [card_homology_sphereQuotient, ← Quaternion.card_signSubgroup]
  exact Nat.card_congr Abelianization.equivOfComm.toEquiv.symm

/-- On the disjoint union of two circles the Hurewicz map is not surjective: the class of the second
circle is not the class of a loop in the first. -/
theorem not_surjective_hurewiczMap_sum :
    ¬ Function.Surjective (hurewiczMap (Sum.inl 0 : UnitAddCircle ⊕ UnitAddCircle)) := by
  intro hs
  let f : C(UnitAddCircle ⊕ UnitAddCircle, UnitAddCircle) :=
    ⟨Sum.elim (fun _ => 0) id, continuous_const.sumElim continuous_id⟩
  let g : C(UnitAddCircle, UnitAddCircle ⊕ UnitAddCircle) := ⟨Sum.inr, continuous_inr⟩
  obtain ⟨p, hp⟩ := hs (Multiplicative.ofAdd
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom g)).hom (UnitAddCircle.homologyOneEquiv.symm 1)))
  have h := HurewiczSanity.hurewiczMap_map f (Sum.inl 0) p
  have hf : FundamentalGroup.map f (Sum.inl 0) p = 1 := by
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    have hγ : γ.map f.continuous = Path.refl _ := by
      ext t
      obtain ⟨a, ha⟩ := (isPreconnected_range γ.continuous).subset_isClopen isClopen_range_inl
        ⟨_, ⟨0, rfl⟩, ⟨0, γ.source.symm⟩⟩ ⟨t, rfl⟩
      exact congrArg f ha.symm
    exact congrArg Path.Homotopic.Quotient.mk hγ
  have hgf : TopCat.ofHom g ≫ TopCat.ofHom f = 𝟙 (TopCat.of UnitAddCircle) := rfl
  have hi := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map_comp (TopCat.ofHom g) (TopCat.ofHom f)).symm
  rw [hgf, CategoryTheory.Functor.map_id] at hi
  rw [hp, hf, map_one] at h
  have h0 := h.trans (congrArg (fun φ => φ.hom (UnitAddCircle.homologyOneEquiv.symm 1)) hi)
  exact one_ne_zero (((LinearEquiv.symm_apply_eq _).1 h0.symm).trans (map_zero _))

end Published2.Homology.HurewiczIsoSanity
