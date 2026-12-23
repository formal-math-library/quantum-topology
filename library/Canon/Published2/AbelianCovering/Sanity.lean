/-
Tests for coverings associated with a homomorphism of the first homology group.
-/
import Canon.Lemmas.Links2.AbelianCovering
import Canon.Published2.AbelianCovering
import Canon.Topology.MaximalAbelianCovering.Sanity
import Mathlib.GroupTheory.Torsion

/-!
# Tests for coverings associated with a homomorphism of the first homology group

* The covering associated with the identity of `H₁(X)` is the library's maximal abelian covering,
  and the covering associated with `q` is the quotient of the maximal abelian covering by the
  kernel of `q`.
* The fundamental group of the covering space is the kernel of `π₁(X) → H₁(X) → G`; the homomorphism
  `q` is onto and is determined by the covering.
* Every finite connected CW complex has a maximal free abelian covering.
* The covering of the circle by itself with `n` sheets is associated with the reduction modulo `n`
  of the winding number, and for `n = 3` not with its negative.
-/

namespace Published2.AbelianCoveringSanity

universe u v w

open CategoryTheory AlgebraicTopology Published2.AbelianCovering

section General

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {G : Type w} [AddGroup G] [AddAction G Y]
  {q : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) →+ G} {p : C(Y, X)}

/-- The maximal abelian covering is the covering associated with the identity of `H₁(X)`. -/
theorem isAssociated_id_iff {E : Type u} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {r : C(E, X)} :
    IsAssociated (AddMonoidHom.id _) r ↔ IsMaximalAbelianCovering r :=
  isAssociated_iff

/-- **The quotient of the maximal abelian covering.** For a homomorphism `q` of `H₁(X)` onto `G`,
a map `p : Y → X` is the covering associated with `q` if and only if it is the quotient of the
maximal abelian covering by the kernel of `q`, with the action of `G` induced by that of
`H₁(X)`. -/
theorem isAssociated_iff_quotient [LocallyPathConnectedSpace X] {E : Type u} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {r : C(E, X)}
    (hr : IsMaximalAbelianCovering r) (hq : Function.Surjective q) :
    IsAssociated q p ↔ ∃ f : C(E, Y), Topology.IsQuotientMap f ∧ (∀ e, p (f e) = r e) ∧
      (∀ c e, f (c +ᵥ e) = q c +ᵥ f e) ∧ ∀ e e', f e = f e' → ∃ c, q c = 0 ∧ c +ᵥ e = e' := by
  constructor
  · exact fun h => h.exists_isQuotientMap hr
  · rintro ⟨f, hf, hpf, hqf, hker⟩
    exact isAssociated_of_isQuotientMap hr hq hf hpf hqf hker

/-- The homomorphism is onto. -/
theorem surjective (h : IsAssociated q p) : Function.Surjective q :=
  h.surjective

/-- **The fundamental group.** A loop at the image of `y` lifts to a loop at `y` if and only if `q`
vanishes on its homology class. -/
theorem range_map (h : IsAssociated q p) (y : Y) :
    (FundamentalGroup.map p y).range =
      ((AddMonoidHom.toMultiplicative q).comp (Homology.hurewiczMap (p y))).ker :=
  h.range_map y

/-- The homomorphism is determined by the covering and the action. -/
theorem eq_of_isAssociated {q' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) →+ G} (h : IsAssociated q p)
    (h' : IsAssociated q' p) : q = q' := by
  obtain ⟨hp, hY, h⟩ := h
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have : PathConnectedSpace X := hp.surjective.pathConnectedSpace p.continuous
  ext c
  obtain ⟨γ, hγ⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ)
    (p y) c
  have h1 := (h y γ.toMul).symm.trans (h'.2.2 y γ.toMul)
  have h2 : Homology.hurewiczMap (p y) γ.toMul = Multiplicative.ofAdd c :=
    Multiplicative.toAdd.injective ((Homology.toAdd_hurewiczMap (p y) _).trans hγ)
  rw [h2] at h1
  exact congrArg Multiplicative.toAdd h1

end General

/-- **The maximal free abelian covering.** Every finite connected CW complex has a covering
associated with the projection of its first homology group onto the quotient by the torsion. -/
theorem exists_maximalFreeAbelianCovering {X : Type u} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.RelCWComplex.Finite (Set.univ : Set X)]
    [ConnectedSpace X] :
    ∃ (Y : Type u) (_ : TopologicalSpace Y)
      (_ : AddAction ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸ AddCommGroup.torsion
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) Y) (p : C(Y, X)),
      IsAssociated (QuotientAddGroup.mk' (AddCommGroup.torsion
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) p := by
  have := Topology.CWComplex.locallyPathConnectedSpace X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact exists_isAssociated Topology.CWComplex.semilocallySimplyConnected _
    (QuotientAddGroup.mk'_surjective _)

section Circle

/-- The group `ℤ/n` acts on the circle `ℝ / ℤ` by the rotations by multiples of `1/n`. -/
@[implicit_reducible] private noncomputable def rotation (n : ℕ) [NeZero n] :
    AddAction (ZMod n) UnitAddCircle :=
  AddAction.compHom UnitAddCircle (ZMod.toAddCircle (N := n))

/-- **Coverings of the circle.** The covering of the circle `ℝ / ℤ` by itself with `n` sheets,
multiplication by `n`, with the group `ℤ/n` acting by rotations, is associated with the reduction
of the winding number modulo `n`. -/
theorem isAssociated_circle (n : ℕ) [NeZero n] :
    @IsAssociated UnitAddCircle _ UnitAddCircle _ (ZMod n) _ (rotation n)
      ((Int.castAddHom (ZMod n)).comp UnitAddCircle.homologyOneEquiv.toAddMonoidHom)
      ⟨fun y => n • y, continuous_const_smul n⟩ := by
  let := rotation n
  obtain ⟨a, ha⟩ := IsMaximalAbelianCovering.exists_addAction_circle
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have hv : ∀ c (x : ℝ), c +ᵥ x = x + UnitAddCircle.homologyOneEquiv c := by
    intro c x
    obtain ⟨z, hz, hzc⟩ := UnitAddCircle.exists_cycles_homologyπ_eq c 0
    exact IsMaximalAbelianCovering.vadd_circle ha _ _
      (by rw [UnitAddCircle.segment_vertex_zero, UnitAddCircle.segment_vertex_one]) z c hz hzc x
  refine isAssociated_of_isQuotientMap (f := fun x : ℝ => ((x / n : ℝ) : UnitAddCircle)) ha ?_ ?_
    ?_ ?_ ?_
  · exact (ZMod.intCast_surjective).comp UnitAddCircle.homologyOneEquiv.surjective
  · exact (AddCircle.isAddQuotientCoveringMap_coe 1).toIsQuotientMap.comp
      (Homeomorph.mulRight₀ (n : ℝ)⁻¹ (inv_ne_zero hn)).isQuotientMap
  · intro x
    show n • ((x / n : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ x hn]
  · intro c x
    show (((c +ᵥ x) / n : ℝ) : UnitAddCircle) =
      ZMod.toAddCircle ((UnitAddCircle.homologyOneEquiv c : ℤ) : ZMod n) +
        ((x / n : ℝ) : UnitAddCircle)
    rw [hv, ZMod.toAddCircle_intCast, ← AddCircle.coe_add, add_comm, add_div]
  · intro x x' h
    obtain ⟨k, hk⟩ := UnitAddCircle.exists_eq_add_intCast (h.symm : _ = _)
    refine ⟨UnitAddCircle.homologyOneEquiv.symm (n * k), ?_, ?_⟩
    · show ((UnitAddCircle.homologyOneEquiv (UnitAddCircle.homologyOneEquiv.symm (n * k)) : ℤ) :
        ZMod n) = 0
      rw [LinearEquiv.apply_symm_apply]
      simp
    · rw [hv, LinearEquiv.apply_symm_apply]
      field_simp at hk
      push_cast
      linarith

/-- The covering of the circle with three sheets is not associated with the negative of this
homomorphism: a loop has to lift to the translation by its class, not by the inverse. -/
theorem not_isAssociated_circle_neg :
    ¬ @IsAssociated UnitAddCircle _ UnitAddCircle _ (ZMod 3) _ (rotation 3)
      (-(Int.castAddHom (ZMod 3)).comp UnitAddCircle.homologyOneEquiv.toAddMonoidHom)
      ⟨fun y => 3 • y, continuous_const_smul 3⟩ := by
  let := rotation 3
  intro h
  have h1 := DFunLike.congr_fun (eq_of_isAssociated (isAssociated_circle 3) h)
    (UnitAddCircle.homologyOneEquiv.symm 1)
  have h2 : ((UnitAddCircle.homologyOneEquiv (UnitAddCircle.homologyOneEquiv.symm 1) : ℤ) :
      ZMod 3) =
      -((UnitAddCircle.homologyOneEquiv (UnitAddCircle.homologyOneEquiv.symm 1) : ℤ) : ZMod 3) := h1
  rw [LinearEquiv.apply_symm_apply] at h2
  exact absurd h2 (by decide)

end Circle

end Published2.AbelianCoveringSanity
