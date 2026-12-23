import Canon.Lemmas.Topology.EquivariantMap
import Canon.Published3.Topology.PullbackBundle
import Canon.Topology.PrincipalBundle.Sanity
import Canon.FiniteGauge.Pullback

/-!
# Tests for `Published3.pullbackBundle`

* `toTotalSpace`, `toTotalSpace_smul`, `proj_toTotalSpace`: the pullback of `P` along `f` has an
  equivariant map to `P` over `f`.
* `exists_homeomorph`: every bundle with such a map is isomorphic to the pullback.  So the pullback
  along the identity is the bundle itself (`exists_homeomorph_id`), the pullback along a composite
  is the pullback of a pullback (`exists_homeomorph_comp`), and for a discrete group the pullback is
  the one of `FiniteGauge.PrincipalBundleB.pullback` (`exists_homeomorph_finiteGauge`).
* `isTrivial_const`, `not_isTrivial_id`: the pullback along a constant map is trivial, while the
  pullback of the bundle `ℝ → ℝ / ℤ` along the identity is not.
-/

namespace Published3.PullbackBundleTests

variable {G X Y Z : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The map `(y, p) ↦ p` from the total space of the pullback to the one of the bundle. -/
def toTotalSpace (P : PrincipalBundleB G X) (f : C(Y, X)) :
    C((pullbackBundle P f).TotalSpace, P.TotalSpace) :=
  ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The map from the pullback to the bundle is equivariant. -/
theorem toTotalSpace_smul (P : PrincipalBundleB G X) (f : C(Y, X)) (g : G)
    (q : (pullbackBundle P f).TotalSpace) : toTotalSpace P f (g • q) = g • toTotalSpace P f q :=
  rfl

/-- The map from the pullback to the bundle lies over the given map of the bases. -/
theorem proj_toTotalSpace (P : PrincipalBundleB G X) (f : C(Y, X))
    (q : (pullbackBundle P f).TotalSpace) :
    P.proj (toTotalSpace P f q) = f ((pullbackBundle P f).proj q) :=
  q.2

variable [IsTopologicalGroup G]

/-- A bundle over `Y` with an equivariant map to `P` over `f : Y → X` is isomorphic to the pullback
of `P` along `f`. -/
theorem exists_homeomorph (P : PrincipalBundleB G X) (f : C(Y, X)) (Q : PrincipalBundleB G Y)
    (φ : C(Q.TotalSpace, P.TotalSpace)) (hφ : ∀ (g : G) (q : Q.TotalSpace), φ (g • q) = g • φ q)
    (hf : ∀ q : Q.TotalSpace, P.proj (φ q) = f (Q.proj q)) :
    ∃ Φ : Q.TotalSpace ≃ₜ (pullbackBundle P f).TotalSpace,
      (∀ q : Q.TotalSpace, (pullbackBundle P f).proj (Φ q) = Q.proj q) ∧
        ∀ (g : G) (q : Q.TotalSpace), Φ (g • q) = g • Φ q := by
  obtain ⟨Φ, h1, -, h2⟩ := Q.isPrincipalBundle.exists_homeomorph_of_apply_proj_eq
    (pullbackBundle P f).isPrincipalBundle P.isPrincipalBundle φ (toTotalSpace P f) hφ
    (toTotalSpace_smul P f) hf (proj_toTotalSpace P f)
  exact ⟨Φ, h1, h2⟩

/-- The pullback along the identity is the bundle itself. -/
theorem exists_homeomorph_id (P : PrincipalBundleB G X) :
    ∃ Φ : P.TotalSpace ≃ₜ (pullbackBundle P (ContinuousMap.id X)).TotalSpace,
      (∀ p : P.TotalSpace, (pullbackBundle P (ContinuousMap.id X)).proj (Φ p) = P.proj p) ∧
        ∀ (g : G) (p : P.TotalSpace), Φ (g • p) = g • Φ p :=
  exists_homeomorph P _ P (ContinuousMap.id _) (fun _ _ => rfl) fun _ => rfl

/-- The pullback along a composite is the pullback of a pullback. -/
theorem exists_homeomorph_comp (P : PrincipalBundleB G X) (f : C(Y, X)) (k : C(Z, Y)) :
    ∃ Φ : (pullbackBundle (pullbackBundle P f) k).TotalSpace ≃ₜ
        (pullbackBundle P (f.comp k)).TotalSpace,
      (∀ q : (pullbackBundle (pullbackBundle P f) k).TotalSpace,
        (pullbackBundle P (f.comp k)).proj (Φ q) = (pullbackBundle (pullbackBundle P f) k).proj q) ∧
        ∀ (g : G) (q : (pullbackBundle (pullbackBundle P f) k).TotalSpace), Φ (g • q) = g • Φ q :=
  exists_homeomorph P _ _ ((toTotalSpace P f).comp (toTotalSpace (pullbackBundle P f) k))
    (fun _ _ => rfl) fun q => (proj_toTotalSpace P f _).trans
      (congrArg f (proj_toTotalSpace (pullbackBundle P f) k q))

/-- The product `Y × G`, with the group acting on the second factor by left multiplication. -/
def productBundle (G Y : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Y] : PrincipalBundleB G Y :=
  letI : MulAction G (Y × G) :=
    { smul := fun g q => (q.1, g * q.2)
      one_smul := fun q => Prod.ext rfl (one_mul q.2)
      mul_smul := fun g h q => Prod.ext rfl (mul_assoc g h q.2) }
  { TotalSpace := Y × G
    proj := Prod.fst
    isPrincipalBundle := IsPrincipalBundle.of_homeomorph (Homeomorph.refl (Y × G)) fun _ _ => rfl }

/-- The pullback along a constant map is trivial: it is isomorphic to the product bundle. -/
theorem exists_homeomorph_const (P : PrincipalBundleB G X) (x : X) :
    ∃ Φ : (productBundle G Y).TotalSpace ≃ₜ
        (pullbackBundle P (ContinuousMap.const Y x)).TotalSpace,
      (∀ q : (productBundle G Y).TotalSpace,
        (pullbackBundle P (ContinuousMap.const Y x)).proj (Φ q) = (productBundle G Y).proj q) ∧
        ∀ (g : G) (q : (productBundle G Y).TotalSpace), Φ (g • q) = g • Φ q := by
  obtain ⟨p, rfl⟩ := P.isPrincipalBundle.surjective x
  exact exists_homeomorph P _ (productBundle G Y)
    ⟨fun q => q.2 • p, continuous_snd.smul continuous_const⟩ (fun g q => mul_smul g q.2 p)
    fun q => P.isPrincipalBundle.map_smul q.2 p

/-- A principal bundle over the circle for the group of the integers with connected total space,
such as the line, is not trivial, and neither is its pullback along the identity: it has no
equivariant map to the group. -/
theorem not_exists_continuousMap_smul
    (P : PrincipalBundleB.{0, 0, 0} (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) UnitAddCircle)
    [ConnectedSpace P.TotalSpace] :
    ¬ ∃ c : C((pullbackBundle P (ContinuousMap.id UnitAddCircle)).TotalSpace,
        Multiplicative (AddSubgroup.zmultiples (1 : ℝ))), ∀ g q, c (g • q) = g * c q := by
  rintro ⟨c, hc⟩
  obtain ⟨Φ, -, hΦ⟩ := exists_homeomorph_id P
  have := UnitAddCircle.nontrivial_zmultiples
  exact IsPrincipalBundle.not_exists_continuousMap_smul (E := P.TotalSpace)
    ⟨c.comp Φ, fun g p => (congrArg c (hΦ g p)).trans (hc g _)⟩

/-- The line over the circle. -/
def line : PrincipalBundleB (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) UnitAddCircle where
  TotalSpace := ℝ
  proj := (↑)
  isPrincipalBundle := UnitAddCircle.isPrincipalBundle_coe

/-- The pullback of the line along the identity of the circle is not trivial. -/
theorem not_exists_continuousMap_smul_line :
    ¬ ∃ c : C((pullbackBundle line (ContinuousMap.id UnitAddCircle)).TotalSpace,
        Multiplicative (AddSubgroup.zmultiples (1 : ℝ))), ∀ g q, c (g • q) = g * c q :=
  have : ConnectedSpace line.TotalSpace := inferInstanceAs (ConnectedSpace ℝ)
  not_exists_continuousMap_smul line

section Discrete

universe u v

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γᵐᵒᵖ] [DiscreteTopology Γᵐᵒᵖ]
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

open PrincipalBundleSanity in
/-- For a discrete group the pullback is the one of `FiniteGauge.PrincipalBundleB.pullback`. -/
theorem exists_homeomorph_finiteGauge (Q : FiniteGauge.PrincipalBundleB Γ X) (f : C(Y, X)) :
    ∃ Φ : (Q.pullback f).TotalSpace ≃ₜ (pullbackBundle (ofFiniteGauge Q) f).TotalSpace,
      (∀ q, (pullbackBundle (ofFiniteGauge Q) f).proj (Φ q) = (Q.pullback f).proj q) ∧
        ∀ (g : Γᵐᵒᵖ) q, Φ (g • q) = g • Φ q :=
  exists_homeomorph (ofFiniteGauge Q) f (ofFiniteGauge (Q.pullback f))
    ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩ (fun _ _ => rfl)
    fun q => q.2.symm

end Discrete

end Published3.PullbackBundleTests
