import Canon.Topology.Homotopy.Equiv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.TotallyDisconnected

open unitInterval

namespace HomotopyEquiv.Sanity

variable {X : Type} [TopologicalSpace X]

/-- Any space retracts onto a point `x₀` of it, via the constant map at `x₀`.
Catches a retraction required to be injective or a homeomorphism onto its image.
Catalogue: ht-def-retraction. -/
theorem isRetract_singleton (x₀ : X) : ({x₀} : Set X).IsRetract :=
  ⟨ContinuousMap.const X ⟨x₀, rfl⟩, fun a ↦ Subtype.ext a.2.symm⟩

/-- Characterisation (Hatcher's ⸢formal viewpoint⸣): `r : X → A` is a retraction iff `i ∘ r` is an
idempotent map `X → X` whose image is exactly `A`.
Catches a retraction defined by surjectivity onto `A` alone, or by a condition off `A`.
Catalogue: ht-def-retraction. -/
theorem isRetraction_iff_idempotent {A : Set X} (r : C(X, A)) :
    r.IsRetraction ↔
      (∀ x, (r (r x : X) : X) = r x) ∧ Set.range (fun x ↦ (r x : X)) = A := by
  constructor
  · intro h
    refine ⟨fun x ↦ congrArg Subtype.val (h (r x)), Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact (r x).2
    · exact ⟨y, congrArg Subtype.val (h ⟨y, hy⟩)⟩
  · rintro ⟨hid, hrange⟩ a
    obtain ⟨x, hx⟩ : (a : X) ∈ Set.range (fun x ↦ (r x : X)) := by
      rw [hrange]; exact a.2
    obtain rfl : a = r x := Subtype.ext hx.symm
    exact Subtype.ext (hid x)

/-- Negation `ℝ → ℝ`, viewed as a map onto the subspace `univ`. -/
def negUniv : C(ℝ, (Set.univ : Set ℝ)) :=
  ⟨fun x ↦ ⟨-x, trivial⟩, continuous_neg.subtype_mk _⟩

/-- Non-instance: negation `ℝ → ℝ` is surjective onto `A = ℝ` but is not a retraction onto it
(it moves `1`). Catches ⸢`r(X) = A`⸣ without ⸢`r|A = 1`⸣, and a vacuous condition.
Catalogue: ht-def-retraction. -/
theorem not_isRetraction_negUniv : ¬ negUniv.IsRetraction := fun h ↦ by
  have h1 := congrArg Subtype.val (h ⟨1, trivial⟩)
  change (-1 : ℝ) = 1 at h1
  norm_num at h1

/-- Degenerate case: a nonempty space does not retract onto the empty subspace.
Catches a retraction taken as a self-map `X → X` fixing `A`, without `r(X) ⊆ A`.
Catalogue: ht-def-retraction. -/
theorem not_isRetract_empty [Nonempty X] : ¬ (∅ : Set X).IsRetract := fun ⟨r, _⟩ ↦
  Set.notMem_empty _ (r (Classical.arbitrary X)).2

/-- The closed unit disk `D² ⊆ ℝ²` deformation retracts onto any one of its points `c`,
by the straight-line contraction `f_t(x) = (1 - t) x + t c`.
Catches a deformation required to fix more than `A`, or to end at a homeomorphism.
Catalogue: ht-def-deformation-retraction. -/
theorem isDeformationRetract_disk (c : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ({c} : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).IsDeformationRetract := by
  have hS := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  exact ⟨{ retraction := ContinuousMap.const _ ⟨c, rfl⟩
           homotopy :=
            { toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin 2)) +
                  (p.1 : ℝ) • (c : EuclideanSpace ℝ (Fin 2)),
                hS p.2.2 c.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)⟩
              continuous_toFun := by fun_prop
              map_zero_left := fun x ↦ Subtype.ext (by simp)
              map_one_left := fun x ↦ Subtype.ext (by simp)
              prop' := fun t x hx ↦ by
                rw [Set.mem_singleton_iff] at hx
                subst hx
                exact Subtype.ext (by simp [← add_smul]) } }⟩

/-- The bottom circle `S¹ × {0}` of the cylinder `S¹ × I`. -/
def cylinderBase : Set (Circle × I) := {p | p.2 = 0}

/-- Inhabitant (Hatcher, Ch. 0): the cylinder `S¹ × I` deformation retracts onto its bottom
circle `S¹ × {0}` by `f_t(z, s) = (z, (1 - t) s)`, fixed on `S¹ × {0}` at every stage.
Catalogue: ht-def-deformation-retraction. -/
def cylinderDeformationRetraction : ContinuousMap.DeformationRetraction cylinderBase where
  retraction := ⟨fun p ↦ ⟨(p.1, 0), rfl⟩, by fun_prop⟩
  homotopy :=
    { toFun := fun q ↦ (q.2.1, σ q.1 * q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp
      prop' := fun t x hx ↦ by
        obtain ⟨z, s⟩ := x
        change s = 0 at hx
        subst hx
        simp }

/-- The centre `0` of the closed unit disk `D² ⊆ ℝ²`. -/
def diskCentre : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The subspace `{0}` of the closed unit disk `D²`. -/
def diskCentreSet : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := {diskCentre}

/-- Inhabitant (from the source): the closed unit disk `D²` deformation retracts onto its
centre by the straight-line contraction `f_t(x) = (1 - t) x`.
Catalogue: ht-def-deformation-retraction. -/
def diskDeformationRetraction : ContinuousMap.DeformationRetraction diskCentreSet where
  retraction := ContinuousMap.const _ ⟨diskCentre, rfl⟩
  homotopy :=
    { toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin 2)),
        convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |>.smul_mem_of_zero_mem
          (Metric.mem_closedBall_self zero_le_one) p.2.2 ⟨sub_nonneg.2 p.1.2.2,
            sub_le_self _ p.1.2.1⟩⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ Subtype.ext (by simp)
      map_one_left := fun x ↦ Subtype.ext (by simp; rfl)
      prop' := fun t x hx ↦ by
        change x = diskCentre at hx
        subst hx
        exact Subtype.ext (by simp [diskCentre]) }

/-- Characterisation: the final map `r` of a deformation retraction is a retraction (`f₁|A = 1`).
Catches a deformation not fixed on `A` during the homotopy (then `f₁` may move `A`).
Catalogue: ht-def-deformation-retraction. -/
theorem deformationRetraction_isRetraction {A : Set X}
    (D : ContinuousMap.DeformationRetraction A) : D.retraction.IsRetraction :=
  fun a ↦ Subtype.ext (D.homotopy.fst_eq_snd a.2).symm

/-- Degenerate case: a nonempty space does not deformation retract onto the empty subspace.
Catches a deformation ending at any self-map fixing `A` (no `f₁(X) ⊆ A`).
Catalogue: ht-def-deformation-retraction. -/
theorem not_isDeformationRetract_empty [Nonempty X] :
    ¬ (∅ : Set X).IsDeformationRetract := fun ⟨D⟩ ↦
  Set.notMem_empty _ (D.retraction (Classical.arbitrary X)).2

/-- Non-instance: in the discrete two-point space `Bool`, the point `true` is a retract but not a
deformation retract (no path joins `false` to `true`). This is an analogue of a non-example in the
source. Guards against reading ⸢deformation retract⸣ as ⸢retract⸣.
Catalogue: ht-def-deformation-retraction. -/
theorem isRetract_not_isDeformationRetract_bool :
    ({true} : Set Bool).IsRetract ∧ ¬ ({true} : Set Bool).IsDeformationRetract := by
  refine ⟨isRetract_singleton true, fun ⟨D⟩ ↦ ?_⟩
  have h0 : D.homotopy (0, false) = false := D.homotopy.apply_zero false
  have h1 : D.homotopy (1, false) = true :=
    (D.homotopy.apply_one false).trans (Set.mem_singleton_iff.1 (D.retraction false).2)
  have hc : Continuous fun t : I ↦ D.homotopy (t, false) :=
    D.homotopy.continuous.comp (continuous_id.prodMk continuous_const)
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp [h0, h1] at this

/-- A deformation retraction of `X` onto `A` is a homotopy rel `A` from `1_X` to the
retraction; in Hatcher's form, every stage `f_t` is the identity on `A`.
Catches a deformation fixed on `A` only at the ends.
Catalogue: ht-def-homotopy-rel-a. -/
theorem deformationRetraction_homotopicRel {A : Set X}
    (D : ContinuousMap.DeformationRetraction A) :
    (ContinuousMap.id X).HomotopicRel (((ContinuousMap.id X).restrict A).comp D.retraction) A ∧
      ∀ (t : I) (a : X), a ∈ A → D.homotopy (t, a) = a :=
  ⟨⟨D.homotopy⟩, fun t _ ha ↦ D.homotopy.eq_fst t ha⟩

/-- Degenerate case: homotopy rel `∅` is ordinary homotopy.
Catches a relative homotopy with a condition off `A`, or one forcing agreement everywhere.
Catalogue: ht-def-homotopy-rel-a. -/
theorem homotopicRel_empty_iff {Y : Type} [TopologicalSpace Y] (f g : C(X, Y)) :
    f.HomotopicRel g ∅ ↔ f.Homotopic g :=
  ContinuousMap.homotopicRel_empty

/-- Non-instance: `1_ℝ` is homotopic to the constant map at `0` (straight line), but not rel
`{1}`, since a homotopy rel `A` forces `f₀ = f₁` on `A`.
Catches ⸢homotopy rel `A`⸣ read as a plain homotopy, or a vacuous condition on `A`.
Catalogue: ht-def-homotopy-rel-a. -/
theorem id_real_homotopic_zero_not_rel :
    (ContinuousMap.id ℝ).Homotopic (ContinuousMap.const ℝ 0) ∧
      ¬ (ContinuousMap.id ℝ).HomotopicRel (ContinuousMap.const ℝ 0) {1} := by
  let H : (ContinuousMap.id ℝ).Homotopy (ContinuousMap.const ℝ 0) :=
    { toFun := fun p ↦ (1 - (p.1 : ℝ)) * p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  refine ⟨⟨H⟩, fun h ↦ ?_⟩
  have h1 : (1 : ℝ) = 0 := h.fst_eq_snd (Set.mem_singleton (1 : ℝ))
  exact one_ne_zero h1

/-- The identity of the contractible space `ℝ` is nullhomotopic.
Catches a nullhomotopy required to be constant in time, or ⸢nullhomotopic⸣ read as ⸢constant⸣.
Catalogue: ht-def-nullhomotopic-map. -/
theorem id_real_nullhomotopic : (ContinuousMap.id ℝ).Nullhomotopic :=
  id_nullhomotopic ℝ

/-- Degenerate case: the identity of the empty space is not nullhomotopic (there is no constant
map into `∅`). Catches a nullhomotopic map defined without a target point.
Catalogue: ht-def-nullhomotopic-map. -/
theorem not_nullhomotopic_id_empty : ¬ (ContinuousMap.id Empty).Nullhomotopic :=
  fun ⟨y, _⟩ ↦ y.elim

/-- Non-instance: the identity of the discrete two-point space `Bool` is not nullhomotopic (no
path joins `false` to `true`). Catches ⸢nullhomotopic⸣ read as ⸢always true⸣.
Catalogue: ht-def-nullhomotopic-map. -/
theorem not_nullhomotopic_id_bool : ¬ (ContinuousMap.id Bool).Nullhomotopic := by
  rintro ⟨y, ⟨H⟩⟩
  have hc : Continuous fun t : I ↦ H (t, !y) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp at this

/-- Agreement (`ht-def-homotopy-3`): a map `G : X × I → Y` is the field's form
`F(x, t) = f_t(x)` of a homotopy `f₀ ≃ f₁` (`ContinuousMap.Homotopy.onCylinder`) exactly when it
is continuous with `G(x, 0) = f₀ x` and `G(x, 1) = f₁ x`.
Catches a cylinder form with the time ends swapped or the coordinates transposed.
Catalogue: ht-def-homotopy-3. -/
theorem onCylinder_agreement {Y : Type} [TopologicalSpace Y] (f₀ f₁ : C(X, Y))
    (G : C(X × I, Y)) :
    (∃ F : f₀.Homotopy f₁, F.onCylinder = G) ↔ (∀ x, G (x, 0) = f₀ x) ∧ ∀ x, G (x, 1) = f₁ x := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨fun x ↦ by simp, fun x ↦ by simp⟩
  · rintro ⟨h0, h1⟩
    exact ⟨{ toFun := fun p ↦ G (p.2, p.1)
             continuous_toFun := by fun_prop
             map_zero_left := h0
             map_one_left := h1 }, ContinuousMap.ext fun _ ↦ rfl⟩

/-- Agreement (`ht-def-homotopy-equivalence-2`): `f : X → Y` is a homotopy equivalence
(`ContinuousMap.IsHomotopyEquiv`) iff there is `g : Y → X` with `fg ≃ 1_Y` and `gf ≃ 1_X`
(Hatcher), iff `f` is the forward map of some `X ≃ₕ Y` (`ContinuousMap.HomotopyEquiv`).
Catches a one-sided homotopy inverse.
Catalogue: ht-def-homotopy-equivalence-2. -/
theorem isHomotopyEquiv_agreement {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) :
    (f.IsHomotopyEquiv ↔
      ∃ g : C(Y, X), (f.comp g).Homotopic (.id Y) ∧ (g.comp f).Homotopic (.id X)) ∧
    (f.IsHomotopyEquiv ↔ ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f) := by
  refine ⟨⟨fun ⟨g, h1, h2⟩ ↦ ⟨g, h2, h1⟩, fun ⟨g, h1, h2⟩ ↦ ⟨g, h2, h1⟩⟩, ?_⟩
  constructor
  · rintro ⟨g, h1, h2⟩
    exact ⟨⟨f, g, h1, h2⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.invFun, e.left_inv, e.right_inv⟩

/-- Agreement (`ht-def-homotopy-rel-a`): there is a homotopy rel `A` from `f₀` to `f₁`
(`ContinuousMap.HomotopyRel`) iff there is a homotopy `f_t` from `f₀` to `f₁` whose restriction
to `A` is independent of `t` (Hatcher).
Catches a relative homotopy fixed on `A` only at the ends.
Catalogue: ht-def-homotopy-rel-a. -/
theorem homotopyRel_agreement {Y : Type} [TopologicalSpace Y] (f₀ f₁ : C(X, Y)) (A : Set X) :
    Nonempty (f₀.HomotopyRel f₁ A) ↔
      ∃ F : f₀.Homotopy f₁, ∀ (s t : I) (a : X), a ∈ A → F (s, a) = F (t, a) := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.toHomotopy, fun s t a ha ↦ (F.eq_fst s ha).trans (F.eq_fst t ha).symm⟩
  · rintro ⟨F, h⟩
    exact ⟨{ toHomotopy := F
             prop' := fun t x hx ↦ (h t 0 x hx).trans (F.apply_zero x) }⟩

/-- Agreement (`ht-def-nullhomotopic-map`): `f` is nullhomotopic (`ContinuousMap.Nullhomotopic`)
iff it is homotopic to some constant map `X → Y` (Hatcher).
Catches ⸢nullhomotopic⸣ read as ⸢constant⸣, or with no target point.
Catalogue: ht-def-nullhomotopic-map. -/
theorem nullhomotopic_agreement {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) :
    f.Nullhomotopic ↔ ∃ g : C(X, Y), (∃ y, g = ContinuousMap.const X y) ∧ f.Homotopic g :=
  ⟨fun ⟨y, h⟩ ↦ ⟨_, ⟨y, rfl⟩, h⟩, fun ⟨_, ⟨y, hg⟩, h⟩ ↦ ⟨y, hg ▸ h⟩⟩

end HomotopyEquiv.Sanity
