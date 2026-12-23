/-
Tests for the torsor structure on the spin structures of a surface under the first cohomology
group mod 2.
-/
import Canon.Surface.SpinCohomologyAction
import Canon.Surface.SpinStructure.Sanity
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Skein.ThreadedDiagramFiniteType
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for the `H¹(S; ℤ/2)`-torsor structure on the spin structures

* On every surface: a class carries a spin structure to another exactly when its values are the
  products of their monodromies; the difference class is the only class that carries the first
  spin structure to the second, and it is the obstruction to their agreement, with value `1` on
  the loops along which their monodromies agree and `-1` on the others; the square of every class
  acts trivially and the difference class does not depend on the order of the two spin
  structures, the group being of exponent two; the action is simply transitive.
* The plane minus two points, a surface of the kind of the source, has a spin structure, and
  every spin structure of it is the image of that one under exactly one class.
* On the flat torus the action on its four spin structures and their difference classes are
  computed.
* On the plane all classes act trivially and all difference classes are trivial. On the punctured
  plane the winding number mod 2 around the puncture exchanges the two spin structures, and it is
  their difference class.
-/

noncomputable section

namespace Surface.SpinCohomologyActionSanity

open scoped Manifold ContDiff

open Manifold Manifold.PuncturedTangentBundle Surface.SpinStructureSanity

attribute [local instance] Complex.finrank_real_complex_fact connectedSpace_units_complex
  connectedSpace_flatTorus

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}

/-- Value. The class `α` carries `ξ` to `ξ'` exactly when its value on the loop of the foot
points of every loop `g` of nonzero tangent vectors is the product of the monodromies of `ξ`
and `ξ'` along `g`, which is `1` where they agree and `-1` where they differ. -/
theorem smul_eq_iff (α : FundamentalGroup S (proj v₀) →* ℤˣ) (ξ ξ' : SpinStructureB I S v₀) :
    α • ξ = ξ' ↔ ∀ g, α (FundamentalGroup.map proj v₀ g) = ξ.1 g * ξ'.1 g := by
  have key : ∀ g, (α • ξ).1 g = ξ.1 g * α (FundamentalGroup.map proj v₀ g) := fun g =>
    SpinStructureB.twist_apply α ξ g
  constructor
  · rintro rfl g
    rw [key, ← mul_assoc, Int.units_mul_self, one_mul]
  · intro h
    refine SpinStructureB.ext (MonoidHom.ext fun g => ?_)
    rw [key, h g, ← mul_assoc, Int.units_mul_self, one_mul]

/-- Property. The form of the source: the difference class is the obstruction to the agreement
of the two spin structures. On the loop of the foot points of a loop `g` of nonzero tangent
vectors its value is the product of the two monodromies along `g`. -/
theorem sdiv_map_proj (ξ ξ' : SpinStructureB I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    (ξ' /ₛ ξ) (FundamentalGroup.map proj v₀ g) = ξ.1 g * ξ'.1 g :=
  (smul_eq_iff _ ξ ξ').1 (spinTorsor.sdiv_smul_eq ξ' ξ) g

/-- Property. The difference class of `ξ` and `ξ'` is the only class that carries `ξ` to
`ξ'`. -/
theorem sdiv_eq_iff (α : FundamentalGroup S (proj v₀) →* ℤˣ) (ξ ξ' : SpinStructureB I S v₀) :
    ξ' /ₛ ξ = α ↔ α • ξ = ξ' :=
  ⟨fun h => h ▸ spinTorsor.sdiv_smul_eq ξ' ξ, fun h => h ▸ spinTorsor.smul_sdiv_eq α ξ⟩

/-- Property. The difference class of two spin structures is `1` on the loop of the foot points
of a loop of nonzero tangent vectors exactly when their monodromies along the loop agree. -/
theorem sdiv_map_proj_eq_one_iff (ξ ξ' : SpinStructureB I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    (ξ' /ₛ ξ) (FundamentalGroup.map proj v₀ g) = 1 ↔ ξ'.1 g = ξ.1 g := by
  rw [sdiv_map_proj]
  constructor
  · intro h
    rw [← mul_one (ξ'.1 g), ← Int.units_mul_self (ξ.1 g), mul_left_comm, mul_comm (ξ'.1 g), h,
      mul_one]
  · intro h
    rw [h, Int.units_mul_self]

/-- Property. The square of every class acts trivially, the group being of exponent two. -/
theorem smul_smul_self (α : FundamentalGroup S (proj v₀) →* ℤˣ) (ξ : SpinStructureB I S v₀) :
    α • α • ξ = ξ := by
  rw [smul_eq_iff]
  intro g
  rw [show (α • ξ).1 g = ξ.1 g * α (FundamentalGroup.map proj v₀ g) from
    SpinStructureB.twist_apply α ξ g, mul_right_comm, Int.units_mul_self, one_mul]

/-- Property. The difference class does not depend on the order of the two spin structures,
the group being of exponent two. -/
theorem sdiv_comm (ξ ξ' : SpinStructureB I S v₀) : ξ' /ₛ ξ = ξ /ₛ ξ' := by
  rw [sdiv_eq_iff]
  conv_rhs => rw [← smul_smul_self (ξ /ₛ ξ') ξ', spinTorsor.sdiv_smul_eq]

/-- Property. The action is simply transitive: for every spin structure `ξ` the map `α ↦ α • ξ`
is a bijection from `H¹(S; ℤ/2)` onto the set of the spin structures. -/
theorem bijective_smul (ξ : SpinStructureB I S v₀) :
    Function.Bijective fun α : FundamentalGroup S (proj v₀) →* ℤˣ => α • ξ :=
  ⟨fun α β h => (spinTorsor.smul_sdiv_eq α ξ).symm.trans
      ((congrArg (· /ₛ ξ) h).trans (spinTorsor.smul_sdiv_eq β ξ)),
    fun ξ' => ⟨ξ' /ₛ ξ, spinTorsor.sdiv_smul_eq ξ' ξ⟩⟩

end General

section Pants

/-- An open subset of the plane, charted by the inclusion, has a global chart. -/
instance hasGlobalChart_opens (U : TopologicalSpace.Opens ℂ) : HasGlobalChart ℂ U where
  chartAt_eq _ _ := rfl
  chartAt_source x := by
    show ((chartAt ℂ (x : ℂ)).subtypeRestr ⟨x⟩).source = Set.univ
    rw [chartAt_self_eq]
    simp

/-- The plane minus the points `0` and `1`, a sphere minus three points: a surface of the kind
of the source, oriented, not compact and of Euler characteristic `-1`. -/
def pants : TopologicalSpace.Opens ℂ :=
  ⟨{0, 1}ᶜ, (Set.toFinite {0, 1}).isClosed.isOpen_compl⟩

/-- The plane minus two points is connected. -/
instance connectedSpace_pants : ConnectedSpace pants :=
  Subtype.connectedSpace
    ((Set.toFinite ({0, 1} : Set ℂ)).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num))

/-- Example. The plane minus two points has a spin structure, that of its chart, and every spin
structure of it is the image of that one under exactly one class: its spin structures are a
torsor. -/
theorem existsUnique_smul_chartSpin_pants (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) pants)
    (ξ : SpinStructureB 𝓘(ℝ, ℂ) pants v₀) :
    ∃! α : FundamentalGroup pants (proj v₀) →* ℤˣ, α • chartSpin 𝓘(ℝ, ℂ) pants v₀ = ξ :=
  (bijective_smul (chartSpin 𝓘(ℝ, ℂ) pants v₀)).existsUnique ξ

/-- The plane minus two points is of finite type: it has genus zero and three ends. -/
theorem isFiniteType_pants : IsFiniteType pants := by
  classical
  have h := (isOfType_complex.compl_finset ({0, 1} : Finset ℂ)).of_homeomorph
    (Homeomorph.setCongr (s := {x : ℂ | x ∉ ({0, 1} : Finset ℂ)}) (t := ({0, 1}ᶜ : Set ℂ))
      (by ext x; simp))
  exact IsOfType.isFiniteType h

/-- Example (the setting of the source). The spin structures of the plane minus two points are a
torsor by the theorem, and its operations are the twist and the difference class: it carries the
spin structure of the chart to every other by exactly one class. -/
theorem spinTorsor_pants (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) pants)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) pants) :
    letI T := spinTorsor o isFiniteType_pants v₀
    (∀ α ξ, T.smul α ξ = ξ.twist α) ∧ Nonempty (SpinStructureB 𝓘(ℝ, ℂ) pants v₀) :=
  ⟨fun _ _ => rfl, ⟨chartSpin 𝓘(ℝ, ℂ) pants v₀⟩⟩

/-- Property (existence). Every connected oriented surface of finite type has a spin structure,
and the torsor structure is the one of the twist and of the difference class. -/
theorem spinTorsor_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [ConnectedSpace S] (o : Manifold.Orientation I S) (hS : IsFiniteType S)
    (v₀ : PuncturedTangentBundle I S) :
    ∃ ξ : SpinStructureB I S v₀, ∀ ξ' : SpinStructureB I S v₀,
      ∃! α : FundamentalGroup S (proj v₀) →* ℤˣ,
        (spinTorsor o hS v₀).smul α ξ = ξ' ∧ (spinTorsor o hS v₀).sdiv ξ' ξ = α := by
  obtain ⟨ξ⟩ := hS.nonempty_spinStructureB o v₀
  refine ⟨ξ, fun ξ' => ?_⟩
  obtain ⟨α, hα, huniq⟩ := (bijective_smul ξ).existsUnique ξ'
  exact ⟨α, ⟨hα, (sdiv_eq_iff α ξ ξ').2 hα⟩, fun β hβ => huniq β hβ.1⟩

/-- Property (what is acted upon). The elements of the torsor and their images are nontrivial on
each fibre: the monodromy of `α • ξ` along a circle in a tangent plane around the origin is
`-1`. -/
theorem spinTorsor_fibreCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [ConnectedSpace S] (o : Manifold.Orientation I S) (hS : IsFiniteType S)
    (v₀ : PuncturedTangentBundle I S) :
    ∀ α ξ, ∀ (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
      (h : LinearIndependent ℝ ![v.1.2, e])
      (g : FundamentalGroup (PuncturedTangentBundle I S) v₀),
      FundamentalGroup.RepresentsLoop g (fibreCircle v e h) →
        ((spinTorsor o hS v₀).smul α ξ).1 g = -1 :=
  fun α ξ => (ξ.twist α).2

/-- Value. On the plane minus two points the difference class of a spin structure `ξ` and the
spin structure of the chart has the value `-1` on the loop of the foot points of a simple closed
curve, run through with its velocity, exactly when the monodromy of `ξ` along that loop is
`1`: the spin structure of the chart has the monodromy `-1` along it. -/
theorem sdiv_chartSpin_pants_tangentLift {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) pants}
    (ξ : SpinStructureB 𝓘(ℝ, ℂ) pants v₀) (γ : C(Circle, pants))
    (hinj : Function.Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) pants) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg)) :
    (ξ /ₛ chartSpin 𝓘(ℝ, ℂ) pants v₀) (FundamentalGroup.map proj v₀ g) = -ξ.1 g := by
  rw [sdiv_map_proj, chartSpin_tangentLift_of_injective γ hinj hγ hreg hg, neg_one_mul]

end Pants

section Torus

open Manifold.FlatTorus

attribute [local instance] finrank_euclideanSpace_two_fact

/-- Value. On the flat torus, the class with the values `δ₁` and `δ₂` on the two coordinate
circles carries the spin structure with the values `ε₁`, `ε₂` on the two coordinate loops with
constant vector to the spin structure with the values `δ₁ ε₁`, `δ₂ ε₂`. -/
theorem coordHom_smul_torusSpin (v₀ : PuncturedTangentBundle (𝓡 2) (FlatTorus 2))
    (δ₁ δ₂ ε₁ ε₂ : ℤˣ) :
    coordHom δ₁ δ₂ (PuncturedTangentBundle.proj v₀) • torusSpin v₀ ε₁ ε₂ =
      torusSpin v₀ (δ₁ * ε₁) (δ₂ * ε₂) := by
  refine SpinStructureB.ext ?_
  have h := spinHom_eq_mul_comp_proj ε₁ ε₂ (δ₁ * ε₁) (δ₂ * ε₂) v₀
  rw [mul_left_comm ε₁ δ₁ ε₁, Int.units_mul_self, mul_one, mul_left_comm ε₂ δ₂ ε₂,
    Int.units_mul_self, mul_one] at h
  exact h.symm

/-- Value. On the flat torus, the difference class of the spin structure with the values `ε₁`,
`ε₂` on the two coordinate loops with constant vector and the spin structure with the values
`ε₁'`, `ε₂'` is the class with the values `ε₁ ε₁'` and `ε₂ ε₂'` on the two coordinate
circles. -/
theorem torusSpin_sdiv_torusSpin (v₀ : PuncturedTangentBundle (𝓡 2) (FlatTorus 2))
    (ε₁ ε₂ ε₁' ε₂' : ℤˣ) :
    torusSpin v₀ ε₁' ε₂' /ₛ torusSpin v₀ ε₁ ε₂ =
      coordHom (ε₁ * ε₁') (ε₂ * ε₂') (PuncturedTangentBundle.proj v₀) := by
  rw [sdiv_eq_iff, coordHom_smul_torusSpin, mul_right_comm ε₁, Int.units_mul_self,
    one_mul, mul_right_comm ε₂, Int.units_mul_self, one_mul]

end Torus

/-- Example. On the plane every class fixes every spin structure: there is only one spin
structure. -/
theorem smul_plane (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ)
    (α : FundamentalGroup ℂ (proj v₀) →* ℤˣ) (ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) : α • ξ = ξ :=
  spinStructure_plane_eq v₀ _ _

/-- Value. On the plane every difference class is trivial. -/
theorem sdiv_plane (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ)
    (ξ ξ' : SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) : ξ' /ₛ ξ = 1 :=
  (sdiv_eq_iff 1 ξ ξ').2 (spinStructure_plane_eq v₀ _ _)

/-- Example. On the punctured plane the winding number mod 2 around the puncture fixes no spin
structure. -/
theorem windingSign_smul_units_ne (ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ unitsBase) :
    FundamentalGroup.windingSign unitsDirection (proj unitsBase) • ξ ≠ ξ := by
  intro h
  obtain ⟨g, hg⟩ := exists_windingSign_unitsDirection_map_proj
  have h1 := (smul_eq_iff _ ξ ξ).1 h g
  rw [hg, Int.units_mul_self] at h1
  exact absurd h1 (by decide)

/-- Value. On the punctured plane the winding number mod 2 around the puncture exchanges the two
spin structures: every spin structure is `ξ` or the image of `ξ`. -/
theorem eq_or_eq_windingSign_smul_units (ξ ξ' : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ unitsBase) :
    ξ' = ξ ∨ ξ' = FundamentalGroup.windingSign unitsDirection (proj unitsBase) • ξ := by
  rcases eq_one_or_eq_windingSign_unitsDirection (ξ' /ₛ ξ) with h | h
  · exact Or.inl (((sdiv_eq_iff 1 ξ ξ').1 h).symm.trans (one_smul _ ξ))
  · exact Or.inr ((sdiv_eq_iff _ ξ ξ').1 h).symm

/-- Value. On the punctured plane the difference class of two different spin structures is the
winding number mod 2 around the puncture. -/
theorem sdiv_units_of_ne (ξ ξ' : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ unitsBase) (h : ξ ≠ ξ') :
    ξ' /ₛ ξ = FundamentalGroup.windingSign unitsDirection (proj unitsBase) :=
  (eq_one_or_eq_windingSign_unitsDirection (ξ' /ₛ ξ)).resolve_left fun h1 =>
    h ((one_smul _ ξ).symm.trans ((sdiv_eq_iff 1 ξ ξ').1 h1))

end Surface.SpinCohomologyActionSanity

end
