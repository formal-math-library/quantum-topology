/-
Tests for the collection of puncture invariants of a representation of a skein algebra, of
`Canon.Skein.PunctureInvariants`.
-/
import Canon.Skein.PunctureInvariants
import Canon.Skein.Algebra
import Canon.Surface.Torus
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.RepresentationTheory.CentralScalar
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureClass
import Canon.Lemmas.Skein.TwicePuncturedPlaneSign
import Canon.Lemmas.Skein.PuncturedPlaneSign
import Canon.Lemmas.Surface.PuncturedPlaneCircle
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.PlanarDomain.Orientation

/-!
# Tests for `Skein.ArePunctureInvariants`

* Properties: the numbers are the scalars by which the classes of the small loops around the
  punctures act; each of them is the puncture invariant at its puncture; on a nonzero space they
  are determined as soon as every puncture has a small loop around it; a surface with `s`
  punctures has `s` of them; a closed surface has none, and the empty family is the collection;
  on the zero space every family is one; there is none when the surface is not presented inside
  a closed surface, as for the plane inside itself.
* The punctured plane, the Riemann sphere without `0` and `∞`, has two punctures and the unit
  circle is a small loop around each.  For a representation on a nonzero space in which every
  link class acts as the identity, such as the augmentation at the sixth root of unity
  `A = 1/2 + (√3/2) i`, the collection of puncture invariants is the family with both values
  `1`, and no other family.  Such a representation exists, irreducible, at a primitive cube root
  of `-1`, as the source requires.
* The invariants depend on the representation: for the winding sign representation of the
  punctured plane at the same parameter, in which a framed link acts by `(-1) ^ k` for `k` the
  number of its components winding an odd number of times around the puncture, the puncture
  invariant at `0` is `-1`, so the family of the augmentation is not its collection.
* The setting of the source: on every punctured surface, at every parameter, the class of a small
  loop around a puncture is central, so an irreducible representation on a finite-dimensional
  space has exactly one collection of puncture invariants.
* The invariants depend on the puncture: on the sphere with three punctures an irreducible
  representation has a collection with the value `-1` at one puncture and `1` at another.
-/

namespace Skein

namespace PunctureInvariantsSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {A : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {Sbar : Type*} [TopologicalSpace Sbar]

/-! ### Properties -/

/-- **The defining relation of the source.**  The numbers `p k` are the puncture invariants of
`ρ` exactly when `ι` presents a punctured surface and, for every puncture `k` and every simple
closed curve `γ` that is a small loop around `k`, the class of the knot over `γ` acts by `p k`
times the identity: `ρ [P_k] = p_k Id`. -/
theorem arePunctureInvariants_iff_forall_apply [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) (ι : S → Sbar) (p : ↥(Set.range ι)ᶜ → ℂ) :
    ArePunctureInvariants o A ρ ι p ↔
      (∃ g s : ℕ, Surface.IsPuncturedSurface ι g s) ∧
        ∀ (k : ↥(Set.range ι)ᶜ) (γ : C(Circle, S)), Function.Injective γ →
          ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) →
          (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
          (∀ z, I.IsInteriorPoint (γ z)) →
          Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ) →
            ρ (curveClass o ℂ A (Set.range γ)) = p k • (1 : Module.End ℂ V) := by
  constructor
  · rintro ⟨hS, h⟩
    exact ⟨hS, fun k => (h k).2.2⟩
  · rintro ⟨hS, h⟩
    exact ⟨hS, fun k => ⟨hS, k.2, h k⟩⟩

/-- **Each member is the puncture invariant at its puncture.**  The numbers `p k` are the
puncture invariants of `ρ` exactly when `ι` presents a punctured surface and, at every puncture
`v`, the member of the family at `v` is the puncture invariant of `ρ` at `v`. -/
theorem arePunctureInvariants_iff_forall_isPunctureInvariant [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) (ι : S → Sbar) (p : ↥(Set.range ι)ᶜ → ℂ) :
    ArePunctureInvariants o A ρ ι p ↔
      (∃ g s : ℕ, Surface.IsPuncturedSurface ι g s) ∧
        ∀ (v : Sbar) (hv : v ∈ (Set.range ι)ᶜ), IsPunctureInvariant o A ρ ι v (p ⟨v, hv⟩) :=
  ⟨fun h => ⟨h.1, fun v hv => h.2 ⟨v, hv⟩⟩, fun h => ⟨h.1, fun k => h.2 k k.2⟩⟩

/-- **Uniqueness.**  On a nonzero space, two collections of puncture invariants of one
representation have the same number at every puncture around which some simple closed curve is a
small loop. -/
theorem ArePunctureInvariants.apply_eq [T2Space S] [Nontrivial V]
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V} {ι : S → Sbar} {p p' : ↥(Set.range ι)ᶜ → ℂ}
    (h : ArePunctureInvariants o A ρ ι p) (h' : ArePunctureInvariants o A ρ ι p')
    (k : ↥(Set.range ι)ᶜ) {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hper : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ)) :
    p k = p' k := by
  have e := ((h.2 k).2.2 γ hinj hsm hreg hint hper).symm.trans
    ((h'.2 k).2.2 γ hinj hsm hreg hint hper)
  have e' : (p k - p' k) • (1 : Module.End ℂ V) = 0 := by rw [sub_smul, e, sub_self]
  rcases smul_eq_zero.1 e' with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 one_ne_zero

/-- **As many numbers as punctures.**  A collection of puncture invariants of a surface with `s`
punctures is a family of `s` numbers. -/
theorem ArePunctureInvariants.card_index [T2Space S]
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V} {ι : S → Sbar} {p : ↥(Set.range ι)ᶜ → ℂ}
    (_h : ArePunctureInvariants o A ρ ι p) {g s : ℕ} (hS : Surface.IsPuncturedSurface ι g s) :
    Nat.card ↥(Set.range ι)ᶜ = s := by
  rw [Nat.card_coe_set_eq]
  exact hS.2.2.2

/-- A collection of puncture invariants exists only for a punctured surface: the map `ι`
presents `S` as a closed surface with finitely many points removed. -/
theorem ArePunctureInvariants.exists_isPuncturedSurface [T2Space S]
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V} {ι : S → Sbar} {p : ↥(Set.range ι)ᶜ → ℂ}
    (h : ArePunctureInvariants o A ρ ι p) : ∃ g s : ℕ, Surface.IsPuncturedSurface ι g s :=
  h.1

/-- Inside a space that is not compact the surface is not presented as a closed surface with
points removed, and no family is a collection of puncture invariants. -/
theorem not_arePunctureInvariants_of_not_compactSpace [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) (hSbar : ¬ CompactSpace Sbar) (ι : S → Sbar)
    (p : ↥(Set.range ι)ᶜ → ℂ) : ¬ ArePunctureInvariants o A ρ ι p := by
  rintro ⟨⟨g, s, hS⟩, -⟩
  exact hSbar (Surface.IsOfType.compactSpace hS.1)

/-- On the zero space every family of numbers indexed by the punctures of a punctured surface is
a collection of puncture invariants. -/
theorem arePunctureInvariants_of_subsingleton [T2Space S] [Subsingleton V]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) {ι : S → Sbar} {g s : ℕ}
    (hS : Surface.IsPuncturedSurface ι g s) (p : ↥(Set.range ι)ᶜ → ℂ) :
    ArePunctureInvariants o A ρ ι p :=
  ⟨⟨g, s, hS⟩, fun k => ⟨⟨g, s, hS⟩, k.2, fun _ _ _ _ _ _ =>
    LinearMap.ext fun _ => Subsingleton.elim _ _⟩⟩

/-- **A closed surface has no puncture invariants.**  When `ι` presents `S` as a closed surface
with no point removed, there is no puncture, the index type is empty, and the empty family is
the collection of puncture invariants of every representation. -/
theorem arePunctureInvariants_of_isPuncturedSurface_zero [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) {ι : S → Sbar} {g : ℕ}
    (hS : Surface.IsPuncturedSurface ι g 0) (p : ↥(Set.range ι)ᶜ → ℂ) :
    IsEmpty ↥(Set.range ι)ᶜ ∧ ArePunctureInvariants o A ρ ι p := by
  have h0 : (Set.range ι)ᶜ = ∅ := (Set.ncard_eq_zero hS.2.2.1).1 hS.2.2.2
  have he : IsEmpty ↥(Set.range ι)ᶜ := Set.isEmpty_coe_sort.2 h0
  exact ⟨he, ⟨g, 0, hS⟩, fun k => he.elim k⟩

/-- **The torus.**  The torus, presented by the identity as a closed surface of genus one with
no puncture, has the empty family as its collection of puncture invariants, for every
representation of its skein algebra. -/
theorem arePunctureInvariants_torus (ρ : SkeinAlgebra Surface.torusOrientation ℂ A →ₐ[ℂ]
      Module.End ℂ V) (p : ↥(Set.range (id : Circle × Circle → Circle × Circle))ᶜ → ℂ) :
    ArePunctureInvariants Surface.torusOrientation A ρ (id : Circle × Circle → Circle × Circle)
      p :=
  (arePunctureInvariants_of_isPuncturedSurface_zero ρ
    ⟨Surface.isOfType_torus, Topology.IsOpenEmbedding.id, by simp, by simp⟩ p).2

/-- **Non-example.**  The plane inside itself is not a closed surface with points removed, and
no family is a collection of puncture invariants there, although no point is missed. -/
theorem not_arePunctureInvariants_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) (p : ↥(Set.range (id : ℂ → ℂ))ᶜ → ℂ) :
    ¬ ArePunctureInvariants o A ρ (id : ℂ → ℂ) p :=
  not_arePunctureInvariants_of_not_compactSpace ρ
    (fun h => (NormedSpace.noncompactSpace ℝ ℂ).noncompact_univ h.isCompact_univ) _ _

/-! ### The punctured plane -/

/-- The punctured plane: the open set of nonzero complex numbers. -/
def puncturedPlane : TopologicalSpace.Opens ℂ := ⟨{z | z ≠ 0}, isOpen_ne⟩

/-- The inclusion of the punctured plane into the Riemann sphere, the one-point compactification
of the plane. -/
def toSphere (z : puncturedPlane) : OnePoint ℂ := ((z : ℂ) : OnePoint ℂ)

/-- The unit circle `z ↦ z`, as a closed curve of the punctured plane. -/
def unitCircle : C(Circle, puncturedPlane) := Surface.PuncturedPlane.unitCircle

/-- The unit circle of the punctured plane is the unit circle of the plane. -/
theorem coe_unitCircle (z : Circle) : ((unitCircle z : puncturedPlane) : ℂ) = z := rfl

/-- The inclusion into the Riemann sphere presents the punctured plane as a punctured surface of
genus zero with two punctures. -/
theorem isPuncturedSurface_toSphere : Surface.IsPuncturedSurface toSphere 0 2 :=
  Surface.PuncturedPlane.isPuncturedSurface_toSphere

/-- The punctures of the punctured plane are the two points `0` and `∞` of the Riemann sphere,
so a collection of puncture invariants consists of two numbers. -/
theorem compl_range_toSphere :
    (Set.range toSphere)ᶜ = {((0 : ℂ) : OnePoint ℂ), OnePoint.infty} :=
  Surface.PuncturedPlane.compl_range_toSphere

/-- The unit circle is a smooth regular simple closed curve of the punctured plane, and a small
loop around each of the two punctures. -/
theorem unitCircle_spec :
    Function.Injective unitCircle ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => unitCircle (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => unitCircle (Circle.exp t)) t ≠ 0) ∧
      (∀ z, (𝓘(ℝ, ℂ)).IsInteriorPoint (unitCircle z)) ∧
      ∀ k : ↥(Set.range toSphere)ᶜ,
        Surface.IsPeripheralLoopAround (Set.range toSphere)ᶜ (k : OnePoint ℂ)
          (toSphere '' Set.range unitCircle) := by
  refine ⟨Surface.PuncturedPlane.unitCircle_injective,
    Surface.PuncturedPlane.contMDiff_unitCircle,
    Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero,
    fun _ => Surface.PuncturedPlane.isInteriorPoint _, ?_⟩
  rintro ⟨k, hk⟩
  have hk' := hk
  rw [compl_range_toSphere] at hk'
  rcases hk' with rfl | hk'
  · exact Surface.PuncturedPlane.isPeripheralLoopAround_unitCircle_toSphere
  · rw [Set.mem_singleton_iff] at hk'
    subst hk'
    exact Surface.PuncturedPlane.isPeripheralLoopAround_unitCircle_toSphere_infty

/-- **Example and value.**  On the punctured plane, for a representation on a nonzero space in
which every link class acts as the identity, the collection of puncture invariants is the family
with value `1` at both punctures, and no other family. -/
theorem arePunctureInvariants_puncturedPlane_iff
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) [Nontrivial V]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) (puncturedPlane × ℝ),
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 1)
    (p : ↥(Set.range toSphere)ᶜ → ℂ) :
    ArePunctureInvariants o A ρ toSphere p ↔ p = fun _ => 1 := by
  have h1 : ArePunctureInvariants o A ρ toSphere fun _ => 1 :=
    ⟨⟨0, 2, isPuncturedSurface_toSphere⟩, fun k => ⟨⟨0, 2, isPuncturedSurface_toSphere⟩, k.2,
      fun γ _ _ _ _ _ => by
        have h2 : ρ (curveClass o ℂ A (Set.range γ)) = 1 := hρ _
        rw [h2, one_smul]⟩⟩
  constructor
  · intro h
    obtain ⟨hinj, hsm, hreg, hint, hper⟩ := unitCircle_spec
    exact funext fun k => ArePunctureInvariants.apply_eq h h1 k hinj hsm hreg hint (hper k)
  · rintro rfl
    exact h1

/-- **The augmentation.**  At the sixth root of unity `A = 1/2 + (√3/2) i`, the collection of
puncture invariants of the augmentation representation of the punctured plane, in which every
link class acts as the identity on `ℂ`, is the family with value `1` at both punctures, and no
other family. -/
theorem arePunctureInvariants_augmentationRep_iff
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) (p : ↥(Set.range toSphere)ᶜ → ℂ) :
    ArePunctureInvariants o SixthRoot.unit
        (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) toSphere p ↔
      p = fun _ => 1 :=
  arePunctureInvariants_puncturedPlane_iff o _
    (SkeinAlgebra.augmentationRep_mk o ℂ SixthRoot.unit SixthRoot.unit_add_inv) p

/-- **Non-example.**  The family with value `2` at both punctures is not the collection of
puncture invariants of the augmentation representation of the punctured plane. -/
theorem not_arePunctureInvariants_augmentationRep_two
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) :
    ¬ ArePunctureInvariants o SixthRoot.unit
        (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) toSphere
        fun _ => 2 := by
  rw [arePunctureInvariants_augmentationRep_iff]
  intro h
  have h2 := congrFun h ⟨((0 : ℂ) : OnePoint ℂ),
    Surface.PuncturedPlane.coe_zero_notMem_range_toSphere⟩
  norm_num at h2

/-- **Non-example.**  Inside the plane, which is not a closed surface, the punctured plane is
not presented as a punctured surface: the origin is not a puncture in the sense of the
definition and the augmentation representation has no collection of puncture invariants. -/
theorem not_arePunctureInvariants_augmentationRep_plane
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane)
    (p : ↥(Set.range fun z : puncturedPlane => (z : ℂ))ᶜ → ℂ) :
    ¬ ArePunctureInvariants o SixthRoot.unit
        (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv)
        (fun z : puncturedPlane => (z : ℂ)) p :=
  not_arePunctureInvariants_of_not_compactSpace _
    (fun h => (NormedSpace.noncompactSpace ℝ ℂ).noncompact_univ h.isCompact_univ) _ _

/-- **The setting of the source.**  The punctured plane has an orientation, a complex number `A`
that is a primitive cube root of `-1`, and an irreducible representation of its skein algebra on
the finite-dimensional space `ℂ` whose collection of puncture invariants is the family with
value `1` at both punctures, and no other family. -/
theorem exists_irreducible_arePunctureInvariants_iff :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) (A : ℂˣ)
      (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ ℂ),
      (A : ℂ) ^ 3 = -1 ∧ (∀ n : ℕ, 0 < n → n < 3 → (A : ℂ) ^ n ≠ -1) ∧
      Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ ℂ) ∧
      ∀ p : ↥(Set.range toSphere)ᶜ → ℂ,
        ArePunctureInvariants o A ρ toSphere p ↔ p = fun _ => 1 := by
  obtain ⟨o⟩ := Surface.PuncturedPlane.nonempty_orientation
  exact ⟨o, SixthRoot.unit,
    SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv,
    SixthRoot.unit_pow_three, fun n h0 h3 => SixthRoot.unit_pow_ne_neg_one h0 h3,
    SkeinAlgebra.isIrreducible_augmentationRep o SixthRoot.unit SixthRoot.unit_add_inv,
    arePunctureInvariants_augmentationRep_iff o⟩

/-! ### The invariants depend on the representation -/

/-- **Value, for a representation that is not constant on knots.**  In a collection of puncture
invariants of the winding sign representation of the punctured plane, the number at the
puncture `0` is `-1`: every small loop around `0` winds once around it. -/
theorem ArePunctureInvariants.signRep_apply_zero
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) {p : ↥(Set.range toSphere)ᶜ → ℂ}
    (h : ArePunctureInvariants o SixthRoot.unit (Surface.PuncturedPlane.signRep o) toSphere p) :
    p ⟨((0 : ℂ) : OnePoint ℂ), Surface.PuncturedPlane.coe_zero_notMem_range_toSphere⟩ = -1 := by
  obtain ⟨hinj, hsm, hreg, hint, hper⟩ := unitCircle_spec
  have hper0 := hper ⟨((0 : ℂ) : OnePoint ℂ),
    Surface.PuncturedPlane.coe_zero_notMem_range_toSphere⟩
  have e := (h.2 ⟨((0 : ℂ) : OnePoint ℂ),
    Surface.PuncturedPlane.coe_zero_notMem_range_toSphere⟩).2.2 unitCircle hinj hsm hreg hint
    hper0
  have e2 : Surface.PuncturedPlane.signRep o
      (curveClass o ℂ SixthRoot.unit (Set.range unitCircle)) = (-1 : ℂ) • (1 : Module.End ℂ ℂ) :=
    Surface.PuncturedPlane.signRep_curveClass_of_isPeripheralLoopAround o _ hinj hsm hreg hper0
  have e3 : p ⟨((0 : ℂ) : OnePoint ℂ),
      Surface.PuncturedPlane.coe_zero_notMem_range_toSphere⟩ • (1 : Module.End ℂ ℂ) =
      (-1 : ℂ) • (1 : Module.End ℂ ℂ) := e.symm.trans e2
  have e' : ((-1 : ℂ) - p ⟨((0 : ℂ) : OnePoint ℂ),
      Surface.PuncturedPlane.coe_zero_notMem_range_toSphere⟩) • (1 : Module.End ℂ ℂ) = 0 := by
    rw [sub_smul, e3, sub_self]
  rcases smul_eq_zero.1 e' with h0 | h0
  · linear_combination -h0
  · exact absurd h0 one_ne_zero

/-- **Two representations, two collections.**  The winding sign representation and the
augmentation representation of the punctured plane, both irreducible on `ℂ` at the same
parameter, do not have the same puncture invariants: the collection of the augmentation is not
one of the winding sign representation. -/
theorem not_arePunctureInvariants_signRep_one
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) :
    ArePunctureInvariants o SixthRoot.unit
        (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) toSphere
        (fun _ => 1) ∧
      ¬ ArePunctureInvariants o SixthRoot.unit (Surface.PuncturedPlane.signRep o) toSphere
        fun _ => 1 := by
  refine ⟨(arePunctureInvariants_augmentationRep_iff o _).2 rfl, fun h => ?_⟩
  have h1 := ArePunctureInvariants.signRep_apply_zero o h
  norm_num at h1

/-! ### Irreducible representations of finite dimension -/

/-- **Small loops are central.**  On a punctured surface the class of a small loop around a
puncture commutes with every skein. -/
theorem commute_curveClass_of_isPeripheralLoopAround [T2Space S] {ι : S → Sbar} {g s : ℕ}
    (hS : Surface.IsPuncturedSurface ι g s) (k : ↥(Set.range ι)ᶜ) (γ : C(Circle, S))
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hper : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ))
    (x : SkeinAlgebra o ℂ A) :
    Commute x (curveClass o ℂ A (Set.range γ)) :=
  Subalgebra.mem_center_iff.1
    (KCF.curveClass_mem_center_of_isPeripheralLoopAround o A ι hS k.2 γ hinj hsm hreg hint hper) x

/-- **Existence and uniqueness in the setting of the source.**  An irreducible representation,
on a finite-dimensional space, of the skein algebra of a punctured surface has exactly one
collection of puncture invariants. -/
theorem existsUnique_arePunctureInvariants [T2Space S] [FiniteDimensional ℂ V] {ι : S → Sbar}
    {g s : ℕ} (hS : Surface.IsPuncturedSurface ι g s)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ V)) :
    ∃! p : ↥(Set.range ι)ᶜ → ℂ, ArePunctureInvariants o A ρ ι p := by
  have := Representation.IsIrreducible.nontrivial_space _ hρ
  have hloop : ∀ k : ↥(Set.range ι)ᶜ, ∃ γ : C(Circle, S), Function.Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, I.IsInteriorPoint (γ z)) ∧
      Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ) := fun k => by
    obtain ⟨γ, hinj, hsm, hreg, hint, f, hf, hC, hV, -⟩ :=
      KCF.exists_smooth_isPeripheralLoopAround o ι hS k.2 (U := Set.univ) Filter.univ_mem
    exact ⟨γ, hinj, hsm, hreg, hint, Surface.isPeripheralLoopAround_iff.2
      ⟨fun h => k.2 (Set.image_subset_range _ _ h), f, hf, hC, hV⟩⟩
  choose γ hinj hsm hreg hint hper using hloop
  choose p hp using fun k => Representation.exists_eq_smul_one_of_mem_center ρ hρ
    (KCF.curveClass_mem_center_of_isPeripheralLoopAround o A ι hS k.2 (γ k) (hinj k) (hsm k)
      (hreg k) (hint k) (hper k))
  have hp' : ArePunctureInvariants o A ρ ι p :=
    ⟨⟨g, s, hS⟩, fun k => ⟨⟨g, s, hS⟩, k.2, fun δ hinjδ hsmδ hregδ hintδ hperδ => by
      rw [KCF.curveClass_eq_of_isPeripheralLoopAround o A ι hS k.2 δ (γ k) hinjδ hsmδ hregδ hintδ
        hperδ (hinj k) (hsm k) (hreg k) (hint k) (hper k), hp]⟩⟩
  exact ⟨p, hp', fun p' h => funext fun k =>
    ArePunctureInvariants.apply_eq h hp' k (hinj k) (hsm k) (hreg k) (hint k) (hper k)⟩

/-! ### The sphere with three punctures -/

/-- **The invariants depend on the puncture.**  On the sphere with three punctures there is an
irreducible representation on `ℂ`, at a primitive cube root of `-1`, with exactly one collection
of puncture invariants; this collection has the value `-1` at the puncture `0` and `1` at the
puncture `1`. -/
theorem exists_irreducible_arePunctureInvariants_apply_ne :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.TwicePuncturedPlane.opens) (A : ℂˣ)
      (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ ℂ)
      (p : ↥(Set.range Surface.TwicePuncturedPlane.toSphere)ᶜ → ℂ),
      (A : ℂ) ^ 3 = -1 ∧
      Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ ℂ) ∧
      (∀ q, ArePunctureInvariants o A ρ Surface.TwicePuncturedPlane.toSphere q ↔ q = p) ∧
      p ⟨((0 : ℂ) : OnePoint ℂ), Surface.TwicePuncturedPlane.coe_zero_notMem_range_toSphere⟩ = -1 ∧
      p ⟨((1 : ℂ) : OnePoint ℂ), Surface.TwicePuncturedPlane.coe_one_notMem_range_toSphere⟩ = 1 := by
  obtain ⟨o⟩ := Surface.TwicePuncturedPlane.nonempty_orientation
  obtain ⟨p, hp, huniq⟩ := existsUnique_arePunctureInvariants
    Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere
    (Surface.TwicePuncturedPlane.signRep o) (Surface.TwicePuncturedPlane.isIrreducible_signRep o)
  refine ⟨o, SixthRoot.unit, Surface.TwicePuncturedPlane.signRep o, p, SixthRoot.unit_pow_three,
    Surface.TwicePuncturedPlane.isIrreducible_signRep o,
    fun q => ⟨huniq q, fun h => h ▸ hp⟩, ?_, ?_⟩
  · have e := (hp.2 ⟨_, Surface.TwicePuncturedPlane.coe_zero_notMem_range_toSphere⟩).2.2
      (Surface.TwicePuncturedPlane.circleAt 0 (Or.inl rfl))
      (Surface.TwicePuncturedPlane.circleAt_injective _)
      (Surface.TwicePuncturedPlane.contMDiff_circleAt _)
      (Surface.TwicePuncturedPlane.mfderiv_circleAt_ne_zero _)
      (fun _ => Surface.TwicePuncturedPlane.isInteriorPoint _)
      (Surface.TwicePuncturedPlane.isPeripheralLoopAround_circleAt _)
    exact smul_left_injective ℂ one_ne_zero (e.symm.trans
      (Surface.TwicePuncturedPlane.signRep_curveClass_of_isPeripheralLoopAround_zero o _
        (Surface.TwicePuncturedPlane.circleAt_injective _)
        (Surface.TwicePuncturedPlane.contMDiff_circleAt _)
        (Surface.TwicePuncturedPlane.mfderiv_circleAt_ne_zero _)
        (Surface.TwicePuncturedPlane.isPeripheralLoopAround_circleAt _)))
  · have e := (hp.2 ⟨_, Surface.TwicePuncturedPlane.coe_one_notMem_range_toSphere⟩).2.2
      (Surface.TwicePuncturedPlane.circleAt 1 (Or.inr rfl))
      (Surface.TwicePuncturedPlane.circleAt_injective _)
      (Surface.TwicePuncturedPlane.contMDiff_circleAt _)
      (Surface.TwicePuncturedPlane.mfderiv_circleAt_ne_zero _)
      (fun _ => Surface.TwicePuncturedPlane.isInteriorPoint _)
      (Surface.TwicePuncturedPlane.isPeripheralLoopAround_circleAt _)
    exact smul_left_injective ℂ one_ne_zero (e.symm.trans
      (Surface.TwicePuncturedPlane.signRep_curveClass_of_isPeripheralLoopAround_one o _
        (Surface.TwicePuncturedPlane.circleAt_injective _)
        (Surface.TwicePuncturedPlane.contMDiff_circleAt _)
        (Surface.TwicePuncturedPlane.mfderiv_circleAt_ne_zero _)
        (Surface.TwicePuncturedPlane.isPeripheralLoopAround_circleAt _)))

end PunctureInvariantsSanity

end Skein
