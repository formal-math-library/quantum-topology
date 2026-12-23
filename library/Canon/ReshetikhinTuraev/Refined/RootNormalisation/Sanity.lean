/-
Tests for the refined invariants in the normalisation of Turaev.
-/
import Canon.ReshetikhinTuraev.Refined.RootNormalisation
import Canon.ReshetikhinTuraev.Refined.Sanity
import Canon.Lemmas.FurtherTheory.RefinedRootNormalisation
import Canon.Lemmas.FurtherTheory.SpinRefinable.Ninth
import Canon.Lemmas.FurtherTheory.SpinRefinable.SurgeryClass
import Canon.Lemmas.FurtherTheory.SpinRefinable.Ternary
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.VecG.DimensionSum

/-!
# Tests for refined invariants with a square root of the dimension

* In a refinable category they are the refined values at `D`, and they are the quotients by the
  unknots times a power `D ^ (-ν - 1)`, in both directions; for the trivial grading they are the
  unrefined invariant of Reshetikhin and Turaev, and the 3-sphere has `D⁻¹`.
* The degrees determine the spin character: structures for another one have no invariants, and
  classes have them only for the trivial one.  Then the structure of a class has the invariants of
  this class.
* The degrees are a grading: the unit object has the degree one.
* The scalar has to square to the dimension: for the toric code `D = 1` gives no value, `D = 2`
  gives the 3-sphere and the lens space `L(4, 1)` the value `1 / 2`.
* In the semion category over the field with `17` elements both unknots with framings `±1` give
  the value `D⁻¹ = 3` of the empty link; in a category with three simple objects every surgery
  that gives the 3-sphere has the value `D⁻¹`.
* The spin structures and the classes of `L(4, 1)` are told apart by their values, which add up to
  the invariant of the lens space.
* For nine colours graded modulo three the trivial class of every manifold has the one value
  `1 / 3`, and another class has the value `ξ³ / 3`.
* Super vector spaces, with `Δ₋ = 0`, give no invariant, and Euclidean space has none.
-/

namespace FurtherTheory.RootNormalisationSanity

universe w' w v u

open CategoryTheory MonoidalCategory Limits
open TensorCat hiding IsSpinRefinable
open ReshetikhinTuraev ReshetikhinTuraev.RefinedSanity
open scoped Manifold ContDiff
open Metric

section Links

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {G : Type*} [CommGroup G] {c : G}
  {γ : FusionGrading k G C} (D z : k)

/-- Where the two Gauss sums multiply to the dimension, the invariant of a generalised spin
structure is its refined value at a non-zero square root of the dimension. -/
theorem isSpinRefinedInvariant_iff [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
    (hγ : IsSpinRefinable k θ γ c) (σ : Manifold.GeneralisedSpinStructure o p₀ c)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ) :
    IsTuraevNormalisedSpinRefinement k θ γ.deg D σ z ↔
      (D ≠ 0 ∧ D ^ 2 = premodularDim k θ) ∧ IsSpinRefinedValue k θ γ.deg D σ z :=
  RefinedRoot.isSpinRefinedInvariant_iff θ γ.deg D z σ hΔ

/-- Where the two Gauss sums multiply to the dimension, the invariant of a class is its refined
value at a non-zero square root of the dimension. -/
theorem isCohomologyRefinedInvariant_iff (hγ : IsSpinRefinable k θ γ 1) {x₀ : M}
    (h : FundamentalGroup M x₀ →* G)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ) :
    IsTuraevNormalisedCohomologyRefinement k θ γ.deg D o h z ↔
      (D ≠ 0 ∧ D ^ 2 = premodularDim k θ) ∧ IsCohomologyRefinedValue k θ γ.deg D o h z :=
  RefinedRoot.isCohomologyRefinedInvariant_iff θ γ.deg D z h hΔ ⟨inferInstance, γ, rfl, hγ⟩

/-- Over an algebraically closed field the hypothesis on the Gauss sums holds in every refinable
category, and no square root of the dimension is zero. -/
theorem invariants_iff_of_isAlgClosed [IsAlgClosed k] [ConnectedSpace M]
    {p₀ : Manifold.OrientedFrameBundle o} {x₀ : M} :
    (IsSpinRefinable k θ γ c → ∀ σ : Manifold.GeneralisedSpinStructure o p₀ c,
      (IsTuraevNormalisedSpinRefinement k θ γ.deg D σ z ↔
        D ^ 2 = premodularDim k θ ∧ IsSpinRefinedValue k θ γ.deg D σ z)) ∧
    (IsSpinRefinable k θ γ 1 → ∀ h : FundamentalGroup M x₀ →* G,
      (IsTuraevNormalisedCohomologyRefinement k θ γ.deg D o h z ↔
        D ^ 2 = premodularDim k θ ∧ IsCohomologyRefinedValue k θ γ.deg D o h z)) := by
  have hD : ∀ {c' : G}, IsSpinRefinable k θ γ c' → (D ≠ 0 ∧ D ^ 2 = premodularDim k θ ↔
      D ^ 2 = premodularDim k θ) := fun hγ =>
    and_iff_right_of_imp fun h h0 => hγ.1.premodularDim_ne_zero k (by rw [← h, h0]; ring)
  exact ⟨fun hγ σ => (isSpinRefinedInvariant_iff D z hγ σ (hγ.1.gaussSum_mul_gaussSum k)).trans
      (and_congr_left' (hD hγ)),
    fun hγ h => (isCohomologyRefinedInvariant_iff D z hγ h (hγ.1.gaussSum_mul_gaussSum k)).trans
      (and_congr_left' (hD hγ))⟩

omit [IsFusion k C] in
/-- The factor between Turaev's normalisation and the quotient by the unknots. -/
theorem exists_rootNormalisedEvaluation_eq {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (hD : D ≠ 0) (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = D ^ 2) :
    ∃ ν : ℕ, ∀ F : k, rootNormalisedEvaluation k θ D L F =
      stabilisedEvaluation k θ L F * D ^ (-(ν : ℤ) - 1) := by
  have hle := Matrix.posInertia_add_negInertia_le
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ))
  rw [Fintype.card_fin] at hle
  refine ⟨m - (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia +
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia), fun F => ?_⟩
  rw [rootNormalisedEvaluation, ← normalisedEvaluation_eq_gaussSum_zpow θ L D F hD hΔ,
    normalisedEvaluation]
  congr 2
  omega

/-- The invariants of a generalised spin structure are the quotients of the coloured evaluation
by those of the unknots, times a power of the root, and every quotient gives an invariant. -/
theorem spinInvariant_stabilised [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
    (hγ : IsSpinRefinable k θ γ c) (σ : Manifold.GeneralisedSpinStructure o p₀ c)
    (hD : D ≠ 0 ∧ D ^ 2 = premodularDim k θ)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ) :
    (IsTuraevNormalisedSpinRefinement k θ γ.deg D σ z →
      ∃ (ν : ℕ) (w : k), IsStabilisedSpinValue k θ γ.deg σ w ∧ z = w * D ^ (-(ν : ℤ) - 1)) ∧
    ∀ w : k, IsStabilisedSpinValue k θ γ.deg σ w →
      ∃ ν : ℕ, IsTuraevNormalisedSpinRefinement k θ γ.deg D σ (w * D ^ (-(ν : ℤ) - 1)) := by
  constructor
  · intro hz
    exact exists_isStabilisedSpinValue_of_isSpinRefinedValue θ γ.deg z σ D
      ((isSpinRefinedInvariant_iff D z hγ σ hΔ).1 hz).2
  · rintro w ⟨m, L, T, g, d, F, hT, hd, hF, rfl⟩
    obtain ⟨ν, hν⟩ := exists_rootNormalisedEvaluation_eq D L hD.1 (hΔ.trans hD.2.symm)
    exact ⟨ν, ⟨inferInstance, γ, rfl, hγ⟩, hD, RefinedRoot.gaussSum_neg_one_ne_zero θ D hD hΔ,
      m, L, T, g, d, F, hT, hd, hF, (hν F).symm⟩

/-- The invariants of a class are the quotients of the coloured evaluation by those of the
unknots, times a power of the root, and every quotient gives an invariant. -/
theorem cohomologyInvariant_stabilised (hγ : IsSpinRefinable k θ γ 1) {x₀ : M}
    (h : FundamentalGroup M x₀ →* G) (hD : D ≠ 0 ∧ D ^ 2 = premodularDim k θ)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ) :
    (IsTuraevNormalisedCohomologyRefinement k θ γ.deg D o h z →
      ∃ (ν : ℕ) (w : k),
        IsCohomologyRefinedValue k θ γ.deg 1 o h w ∧ z = w * D ^ (-(ν : ℤ) - 1)) ∧
    ∀ w : k, IsCohomologyRefinedValue k θ γ.deg 1 o h w →
      ∃ ν : ℕ, IsTuraevNormalisedCohomologyRefinement k θ γ.deg D o h
        (w * D ^ (-(ν : ℤ) - 1)) := by
  constructor
  · rintro ⟨-, -, -, m, L, T, g, d, F, hT, hd, hF, rfl⟩
    obtain ⟨ν, hν⟩ := exists_rootNormalisedEvaluation_eq D L hD.1 (hΔ.trans hD.2.symm)
    exact ⟨ν, _, ⟨m, L, T, g, d, F, hT, hd, hF, rfl⟩, by rw [hν, normalisedEvaluation_one]⟩
  · rintro w ⟨m, L, T, g, d, F, hT, hd, hF, rfl⟩
    obtain ⟨ν, hν⟩ := exists_rootNormalisedEvaluation_eq D L hD.1 (hΔ.trans hD.2.symm)
    exact ⟨ν, ⟨inferInstance, γ, rfl, isSpinRefinable_one_iff.1 hγ⟩, hD,
      RefinedRoot.gaussSum_neg_one_ne_zero θ D hD hΔ, m, L, T, g, d, F, hT, hd, hF,
      by rw [hν, normalisedEvaluation_one]⟩

/-- The degrees determine the spin character. -/
theorem eq_of_isSpinRefinable [IsAlgClosed k] {γ' : FusionGrading k G C} {c' : G}
    (hγ : IsSpinRefinable k θ γ c) (hγ' : IsSpinRefinable k θ γ' c') (hdeg : γ'.deg = γ.deg) :
    c' = c := by
  refine div_eq_one.1 (hγ.2.1.2 _ fun χ => ?_)
  obtain ⟨a, ha, -, hta⟩ := hγ.2.2 χ
  obtain ⟨b, hb, -, htb⟩ := hγ'.2.2 χ
  have hab := eq_of_doubleBraiding_eq hγ.1 _ ha.2 fun x => hdeg ▸ hb.2 x
  rw [map_div, div_eq_one]
  exact Units.ext (by rw [← hta, ← htb, hab])

/-- If the category is refinable with spin character `c`, only `(G, c)`-spin structures have
invariants, and classes have them only when `c` is the unit. -/
theorem eq_of_invariant [IsAlgClosed k] (hγ : IsSpinRefinable k θ γ c) :
    (∀ [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o} {c' : G}
      (σ : Manifold.GeneralisedSpinStructure o p₀ c'),
      IsTuraevNormalisedSpinRefinement k θ γ.deg D σ z → c' = c) ∧
    ∀ {x₀ : M} (h : FundamentalGroup M x₀ →* G),
      IsTuraevNormalisedCohomologyRefinement k θ γ.deg D o h z → c = 1 :=
  ⟨fun _ ⟨⟨_, _, hdeg, hγ'⟩, _⟩ => eq_of_isSpinRefinable hγ hγ' hdeg,
    fun _ ⟨⟨_, _, hdeg, hγ'⟩, _⟩ =>
      (eq_of_isSpinRefinable hγ (isSpinRefinable_one_iff.2 hγ') hdeg).symm⟩

/-- Where a structure or a class has an invariant the degrees are a grading, so the unit object
has the degree one. -/
theorem deg_unit_of_invariant (deg : SimpleClass C → G) :
    (∀ [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
      (σ : Manifold.GeneralisedSpinStructure o p₀ c),
      IsTuraevNormalisedSpinRefinement k θ deg D σ z → deg (SimpleClass.unit k C) = 1) ∧
    ∀ {x₀ : M} (h : FundamentalGroup M x₀ →* G),
      IsTuraevNormalisedCohomologyRefinement k θ deg D o h z →
        deg (SimpleClass.unit k C) = 1 := by
  have key : ∀ γ : FusionGrading k G C, γ.deg (SimpleClass.unit k C) = 1 := fun γ => by
    have := IsFusion.simple_unit k C
    exact left_eq_mul.1 (γ.deg_eq_mul (𝟙_ C) (𝟙_ C) (𝟙_ C) ⟨Retract.ofIso (λ_ (𝟙_ C)).symm⟩)
  exact ⟨fun _ ⟨⟨_, γ, hγ, _⟩, _⟩ => hγ ▸ key γ, fun _ ⟨⟨_, γ, hγ, _⟩, _⟩ => hγ ▸ key γ⟩

/-- The structure of a class `h` of the manifold, for the trivial spin character, has the values
of `h` on the meridians of a surgery. -/
theorem isMeridianValue_class_iff [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
    (h : FundamentalGroup M (Manifold.OrientedFrameBundle.proj p₀) →* G) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hT : Kirby.IsSurgeryExterior L T M o g) (i : Fin m) (a : G) :
    Manifold.GeneralisedSpinStructure.IsMeridianValue
        (⟨h.comp (FundamentalGroup.map Manifold.OrientedFrameBundle.proj p₀),
          Manifold.GeneralisedSpinStructure.isGeneralisedSpinClass_comp_proj h⟩ :
            Manifold.GeneralisedSpinStructure o p₀ (1 : G)) g T i a ↔
      Kirby.IsMeridianClassValue h g T i a := by
  have := Manifold.connectedSpace_sphere (n := 3)
  have hsph : ∀ {q₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)}
      {σ₀ : FundamentalGroup (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) q₀ →* G},
      Manifold.IsGeneralisedSpinClass 1 σ₀ → σ₀ = 1 := fun {q₀ σ₀} hσ₀ =>
    congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1
      (Manifold.GeneralisedSpinStructure.natCard_sphere_three (one_mul (1 : G)) q₀)).1.elim
        ⟨σ₀, hσ₀⟩ ⟨1, fun _ _ _ _ _ _ => rfl⟩)
  constructor
  · rintro ⟨⟨q₀, σ₀, hσ₀, e, e', he, hi, ⟨u, hu⟩, u', hu'⟩, hall⟩
    refine ⟨Manifold.OrientedFrameBundle.proj.comp e', _,
      fun z => (hi z).1.trans (congrArg g (he z)), hu'.map _, ?_⟩
    exact (hall q₀ σ₀ hσ₀ e e' he hi u u' hu hu').trans (by rw [hsph hσ₀]; exact mul_one a)
  · rintro ⟨η, v, hη, hv, rfl⟩
    obtain ⟨q, -⟩ := Kirby.SurgeryMeridianSanity.exists_isMeridianValue_sphere_greatCircle
    obtain ⟨e, he⟩ := Kirby.SurgeryMeridianSanity.exists_frameLoop q (T.positiveMeridian i)
    obtain ⟨e', he'⟩ := Manifold.OrientedFrameBundle.exists_imageFamily
      T.isCompact_closedTube.isClosed.isOpen_compl (hT.2.2.1.of_le (by simp)) hT.2.2.2 e
      fun z => (he z).symm ▸ Kirby.SurgeryMeridianSanity.positiveMeridian_notMem_closedTube T i z
    have : PathConnectedSpace (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) :=
      ⟨⟨q⟩, Manifold.OrientedFrameBundle.joined⟩
    have : PathConnectedSpace (Manifold.OrientedFrameBundle o) :=
      ⟨⟨p₀⟩, Manifold.OrientedFrameBundle.joined⟩
    refine ⟨⟨q, 1, fun _ _ _ _ _ _ => rfl, e, e', he, he',
      FundamentalGroup.exists_representsLoop q e, FundamentalGroup.exists_representsLoop p₀ e'⟩,
      fun q₀ σ₀ hσ₀ f f' hf hi u u' hu hu' => ?_⟩
    have hl : Manifold.OrientedFrameBundle.proj.comp f' = η :=
      ContinuousMap.ext fun z => ((hi z).1.trans (congrArg g (hf z))).trans (hη z).symm
    have hr := hu'.map Manifold.OrientedFrameBundle.proj
    rw [hl] at hr
    rw [hsph hσ₀, MonoidHom.one_apply, mul_one]
    exact hr.map_eq h hv

/-- For the trivial spin character the structures of the classes of the manifold have the
invariants of these classes. -/
theorem spinInvariant_class_iff [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
    (h : FundamentalGroup M (Manifold.OrientedFrameBundle.proj p₀) →* G) :
    IsTuraevNormalisedSpinRefinement k θ γ.deg D
        (⟨h.comp (FundamentalGroup.map Manifold.OrientedFrameBundle.proj p₀),
          Manifold.GeneralisedSpinStructure.isGeneralisedSpinClass_comp_proj h⟩ :
            Manifold.GeneralisedSpinStructure o p₀ (1 : G)) z ↔
      IsTuraevNormalisedCohomologyRefinement k θ γ.deg D o h z := by
  refine and_congr (exists₂_congr fun _ _ => and_congr_right' isSpinRefinable_one_iff)
    (and_congr_right' (and_congr_right' ?_))
  refine exists_congr fun m => exists_congr fun L => exists_congr fun T => exists_congr fun g =>
    exists_congr fun d => exists_congr fun F => and_congr_right fun hT => and_congr_left' ?_
  exact forall_congr' fun i => isMeridianValue_class_iff h hT i (d i)

/-- For the trivial grading the invariants of the one class are the surgery values of the
invariant of Reshetikhin and Turaev. -/
theorem cohomologyInvariant_unit_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} (hC : IsModular k θ)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ) :
    IsTuraevNormalisedCohomologyRefinement k θ (fun _ => (1 : PUnit.{1})) D o
        (1 : FundamentalGroup M x₀ →* PUnit.{1}) z ↔
      (D ≠ 0 ∧ D ^ 2 = premodularDim k θ) ∧ IsInvariant.IsSurgeryValue k θ D M o z := by
  have hγ : IsSpinRefinable k θ (⟨fun _ => 1, fun _ _ _ _ _ _ _ => rfl⟩ :
      FusionGrading k PUnit.{1} C) 1 := by
    refine ⟨hC, ⟨rfl, fun _ _ => rfl⟩, fun χ => ?_⟩
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso (C := C) k
    exact ⟨_, ⟨IsInvertible.unit.of_iso e.symm, fun b => doubleBraiding_of_iso e.symm (Iso.refl _)
      (by rw [map_one χ]; simp)⟩, rfl, by rw [map_one χ]; exact hC.1.2.1.twistScalar_unit_out k⟩
  refine (isCohomologyRefinedInvariant_iff D z hγ _ hΔ).trans (and_congr_right fun hD => ?_)
  exact isCohomologyRefinedValue_unit_iff θ hC.1 D z hD.1 (hΔ.trans hD.2.symm)

/-- Example.  In every refinable category the structure and the class of the 3-sphere have the
invariant `D⁻¹`. -/
theorem invariants_sphere [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (hD : D ≠ 0 ∧ D ^ 2 = premodularDim k θ)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ)
    {p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)}
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    (IsSpinRefinable k θ γ c →
      ∀ σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ c,
        IsTuraevNormalisedSpinRefinement k θ γ.deg D σ D⁻¹) ∧
    (IsSpinRefinable k θ γ 1 →
      ∀ h : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →* G,
        IsTuraevNormalisedCohomologyRefinement k θ γ.deg D (Manifold.sphereOrientation 3) h
          D⁻¹) := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    have := IsFusion.simple_unit k C
    exact id_nonzero _
  constructor
  · intro hγ σ
    have := hγ.1.2.1
    have := Fintype.ofFinite (SimpleClass C)
    exact (isSpinRefinedInvariant_iff D _ hγ σ hΔ).2
      ⟨hD, isSpinRefinedValue_sphere θ hγ.1.1.2.1 h1 γ.deg D σ⟩
  · intro hγ h
    have := hγ.1.2.1
    have := Fintype.ofFinite (SimpleClass C)
    exact (isCohomologyRefinedInvariant_iff D _ hγ h hΔ).2
      ⟨hD, isCohomologyRefinedValue_sphere θ hγ.1.1.2.1 h1 γ.deg D h⟩

omit [IsFusion k C] in
/-- Non-example.  Euclidean space has no invariant. -/
theorem not_invariants_euclideanSpace (deg : SimpleClass C → G)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.GeneralisedSpinStructure o p₀ c)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (h : FundamentalGroup (EuclideanSpace ℝ (Fin 3)) x₀ →* G) :
    ¬ IsTuraevNormalisedSpinRefinement k θ deg D σ z ∧
      ¬ IsTuraevNormalisedCohomologyRefinement k θ deg D o h z := by
  constructor
  · rintro ⟨-, -, -, m, L, T, g, d, F, hT, -⟩
    exact Kirby.SurgeryMeridianSanity.not_isSurgeryExterior_euclideanSpace L T o g hT
  · rintro ⟨-, -, -, m, L, T, g, d, F, hT, -⟩
    exact Kirby.SurgeryMeridianSanity.not_isSurgeryExterior_euclideanSpace L T o g hT

end Links

section Semion

open groupCohomology.mulAbelianCocycles₃

attribute [local instance] fact_prime_seventeen

/-- The semion category over the field with `17` elements. -/
noncomputable abbrev semion : groupCohomology.mulAbelianCocycles₃ (Multiplicative (ZMod 2))
    (ZMod 17)ˣ :=
  cyclic (n := 2) (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide)

/-- Example.  `6` is a square root of the dimension `2` of the semion category. -/
theorem root_semion :
    (6 : ZMod 17) ≠ 0 ∧ (6 : ZMod 17) ^ 2 = premodularDim (ZMod 17) (VecG.twist semion) := by
  refine ⟨by decide, ?_⟩
  rw [VecG.premodularDim_twist_cyclic_two]
  decide

/-- Value.  The unknots with framings `1` and `-1`, whose evaluations are `1 + i = 5` and
`1 - i = 14`, have the value `D⁻¹ = 3` of the empty link, and the empty link has it too. -/
theorem rootNormalisedEvaluation_semion :
    rootNormalisedEvaluation (ZMod 17) (VecG.twist semion) 6
      (⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ : Knot.IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 5 = 3 ∧
    rootNormalisedEvaluation (ZMod 17) (VecG.twist semion) 6
      (⟨(Knot.unlink 1).toSphere, fun _ => -1⟩ : Knot.IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 14 = 3 ∧
    rootNormalisedEvaluation (ZMod 17) (VecG.twist semion) 6
      (⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩ : Knot.IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) 1 = 3 := by
  have key : ∀ (n : ℤ),
      ((((Knot.unlink 1).toSphere).linkingMatrix (fun _ => n)).map
        (Int.cast : ℤ → ℝ)).signature =
        (if (0 : ℝ) < n then 1 else 0) - (if (n : ℝ) < 0 then 1 else 0) := fun n => by
    rw [Matrix.signature, Matrix.posInertia_of_subsingleton _ 0,
      Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply, linkingMatrix_circle]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [rootNormalisedEvaluation, key, gaussSum_semion.2]
    norm_num
    rw [inv_eq_of_mul_eq_one_right (show (216 : ZMod 17) * 10 = 1 by decide)]
    decide
  · rw [rootNormalisedEvaluation, key, gaussSum_semion.2]
    norm_num
    rw [inv_eq_of_mul_eq_one_right (show (14 : ZMod 17) * 11 = 1 by decide),
      inv_eq_of_mul_eq_one_right (show (6 : ZMod 17) * 3 = 1 by decide)]
    decide
  · rw [rootNormalisedEvaluation, Matrix.signature, Matrix.posInertia_of_isEmpty,
      Matrix.negInertia_of_isEmpty, gaussSum_semion.2]
    norm_num
    exact inv_eq_of_mul_eq_one_right (by decide)

/-- Non-example.  `1` is no root of the dimension `2` of the semion category: no class of any
manifold has an invariant there. -/
theorem not_cohomologyInvariant_semion_one :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (x₀ : M)
      (h : FundamentalGroup M x₀ →* ℤˣ) (z : ZMod 17),
      ¬ IsTuraevNormalisedCohomologyRefinement (ZMod 17) (VecG.twist semion)
        (fun _ => (1 : ℤˣ)) 1 o h z := by
  intro M _ _ _ o x₀ h z hz
  have h2 := hz.2.1.2
  rw [VecG.premodularDim_twist_cyclic_two] at h2
  revert h2
  decide

/-- Non-example.  `6` is a root, but the degree `-1` for both objects of the semion category is no
grading: no class of any manifold has an invariant there. -/
theorem not_cohomologyInvariant_semion_const :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (x₀ : M)
      (h : FundamentalGroup M x₀ →* ℤˣ) (z : ZMod 17),
      ¬ IsTuraevNormalisedCohomologyRefinement (ZMod 17) (VecG.twist semion)
        (fun _ => (-1 : ℤˣ)) 6 o h z :=
  fun _ _ _ _ _ _ h z hz => absurd ((deg_unit_of_invariant (c := 1) 6 z _).2 h hz) (by decide)

end Semion

section Toric

open Manifold3 groupCohomology groupCohomology.mulAbelianCocycles₃
open TensorCat.SpinRefinableSanity (toric homGrading mulCoord isSpinRefinable_toric_fermion
  isSpinRefinable_toric_boson)

/-- The dimension of the toric code is `4`, the product of its Gauss sums `2` and `2`. -/
theorem premodularDim_toric : premodularDim ℂ (VecG.twist toric) = 4 := by
  rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
  norm_num

/-- Non-example.  `1` is no root of the dimension of the toric code: it gives no invariant. -/
theorem not_invariants_toric_one : ∀ {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M),
    (∀ [ConnectedSpace M] (p₀ : Manifold.OrientedFrameBundle o)
      (σ : Manifold.GeneralisedSpinStructure o p₀ (-1 : ℤˣ)) (z : ℂ),
      ¬ IsTuraevNormalisedSpinRefinement ℂ (VecG.twist toric)
        (homGrading toric mulCoord).deg 1 σ z) ∧
    ∀ (x₀ : M) (h : FundamentalGroup M x₀ →* ℤˣ) (z : ℂ),
      ¬ IsTuraevNormalisedCohomologyRefinement ℂ (VecG.twist toric)
        (homGrading toric mulCoord).deg 1 o h z := by
  intro M _ _ _ o
  constructor
  · intro _ p₀ σ z hz
    have h := hz.2.1.2
    rw [premodularDim_toric] at h
    norm_num at h
  · intro x₀ h z hz
    have h := hz.2.1.2
    rw [premodularDim_toric] at h
    norm_num at h

/-- Value, spin case.  At `D = 2` the spin structure of the 3-sphere gets `1 / 2` from the
unknot with framing `1`. -/
theorem isSpinRefinedInvariant_toric_oneFramed : ∀
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ (-1 : ℤˣ)),
    IsTuraevNormalisedSpinRefinement ℂ (VecG.twist toric) (homGrading toric mulCoord).deg 2 σ
      (1 / 2) := by
  intro _ p₀ σ
  refine (isSpinRefinedInvariant_iff 2 _ isSpinRefinable_toric_fermion σ ?_).2
    ⟨⟨two_ne_zero, ?_⟩, isSpinRefinedValue_toric_oneFramed p₀ σ⟩
  · rw [premodularDim_toric, gaussSum_toric, gaussSum_toric]; norm_num
  · rw [premodularDim_toric]; norm_num

/-- Value.  At `D = 2` the trivial class of the lens space `L(4, 1)` has the invariant `1 / 2`. -/
theorem isCohomologyRefinedInvariant_toric_lens :
    ∀ x₀ : SphereQuotient Quaternion.quarterSubgroup,
      IsTuraevNormalisedCohomologyRefinement ℂ (VecG.twist toric)
        (homGrading toric (MonoidHom.snd ℤˣ ℤˣ)).deg 2
        (SphereQuotient.orientation Quaternion.quarterSubgroup)
        (1 : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ) (1 / 2) := by
  intro x₀
  refine (isCohomologyRefinedInvariant_iff 2 _ isSpinRefinable_toric_boson _ ?_).2
    ⟨⟨two_ne_zero, ?_⟩, isCohomologyRefinedValue_toric_lens x₀⟩
  · rw [premodularDim_toric, gaussSum_toric, gaussSum_toric]; norm_num
  · rw [premodularDim_toric]; norm_num

/-- Non-example.  The boson of the toric code gives degrees for classes and not for spin
structures, the fermion gives degrees for spin structures and not for classes. -/
theorem not_invariants_toric_exchanged : ∀ {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M),
    (∀ [ConnectedSpace M] (p₀ : Manifold.OrientedFrameBundle o)
      (σ : Manifold.GeneralisedSpinStructure o p₀ (-1 : ℤˣ)) (z : ℂ),
      ¬ IsTuraevNormalisedSpinRefinement ℂ (VecG.twist toric)
        (homGrading toric (MonoidHom.snd ℤˣ ℤˣ)).deg 2 σ z) ∧
    ∀ (x₀ : M) (h : FundamentalGroup M x₀ →* ℤˣ) (z : ℂ),
      ¬ IsTuraevNormalisedCohomologyRefinement ℂ (VecG.twist toric) (homGrading toric mulCoord).deg
        2 o h z :=
  fun _ => ⟨fun _ σ z hz => absurd ((eq_of_invariant 2 z isSpinRefinable_toric_boson).1 σ hz)
      (by decide),
    fun _ h z hz => absurd ((eq_of_invariant 2 z isSpinRefinable_toric_fermion).2 h hz)
      (by decide)⟩

end Toric

section Lens

open Manifold3 groupCohomology groupCohomology.mulAbelianCocycles₃
open TensorCat.SpinRefinableSanity (homGrading)

attribute [local instance] fact_prime_seventeen

/-- The lens space `L(4, 1)` has two classes with values in `{1, -1}`. -/
theorem class_lens_eq_or : ∀ (x₀ : SphereQuotient Quaternion.quarterSubgroup)
    (h h' : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ),
      h ≠ 1 → h' = 1 ∨ h' = h := by
  intro x₀ h h' hne
  obtain ⟨e⟩ := SphereQuotient.nonempty_fundamentalGroup_mulEquiv Quaternion.quarterSubgroup x₀
  let x := e.symm ⟨Quaternion.iUnitB, Subgroup.mem_zpowers _⟩
  have hinj : ∀ α β : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ,
      α x = β x → α = β := fun α β hx => by
    refine MonoidHom.ext fun y => ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (e y).2
    have hy : y = x ^ n := by
      rw [← map_zpow, ← e.symm_apply_apply y]
      exact congrArg e.symm (Subtype.ext (by simpa using hn.symm))
    rw [hy, map_zpow, map_zpow, hx]
  have hx : h x = -1 := (Int.units_eq_one_or _).resolve_left fun h1 => hne (hinj h 1 h1)
  exact (Int.units_eq_one_or (h' x)).imp (hinj h' 1) fun h1 => hinj h' h (h1.trans hx.symm)

/-- Value, dependence on the class.  At the root `5` of the dimension `8` the two classes of
`L(4, 1)` with values in `{1, -1}` have the invariants `13` and `1`, whose sum is the invariant
of the lens space. -/
theorem cohomologyInvariants_lens : ∀ x₀ : SphereQuotient Quaternion.quarterSubgroup,
    ∃ h : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ,
      (h ≠ 1 ∧ ∀ h', h' = 1 ∨ h' = h) ∧
      IsTuraevNormalisedCohomologyRefinement (ZMod 17) (VecG.twist eighthCocycle)
        (homGrading eighthCocycle parityHomEight).deg 5
        (SphereQuotient.orientation Quaternion.quarterSubgroup)
        (1 : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ) 13 ∧
      IsTuraevNormalisedCohomologyRefinement (ZMod 17) (VecG.twist eighthCocycle)
        (homGrading eighthCocycle parityHomEight).deg 5
        (SphereQuotient.orientation Quaternion.quarterSubgroup) h 1 ∧
      IsInvariant.IsSurgeryValue (ZMod 17) (VecG.twist eighthCocycle) 5
        (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) (13 + 1) := by
  intro x₀
  obtain ⟨h, hne, hv, -⟩ := cohomologyValues_lens x₀
  have hdim : premodularDim (ZMod 17) (VecG.twist eighthCocycle) = 8 := by
    rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
    simp
  have hD : (5 : ZMod 17) ≠ 0 ∧
      (5 : ZMod 17) ^ 2 = premodularDim (ZMod 17) (VecG.twist eighthCocycle) :=
    ⟨by decide, by rw [hdim]; decide⟩
  have hΔ : gaussSum (ZMod 17) (VecG.twist eighthCocycle) 1 *
      gaussSum (ZMod 17) (VecG.twist eighthCocycle) (-1) =
        premodularDim (ZMod 17) (VecG.twist eighthCocycle) := by
    rw [gaussSum_eighth.1, gaussSum_eighth.2, hdim]; decide
  have h5 : (5 : ZMod 17)⁻¹ = 7 := inv_eq_of_mul_eq_one_right (by decide)
  obtain ⟨h₁, h₂⟩ := hv 5
  rw [h5] at h₁ h₂
  refine ⟨h, ⟨hne, fun h' => class_lens_eq_or x₀ h h' hne⟩,
    (isCohomologyRefinedInvariant_iff 5 _ isSpinRefinable_eighth _ hΔ).2
      ⟨hD, by rw [show (13 : ZMod 17) = 14 * 7 from by decide]; exact h₁⟩,
    (isCohomologyRefinedInvariant_iff 5 _ isSpinRefinable_eighth _ hΔ).2
      ⟨hD, by rw [show (1 : ZMod 17) = 5 * 7 from by decide]; exact h₂⟩, ?_⟩
  obtain ⟨T, g, hT⟩ := Kirby.SurgeryMeridianSanity.exists_isSurgeryExterior_lens
  refine (isSurgeryValue_iff _ (VecG.isPremodular_twist _) 5 _ hD.1 (hΔ.trans hD.2.symm)).2
    ⟨1, _, _, Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.2
      ⟨inferInstance, T, g, hT⟩, (isGradedEvaluation_vecG_iff eighthCocycle _ _ _ _).2 rfl, ?_⟩
  have hF : ∀ F : ZMod 17, normalisedEvaluation (ZMod 17) (VecG.twist eighthCocycle) 5
      (⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) F = F * 16 := by
    intro F
    rw [normalisedEvaluation, stabilisedEvaluation, Matrix.posInertia_of_subsingleton _ 0,
      Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply,
      linkingMatrix_greatCircle (-4 : ℤ) 0 0, gaussSum_eighth.1, gaussSum_eighth.2]
    norm_num
    rw [div_eq_mul_inv, show (10 : ZMod 17)⁻¹ = 12 from inv_eq_of_mul_eq_one_right (by decide), h5,
      mul_assoc, show (12 * 7 : ZMod 17) = 16 by decide]
  rw [hF]
  simp only [if_true]
  decide

/-- Value, dependence on the structure.  At the root `2` of the dimension `4` the two spin
structures of `L(4, 1)` have the invariants `1` and `-1`, whose sum is the invariant of the lens
space. -/
theorem spinInvariants_lens :
    ∀ [ConnectedSpace (SphereQuotient Quaternion.quarterSubgroup)],
    ∃ (p₀ : Manifold.OrientedFrameBundle (SphereQuotient.orientation Quaternion.quarterSubgroup))
      (σ σ' : Manifold.GeneralisedSpinStructure
        (SphereQuotient.orientation Quaternion.quarterSubgroup) p₀ (-1 : ℤˣ)),
      (σ ≠ σ' ∧ ∀ τ, τ = σ ∨ τ = σ') ∧
      IsTuraevNormalisedSpinRefinement (ZMod 17) (VecG.twist quarterCocycle)
        (homGrading quarterCocycle parityHom).deg 2 σ 1 ∧
      IsTuraevNormalisedSpinRefinement (ZMod 17) (VecG.twist quarterCocycle)
        (homGrading quarterCocycle parityHom).deg 2 σ' (-1) ∧
      IsInvariant.IsSurgeryValue (ZMod 17) (VecG.twist quarterCocycle) 2
        (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) (1 + -1) := by
  intro _
  obtain ⟨p₀, σ, σ', hne, hor, -, -, hv, hv', -⟩ := spinValues_lens
  have hdim : premodularDim (ZMod 17) (VecG.twist quarterCocycle) = 4 := by
    rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
    simp
  have hD : (2 : ZMod 17) ≠ 0 ∧
      (2 : ZMod 17) ^ 2 = premodularDim (ZMod 17) (VecG.twist quarterCocycle) :=
    ⟨by decide, by rw [hdim]; decide⟩
  have hΔ : gaussSum (ZMod 17) (VecG.twist quarterCocycle) 1 *
      gaussSum (ZMod 17) (VecG.twist quarterCocycle) (-1) =
        premodularDim (ZMod 17) (VecG.twist quarterCocycle) := by
    rw [gaussSum_quarter.1, gaussSum_quarter.2, hdim]; decide
  refine ⟨p₀, σ, σ', ⟨hne, hor⟩,
    (isSpinRefinedInvariant_iff 2 1 isSpinRefinable_quarter σ hΔ).2 ⟨hD, hv⟩,
    (isSpinRefinedInvariant_iff 2 (-1) isSpinRefinable_quarter σ' hΔ).2 ⟨hD, hv'⟩, ?_⟩
  obtain ⟨T, g, hT⟩ := Kirby.SurgeryMeridianSanity.exists_isSurgeryExterior_lens
  refine (isSurgeryValue_iff _ (VecG.isPremodular_twist _) 2 _ hD.1 (hΔ.trans hD.2.symm)).2
    ⟨1, _, _, Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.2
      ⟨inferInstance, T, g, hT⟩, (isGradedEvaluation_vecG_iff quarterCocycle _ _ _ _).2 rfl, ?_⟩
  rw [normalisedEvaluation_quarter_lens, show (2 : ZMod 17)⁻¹ = 9 from
    inv_eq_of_mul_eq_one_right (by decide)]
  simp only [if_true]
  decide

/-- Non-example.  The monodromy of that category is the one of a fermion, of twist `-1`: it has
invariants of spin structures and none of classes. -/
theorem not_cohomologyInvariant_quarter :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (x₀ : M)
      (h : FundamentalGroup M x₀ →* ℤˣ) (z : ZMod 17),
      ¬ IsTuraevNormalisedCohomologyRefinement (ZMod 17) (VecG.twist quarterCocycle)
        (homGrading quarterCocycle parityHom).deg 2 o h z := by
  rintro M _ _ _ o x₀ h z ⟨⟨_, γ, hγ, h1⟩, -⟩
  obtain ⟨-, -, hχ⟩ := (exists_isSpinRefinable_vecG_iff quarterCocycle parityHom 1).1
    ⟨γ, hγ, isSpinRefinable_one_iff.2 h1⟩
  obtain ⟨g, hg⟩ := hχ (Units.map (Int.castRingHom (ZMod 17)).toMonoidHom)
  revert g
  decide

end Lens

section Ninth

/-- With the degree one on every component the factor and the evaluation multiply to `1 / 3`. -/
theorem rootNormalisedEvaluation_ninth {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    rootNormalisedEvaluation ℂ (VecG.twist Ninth.cocycle) 3 L (3 ^ m) = 1 / 3 := by
  rw [rootNormalisedEvaluation, Ninth.gaussSum_eq, ← zpow_natCast, ← zpow_add₀ three_ne_zero,
    ← zpow_add₀ three_ne_zero, one_div, ← zpow_neg_one]
  congr 1
  ring

/-- Value.  For nine colours with the twists `ξ ^ (x²)`, graded modulo three, the trivial class of
every manifold has the invariant `1 / 3` and no other, whatever the surgery. -/
theorem eq_third_of_cohomologyInvariant_one :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) (x₀ : M) (z : ℂ),
      IsTuraevNormalisedCohomologyRefinement ℂ (VecG.twist Ninth.cocycle) Ninth.deg 3 o
        (1 : FundamentalGroup M x₀ →* Multiplicative (ZMod 3)) z → z = 1 / 3 := by
  rintro M _ _ _ o x₀ z ⟨-, -, -, m, L, T, g, d, F, hT, hd, hF, rfl⟩
  obtain rfl : d = fun _ => 1 := funext fun i => by
    obtain ⟨_, _, _, _, h⟩ := hd i
    exact h.symm
  rw [(Ninth.isGradedEvaluation_one_iff L F).1 hF, rootNormalisedEvaluation_ninth]

/-- Value, dependence on the class.  Surgery on the unknot with framing three gives a manifold
with a class, of value `1` on the meridian, that has the invariant `ξ³ / 3`; so has the structure
of this class for the trivial spin character. -/
theorem exists_invariants_ninth :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) 1 M) (_ : ConnectedSpace M) (o : Manifold.Orientation (𝓡 3) M)
      (p₀ : Manifold.OrientedFrameBundle o)
      (σ : Manifold.GeneralisedSpinStructure o p₀ (1 : Multiplicative (ZMod 3)))
      (x₀ : M) (h : FundamentalGroup M x₀ →* Multiplicative (ZMod 3)),
      IsTuraevNormalisedSpinRefinement ℂ (VecG.twist Ninth.cocycle) Ninth.deg 3 σ
        ((Ninth.root : ℂ) ^ 3 / 3) ∧
      IsTuraevNormalisedCohomologyRefinement ℂ (VecG.twist Ninth.cocycle) Ninth.deg 3 o h
        ((Ninth.root : ℂ) ^ 3 / 3) := by
  let K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    ⟨Knot.SphereTube.greatCircle, fun _ => 3⟩
  obtain ⟨M, _, _, _, _, o, T, g, hT, hcl⟩ := Kirby.exists_isSurgeryExterior_isMeridianClassValue K
  obtain ⟨q, -⟩ := Kirby.SurgeryMeridianSanity.exists_isMeridianValue_sphere_greatCircle
  obtain ⟨e, he⟩ := Kirby.SurgeryMeridianSanity.exists_frameLoop q (T.positiveMeridian 0)
  obtain ⟨e', -⟩ := Manifold.OrientedFrameBundle.exists_imageFamily
    T.isCompact_closedTube.isClosed.isOpen_compl (hT.2.2.1.of_le (by simp)) hT.2.2.2 e
    fun z => (he z).symm ▸ Kirby.SurgeryMeridianSanity.positiveMeridian_notMem_closedTube T 0 z
  obtain ⟨h, hh⟩ := hcl (Manifold.OrientedFrameBundle.proj (e' 1))
    (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ZMod 3)) fun j => by
      rw [Fin.prod_univ_one, linkingMatrix_greatCircle]
      decide
  have hz : IsTuraevNormalisedCohomologyRefinement ℂ (VecG.twist Ninth.cocycle) Ninth.deg 3 o h
      ((Ninth.root : ℂ) ^ 3 / 3) := by
    obtain ⟨γ, hγ, h1⟩ := Ninth.exists_isSpinRefinable
    refine ⟨⟨inferInstance, γ, hγ, isSpinRefinable_one_iff.1 h1⟩,
      ⟨three_ne_zero, Ninth.premodularDim_eq.symm⟩,
      by rw [Ninth.gaussSum_eq]; exact three_ne_zero, 1, K, T, g, _, _, hT, hh,
      ((Ninth.isGradedEvaluation_knot_ofAdd_one_iff K _).2 rfl).2 rfl, ?_⟩
    have h1 := rootNormalisedEvaluation_ninth K
    rw [pow_one, rootNormalisedEvaluation] at h1
    rw [rootNormalisedEvaluation, ← mul_assoc, h1]
    ring
  obtain ⟨γ, hγ, -⟩ := Ninth.exists_isSpinRefinable
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, o, e' 1, _, _, h,
    hγ ▸ (spinInvariant_class_iff (γ := γ) 3 _ h).2 (hγ.symm ▸ hz), hz⟩

end Ninth

section Ternary

open ShortProofs.SurgeryTernary (root root_ne_zero)

/-- Value.  For vector spaces graded by `ℤ/3` with the twists `ω ^ (x²)`, where `ω` is a cube root of
unity, all in one degree, the structure and the class of the 3-sphere have for `D = √3` the invariant
`D⁻¹` and no other, whatever the surgery. -/
theorem invariants_sphere_ternary_iff :
    (∀ [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
      (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ (1 : PUnit.{1}))
      (z : ℂ), IsTuraevNormalisedSpinRefinement ℂ (VecG.twist Ternary.cocycle) (fun _ => 1)
        root σ z ↔ z = root⁻¹) ∧
    ∀ (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →* PUnit.{1}) (z : ℂ),
      IsTuraevNormalisedCohomologyRefinement ℂ (VecG.twist Ternary.cocycle) (fun _ => 1)
        root (Manifold.sphereOrientation 3) h z ↔ z = root⁻¹ := by
  obtain ⟨γ, hγ, hr⟩ := Ternary.exists_isSpinRefinable
  have hD : root ≠ 0 ∧ root ^ 2 = premodularDim ℂ (VecG.twist Ternary.cocycle) :=
    ⟨root_ne_zero, Ternary.premodularDim_eq.symm⟩
  have hΔ := hr.1.gaussSum_mul_gaussSum ℂ
  have key : ∀ {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {T : Knot.Tube L.toLink} {g} {d : Fin m → PUnit.{1}} {F : ℂ},
      Kirby.IsSurgeryExterior L T (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) g →
      IsGradedEvaluation ℂ (VecG.twist Ternary.cocycle) (fun _ => 1) L d F →
      rootNormalisedEvaluation ℂ (VecG.twist Ternary.cocycle) root L F = root⁻¹ := by
    intro m L T g d F hT hF
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    have hL := hT.isUnit_det_linkingMatrix
    have hc := (ShortProofs.SurgeryTernary.det_eq_neg_one_pow_negInertia
      (Knot.Link.linkingMatrix_isSymm _ _) hL).2
    rw [Fintype.card_fin] at hc
    have h0 : gaussSum ℂ (VecG.twist Ternary.cocycle) 1 *
        gaussSum ℂ (VecG.twist Ternary.cocycle) (-1) ≠ 0 := by
      rw [hΔ, ← hD.2]
      exact pow_ne_zero 2 hD.1
    rw [(Ternary.isGradedEvaluation_iff L hL d F).1 hF, rootNormalisedEvaluation,
      ← normalisedEvaluation_eq_gaussSum_zpow _ L root _ hD.1 (hΔ.trans hD.2.symm),
      normalisedEvaluation, stabilisedEvaluation, div_self (mul_ne_zero
        (pow_ne_zero _ (left_ne_zero_of_mul h0)) (pow_ne_zero _ (right_ne_zero_of_mul h0))),
      one_mul, ← Nat.cast_add, hc, sub_self, zero_sub, zpow_neg_one]
  refine ⟨fun p₀ σ z => ⟨?_, ?_⟩, fun x₀ h z => ⟨?_, ?_⟩⟩
  · rintro ⟨-, -, -, m, L, T, g, d, F, hT, -, hF, rfl⟩
    exact key hT hF
  · rintro rfl
    rw [← hγ]
    exact (invariants_sphere (x₀ := (Manifold.OrientedFrameBundle.proj p₀)) root hD hΔ).1 hr σ
  · rintro ⟨-, -, -, m, L, T, g, d, F, hT, -, hF, rfl⟩
    exact key hT hF
  · rintro rfl
    rw [← hγ]
    have := Manifold.connectedSpace_sphere (n := 3)
    obtain ⟨q, -⟩ := Kirby.SurgeryMeridianSanity.exists_isMeridianValue_sphere_greatCircle
    exact (invariants_sphere (c := 1) (p₀ := q) root hD hΔ).2 hr h

end Ternary

/-- Non-example.  Super vector spaces, where `Δ₋ = 1 - 1 = 0`, give no invariant at any `D`. -/
theorem not_cohomologyInvariant_sVec : ∀ (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (x₀ : M) (h : FundamentalGroup M x₀ →* ℤˣ) (D z : ℂ),
    ¬ IsTuraevNormalisedCohomologyRefinement ℂ (VecG.twist (VecG.sVecCocycle ℂ))
      (fun _ => (1 : ℤˣ)) D o h z :=
  fun _ _ _ _ _ _ _ _ _ hz => hz.2.2.1 (VecG.gaussSum_twist_sVec ℂ (-1))

end FurtherTheory.RootNormalisationSanity
