/-
Tests for the invariant of a framed link in the normalisation of the Killing form.
-/
import Canon.QuantumInvariant.KillingLinkValue
import Canon.QuantumInvariant.LinkValue.Sanity
import Canon.Lemmas.QuantumInvariant.KillingFirstOrder
import Canon.Lemmas.QuantumInvariant.KillingSlTwo
import Canon.Lemmas.QuantumInvariant.KillingLinkValueIff
import Canon.QuantumGroup.UhDrinfeldJimboRibbon.Sanity
import Canon.Hadic.RibbonElement.Sanity

/-!
# Tests for `QuantumInvariant.IsKillingLinkValue`

* `existsUnique_isKillingLinkValue`: for every simple Lie algebra, representation and framed link
  there is exactly one value.
* `existsUnique_isMorphismOf`, `exists_isMorphismOf`: every framed link is exactly one endomorphism
  of the unit object of the category of framed tangles, and every endomorphism is a framed link.
* `isKillingLinkValue_iff_of_functor`: any one choice of the Chevalley generators, the reduced word,
  the isomorphism with `U(g)⟦h⟧` and the functor computes the value.
* `isKillingLinkValue_iff_of_isotopicB`: isotopy invariance.
* `isKillingLinkValue_iff_trace`: on the closure of a braid the value is the quantum trace.
* `isKillingLinkValue_empty_iff`: the empty link has the value `1` and no other.
* `constantCoeff_of_isKillingLinkValue`: the value of a link of `m` components is `(dim V) ^ m`
  modulo `h`.
* `coeff_one_of_isKillingLinkValue_adjoint`: the normalisation, for every simple Lie algebra, of
  every type: for the adjoint representation, of dimension `d`, the coefficient of `h` is
  `d ^ m / 2` times the sum of the framings, the Casimir element of the Killing form acting by `1`;
  so a change of a framing by `1` changes it by `d ^ m / 2`, and the linking numbers do not enter.
* `coeff_one_of_isKillingLinkValue_sl_two`: for the vector representation of `sl₂` it is
  `3/16 · 2 ^ m` times the sum of the framings, the first term of the twist `e^{3h/16}`.
* `isKillingLinkValue_vectorRep_iff`: for the vector representation of `sl₂` the values are those
  of `QuantumInvariant.IsLinkValue` at `s = e^{h/16}`; so the unknots, the right trefoil and the
  Hopf link have their Jones values at `q = e^{h/8}`.
* `not_isKillingLinkValue_zero`, `not_isKillingLinkValue_two_unknot_vectorRep`,
  `not_isKillingLinkValue_two_sl_two`, `not_isKillingLinkValue_neg_framing_sl_two`: series that are
  not values.
-/

namespace QuantumInvariant

open scoped Manifold TensorProduct

open PowerSeries

namespace KillingLinkValueSanity

open CategoryTheory Kontsevich QuantumGroup TangleB

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- **Exactly one value.**  For every simple Lie algebra, representation and framed link there is
exactly one value. -/
theorem existsUnique_isKillingLinkValue {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃! x, IsKillingLinkValue ρ L x :=
  IsKillingLinkValue.existsUnique ρ L

/-- The link of a morphism, read on a closed framed tangle of its class. -/
theorem isMorphismOf_iff {m : ℕ} {f : FT.of [] ⟶ FT.of []}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} :
    IsKillingLinkValue.IsMorphismOf f L ↔ ∃ T : FramedTangleB 0 m, FT.IsMember f T ∧
      (∀ j, T.selfLinking j = L.framing j) ∧
        L.toLink.IsotopicB (circleLink3 T.toTangleB).toSphere := by
  constructor
  · rintro ⟨T, K, hf, hK, hs, hL⟩
    exact ⟨T, hf, fun j => (T.isSelfLinkingNumber_component_iff hK j _).1 (hs j),
      FramedTangleB.toLink_eq_circleLink3 hK ▸ hL⟩
  · rintro ⟨T, hf, hs, hL⟩
    obtain ⟨K, hK⟩ := T.exists_framedLink
    exact ⟨T, K, hf, hK, fun j => (FramedTangleB.isSelfLinkingNumber_component_iff hK j _).2 (hs j),
      (FramedTangleB.toLink_eq_circleLink3 hK).symm ▸ hL⟩

/-- **A framed link is exactly one endomorphism** of the unit object of the category of framed
tangles. -/
theorem existsUnique_isMorphismOf {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃! f, IsKillingLinkValue.IsMorphismOf f L := by
  simpa only [isMorphismOf_iff] using existsUnique_closedClass L

/-- **Every endomorphism** of the unit object is a framed link. -/
theorem exists_isMorphismOf (f : FT.of [] ⟶ FT.of []) :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      IsKillingLinkValue.IsMorphismOf f L := by
  obtain ⟨m, L, T, hf, hs, hL⟩ := exists_closedClass_link f
  exact ⟨m, L, isMorphismOf_iff.2 ⟨T, hf, hs, hL ▸ .refl _⟩⟩

/-- **Isotopy invariance.**  Framed links with isotopic curves and equal framings have the same
value. -/
theorem isKillingLinkValue_iff_of_isotopicB {m : ℕ}
    {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : L.toLink.IsotopicB L'.toLink) (hf : L.framing = L'.framing) (x : ℂ⟦X⟧) :
    IsKillingLinkValue ρ L x ↔ IsKillingLinkValue ρ L' x := by
  have key : ∀ f, IsKillingLinkValue.IsMorphismOf f L ↔ IsKillingLinkValue.IsMorphismOf f L' :=
    fun f => by
      simp only [isMorphismOf_iff, hf]
      exact exists_congr fun T => and_congr_right fun _ => and_congr_right fun _ =>
        ⟨h.symm.trans, h.trans⟩
  simp only [IsKillingLinkValue, key]

/-- **Any data compute the value.**  For any Chevalley generators, Cartan datum, reduced word and
index, any isomorphism with `U(g)⟦h⟧` and any functor `F` as in the definition, the value of the
link `L` is `F(L)`. -/
theorem isKillingLinkValue_iff_of_functor {r : ℕ} {𝔥 : LieSubalgebra ℂ g}
    (b : LieAlgebra.Basis (Fin r) 𝔥) (C : CartanDatum (Fin r))
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
    (w₀ : List (Fin r)) (hw₀ : C.IsLongestWord w₀) (i : Fin r) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {f : FT.of [] ⟶ FT.of []} (hf : IsKillingLinkValue.IsMorphismOf f L) {y : ℂ⟦X⟧}
    (hy : IsKillingLinkValue.IsFunctorValue
      (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2 ρ f y)
    (x : ℂ⟦X⟧) : IsKillingLinkValue ρ L x ↔ x = y := by
  obtain ⟨z, hz, hz'⟩ := existsUnique_isKillingLinkValue ρ L
  obtain rfl : y = z := (Set.ext_iff.1 hz y).1 ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, f, hf, hy⟩
  exact ⟨hz' x, fun h => h ▸ hz⟩

/-- **The empty link** has the value `1` and no other. -/
theorem isKillingLinkValue_empty_iff
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (x : ℂ⟦X⟧) : IsKillingLinkValue ρ L x ↔ x = 1 := by
  have key : ∀ y, IsKillingLinkValue ρ L y → y = 1 := by
    intro y hy
    obtain ⟨r', 𝔥', b', C', hb', hC₁, hC₂, w', hw', i', ψ, -, n, w, e, hw, hy⟩ :=
      isKillingLinkValue_iff_isKillingWordValue.1 hy
    obtain rfl : n = 0 := by
      by_contra hn
      obtain ⟨c, -⟩ := hw.bijective.2
        (ReshetikhinTuraev.Component.mk w ⟨0, Nat.pos_of_ne_zero hn⟩)
      exact c.elim0
    obtain rfl : w = [] := by
      cases w with
      | nil => rfl
      | cons a w => exact a.1.elim0
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    rw [hy, map_one]
    simp [IsLinkValue.powOp, IsLinkValue.wordOp, Matrix.trace]
  refine ⟨key x, ?_⟩
  rintro rfl
  obtain ⟨y, hy, -⟩ := existsUnique_isKillingLinkValue ρ L
  exact key y hy ▸ hy

/-- **The constant term.**  Every value is `(dim V) ^ m` modulo `h`. -/
theorem constantCoeff_of_isKillingLinkValue {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {x : ℂ⟦X⟧}
    (hx : IsKillingLinkValue ρ L x) :
    constantCoeff x = (Module.finrank ℂ V : ℂ) ^ m :=
  (isKillingLinkValue_iff_isKillingWordValue.1 hx).constantCoeff_eq

/-- **The first order, for a representation whose trace form is `c` times the Killing form:**
`2 (dim V) x₁ = c (dim g) (dim V) ^ m` times the sum of the framings. -/
theorem coeff_one_of_isKillingLinkValue_of_traceForm {c : ℂ}
    (hc : ∀ y z, LinearMap.trace ℂ V (ρ y * ρ z) = c * killingForm ℂ g y z) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {x : ℂ⟦X⟧}
    (hx : IsKillingLinkValue ρ L x) :
    2 * (Module.finrank ℂ V : ℂ) * coeff 1 x =
      ((∑ j, L.framing j : ℤ) : ℂ) * (c * (Module.finrank ℂ g : ℂ)) *
        (Module.finrank ℂ V : ℂ) ^ m :=
  (isKillingLinkValue_iff_isKillingWordValue.1 hx).coeff_one_of_traceForm hc

/-- **The Killing normalisation, in every type.**  For the adjoint representation of a simple Lie
algebra of dimension `d`, the coefficient of `h` of every value is `d ^ m / 2` times the sum of
the framings. -/
theorem coeff_one_of_isKillingLinkValue_adjoint {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {x : ℂ⟦X⟧}
    (hx : IsKillingLinkValue (LieAlgebra.ad ℂ g) L x) :
    coeff 1 x = ((∑ j, L.framing j : ℤ) : ℂ) * (Module.finrank ℂ g : ℂ) ^ m / 2 :=
  (isKillingLinkValue_iff_isKillingWordValue.1 hx).coeff_one_adjoint

/-- **The unknot with framing `ε`, for the adjoint representation** of a simple Lie algebra of
dimension `d`: it has a value, with constant term `d` and coefficient `ε d / 2` of `h`. -/
theorem exists_isKillingLinkValue_unknot_adjoint (ε : ℤ) :
    ∃ x, IsKillingLinkValue (LieAlgebra.ad ℂ g) ⟨Knot.unknot.toSphere, fun _ : Fin 1 => ε⟩ x ∧
      constantCoeff x = (Module.finrank ℂ g : ℂ) ∧
        coeff 1 x = (ε : ℂ) * (Module.finrank ℂ g : ℂ) / 2 := by
  obtain ⟨x, hx, -⟩ := existsUnique_isKillingLinkValue (LieAlgebra.ad ℂ g)
    ⟨Knot.unknot.toSphere, fun _ : Fin 1 => ε⟩
  refine ⟨x, hx, ?_, ?_⟩
  · rw [constantCoeff_of_isKillingLinkValue _ hx, pow_one]
  · rw [coeff_one_of_isKillingLinkValue_adjoint hx]
    simp

/-- **A non-example.**  The series `0` is not a value of any framed link, for a representation
that is not zero-dimensional. -/
theorem not_isKillingLinkValue_zero (hV : Module.finrank ℂ V ≠ 0) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ¬ IsKillingLinkValue ρ L 0 := fun h => by
  have := constantCoeff_of_isKillingLinkValue ρ h
  rw [map_zero] at this
  exact pow_ne_zero m (Nat.cast_ne_zero.mpr hV) this.symm

/-- **The element on every strand is the balanced element.**  For the R-matrix `R` and the ribbon
element `v` of `drinfeldJimboRibbon`, `v` is invertible and `K_{-2ρ} = u v⁻¹`, where `u` is the
Drinfeld element of `R`. -/
theorem rootK_eq_drinfeldElement_mul_inverse {r : ℕ} {𝔥 : LieSubalgebra ℂ g}
    (b : LieAlgebra.Basis (Fin r) 𝔥) (C : CartanDatum (Fin r))
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
    {w₀ : List (Fin r)} (hw₀ : C.IsLongestWord w₀) (i : Fin r) :
    IsUnit (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.2 ∧
      (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) :
          UhB ℂ C (UhB.killingParameter b C i)) =
        Hadic.drinfeldElement ℂ (UhB.antipode ℂ C (UhB.killingParameter b C i))
            (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1 *
          Ring.inverse (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.2 := by
  have h := (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2
  have hv := Hadic.RibbonElementSanity.isUnit_of_isRibbonElement ℂ h.1 h.2.1
  refine ⟨hv, ?_⟩
  rw [← UhB.DrinfeldJimboRibbonSanity.rootK_mul_snd b C hb hC hC' hw₀ i, mul_assoc,
    Ring.mul_inverse_cancel _ hv, mul_one]

/-- **Closed braids.**  On the closure of a braid word `w` the functor is the quantum trace: a
series is the value exactly when it is the trace of the braidings along `w` followed by `K_{-2ρ}` on
every strand. -/
theorem isKillingLinkValue_iff_trace {r : ℕ} {𝔥 : LieSubalgebra ℂ g}
    (b : LieAlgebra.Basis (Fin r) 𝔥) (C : CartanDatum (Fin r))
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
    (w₀ : List (Fin r)) (hw₀ : C.IsLongestWord w₀) (i : Fin r)
    (ψ : UhB ℂ C (UhB.killingParameter b C i) ≃ₐ[ℂ⟦X⟧]
      Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (hψ : IsKillingLinkValue.IsLift b ψ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w)
    (hw : Braid.IsFramedClosure w L e) (x : ℂ⟦X⟧) :
    IsKillingLinkValue ρ L x ↔ HahnSeries.ofPowerSeries ℤ ℂ x =
      (IsLinkValue.powOp (IsKillingWordValue.actionMatrix ρ ψ
          (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) :
            UhB ℂ C (UhB.killingParameter b C i))) *
        IsLinkValue.wordOp (IsKillingWordValue.braidingMatrix ρ ψ
          (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1) w :
        Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
          (LaurentSeries ℂ)).trace := by
  obtain ⟨y, hy⟩ := IsKillingWordValue.exists_ofPowerSeries_trace_eq ρ ψ hC w₀ w
    (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) :
      UhB ℂ C (UhB.killingParameter b C i))
  have hval : IsKillingWordValue ρ L y :=
    ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, ψ, hψ, n, w, e, hw, hy⟩
  rw [isKillingLinkValue_iff_isKillingWordValue]
  constructor
  · intro hx
    rw [hx.unique hval]
    exact hy
  · intro hx
    rw [HahnSeries.ofPowerSeries_injective (hx.trans hy.symm)]
    exact hval

section SlTwo

open LieAlgebra.SpecialLinear

/-- The vector representation of `sl₂`. -/
noncomputable def vectorRep : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)).toAlgHom.toLieHom.comp (sl (Fin 2) ℂ).incl

/-- **The normalisation for `sl₂`.**  For the vector representation the coefficient of `h` of
every value is `3/16 · 2 ^ m` times the sum of the framings. -/
theorem coeff_one_of_isKillingLinkValue_sl_two {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {x : ℂ⟦X⟧}
    (hx : IsKillingLinkValue vectorRep L x) :
    coeff 1 x = 3 / 16 * ((∑ j, L.framing j : ℤ) : ℂ) * 2 ^ m := by
  have h := coeff_one_of_isKillingLinkValue_of_traceForm vectorRep (c := (4 : ℂ)⁻¹)
    (fun y z => by
      rw [LieAlgebra.Sl2Chevalley.killingForm_eq, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by norm_num), one_mul, vectorRep, LieHom.comp_apply, LieHom.comp_apply]
      change LinearMap.trace ℂ (Fin 2 → ℂ)
        ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)) y.val *
          (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)) z.val) = _
      rw [← map_mul]
      exact Matrix.trace_toLin'_eq (y.val * z.val)) hx
  have h2 : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
  have h3 : Module.finrank ℂ (sl (Fin 2) ℂ) = 3 := by
    have hne : Matrix.traceLinearMap (Fin 2) ℂ ℂ ≠ 0 := fun h0 => by
      have h1 := LinearMap.congr_fun h0 (Matrix.single 0 0 1)
      simp at h1
    have h4 := Module.Dual.finrank_ker_add_one_of_ne_zero hne
    rw [Module.finrank_matrix] at h4
    have h5 : Module.finrank ℂ (sl (Fin 2) ℂ) =
        Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)) := rfl
    simp at h4
    omega
  rw [h2, h3] at h
  push_cast at h ⊢
  linear_combination h / 4

/-- The unknot with framing `ε` has a value, with constant term `2` and coefficient `3 ε / 8` of
`h`. -/
theorem exists_isKillingLinkValue_unknot_sl_two (ε : ℤ) :
    ∃ x, IsKillingLinkValue vectorRep ⟨Knot.unknot.toSphere, fun _ : Fin 1 => ε⟩ x ∧
      constantCoeff x = 2 ∧ coeff 1 x = 3 / 8 * (ε : ℂ) := by
  obtain ⟨x, hx, -⟩ := existsUnique_isKillingLinkValue vectorRep
    ⟨Knot.unknot.toSphere, fun _ : Fin 1 => ε⟩
  refine ⟨x, hx, ?_, ?_⟩
  · rw [constantCoeff_of_isKillingLinkValue _ hx]; simp
  · rw [coeff_one_of_isKillingLinkValue_sl_two hx]; simp; ring

/-- The constant series `2` is not a value of the unknot with framing `1`. -/
theorem not_isKillingLinkValue_two_sl_two :
    ¬ IsKillingLinkValue vectorRep ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 1⟩
      (PowerSeries.C 2) := fun h => by
  have := coeff_one_of_isKillingLinkValue_sl_two h
  simp at this

/-- The two kinks are told apart: no series is a value of both. -/
theorem not_isKillingLinkValue_neg_framing_sl_two {x : ℂ⟦X⟧}
    (hx : IsKillingLinkValue vectorRep ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 1⟩ x) :
    ¬ IsKillingLinkValue vectorRep ⟨Knot.unknot.toSphere, fun _ : Fin 1 => -1⟩ x := fun h => by
  have h1 := coeff_one_of_isKillingLinkValue_sl_two hx
  rw [coeff_one_of_isKillingLinkValue_sl_two h] at h1
  norm_num at h1

/-- The vector representation is faithful. -/
theorem vectorRep_injective : Function.Injective vectorRep := fun _ _ h =>
  Subtype.ext ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)).injective h)

/-- **The link with quantum `sl₂`.**  For the vector representation of `sl₂` the values are exactly
the values of `QuantumInvariant.IsLinkValue` of the two-dimensional module at `s = e^{h/16}`, that
is `q = s² = e^{h/8}` in the units of the Killing form. -/
theorem isKillingLinkValue_vectorRep_iff {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (x : ℂ⟦X⟧) :
    IsKillingLinkValue vectorRep L x ↔
      IsLinkValue (CartanDatum.typeA 1) sixteenthExp L (fun _ _ => 1)
        (HahnSeries.ofPowerSeries ℤ ℂ x) := by
  have hto : ∀ y, IsKillingLinkValue vectorRep L y → IsLinkValue (CartanDatum.typeA 1)
      sixteenthExp L (fun _ _ => 1) (HahnSeries.ofPowerSeries ℤ ℂ y) := fun y hy =>
    isLinkValue_of_isKillingWordValue_sl_two vectorRep vectorRep_injective (by simp)
      (isKillingLinkValue_iff_isKillingWordValue.1 hy)
  refine ⟨hto x, fun h => ?_⟩
  obtain ⟨y, hy, -⟩ := existsUnique_isKillingLinkValue vectorRep L
  rwa [HahnSeries.ofPowerSeries_injective (h.unique (hto y hy))]

/-- **The unknot, with framing `0`, `1`, `-1`:** the only values are `e^{h/8} + e^{-h/8}`, the
quantum dimension of the balanced element, and this times `e^{± 3h/16}`. -/
theorem isKillingLinkValue_unknot_vectorRep_iff (x : ℂ⟦X⟧) :
    (IsKillingLinkValue vectorRep ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 0⟩ x ↔
        x = rescale (8⁻¹ : ℂ) (exp ℂ) + rescale (-8⁻¹ : ℂ) (exp ℂ)) ∧
      (IsKillingLinkValue vectorRep ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 1⟩ x ↔
        x = rescale (3 / 16 : ℂ) (exp ℂ) *
          (rescale (8⁻¹ : ℂ) (exp ℂ) + rescale (-8⁻¹ : ℂ) (exp ℂ))) ∧
      (IsKillingLinkValue vectorRep ⟨Knot.unknot.toSphere, fun _ : Fin 1 => -1⟩ x ↔
        x = rescale (-3 / 16 : ℂ) (exp ℂ) *
          (rescale (8⁻¹ : ℂ) (exp ℂ) + rescale (-8⁻¹ : ℂ) (exp ℂ))) := by
  have h2 : ((2 : ℤ) : ℂ) / 16 = 8⁻¹ := by norm_num
  have h2' : ((-2 : ℤ) : ℂ) / 16 = -8⁻¹ := by norm_num
  have hi := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
  refine ⟨?_, ?_, ?_⟩ <;> rw [isKillingLinkValue_vectorRep_iff]
  · rw [IsLinkValue.Sanity.isLinkValue_unknot_typeA_one_iff _ not_isOfFinOrder_sixteenthExp,
      val_sixteenthExp_zpow, val_sixteenthExp_zpow, h2, h2', ← map_add, hi.eq_iff]
  · rw [(IsLinkValue.Sanity.isLinkValue_unknot_typeA_one_framing_iff _
        not_isOfFinOrder_sixteenthExp _).1, val_sixteenthExp_zpow, val_sixteenthExp_zpow,
      val_sixteenthExp_zpow, h2, h2', ← map_add, ← map_mul, hi.eq_iff]
    norm_num
  · rw [(IsLinkValue.Sanity.isLinkValue_unknot_typeA_one_framing_iff _
        not_isOfFinOrder_sixteenthExp _).2, val_sixteenthExp_zpow, val_sixteenthExp_zpow,
      val_sixteenthExp_zpow, h2, h2', ← map_add, ← map_mul, hi.eq_iff]
    norm_num

/-- The plain trace is not the value: the unknot with framing `0` is not worth `2`. -/
theorem not_isKillingLinkValue_two_unknot_vectorRep :
    ¬ IsKillingLinkValue vectorRep ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 0⟩
      (PowerSeries.C 2) := fun h => by
  have h2 := congrArg (coeff 2) ((isKillingLinkValue_unknot_vectorRep_iff _).1.1 h)
  simp [coeff_rescale, coeff_exp] at h2
  norm_num at h2

/-- **The Jones values.**  The right trefoil with framing `3` has the only value
`e^{7h/16} + e^{3h/16} + e^{-h/16} - e^{-9h/16}`, the Jones polynomial at `q = e^{h/8}` times the
framing factor. -/
theorem isKillingLinkValue_rightTrefoil_vectorRep_iff (x : ℂ⟦X⟧) :
    IsKillingLinkValue vectorRep ⟨Knot.rightTrefoil.toSphere, fun _ : Fin 1 => 3⟩ x ↔
      x = rescale (7 / 16 : ℂ) (exp ℂ) + rescale (3 / 16 : ℂ) (exp ℂ) +
        rescale (-1 / 16 : ℂ) (exp ℂ) - rescale (-9 / 16 : ℂ) (exp ℂ) := by
  rw [isKillingLinkValue_vectorRep_iff,
    (IsLinkValue.Sanity.isLinkValue_rightTrefoil_typeA_one_iff _
      not_isOfFinOrder_sixteenthExp _).2, val_sixteenthExp_zpow, val_sixteenthExp_zpow,
    val_sixteenthExp_zpow, val_sixteenthExp_zpow, ← map_add, ← map_add, ← map_sub,
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)).eq_iff]
  norm_num

/-- The positive Hopf link with framings `0` has the only value
`e^{3h/8} + e^{h/8} + e^{-h/8} + e^{-3h/8}`. -/
theorem isKillingLinkValue_hopf_vectorRep_iff (x : ℂ⟦X⟧) :
    ∃ hf : ∀ k : Fin 2, ∃! c : Fin 2,
        (Braid.strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
          ((id : Fin 2 → Fin 2) c) k,
      (IsKillingLinkValue vectorRep
          ⟨(Braid.ClosedBraid.closedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
            id hf).toSphere, fun _ : Fin 2 => 0⟩ x ↔
        x = rescale (6 / 16 : ℂ) (exp ℂ) + rescale (2 / 16 : ℂ) (exp ℂ) +
          rescale (-2 / 16 : ℂ) (exp ℂ) + rescale (-6 / 16 : ℂ) (exp ℂ)) := by
  obtain ⟨hf, h⟩ := IsLinkValue.Sanity.isLinkValue_hopf_typeA_one_iff _
    not_isOfFinOrder_sixteenthExp (HahnSeries.ofPowerSeries ℤ ℂ x)
  refine ⟨hf, ?_⟩
  rw [isKillingLinkValue_vectorRep_iff, h, val_sixteenthExp_zpow, val_sixteenthExp_zpow,
    val_sixteenthExp_zpow, val_sixteenthExp_zpow, ← map_add, ← map_add, ← map_add,
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)).eq_iff]
  norm_num

end SlTwo

end KillingLinkValueSanity

end QuantumInvariant
