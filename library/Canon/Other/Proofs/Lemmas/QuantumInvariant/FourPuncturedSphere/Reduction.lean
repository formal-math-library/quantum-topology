import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Transport
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Straighten
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SkeinAction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.Criterion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.InfiniteOrder
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.AMU

/-!
# Pseudo-Anosov classes of the four-punctured sphere: reduction to a twist functional

In a plane chart a power of a pseudo-Anosov class is a twist word without parabolic conjugates.
A twist functional at the parameter `A` is a matrix valued linear map on the skein algebra of the
plane with three punctures that vanishes on what the coloured sphere kills in colour one, sees
more than scalars, and turns the two twists into the twist matrices at `p = A⁻⁴`. Where there is
one, the class has an image of infinite order.

## Main results

* `Canon.FourPuncturedSphere.exists_forall_hasInfiniteOrderColouring`: the reduction;
* `Canon.FourPuncturedSphere.exists_forall_hasInfiniteOrderColouring_of_word`: the reduction for a
  class given by a twist word.
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff

namespace Canon.FourPuncturedSphere

open QuantumRep

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {ψ : ℂ → M} {P : Finset M} (hψ : IsPlaneChart ψ P)
  {oc : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ} {o : ManifoldOrientation (𝓡 2) M}
  (hor : IsOrientationPreserving oc o ψ)

namespace IsPlaneChart

include hψ

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
/-- The chart carries only the three points to marked points. -/
theorem apply_notMem {z : ℂ} (hz : z ∉ points) : ψ z ∉ (P : Set M) := by
  obtain ⟨p, hr, hP⟩ := hψ.exists_infinity
  rw [hP]
  rintro (h | ⟨q, hq, h⟩)
  · have : ψ z ∈ ({p}ᶜ : Set M) := hr ▸ Set.mem_range_self z
    exact this h
  · exact hz (hψ.isOpenEmbedding.injective h ▸ hq)

/-- The chart between the punctured surfaces. -/
def puncturedChart (z : puncturedOpens points) : puncturedOpens P :=
  ⟨ψ z, hψ.apply_notMem z.2⟩

omit [IsManifold (𝓡 2) ∞ M] in
/-- The chart between the punctured surfaces is smooth. -/
theorem contMDiff_puncturedChart :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ hψ.puncturedChart :=
  (ContMDiff.subtypeVal_comp_iff (puncturedOpens P) _).1
    (hψ.contMDiff.comp contMDiff_subtype_val)

omit [IsManifold (𝓡 2) ∞ M] in
/-- The chart between the punctured surfaces is injective. -/
theorem injective_puncturedChart : Function.Injective hψ.puncturedChart := fun _ _ h =>
  Subtype.ext (hψ.isOpenEmbedding.injective (congrArg Subtype.val h))

include hor in
/-- The chart between the punctured surfaces preserves the orientations. -/
theorem isOrientationPreserving_puncturedChart :
    IsOrientationPreserving (oc.restrict (puncturedOpens points))
      (o.restrict (puncturedOpens P)) hψ.puncturedChart := fun x => by
  refine PreservesOrientation.of_comp_left
    (o.isOrientationPreserving_restrict (puncturedOpens P) (hψ.puncturedChart x)) ?_
  have h := (oc.isOrientationPreserving_restrict (puncturedOpens points) x).comp (hor (x : ℂ))
  rw [← ContinuousLinearMap.toLinearMap_comp] at h ⊢
  have hd : differential (𝓡 2) (𝓡 2) (Subtype.val : puncturedOpens P → M) (hψ.puncturedChart x) ∘L
      differential 𝓘(ℝ, ℂ) (𝓡 2) hψ.puncturedChart x =
      differential 𝓘(ℝ, ℂ) (𝓡 2) ψ (x : ℂ) ∘L
        differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : puncturedOpens points → ℂ) x :=
    ((mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hψ.contMDiff_puncturedChart.mdifferentiableAt (by simp))).symm).trans
      (mfderiv_comp (f := (Subtype.val : puncturedOpens points → ℂ)) (g := ψ) x
        (hψ.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)))
  rw [hd]
  exact h

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The map of skein algebras induced by the chart. -/
def chartMap : SkeinAlgebra (oc.restrict (puncturedOpens points)) R A →ₐ[R]
    SkeinAlgebra (o.restrict (puncturedOpens P)) R A :=
  SkeinAlgebra.inducedMap R A hψ.contMDiff_puncturedChart hψ.injective_puncturedChart
    (hψ.isOrientationPreserving_puncturedChart hor)

/-- A diffeomorphism fixing the marked points and its reading in the chart act alike. -/
theorem chartMap_skeinAction (f : markedDiffeomorphismGroup o (P : Set M))
    (hf : ∀ p ∈ P, (f : M ≃ₜ M) p = p)
    (x : SkeinAlgebra (oc.restrict (puncturedOpens points)) R A) :
    hψ.chartMap hor A (skeinAction _ R A
        (restrictClass oc points (MappingClassGroup.mk oc _ (hψ.readMarked hor f hf))) x) =
      skeinAction _ R A (restrictClass o P (MappingClassGroup.mk o _ f)) (hψ.chartMap hor A x) := by
  rw [restrictClass_mk, restrictClass_mk]
  exact SkeinAlgebra.map_map_eq hψ.contMDiff_puncturedChart hψ.injective_puncturedChart
    (hψ.isOrientationPreserving_puncturedChart hor)
    (restrictDiffeo (hψ.readMarked hor f hf)).2.1.1
    (Homeomorph.injective _)
    (restrictDiffeo (hψ.readMarked hor f hf)).2.2.1
    (restrictDiffeo f).2.1.1 (Homeomorph.injective _)
    (restrictDiffeo f).2.2.1 hψ.contMDiff_puncturedChart hψ.injective_puncturedChart
    (hψ.isOrientationPreserving_puncturedChart hor)
    (funext fun z => Subtype.ext (hψ.apply_read _ hf z)) x

end IsPlaneChart

/-- A twist functional of the four-punctured sphere in colour one at the parameter `A`: it
vanishes on the skeins that the coloured sphere kills, is invertible at one, sees more than
scalars, and turns the two twists into the monodromy matrices at `A⁻⁴`, up to scalars and in one
basis, times matrices on the right. -/
structure IsTwistFunctional (A : ℂˣ)
    (Φ : SkeinAlgebra (oc.restrict (puncturedOpens points)) ℂ A →ₗ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  map_eq_zero : ∀ x, Ideal.Quotient.mk (nullSkeinIdeal (o.restrict (puncturedOpens P)) ℂ A)
    (hψ.chartMap hor A x) ∈ meridianIdeal o ℂ A (fun _ : ↥(P : Set M) => 1) → Φ x = 0
  isUnit_one : IsUnit (Φ 1)
  exists_ne_smul : ∃ x, ∀ c : ℂ, Φ x ≠ c • Φ 1
  twist : ∃ (D : GL (Fin 2) ℂ) (u : Bool → ℂˣ) (Q : Bool → Matrix (Fin 2) (Fin 2) ℂ), ∀ b x,
    Φ (skeinAction _ ℂ A (restrictClass oc points (twistHom oc (.of b))) x) =
      ((u b : ℂ) • ((D : Matrix (Fin 2) (Fin 2) ℂ) *
        (TwistMonodromy.monodromy (A⁻¹ ^ 4) (.of b) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((D⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))) * Φ x * Q b

include hψ hor in
/-- A positive power of a pseudo-Anosov class fixes the marked points and is, in the chart, a twist
word that is not parabolic. -/
theorem exists_twist_word {φ : MappingClassGroup o (P : Set M)}
    (hφ : IsPseudoAnosov φ) :
    ∃ N : ℕ, 0 < N ∧ ∃ (f : markedDiffeomorphismGroup o (P : Set M))
      (hf : ∀ p ∈ P, (f : M ≃ₜ M) p = p) (w : FreeGroup Bool),
      MappingClassGroup.mk o _ f = φ ^ N ∧
      twistHom oc w = MappingClassGroup.mk oc _ (hψ.readMarked hor f hf) ∧
      ¬ TwistMonodromy.IsParabolic w := by
  set N := orderOf (MappingClassGroup.perm o (P : Set M) φ) with hN
  have hN0 : 0 < N := orderOf_pos _
  obtain ⟨f, hfφ⟩ := MappingClassGroup.mk_surjective o (P : Set M) (φ ^ N)
  have hf : ∀ p ∈ P, (f : M ≃ₜ M) p = p := fun p hp => by
    have h := MappingClassGroup.coe_perm_mk_apply o (P : Set M) f ⟨p, hp⟩
    rw [hfφ, map_pow, hN, pow_orderOf_eq_one] at h
    exact h.symm
  set g := hψ.readMarked hor f hf
  have hg : ∀ q ∈ points, (g : ℂ ≃ₜ ℂ) q = q := fun q hq => hψ.read_apply_point _ hf hq
  obtain ⟨w, hw⟩ := exists_mk_eq_twistHom g (hg 0 (by simp [points]))
    (hg (-1) (by simp [points])) (hg 1 (by simp [points]))
  exact ⟨N, hN0, f, hf, w, hfφ, hw,
    fun h => hφ.2.2 (hψ.hasPeriodicCurve hor hN0 f hfφ hf h hw)⟩

/-- If a twist word is the reading of a diffeomorphism, so are its powers on skeins. -/
theorem chartMap_twistHom_pow (A : ℂˣ) {f : markedDiffeomorphismGroup o (P : Set M)}
    (hf : ∀ p ∈ P, (f : M ≃ₜ M) p = p) {w : FreeGroup Bool}
    (hw : twistHom oc w = MappingClassGroup.mk oc _ (hψ.readMarked hor f hf)) (n : ℕ)
    (x : SkeinAlgebra (oc.restrict (puncturedOpens points)) ℂ A) :
    hψ.chartMap hor A (skeinAction _ ℂ A (restrictClass oc points (twistHom oc (w ^ n))) x) =
      skeinAction _ ℂ A (restrictClass o P (MappingClassGroup.mk o _ f ^ n))
        (hψ.chartMap hor A x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', map_mul, map_mul, map_mul, map_mul, map_mul, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, hw, hψ.chartMap_skeinAction hor A f hf, ih]

/-- A power of a class that acts trivially on the coloured operators moves every skein by an
element of the meridian ideal. -/
theorem skeinAction_sub_mem_meridianIdeal (A : ℂˣ)
    (c : ↥(P : Set M) → suTwoColours (orderOf (A ^ 4))) {φ : MappingClassGroup o (P : Set M)}
    (hφ : φ ∈ colourPreservingSubgroup o (fun p => (c p : ℕ)))
    (h : colouredQuantumRepresentation o ℂ A c ⟨φ, hφ⟩ = 1)
    (y : SkeinAlgebra (o.restrict (puncturedOpens P)) ℂ A) :
    Ideal.Quotient.mk (nullSkeinIdeal (o.restrict (puncturedOpens P)) ℂ A)
        (skeinAction _ ℂ A (restrictClass o P φ) y - y) ∈
      meridianIdeal o ℂ A (fun p => (c p : ℕ)) := by
  have h' := DFunLike.congr_fun h (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ y))
  rw [colouredQuantumRepresentation_apply, AlgEquiv.one_apply] at h'
  rw [map_sub]
  obtain ⟨F, hF⟩ := MappingClassGroup.mk_surjective _ _ (restrictClass o P φ)
  simp only [← hF] at h' ⊢
  exact Ideal.Quotient.eq.1 h'

include hor in
/-- **Reduction for twist words.** For large `r`, a class one of whose positive powers reads in
the chart as a twist word that is not parabolic has an image of infinite order at every parameter
with `A ^ 4` of order `r` at which some colour of the theory acts as colour one does and a twist
functional exists. -/
theorem exists_forall_hasInfiniteOrderColouring_of_word {φ : MappingClassGroup o (P : Set M)}
    {N : ℕ}
    {f : markedDiffeomorphismGroup o (P : Set M)} (hf : ∀ p ∈ P, (f : M ≃ₜ M) p = p)
    {w : FreeGroup Bool} (hfφ : MappingClassGroup.mk o _ f = φ ^ N)
    (hw : twistHom oc w = MappingClassGroup.mk oc _ (hψ.readMarked hor f hf))
    (hpar : ¬ TwistMonodromy.IsParabolic w) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (A : ℂˣ) (S : Finset ℕ) (c : ℕ), IsPrimitiveRoot (A ^ 4) r →
      c ∈ S → c ∈ suTwoColours r → meridianEigenvalue A c = meridianEigenvalue A 1 →
      (∃ Φ, IsTwistFunctional hψ hor A Φ) → HasInfiniteOrderColouring A S φ := by
  obtain ⟨r₀, hr₀⟩ := TwistMonodromy.exists_forall_pow_ne_smul hpar
  refine ⟨max r₀ 5, fun r hr A S c hA hcS hc hev hΦ => ?_⟩
  obtain ⟨Φ, hΦ⟩ := hΦ
  refine ⟨fun _ => ⟨c, hA.eq_orderOf ▸ hc⟩, fun _ => hcS, fun _ => rfl, fun hfin => ?_⟩
  obtain ⟨k, hk, hk1⟩ := hfin.exists_pow_eq_one
  set p : ℂˣ := A⁻¹ ^ 4 with hp
  have hp' : IsPrimitiveRoot p r := by rw [hp, inv_pow]; exact hA.inv
  have hne : ∀ n : ℕ, 0 < n → n < r → (p : ℂ) ^ n ≠ 1 := fun n h0 hn h =>
    hp'.pow_ne_one_of_pos_of_lt h0.ne' hn (Units.ext (by simpa using h))
  obtain ⟨D, u, Q, hQ⟩ := hΦ.twist
  obtain ⟨x, hx⟩ := TwistMonodromy.exists_apply_ne_of_functional (p := p)
    (hne 4 (by norm_num) (by omega)) (hne 3 (by norm_num) (by omega))
    ((skeinAction _ ℂ A).comp ((restrictClass oc points).comp (twistHom oc))) Φ hΦ.isUnit_one
    hΦ.exists_ne_smul D u Q hQ (hr₀ r (le_of_max_le_left hr) p hp') hk.ne'
  refine hx (sub_eq_zero.1 ((map_sub Φ _ _).symm.trans (hΦ.map_eq_zero _ ?_)))
  rw [map_sub, MonoidHom.comp_apply, MonoidHom.comp_apply, chartMap_twistHom_pow hψ hor A hf hw,
    hfφ, ← pow_mul]
  have hI : meridianIdeal o ℂ A (fun _ : ↥(P : Set M) => 1) =
      meridianIdeal o ℂ A (fun _ : ↥(P : Set M) => c) := by
    simp only [meridianIdeal, hev]
  rw [hI]
  refine skeinAction_sub_mem_meridianIdeal A (fun _ => ⟨c, hA.eq_orderOf ▸ hc⟩)
    (φ := φ ^ (N * k)) (fun _ => rfl) ?_ _
  rw [show (⟨φ ^ (N * k), _⟩ : colourPreservingSubgroup o fun _ : ↥(P : Set M) => c) =
    ⟨φ, fun _ => rfl⟩ ^ (N * k) from rfl, map_pow, mul_comm, pow_mul, hk1, one_pow]

include hor in
/-- **Reduction.** For large `r`, a pseudo-Anosov class has an image of infinite order at every
parameter with `A ^ 4` of order `r` at which some colour of the theory acts as colour one does
and a twist functional exists. -/
theorem exists_forall_hasInfiniteOrderColouring {φ : MappingClassGroup o (P : Set M)}
    (hφ : IsPseudoAnosov φ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (A : ℂˣ) (S : Finset ℕ) (c : ℕ), IsPrimitiveRoot (A ^ 4) r →
      c ∈ S → c ∈ suTwoColours r → meridianEigenvalue A c = meridianEigenvalue A 1 →
      (∃ Φ, IsTwistFunctional hψ hor A Φ) → HasInfiniteOrderColouring A S φ := by
  obtain ⟨N, -, f, hf, w, hfφ, hw, hpar⟩ := exists_twist_word hψ hor hφ
  exact exists_forall_hasInfiniteOrderColouring_of_word hψ hor hf hfφ hw hpar

end Canon.FourPuncturedSphere

end
