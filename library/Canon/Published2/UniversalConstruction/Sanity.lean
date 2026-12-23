/-
Tests for `Canon.Published2.UniversalConstruction`.
-/
import Canon.AlgebraicTopology.TQFT.NonSemisimple.UniversalConstruction
import Canon.Export.TQFT.StandardStateSpace.Sanity
import Canon.Published2.UniversalConstruction
import Canon.ReshetikhinTuraev.UniversalConstruction

/-!
# Tests for the universal construction

* A combination of vectors is zero exactly when all its values at the tests vanish; the vectors
  span, and the linear forms of the tests separate the points.
* For the identity matrix the state space has the states as a basis, and for the zero matrix it is
  zero.
* Over the complex numbers it is the space of `UniversalConstruction.space`.
* The spaces of a universal construction on the cobordisms of decorated surfaces are of this form.
* The state space of standard handlebodies in space, made of skeins, is the universal construction
  for the Kauffman bracket of a link inside together with a link outside.
-/

noncomputable section

namespace Published2.UniversalConstruction.Sanity

variable {X Y k : Type*} [CommRing k] {z : X → Y → k}

/-- The linear form of a test has the given value at the vector of a state. -/
theorem evaluate_vector (x : X) (y : Y) : evaluate z y (vector z x) = z x y :=
  ((kernel z).liftQ_apply ..).trans (by rw [Finsupp.linearCombination_single, one_smul])

/-- The vectors of the states span the state space. -/
theorem span_range_vector : Submodule.span k (Set.range (vector z)) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (kernel z) v
  induction f using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | single x c =>
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem (Submodule.span k (Set.range (vector z))) c
      (Submodule.subset_span (Set.mem_range_self x))

/-- The linear forms of the tests separate the points. -/
theorem eq_of_forall_evaluate {v w : Space z} (h : ∀ y, evaluate z y v = evaluate z y w) :
    v = w := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (kernel z) v
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective (kernel z) w
  refine (Submodule.Quotient.eq _).2 ((Submodule.mem_iInf _).2 fun y => ?_)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact h y

/-- A combination of vectors is zero exactly when all its values at the tests vanish. -/
theorem sum_smul_vector_eq_zero_iff {m : ℕ} (r : Fin m → k) (x : Fin m → X) :
    ∑ i, r i • vector z (x i) = 0 ↔ ∀ y, ∑ i, r i * z (x i) y = 0 := by
  have h : ∀ y, evaluate z y (∑ i, r i • vector z (x i)) = ∑ i, r i * z (x i) y := fun y => by
    simp only [map_sum, map_smul, evaluate_vector, smul_eq_mul]
  exact ⟨fun h0 y => by rw [← h, h0, map_zero],
    fun h0 => eq_of_forall_evaluate fun y => by rw [h, h0, map_zero]⟩

/-- Two states have the same vector exactly when they have the same values. -/
theorem vector_eq_iff (x x' : X) : vector z x = vector z x' ↔ z x = z x' := by
  refine ⟨fun h => funext fun y => ?_, fun h => eq_of_forall_evaluate fun y => ?_⟩
  · rw [← evaluate_vector (z := z) x, h, evaluate_vector]
  · rw [evaluate_vector, evaluate_vector, h]

/-- For the identity matrix of size `n` the state space is free of rank `n`: its vectors form a
basis. -/
theorem exists_basis_one (n : ℕ) :
    ∃ b : Module.Basis (Fin n) k (Space fun x y : Fin n => if x = y then (1 : k) else 0),
      ∀ x, b x = vector _ x := by
  have h : LinearIndependent k (vector fun x y : Fin n => if x = y then (1 : k) else 0) := by
    refine Fintype.linearIndependent_iff.2 fun r hr y => ?_
    have h1 := congrArg (evaluate _ y) hr
    simpa only [map_sum, map_smul, evaluate_vector, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero] using h1
  exact ⟨Module.Basis.mk h span_range_vector.ge, fun x => Module.Basis.mk_apply ..⟩

/-- For the zero matrix the state space is zero. -/
theorem vector_zero (x : X) : vector (fun (_ : X) (_ : Y) => (0 : k)) x = 0 :=
  eq_of_forall_evaluate fun y => by rw [evaluate_vector, map_zero]

/-- Over the complex numbers the state space is the one of `UniversalConstruction.space`, whose
matrix has the tests first: the vectors of the states and the linear forms of the tests agree. -/
theorem exists_equiv_complex (z : X → Y → ℂ) :
    ∃ e : Space z ≃ₗ[ℂ] _root_.UniversalConstruction.space fun y x => z x y,
      (∀ x, e (vector z x) = Submodule.Quotient.mk (Finsupp.single x 1)) ∧
      ∀ y v, _root_.UniversalConstruction.inducedPairing (fun y x => z x y)
        (Submodule.Quotient.mk (Finsupp.single y 1)) (e v) = evaluate z y v := by
  have hp : ∀ f y, _root_.UniversalConstruction.pairing (fun y x => z x y) (Finsupp.single y 1) f =
      Finsupp.linearCombination ℂ (fun x => z x y) f := fun f y => by
    rw [_root_.UniversalConstruction.pairing, Finsupp.linearCombination_single, one_smul]
  have h : kernel z =
      LinearMap.ker (_root_.UniversalConstruction.pairing fun y x => z x y).flip := by
    ext f
    rw [kernel, Submodule.mem_iInf, LinearMap.mem_ker]
    refine ⟨fun hf => Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_, fun hf y => ?_⟩
    · exact (hp f y).trans (hf y)
    · exact (hp f y).symm.trans (LinearMap.congr_fun hf (Finsupp.single y 1))
  refine ⟨Submodule.quotEquivOfEq _ _ h, fun x => rfl, fun y v => ?_⟩
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (kernel z) v
  exact hp f y

open CategoryTheory MonoidalCategory DGGPR in
/-- The space of a decorated surface `S` in a universal construction on cobordisms is the state
space whose states are the cobordisms out of the empty surface into `S` and whose tests are those
from `S` into the empty surface; the values are those of the invariant on the glued cobordisms. -/
theorem exists_equiv_isUniversalConstruction {k C : Type*} [Field k] [Category C]
    [MonoidalCategory C] [RightRigidCategory C]
    {τ : DecoratedCobordism (C := C) DecoratedSurface.empty DecoratedSurface.empty → k}
    {obj : DecoratedSurface C → ModuleCat k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {u : 𝟙_ (ModuleCat k) ≅ obj DecoratedSurface.empty}
    (h : ReshetikhinTuraev.IsUniversalConstruction k τ obj map u) (S : DecoratedSurface C)
    (G : DecoratedCobordism DecoratedSurface.empty S → DecoratedCobordism S DecoratedSurface.empty →
      DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty)
    (hG : ∀ H N, DecoratedCobordism.IsGluing H N (G H N)) :
    ∃ e : Space (fun H N => τ (G H N)) ≃ₗ[k] obj S,
      ∀ H, e (vector _ H) = (u.hom ≫ map H).hom (1 : k) := by
  have hτ : ∀ (H : DecoratedCobordism DecoratedSurface.empty S) N X, H.IsGluing N X →
      τ X = τ (G H N) := by
    intro H N X hX
    have h1 : (u.hom ≫ map X).hom (1 : k) = (u.hom ≫ map (G H N)).hom (1 : k) :=
      (h.map_vector H N X hX).symm.trans (h.map_vector H N _ (hG H N))
    have h2 : ∀ X, u.inv.hom ((u.hom ≫ map X).hom (1 : k)) = τ X := fun X => by
      have h3 := congrArg (fun f => f.hom (1 : k)) (h.map_closed X)
      refine Eq.trans ?_ (h3.trans ?_)
      · rfl
      · exact mul_one _
    rw [← h2, ← h2, h1]
  have hk : kernel (fun H N => τ (G H N)) =
      LinearMap.ker (ReshetikhinTuraev.cobordismVector k map u S) := by
    ext c
    rw [LinearMap.mem_ker, h.vector_eq_zero_iff, kernel, Submodule.mem_iInf]
    refine ⟨fun hc N X hX => ?_, fun hc N => hc N (G · N) (hG · N)⟩
    rw [← LinearMap.mem_ker.1 (hc N)]
    exact congrArg (fun f => Finsupp.linearCombination k f c) (funext fun H => hτ H N _ (hX H))
  refine ⟨(Submodule.quotEquivOfEq _ _ hk).trans
    ((ReshetikhinTuraev.cobordismVector k map u S).quotKerEquivOfSurjective
      (h.surjective_vector S)), fun H => ?_⟩
  refine (Finsupp.linearCombination_single k (1 : k) H).trans (one_smul _ _)

section Skein

open scoped Manifold ContDiff
open Skein Export

/-- The state space of standard handlebodies in space is the universal construction whose states
are the framed links in the handlebodies, whose tests are the framed links outside, and whose
values are the Kauffman brackets of the unions. -/
theorem exists_equiv_standardStateSpace (genera : List ℕ) (A : kˣ) :
    ∃ e : Space (fun (L : FramedLink (𝓡 3) (standardHandlebodies genera))
        (V : {V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) //
          Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
            (V : Set (EuclideanSpace ℝ (Fin 3)))}) =>
        (((L.map Subtype.val).union V.1).bracket A : k)) ≃ₗ[k] StandardStateSpace genera k A,
      ∀ L, e (vector _ L) = StandardStateSpace.ofLink k A L := by
  set z := fun (L : FramedLink (𝓡 3) (standardHandlebodies genera))
    (V : {V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) //
      Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
        (V : Set (EuclideanSpace ℝ (Fin 3)))}) => (((L.map Subtype.val).union V.1).bracket A : k)
  let f : (FramedLink (𝓡 3) (standardHandlebodies genera) →₀ k) →ₗ[k]
      StandardStateSpace genera k A :=
    Finsupp.linearCombination k fun L => StandardStateSpace.ofLink k A L
  have hf : Function.Surjective f := LinearMap.range_eq_top.1
    ((Finsupp.range_linearCombination k).trans StandardStateSpaceSanity.span_range_ofLink)
  let q : (FramedLink (𝓡 3) (standardHandlebodies genera) →₀ k) →ₗ[k]
      SkeinModule (standardHandlebodiesOrientation genera) k A :=
    Finsupp.linearCombination k (SkeinModule.mk (standardHandlebodiesOrientation genera) k A)
  have hq : f = StandardStateSpaceSanity.toSpace ∘ₗ q := Finsupp.lhom_ext' fun L =>
    LinearMap.ext_ring (by simp [f, q, StandardStateSpaceSanity.toSpace_mk])
  have hV : ∀ V, (SkeinModule.bracketEquiv A).toLinearMap ∘ₗ
      StandardStateSpace.pairing genera k A V.1 V.2 ∘ₗ q =
        Finsupp.linearCombination k fun L => z L V := fun V => Finsupp.lhom_ext' fun L =>
    LinearMap.ext_ring (by
      have hr : Disjoint (Set.range (Subtype.val : standardHandlebodies genera → _))
        (V.1 : Set (EuclideanSpace ℝ (Fin 3))) := by rw [Subtype.range_coe]; exact V.2
      simp only [q, z, LinearMap.comp_apply, Finsupp.lsingle_apply, one_smul,
        Finsupp.linearCombination_single, StandardStateSpace.pairing_eq_unionRight]
      rw [SkeinModule.unionRight_mk contMDiff_subtype_val Subtype.val_injective
        StandardStateSpaceSanity.preserves_subtype_val hr]
      exact SkeinModule.bracketEquiv_mk A _)
  have h : kernel z = LinearMap.ker f := by
    ext v
    rw [LinearMap.mem_ker, hq, LinearMap.comp_apply]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
    simp only [kernel, StandardStateSpace.radical, Submodule.mem_iInf, LinearMap.mem_ker]
    refine ⟨fun h V hVd => (SkeinModule.bracketEquiv A).injective ?_, fun h V => ?_⟩
    · rw [map_zero]
      exact (LinearMap.congr_fun (hV ⟨V, hVd⟩) v).trans (h ⟨V, hVd⟩)
    · rw [← hV V, LinearMap.comp_apply, LinearMap.comp_apply, h V.1 V.2, map_zero]
  refine ⟨(Submodule.quotEquivOfEq _ _ h).trans (f.quotKerEquivOfSurjective hf), fun L => ?_⟩
  exact (Finsupp.linearCombination_single k 1 L).trans (one_smul k _)

end Skein

end Published2.UniversalConstruction.Sanity

end
