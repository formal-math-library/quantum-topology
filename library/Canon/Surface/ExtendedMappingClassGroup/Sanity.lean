/-
Tests for the extended mapping class group.
-/
import Canon.Surface.ExtendedMappingClassGroup
import Canon.Surface.DehnNielsenBaer
import Canon.Lemmas.Surface.ExtendedMappingClass
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Surface.Homeotopy
import Canon.Lemmas.FundamentalGroup.TorusMonomial
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.UnitInterval

/-!
# Tests for `Homeomorph.MappingClassGroup`

Classes multiply by composition, are exhausted by homeomorphisms and coincide exactly for
isotopic ones; on the line the translation has the trivial class and the reflection, though
homotopic to the identity, does not; on three points every permutation has a class of its own.
On the torus, a closed surface of genus one, the mirror is an orientation-reversing class of
order two and the twist `(a, b) ↦ (a, a b)` has infinite order, as their actions on the
fundamental group show.  On an oriented manifold without boundary the orientation-preserving
classes, `Surface.HomeoMod`, form a subgroup of the extended group.
-/

namespace Homeomorph.MappingClassGroup

variable {X : Type*} [TopologicalSpace X]

/-- The product of classes is the class of the composite, the right factor applied first. -/
theorem mk_mul_mk (f g : X ≃ₜ X) :
    mk f * mk g = mk (g.trans f) :=
  rfl

/-- Every class is the class of a homeomorphism, and two are equal exactly for isotopic ones. -/
theorem mk_surjective_and_eq_iff :
    Function.Surjective (mk (X := X)) ∧
      ∀ f g : X ≃ₜ X, mk f = mk g ↔ IsotopicThrough ⊤ f g :=
  ⟨fun c => by obtain ⟨⟨f, hf⟩, rfl⟩ := QuotientGroup.mk_surjective c; exact ⟨f, rfl⟩,
    fun _ _ => mk_eq_mk_iff_isotopicThrough⟩

/-- A translation of the line is isotopic to the identity. -/
theorem mk_addRight_real : mk (Homeomorph.addRight (1 : ℝ)) = (1 : MappingClassGroup ℝ) := by
  refine (mk_eq_mk_iff_isotopicThrough).2 (isotopicThrough_iff.2
    ⟨⟨fun p => p.2 + (1 - (p.1 : ℝ)), by fun_prop⟩, fun x => by simp, fun x => by simp,
      fun t => ⟨Homeomorph.addRight (1 - (t : ℝ)), Subgroup.mem_top _, fun x => rfl⟩⟩)

/-- The reflection of the line is not isotopic to the identity: an orientation-reversing class is
kept apart. -/
theorem mk_neg_real_ne_one : mk (Homeomorph.neg ℝ) ≠ (1 : MappingClassGroup ℝ) := by
  intro h
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 ((mk_eq_mk_iff_isotopicThrough).1 h)
  have hc : Continuous fun t : unitInterval => F (t, 1) - F (t, 0) := by fun_prop
  obtain ⟨t, ht⟩ : ∃ t : unitInterval, F (t, 1) - F (t, 0) = 0 := by
    have := intermediate_value_univ (0 : unitInterval) 1 hc
    simp [h0, h1] at this
    exact this ⟨by norm_num, by norm_num⟩
  obtain ⟨k, -, hk⟩ := hF t
  exact one_ne_zero (k.injective (by rw [hk, hk]; linarith : k 1 = k 0))

/-- A translation of the line has the class of the identity map. -/
theorem mk_addRight_real_eq_mk_one :
    mk (Homeomorph.addRight (1 : ℝ)) = mk (1 : ℝ ≃ₜ ℝ) :=
  mk_addRight_real

/-- The reflection of the line does not have the class of the identity map. -/
theorem mk_neg_real_ne_mk_one : mk (Homeomorph.neg ℝ) ≠ mk (1 : ℝ ≃ₜ ℝ) :=
  mk_neg_real_ne_one

/-- On three points, too, the right factor is applied first. -/
theorem mk_mul_mk_fin_three (f g : Fin 3 ≃ₜ Fin 3) : mk f * mk g = mk (g.trans f) :=
  rfl

/-- On three points, as the discrete space, different permutations have different classes. -/
theorem mk_injective_fin_three : Function.Injective (mk (X := Fin 3)) := by
  intro f g h
  obtain ⟨F, h0, h1, -⟩ := isotopicThrough_iff.1 (mk_eq_mk_iff_isotopicThrough.1 h)
  refine Homeomorph.ext fun x => ?_
  rw [← h0 x, ← h1 x]
  exact (PreconnectedSpace.constant ⟨isPreconnected_univ⟩
    (f := fun t : unitInterval => F (t, x)) (by fun_prop))

/-- The mirror `(a, b) ↦ (a⁻¹, b)` of the torus. -/
noncomputable def torusMirror : Circle × Circle ≃ₜ Circle × Circle :=
  (Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)

/-- A monomial homeomorphism fixing the base point of the torus acts on the winding numbers
through its matrix, along any path. -/
theorem torusEquiv_mulAut_monomial (f : Circle × Circle ≃ₜ Circle × Circle) (p q r t : ℤ)
    (hf : ∀ a b : Circle, f (a, b) = (a ^ p * b ^ q, a ^ r * b ^ t))
    (γ : Path (f (1, 1)) (1, 1)) (y : FundamentalGroup.Concat (Circle × Circle) (1, 1)) :
    FundamentalGroup.torusEquiv 1 1 (f.mulAutFundamentalGroup γ y).unop =
      ((FundamentalGroup.torusEquiv 1 1 y.unop).1 ^ p *
          (FundamentalGroup.torusEquiv 1 1 y.unop).2 ^ q,
        (FundamentalGroup.torusEquiv 1 1 y.unop).1 ^ r *
          (FundamentalGroup.torusEquiv 1 1 y.unop).2 ^ t) := by
  change FundamentalGroup.torusEquiv 1 1 (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
    (FundamentalGroup.map (f : C(Circle × Circle, Circle × Circle)) (1, 1) y.unop)) = _
  exact (FundamentalGroup.torusEquiv_mulEquivOfPath (z := (f (1, 1)).1) (w := (f (1, 1)).2) γ
    _).trans (FundamentalGroup.torusEquiv_map_monomial
      (f : C(Circle × Circle, Circle × Circle)) p q r t hf 1 1 y.unop)

/-- A torus homeomorphism whose class is trivial fixes both winding numbers. -/
theorem torusEquiv_mulAut_eq_of_mk_eq_one (f : Circle × Circle ≃ₜ Circle × Circle)
    (hf : mk f = (1 : MappingClassGroup (Circle × Circle))) (γ : Path (f (1, 1)) (1, 1))
    (y : FundamentalGroup.Concat (Circle × Circle) (1, 1)) :
    FundamentalGroup.torusEquiv 1 1 (f.mulAutFundamentalGroup γ y).unop =
      FundamentalGroup.torusEquiv 1 1 y.unop := by
  have h := congrArg (toOuterMulAut ((1, 1) : Circle × Circle)) hf
  rw [map_one, toOuterMulAut_mk, toOuterMulAut_eq_mk _ _ γ, QuotientGroup.eq_one_iff] at h
  obtain ⟨c, hc⟩ := h
  rw [← DFunLike.congr_fun hc y, MulAut.conj_apply,
    MulOpposite.map_unop_conj_eq (FundamentalGroup.torusEquiv 1 1)]

/-- On the torus, a closed surface of genus one, the mirror is a class of order two. -/
theorem mk_torusMirror :
    Surface.IsOfType (Circle × Circle) 1 0 0 ∧
      mk torusMirror ≠ (1 : MappingClassGroup (Circle × Circle)) ∧
      mk torusMirror * mk torusMirror = 1 := by
  refine ⟨Surface.isOfType_torus, fun h => ?_, ?_⟩
  · let y : FundamentalGroup.Concat (Circle × Circle) (1, 1) :=
      MulOpposite.op ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1))
    have h1 := torusEquiv_mulAut_eq_of_mk_eq_one _ h (PathConnectedSpace.somePath _ _) y
    rw [torusEquiv_mulAut_monomial torusMirror (-1) 0 0 1
      (fun a b => by simp [torusMirror]) _ y] at h1
    simp [y] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  · rw [mk_mul_mk]
    have h : torusMirror.trans torusMirror = 1 :=
      Homeomorph.ext fun x => by obtain ⟨a, b⟩ := x; simp [torusMirror]
    rw [h]
    rfl

/-- On the torus the twist `(a, b) ↦ (a, a b)` has a class of infinite order. -/
theorem not_isOfFinOrder_mk_shear :
    ¬ IsOfFinOrder (mk (Homeomorph.shearMulRight Circle)) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have hpow : ∀ m : ℕ, mk (Homeomorph.shearMulRight Circle) ^ m =
      mk (Homeomorph.shearMulRight Circle ^ m) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, ih, pow_succ]; rfl
  have happ : ∀ (m : ℕ) (a b : Circle), (Homeomorph.shearMulRight Circle ^ m) (a, b) =
      (a ^ (1 : ℤ) * b ^ (0 : ℤ), a ^ (m : ℤ) * b ^ (1 : ℤ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro a b
      rw [pow_succ]
      refine (ih a (a * b)).trans ?_
      rw [Nat.cast_succ, zpow_add_one]
      simp [mul_assoc]
  rw [hpow] at h
  let y : FundamentalGroup.Concat (Circle × Circle) (1, 1) :=
    MulOpposite.op ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1))
  have h1 := torusEquiv_mulAut_eq_of_mk_eq_one _ h (PathConnectedSpace.somePath _ _) y
  rw [torusEquiv_mulAut_monomial _ 1 0 n 1 (happ n) _ y] at h1
  simp [y, ← ofAdd_nsmul] at h1
  omega

section Oriented

open scoped Manifold ContDiff unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold J ∞ S]

/-- Link with the mapping class group of orientation-preserving homeomorphisms: on an oriented
manifold without boundary it is, class by class, a subgroup of the extended one. -/
theorem exists_injective_homeoMod_hom (o : Manifold.Orientation J S) :
    ∃ L : Surface.HomeoMod o (∅ : Set S) →* MappingClassGroup S,
      Function.Injective L ∧
        ∀ f : Surface.homeoGroup o (∅ : Set S),
          L (QuotientGroup.mk f) = mk (f : S ≃ₜ S) := by
  let φ : Surface.homeoGroup o (∅ : Set S) →* MappingClassGroup S :=
    MonoidHom.mk' (fun f => mk (f : S ≃ₜ S)) fun f g => (mk_mul_mk _ _).symm
  have hker : Homeomorph.isotopicToOne (Surface.homeoGroup o (∅ : Set S)) ≤ φ.ker := by
    intro f hf
    obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 hf
    exact mk_eq_mk_iff_isotopicThrough.2 (isotopicThrough_iff.2
      ⟨F, h0, h1, fun t => (hF t).imp fun _ hk => ⟨Subgroup.mem_top _, hk.2⟩⟩)
  refine ⟨QuotientGroup.lift _ φ hker, ?_, fun f => rfl⟩
  refine (injective_iff_map_eq_one _).2 fun c => ?_
  induction c using QuotientGroup.induction_on with
  | H f =>
    intro hf
    refine (QuotientGroup.eq_one_iff _).2 ?_
    have h : IsotopicThrough ⊤ (1 : S ≃ₜ S) f :=
      (mk_eq_mk_iff_isotopicThrough.1 (hf : mk (f : S ≃ₜ S) = mk 1)).symm
    obtain ⟨K, hK0, hK1, hK⟩ := isotopicThrough_iff.1 h
    choose F hFmem hFK using hK
    have hFc : Continuous fun p : I × S => F p.1 p.2 := by simpa only [hFK] using K.continuous
    have hF0 : F 0 = 1 := Homeomorph.ext fun y => (hFK 0 y).trans (hK0 y)
    refine IsotopicThrough.symm (isotopicThrough_iff.2 ⟨K, hK0, hK1, fun t => ⟨F t, ?_, hFK t⟩⟩)
    exact ⟨Surface.homeomorphPreserves_of_isotopy hFc hF0
        (fun _ _ _ => BoundarylessManifold.isInteriorPoint) t,
      fun _ hx => (J.disjoint_interior_boundary.ne_of_mem BoundarylessManifold.isInteriorPoint hx
        rfl).elim, Set.image_empty _⟩

end Oriented

end Homeomorph.MappingClassGroup
