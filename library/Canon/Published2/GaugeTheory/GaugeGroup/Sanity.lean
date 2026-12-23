/-
Tests for the group of gauge transformations and for the extension of the structure group.
-/
import Canon.Published2.GaugeTheory.GaugeGroup
import Canon.Gauge.GaugeEquivalence.Sanity
import Canon.Gauge.Connection.Sanity
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Gauge.VectorSpace
import Canon.MonopoleFloer.Configuration
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Tests for the group of gauge transformations

The group.  Products and inverses are pointwise; the group is the subgroup, of the smooth maps
with values in `G`, of Mathlib's group of the smooth maps to the Lie group of the invertible
elements.  It acts on connections on the right.  For `SU(2)` it is not commutative.  For `U(1)` and
`SU(2)` over a 3-manifold it is the gauge group of Floer theory.

Constant gauge transformations.  They act by conjugation; the constant `-1` of `SU(2)` fixes every
connection, while the constant `j` carries the connection `i dt` on the line to `-i dt`.

Extension of the structure group.  It is a homomorphism on gauge transformations, it is compatible
with the action on connections and it keeps the curvature; the connections of the larger bundle
that are extended are those whose values lie in the Lie algebra of the smaller group, so that on
the line the connection `j dt` does not come from the group of diagonal matrices.
-/

namespace Published2.GaugeTheory.GaugeGroupSanity

open Gauge Gauge.GaugeEquivalenceSanity Matrix SU2Rep
open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

attribute [local instance] gaugeGroup

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G G' : Submonoid 𝔸}

/-! ### The group -/

section Group

variable [CompleteSpace 𝔸]

/-- Value. The product of gauge transformations is the pointwise product. -/
theorem mul_apply (g g' : GaugeTransformation I M G) (x : M) : (g * g') x = g x * g' x :=
  rfl

/-- Value. The neutral gauge transformation is the constant map `1`. -/
theorem one_apply (x : M) : (1 : GaugeTransformation I M G) x = 1 :=
  rfl

/-- Value. The inverse of a gauge transformation has the inverse values. -/
theorem inv_apply_eq_iff (g : GaugeTransformation I M G) (x : M) (a : 𝔸) :
    g⁻¹ x = a ↔ a * g x = 1 := by
  constructor
  · rintro rfl
    exact Ring.inverse_mul_cancel _ (g.isUnit' x)
  · intro h
    have h1 : g⁻¹ x = (a * g x) * Ring.inverse (g x) := by
      rw [h, one_mul]
      rfl
    rw [h1, mul_assoc, Ring.mul_inverse_cancel _ (g.isUnit' x), mul_one]

/-- Property. The group of gauge transformations is a subgroup of Mathlib's group of the smooth
maps from `M` to the Lie group of the invertible elements of the algebra: it consists of the maps
whose values and their inverses lie in `G`. -/
theorem exists_monoidHom_contMDiffMap :
    ∃ φ : GaugeTransformation I M G →* C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸ˣ⟯, Function.Injective φ ∧
      (∀ g x, (φ g x : 𝔸) = g x) ∧
      ∀ f : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸ˣ⟯,
        f ∈ φ.range ↔ ∀ x, (f x : 𝔸) ∈ G ∧ (↑(f x)⁻¹ : 𝔸) ∈ G := by
  have hs : ∀ g : GaugeTransformation I M G,
      ContMDiff I 𝓘(ℝ, 𝔸) ∞ fun x => (g.isUnit' x).unit := fun g =>
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val g.smooth'
  refine ⟨⟨⟨fun g => ⟨fun x => (g.isUnit' x).unit, hs g⟩, ?_⟩, fun g g' => ?_⟩, fun g g' h => ?_,
    fun g x => rfl, fun f => ⟨?_, fun h => ?_⟩⟩
  · ext x
    rfl
  · ext x
    rfl
  · refine gaugeTransformation_ext g g' fun x => ?_
    exact congrArg (fun f : C^∞⟮I, M; 𝓘(ℝ, 𝔸), 𝔸ˣ⟯ => ((f x : 𝔸ˣ) : 𝔸)) h
  · rintro ⟨g, rfl⟩ x
    refine ⟨g.mem' x, ?_⟩
    have h := g.inverse_mem' x
    rwa [show g.toFun x = ((g.isUnit' x).unit : 𝔸) from rfl, Ring.inverse_unit] at h
  · refine ⟨⟨fun x => f x, Units.contMDiff_val.comp f.contMDiff, fun x => (h x).1,
      fun x => (f x).isUnit, fun x => by rw [Ring.inverse_unit]; exact (h x).2⟩, ?_⟩
    ext x
    rfl

/-- Property. The group acts on the connections on the right: if `g` carries `A` to `A'` and `g'`
carries `A'` to `A''`, then `g * g'` carries `A` to `A''`, and `g⁻¹` carries `A'` to `A`. -/
theorem carries_mul_and_carries_inv {A A' A'' : Connection I M G}
    {g g' : GaugeTransformation I M G} (hg : g.Carries A A') (hg' : g'.Carries A' A'') :
    (g * g').Carries A A'' ∧ g⁻¹.Carries A' A :=
  ⟨carries_mul (fun _ => rfl) hg hg', carries_inverse (fun _ => rfl) hg⟩

/-- A map is a gauge transformation for the group of the elements of length one of a division
algebra if and only if it is smooth and its values have length one. -/
theorem exists_coe_eq_iff {𝔹 : Type*} [NormedDivisionRing 𝔹] [NormedAlgebra ℝ 𝔹] {f : M → 𝔹} :
    (∃ g : GaugeTransformation I M (Submonoid.unitSphere 𝔹), g.toFun = f) ↔
      ContMDiff I 𝓘(ℝ, 𝔹) ∞ f ∧ ∀ x, ‖f x‖ = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.smooth', fun x => mem_sphere_zero_iff_norm.1 (g.mem' x)⟩
  · rintro ⟨hf, h1⟩
    exact ⟨⟨f, hf, fun x => mem_sphere_zero_iff_norm.2 (h1 x),
      fun x => isUnit_iff_ne_zero.2 (norm_ne_zero_iff.1 (by rw [h1 x]; exact one_ne_zero)),
      fun x => mem_sphere_zero_iff_norm.2 (by rw [Ring.inverse_eq_inv', norm_inv, h1 x, inv_one])⟩,
      rfl⟩

/-- Property. The gauge groups of monopole and of instanton Floer homology are those of the trivial
bundles over a 3-manifold for the group `U(1)` of the complex numbers of length one and for the
group `SU(2)` of the quaternions of length one. -/
theorem exists_coe_eq_iff_mem_gaugeGroup {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] :
    (∀ f : Y → ℂ, (∃ g : GaugeTransformation (𝓡 3) Y (Submonoid.unitSphere ℂ), g.toFun = f) ↔
      f ∈ MonopoleFloer.gaugeGroup Y) ∧
    ∀ f : Y → ℍ[ℝ], (∃ g : GaugeTransformation (𝓡 3) Y (Submonoid.unitSphere ℍ[ℝ]), g.toFun = f) ↔
      f ∈ InstantonFloer.Closed.gaugeGroup Y :=
  ⟨fun _ => exists_coe_eq_iff, fun _ => exists_coe_eq_iff⟩

/-- Property. The gauge transformations that fix a connection form a subgroup, the stabiliser of
the connection. -/
theorem exists_subgroup_carries_self (A : Connection I M G) :
    ∃ S : Subgroup (GaugeTransformation I M G), ∀ g, g ∈ S ↔ g.Carries A A :=
  ⟨{ carrier := {g | g.Carries A A}
     mul_mem' := fun hg hg' => (carries_mul_and_carries_inv hg hg').1
     one_mem' := (carries_const_iff (a := 1) 1 (fun _ => rfl) A A).2 fun x v => by
       rw [Ring.inverse_one, one_mul, mul_one]
     inv_mem' := fun hg => (carries_mul_and_carries_inv hg hg).2 }, fun _ => Iff.rfl⟩

/-- Property. For `SU(2)` and a non-empty manifold the group is not commutative. -/
theorem exists_mul_ne [Nonempty M] :
    ∃ g g' : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ), g * g' ≠ g' * g := by
  have hi : su2Mat 1 0 0 ∈ specialUnitaryGroup (Fin 2) ℂ :=
    su2Mat_mem_specialUnitaryGroup (by norm_num)
  have hj : su2Mat 0 1 0 ∈ specialUnitaryGroup (Fin 2) ℂ :=
    su2Mat_mem_specialUnitaryGroup (by norm_num)
  obtain ⟨g, hg⟩ := exists_gaugeTransformation_const (I := I) (M := M) hi
    (isUnit_and_inverse_mem_specialUnitaryGroup hi).1
    (isUnit_and_inverse_mem_specialUnitaryGroup hi).2
  obtain ⟨g', hg'⟩ := exists_gaugeTransformation_const (I := I) (M := M) hj
    (isUnit_and_inverse_mem_specialUnitaryGroup hj).1
    (isUnit_and_inverse_mem_specialUnitaryGroup hj).2
  refine ⟨g, g', fun h => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 : g x * g' x = g' x * g x := congrArg (fun k : GaugeTransformation I M _ => k x) h
  rw [hg, hg'] at h1
  have h2 := (su2Mat_commute_iff 1 0 0 0 1 0).1 h1
  norm_num at h2

end Group

/-! ### Constant gauge transformations -/

section Constant

/-- Property. The gauge transformations with the same value at all points are the constant ones. -/
theorem forall_apply_eq_iff [Nonempty M] (g : GaugeTransformation I M G) :
    (∀ x y, g x = g y) ↔ ∃ (a : 𝔸ˣ) (ha : (a : 𝔸) ∈ G) (ha' : (↑a⁻¹ : 𝔸) ∈ G),
      g = constantGauge I M a ha ha' := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty M›
    refine ⟨(g.isUnit' x₀).unit, g.mem' x₀, ?_, gaugeTransformation_ext _ _ fun x => h x x₀⟩
    have h1 := g.inverse_mem' x₀
    rwa [show g.toFun x₀ = ((g.isUnit' x₀).unit : 𝔸) from rfl, Ring.inverse_unit] at h1
  · rintro ⟨a, ha, ha', rfl⟩ x y
    rfl

/-- Property. Constant gauge transformations multiply as the elements of the group. -/
theorem constantGauge_mul [CompleteSpace 𝔸] (a b : 𝔸ˣ) (ha : (a : 𝔸) ∈ G)
    (ha' : (↑a⁻¹ : 𝔸) ∈ G) (hb : (b : 𝔸) ∈ G) (hb' : (↑b⁻¹ : 𝔸) ∈ G) (hab : (↑(a * b) : 𝔸) ∈ G)
    (hab' : (↑(a * b)⁻¹ : 𝔸) ∈ G) :
    constantGauge I M (a * b) hab hab' = constantGauge I M a ha ha' * constantGauge I M b hb hb' :=
  gaugeTransformation_ext _ _ fun _ => Units.val_mul a b

/-- Property. The constant gauge transformation `a` acts on connections by conjugation: it carries
`A` to `a⁻¹ A a`. -/
theorem carries_constantGauge_iff (a : 𝔸ˣ) (ha : (a : 𝔸) ∈ G) (ha' : (↑a⁻¹ : 𝔸) ∈ G)
    (A A' : Connection I M G) :
    (constantGauge I M a ha ha').Carries A A' ↔
      ∀ (x : M) (v : TangentSpace I x), A' x ![v] = ↑a⁻¹ * A x ![v] * a := by
  rw [carries_const_iff (a := (a : 𝔸)) _ (fun _ => rfl), Ring.inverse_unit]

/-- Example. For `SU(2)` the centre `{1, -1}` acts trivially: the constant gauge transformation
`-1` fixes every connection. -/
theorem carries_constantGauge_neg_one (h : (↑(-1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ)
    (h' : (↑(-1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) ∈
      specialUnitaryGroup (Fin 2) ℂ) (A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)) :
    (constantGauge I M (-1) h h').Carries A A := by
  rw [carries_constantGauge_iff]
  intro x v
  simp

end Constant

/-! ### Extension of the structure group -/

section Extension

/-- Property. The extension of gauge transformations is an injective homomorphism of groups. -/
theorem extendGauge_mul_and_injective [CompleteSpace 𝔸] (h : G ≤ G') :
    (∀ g g' : GaugeTransformation I M G,
      extendGauge h (g * g') = extendGauge h g * extendGauge h g') ∧
    Function.Injective (extendGauge h : GaugeTransformation I M G → GaugeTransformation I M G') :=
  ⟨fun _ _ => rfl, fun g g' hg => gaugeTransformation_ext g g' fun x =>
    congrArg (fun k : GaugeTransformation I M G' => k x) hg⟩

/-- Property. The extension to a larger structure group is compatible with the action of gauge
transformations on connections. -/
theorem carries_extend_iff (h : G ≤ G') (g : GaugeTransformation I M G) (A A' : Connection I M G) :
    (extendGauge h g).Carries (extendConnection h A) (extendConnection h A') ↔ g.Carries A A' :=
  Iff.rfl

/-- Property. A connection and its extension have the same curvature; they are flat together. -/
theorem curvature_extendConnection (h : G ≤ G') (A : Connection I M G) :
    (extendConnection h A).curvature = A.curvature ∧ ((extendConnection h A).IsFlat ↔ A.IsFlat) :=
  ⟨rfl, Iff.rfl⟩

/-- Property. The extended connections are those whose values lie in the Lie algebra of the smaller
group. -/
theorem exists_extendConnection_eq_iff (h : G ≤ G') (A' : Connection I M G') :
    (∃ A : Connection I M G, extendConnection h A = A') ↔
      ∀ (x : M) (v : TangentSpace I x), A' x ![v] ∈ lieAlgebra G := by
  constructor
  · rintro ⟨A, rfl⟩ x v
    exact A.mem_lieAlgebra' x ![v]
  · intro hA
    refine ⟨⟨A'.toFun, A'.smooth', fun x v => ?_⟩, rfl⟩
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv]
    exact hA x (v 0)

/-- Example. Connections that are not gauge equivalent can have gauge equivalent extensions.  Let
`T` be the group of the diagonal matrices in `SU(2)`, the elements that commute with `diag(i, -i)`,
and `A = x diag(i, -i) dy` on the plane.  The `T`-connections `A` and `-A` have different
curvature and are not gauge equivalent; the constant gauge transformation `j` of `SU(2)` carries
the extension of the one to that of the other. -/
theorem exists_gaugeEquivalent_extendConnection :
    ∃ (T : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) (h : T ≤ specialUnitaryGroup (Fin 2) ℂ)
      (A A' : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) T),
      (∀ U, U ∈ T ↔ U ∈ specialUnitaryGroup (Fin 2) ℂ ∧
        !![Complex.I, 0; 0, -Complex.I] * U = U * !![Complex.I, 0; 0, -Complex.I]) ∧
      (∀ p v : ℝ × ℝ, A p ![v] = (p.1 * v.2) • !![Complex.I, 0; 0, -Complex.I]) ∧
      (∀ p v : ℝ × ℝ, A' p ![v] = -A p ![v]) ∧
      ¬ GaugeEquivalent A A' ∧ GaugeEquivalent (extendConnection h A) (extendConnection h A') := by
  rw [← su2Mat_one_zero_zero]
  set i : Matrix (Fin 2) (Fin 2) ℂ := su2Mat 1 0 0 with hi
  have hmem : ∀ U, U ∈ specialUnitaryGroup (Fin 2) ℂ ⊓ Submonoid.centralizer {i} ↔
      U ∈ specialUnitaryGroup (Fin 2) ℂ ∧ i * U = U * i := fun U => by
    rw [Submonoid.mem_inf, Submonoid.mem_centralizer_iff]
    simp
  have hX : ∀ c : ℝ, c • i ∈
      lieAlgebra (specialUnitaryGroup (Fin 2) ℂ ⊓ Submonoid.centralizer {i}) := fun c t => by
    rw [hmem]
    refine ⟨smul_mem_lieAlgebra (su2Mat_mem_lieAlgebra 1 0 0) c t, ?_⟩
    rw [smul_smul]
    exact (((Commute.refl i).smul_right (t * c)).exp_right)
  have hi0 : i ≠ 0 := fun h => by
    have h1 := su2Mat_eq_zero_iff.1 h
    norm_num at h1
  obtain ⟨A, hA, -⟩ := ConnectionSanity.exists_connection_not_isFlat_fst_smul_dy (hX 1)
    (by rwa [one_smul])
  obtain ⟨A', hA', -⟩ := ConnectionSanity.exists_connection_not_isFlat_fst_smul_dy (hX (-1))
    (by rwa [neg_one_smul, neg_ne_zero])
  have hAA' : ∀ p v : ℝ × ℝ, A' p ![v] = -A p ![v] := fun p v => by
    rw [hA, hA', one_smul, neg_one_smul, smul_neg]
  refine ⟨_, inf_le_left, A, A', hmem, fun p v => by rw [hA, one_smul], hAA', ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have h1 := mul_curvature_of_carries hg 0 (1, 0) (0, 1)
    rw [ConnectionSanity.curvature_fst_smul_dy A hA,
      ConnectionSanity.curvature_fst_smul_dy A' hA'] at h1
    have h2 : i * g 0 = g 0 * i := ((hmem _).1 (g.mem' 0)).2
    have h3 : g 0 * -i = g 0 * i := by
      rw [← h2]
      simpa using h1
    have h4 : -i = i := (g.isUnit' 0).mul_left_cancel h3
    have h5 : (2 : ℝ) • i = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h4]
      exact neg_add_cancel i
    exact hi0 ((smul_eq_zero.1 h5).resolve_left two_ne_zero)
  · have hj : su2Mat 0 1 0 ∈ specialUnitaryGroup (Fin 2) ℂ :=
      su2Mat_mem_specialUnitaryGroup (by norm_num)
    obtain ⟨hu, hinv⟩ := isUnit_and_inverse_mem_specialUnitaryGroup hj
    obtain ⟨g, hg⟩ := exists_gaugeTransformation_const (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) hj hu hinv
    have hanti : i * su2Mat 0 1 0 = su2Mat 0 1 0 * -i := by
      rw [hi, su2Mat_one_zero_zero, su2Mat_zero_one_zero]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    have key : ∀ p v : ℝ × ℝ,
        A' p ![v] = Ring.inverse (su2Mat 0 1 0) * A p ![v] * su2Mat 0 1 0 := fun p v => by
      rw [hAA', hA, one_smul, mul_smul_comm, smul_mul_assoc, mul_assoc, hanti, ← mul_assoc,
        Ring.inverse_mul_cancel _ hu, one_mul, smul_neg]
    exact ⟨g, (carries_const_iff g hg _ _).2 key⟩

end Extension

end

end Published2.GaugeTheory.GaugeGroupSanity
