import Canon.Topology.AssociatedFrameBundle
import Canon.Lemmas.Topology.OrthonormalFrameBases
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Canon.Lemmas.Bordism.FlatFrames
import Canon.Topology.FiberBundle.Associated
import Canon.Geometry.Manifold.Bordism.HnStructure

/-!
# Tests for the orthonormal frame bundle of a Riemannian manifold and the associated bundle

The frame bundle, the first component. It is the bundle `Bundle.orthonormalFrameBundle` of the
tangent bundle of `X`. Its points over a point `x` are the orthonormal bases of the tangent
space at `x`, and the group acts on the right by change of basis, the `j`-th vector of the
frame `b · a` being `∑ i, a i j • b i`; the vectors of a frame are orthonormal for the metric of
`X` and every tangent vector is recovered from its inner products with them; the group acts
simply transitively on the fibres of the projection, the bundle is locally the product of `X`
with `O(n)`, and a map into it is continuous exactly when its base point and its frame
vectors, as points of the tangent bundle, are.

The associated bundle, the second component. Every point is a class `[p, g]`; the rule
`[p · h, g] = [p, ρ(h) g]` holds and identifies nothing more; the projection sends `[p, g]` to
the base point of `p`, and a matrix `a` acts on the right by `[p, g] · a = [p, g a]`; a point
of `P` over `x` identifies the fibre over `x` with `O(n)`; the class map is a quotient map;
the group acts simply transitively on the fibres of the projection, and the bundle is locally
the product of `X` with `O(n)`.

Examples. For flat space `ℝⁿ` the first component is `ℝⁿ × O(n)`, the columns of the matrix
being the vectors of the frame and the change of basis being right multiplication; the
standard frame `(e₁, e₂)` of the flat plane at `(1, 2)` is a point of it, which the quarter
turn changes to `(e₂, -e₁)`, while `2 e₁` is not the first vector of a frame. For the identity
of `O(n)` the second component gives the bundle `P` back, `[p, g]` being `p · g`; in
particular the bundle associated to the frame bundle is the frame bundle. For the trivial
homomorphism the second component is the product `X × O(n)`. For an injective homomorphism
the points `p` of `P` give distinct classes `[p, 1]`, and for the inclusion of the rotation
group the determinant of the second entry is a continuous function on the second component.
For the identity of `O(2)` and the quarter turn `q`, the class of `(p · q, 1)` is that of
`(p, q)` and not that of `(p, 1)`. Over flat space `ℝⁿ`, for the frame bundle of `ℝⁿ` itself
and the identity of `O(n)`, the second component is `ℝⁿ × O(n)`, the class `[p, g]` going to
the product of the matrix of the frame `p` with `g`.

The other forms of the library. The first component is the space of frames
`OrthonormalFrameBundle` of the tangent bundle, with its action `OrthonormalFrameBundle.smul`.
The bundles of `PrincipalBundle`, where the group acts on the right, are bundles of
`PrincipalBundleB` with the same total space, and for them the second component is the space
`PrincipalBundle.extendGroup` with its class map, projection and action.
-/

namespace Manifold

open Bundle
open scoped Manifold ContDiff

section Frames

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
  {H : Type*} [Group H] [TopologicalSpace H]
  (ρ : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (P : PrincipalBundleB H X)

/-- The first component is the bundle of orthonormal frames `Bundle.orthonormalFrameBundle` of
the tangent bundle of `X`. -/
theorem frameAndAssociatedBundle.fst_eq :
    (frameAndAssociatedBundle n X ρ P).1 =
      orthonormalFrameBundle n (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
  rfl

/-- The points of the total space of the first component over a point `x` of `X` are the
orthonormal bases of the tangent space at `x`: a bijection from the pairs of a point `x` and
an orthonormal basis `b` of `T_x X`, over `X`, sends `⟨x, b⟩` to the frame whose vectors are
those of `b`. The group acts on the right by change of basis: the `j`-th vector of the frame
`⟨x, b⟩ · a = a⁻¹ • ⟨x, b⟩` is `∑ i, a i j • b i`. -/
theorem frameAndAssociatedBundle.exists_equiv_orthonormalBases :
    ∃ e : (Σ x : X, OrthonormalBasis (Fin n) ℝ
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)) ≃
        (frameAndAssociatedBundle n X ρ P).1.TotalSpace,
      (∀ q, (frameAndAssociatedBundle n X ρ P).1.proj (e q) = q.1) ∧
      (∀ q i, (⟨(e q).proj, (e q).basis i⟩ :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X) = ⟨q.1, q.2 i⟩) ∧
      ∀ (a : Matrix.orthogonalGroup (Fin n) ℝ) q j,
        (⟨(a⁻¹ • e q).proj, (a⁻¹ • e q).basis j⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X) =
          ⟨q.1, ∑ i, (a : Matrix (Fin n) (Fin n) ℝ) i j • q.2 i⟩ := by
  refine ⟨⟨fun q => OrthonormalFrameB.mk q.1 q.2, fun p => ⟨p.proj, p.basis⟩, ?_, ?_⟩,
    fun _ => rfl, fun _ _ => rfl, ?_⟩
  · rintro ⟨x, b⟩
    rfl
  · rintro ⟨x, b⟩
    rfl
  · rintro a ⟨x, b⟩ j
    exact congrArg (TotalSpace.mk x) (rotateBasis_apply a⁻¹ b j)

/-- The vectors of a point of the first component are orthonormal for the Riemannian metric
of `X`. -/
theorem frameAndAssociatedBundle.inner_basis
    (p : (frameAndAssociatedBundle n X ρ P).1.TotalSpace) (i j : Fin n) :
    inner ℝ (p.basis i) (p.basis j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp p.basis.orthonormal i j

/-- Every tangent vector at the base point of a frame is the combination of the vectors of
the frame whose coefficients are its inner products with them. -/
theorem frameAndAssociatedBundle.sum_inner_smul_basis
    (p : (frameAndAssociatedBundle n X ρ P).1.TotalSpace)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p.proj) :
    ∑ i, inner ℝ (p.basis i) v • p.basis i = v :=
  p.basis.sum_repr' v

/-- Two frames lie over the same point of `X` exactly when one orthogonal matrix, and only
one, moves the first to the second: the fibres of the projection of the first component are
the orbits of `O(n)`, which acts freely. -/
theorem frameAndAssociatedBundle.fst_proj_eq_iff
    (p q : (frameAndAssociatedBundle n X ρ P).1.TotalSpace) :
    (frameAndAssociatedBundle n X ρ P).1.proj p = (frameAndAssociatedBundle n X ρ P).1.proj q ↔
      ∃! g : Matrix.orthogonalGroup (Fin n) ℝ, g • p = q := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (frameAndAssociatedBundle n X ρ P).1.isPrincipalBundle.apply_eq_iff.mp h
    exact ⟨g, hg, fun g' hg' => OrthonormalFrameB.smul_left_injective p (hg'.trans hg.symm)⟩
  · rintro ⟨g, hg, -⟩
    exact (frameAndAssociatedBundle n X ρ P).1.isPrincipalBundle.apply_eq_iff.mpr ⟨g, hg⟩

/-- The first component is locally the product of `X` with `O(n)`: every point of `X` lies in
the domain of a local trivialisation of the projection that carries the action on frames to
left multiplication on the second factor. -/
theorem frameAndAssociatedBundle.fst_exists_trivialization (x₀ : X) :
    ∃ e : Trivialization (Matrix.orthogonalGroup (Fin n) ℝ)
        (frameAndAssociatedBundle n X ρ P).1.proj,
      x₀ ∈ e.baseSet ∧ ∀ p ∈ e.source, ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
        g • p ∈ e.source ∧ e (g • p) = ((e p).1, g * (e p).2) :=
  (frameAndAssociatedBundle n X ρ P).1.isPrincipalBundle.exists_leftChart x₀

/-- A map into the total space of the first component is continuous exactly when its base
point and each of its frame vectors, as points of the tangent bundle of `X`, are
continuous. -/
theorem frameAndAssociatedBundle.fst_continuous_iff {Y : Type*} [TopologicalSpace Y]
    (f : Y → (frameAndAssociatedBundle n X ρ P).1.TotalSpace) :
    Continuous f ↔ Continuous (fun y => (f y).proj) ∧
      ∀ i, Continuous (fun y =>
        (⟨(f y).proj, (f y).basis i⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X)) := by
  have key : Continuous f ↔ Continuous (fun y => ((f y).proj, fun i =>
      (⟨(f y).proj, (f y).basis i⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X))) :=
    (OrthonormalFrameB.isInducing_toProd (n := n)
      (E := fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)).continuous_iff
  rw [key]
  constructor
  · intro h
    exact ⟨continuous_fst.comp h, fun i => (continuous_apply i).comp (continuous_snd.comp h)⟩
  · rintro ⟨h₁, h₂⟩
    exact h₁.prodMk (continuous_pi h₂)

end Frames

section Relation

variable {H K X : Type*} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] (ρ : H →ₜ* K) (P : PrincipalBundleB H X)

/-- The relation of the rule `[p · h, k] = [p, ρ(h) k]` is an equivalence relation on the
pairs. -/
theorem frameAndAssociatedBundle.equivalence_mixingRel :
    Equivalence (frameAndAssociatedBundle.MixingRel ρ P) where
  refl a := ⟨1, by rw [one_smul, map_one, one_mul]⟩
  symm := by
    rintro a b ⟨h, rfl⟩
    exact ⟨h⁻¹, by rw [inv_smul_smul, map_inv, inv_mul_cancel_left]⟩
  trans := by
    rintro a b c ⟨h, rfl⟩ ⟨h', rfl⟩
    exact ⟨h' * h, by rw [mul_smul, map_mul, mul_assoc]⟩

end Relation

section Associated

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
  {H : Type*} [Group H] [TopologicalSpace H]
  (ρ : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (P : PrincipalBundleB H X)

/-- Every point of the total space of the second component is the class `[p, g]` of a pair of
a point `p` of `P` and a matrix `g`. -/
theorem frameAndAssociatedBundle.mk_surjective :
    Function.Surjective (frameAndAssociatedBundle.mk n X ρ P) :=
  fun z => Quot.inductionOn z fun a => ⟨a, rfl⟩

/-- The rule of the second component: `[p · h, g] = [p, ρ(h) g]` for every point `p` of `P`,
matrix `g` and element `h` of `H`, where `p · h` is `h⁻¹ • p`. -/
theorem frameAndAssociatedBundle.mk_smul_inv (p : P.TotalSpace)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (h : H) :
    frameAndAssociatedBundle.mk n X ρ P (h⁻¹ • p, g) =
      frameAndAssociatedBundle.mk n X ρ P (p, ρ h * g) :=
  Quot.sound ⟨h, by rw [smul_inv_smul]⟩

/-- The rule identifies nothing more: the classes `[p, g]` and `[p', g']` are equal exactly
when `p = p' · h` and `g' = ρ(h) g` for some element `h` of `H`. -/
theorem frameAndAssociatedBundle.mk_eq_mk_iff (p p' : P.TotalSpace)
    (g g' : Matrix.orthogonalGroup (Fin n) ℝ) :
    frameAndAssociatedBundle.mk n X ρ P (p, g) = frameAndAssociatedBundle.mk n X ρ P (p', g') ↔
      ∃ h : H, p = h⁻¹ • p' ∧ g' = ρ h * g := by
  have key : frameAndAssociatedBundle.mk n X ρ P (p, g) =
      frameAndAssociatedBundle.mk n X ρ P (p', g') ↔
      frameAndAssociatedBundle.MixingRel ρ P (p, g) (p', g') :=
    Quot.eq.trans (frameAndAssociatedBundle.equivalence_mixingRel ρ P).eqvGen_iff
  rw [key]
  constructor
  · rintro ⟨h, hh⟩
    have h1 : p' = h • p := (Prod.ext_iff.mp hh).1
    exact ⟨h, by rw [h1, inv_smul_smul], (Prod.ext_iff.mp hh).2⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h, by rw [smul_inv_smul]⟩

/-- The projection of the second component sends the class `[p, g]` to the base point of
`p`. -/
theorem frameAndAssociatedBundle.snd_proj_mk (p : P.TotalSpace)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    (frameAndAssociatedBundle n X ρ P).2.proj (frameAndAssociatedBundle.mk n X ρ P (p, g)) =
      P.proj p :=
  rfl

/-- The group acts on the right of the second component through the second entry:
`[p, g] · a = [p, g a]`, where `z · a` is `a⁻¹ • z`. -/
theorem frameAndAssociatedBundle.inv_smul_mk (a : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : P.TotalSpace) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    a⁻¹ • frameAndAssociatedBundle.mk n X ρ P (p, g) =
      frameAndAssociatedBundle.mk n X ρ P (p, g * a) := by
  change frameAndAssociatedBundle.AssociatedSpace.mk ρ P (p, g * a⁻¹⁻¹) = _
  rw [inv_inv]
  rfl

/-- A point `p₀` of `P` over `x` identifies the fibre of the second component over `x` with
`O(n)`: every class over `x` is `[p₀, g]` for exactly one matrix `g`. -/
theorem frameAndAssociatedBundle.existsUnique_mk_eq (p₀ : P.TotalSpace)
    (z : (frameAndAssociatedBundle n X ρ P).2.TotalSpace)
    (hz : (frameAndAssociatedBundle n X ρ P).2.proj z = P.proj p₀) :
    ∃! g : Matrix.orthogonalGroup (Fin n) ℝ, frameAndAssociatedBundle.mk n X ρ P (p₀, g) = z := by
  obtain ⟨⟨p, g⟩, rfl⟩ := frameAndAssociatedBundle.mk_surjective ρ P z
  have hp : P.proj p₀ = P.proj p := hz.symm
  obtain ⟨h, rfl⟩ := P.isPrincipalBundle.apply_eq_iff.mp hp
  refine ⟨ρ h⁻¹ * g, ?_, ?_⟩
  · have h1 := frameAndAssociatedBundle.mk_smul_inv ρ P p₀ g h⁻¹
    rw [inv_inv] at h1
    exact h1.symm
  · intro g' hg'
    obtain ⟨k, hk1, hk2⟩ := (frameAndAssociatedBundle.mk_eq_mk_iff ρ P _ _ _ _).mp hg'
    have h2 : (k⁻¹ * h) • p₀ = p₀ := by rw [mul_smul]; exact hk1.symm
    have h3 : h = k := by
      have h4 := P.isPrincipalBundle.eq_one_of_smul_eq h2
      rw [inv_mul_eq_one] at h4
      exact h4.symm
    rw [hk2, h3, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- The total space of the second component carries the quotient topology of the product of
the total space of `P` with `O(n)`: the class map is a quotient map. -/
theorem frameAndAssociatedBundle.isQuotientMap_mk :
    Topology.IsQuotientMap (frameAndAssociatedBundle.mk n X ρ P) :=
  isQuotientMap_quot_mk

/-- Two points of the second component lie over the same point of `X` exactly when one
orthogonal matrix, and only one, moves the first to the second. -/
theorem frameAndAssociatedBundle.snd_proj_eq_iff
    (z z' : (frameAndAssociatedBundle n X ρ P).2.TotalSpace) :
    (frameAndAssociatedBundle n X ρ P).2.proj z = (frameAndAssociatedBundle n X ρ P).2.proj z' ↔
      ∃! a : Matrix.orthogonalGroup (Fin n) ℝ, a • z = z' := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (frameAndAssociatedBundle n X ρ P).2.isPrincipalBundle.apply_eq_iff.mp h
    refine ⟨a, ha, fun a' ha' => ?_⟩
    have h1 : (a⁻¹ * a') • z = z := by rw [mul_smul, ha', ← ha, inv_smul_smul]
    have h2 := (frameAndAssociatedBundle n X ρ P).2.isPrincipalBundle.eq_one_of_smul_eq h1
    rw [inv_mul_eq_one] at h2
    exact h2.symm
  · rintro ⟨a, ha, -⟩
    exact (frameAndAssociatedBundle n X ρ P).2.isPrincipalBundle.apply_eq_iff.mpr ⟨a, ha⟩

/-- The second component is locally the product of `X` with `O(n)`: every point of `X` lies
in the domain of a local trivialisation of the projection that carries the action to left
multiplication on the second factor. -/
theorem frameAndAssociatedBundle.snd_exists_trivialization (x₀ : X) :
    ∃ e : Trivialization (Matrix.orthogonalGroup (Fin n) ℝ)
        (frameAndAssociatedBundle n X ρ P).2.proj,
      x₀ ∈ e.baseSet ∧ ∀ z ∈ e.source, ∀ a : Matrix.orthogonalGroup (Fin n) ℝ,
        a • z ∈ e.source ∧ e (a • z) = ((e z).1, a * (e z).2) :=
  (frameAndAssociatedBundle n X ρ P).2.isPrincipalBundle.exists_leftChart x₀

/-- For the identity of `O(n)` the second component gives the bundle back: for a principal
`O(n)`-bundle `P`, sending the class `[p, g]` to `p · g = g⁻¹ • p` is a homeomorphism from the
total space of the second component onto that of `P`, over `X` and compatible with the
actions. -/
theorem frameAndAssociatedBundle.exists_homeomorph_of_id
    (P : PrincipalBundleB (Matrix.orthogonalGroup (Fin n) ℝ) X) :
    ∃ e : (frameAndAssociatedBundle n X (ContinuousMonoidHom.id _) P).2.TotalSpace ≃ₜ
        P.TotalSpace,
      (∀ p g, e (frameAndAssociatedBundle.mk n X (ContinuousMonoidHom.id _) P (p, g)) =
        g⁻¹ • p) ∧
      (∀ z, P.proj (e z) = (frameAndAssociatedBundle n X (ContinuousMonoidHom.id _) P).2.proj z) ∧
      ∀ (a : Matrix.orthogonalGroup (Fin n) ℝ) z, e (a • z) = a • e z := by
  refine ⟨
    { toFun := Quot.lift (fun a : P.TotalSpace × Matrix.orthogonalGroup (Fin n) ℝ =>
        a.2⁻¹ • a.1) ?_
      invFun := fun p => frameAndAssociatedBundle.mk n X (ContinuousMonoidHom.id _) P (p, 1)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun _ _ => rfl, ?_, ?_⟩
  · rintro a b ⟨h, rfl⟩
    change a.2⁻¹ • a.1 = (h * a.2)⁻¹ • h • a.1
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
  · rintro ⟨p, g⟩
    refine (frameAndAssociatedBundle.mk_smul_inv (ContinuousMonoidHom.id _) P p 1 g).trans ?_
    change frameAndAssociatedBundle.mk n X (ContinuousMonoidHom.id _) P (p, g * 1) = _
    rw [mul_one]
    rfl
  · intro p
    change (1 : Matrix.orthogonalGroup (Fin n) ℝ)⁻¹ • p = p
    rw [inv_one, one_smul]
  · exact continuous_quot_lift _ (continuous_snd.inv.smul continuous_fst)
  · exact continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
  · rintro ⟨p, g⟩
    exact P.isPrincipalBundle.map_smul g⁻¹ p
  · rintro a ⟨p, g⟩
    change (g * a⁻¹)⁻¹ • p = a • g⁻¹ • p
    rw [mul_inv_rev, inv_inv, mul_smul]

/-- For the trivial homomorphism the second component is the product of `X` with `O(n)`:
sending the class `[p, g]` to the pair of the base point of `p` and `g` is a homeomorphism
from its total space onto `X × O(n)`, over `X`, under which the right action of a matrix is
right multiplication on the second factor. -/
theorem frameAndAssociatedBundle.exists_homeomorph_of_one :
    ∃ e : (frameAndAssociatedBundle n X
          (1 : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) P).2.TotalSpace ≃ₜ
        X × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ p g, e (frameAndAssociatedBundle.mk n X 1 P (p, g)) = (P.proj p, g)) ∧
      (∀ z, (e z).1 = (frameAndAssociatedBundle n X
        (1 : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) P).2.proj z) ∧
      ∀ (a : Matrix.orthogonalGroup (Fin n) ℝ) z, e (a⁻¹ • z) = ((e z).1, (e z).2 * a) := by
  classical
  have hsurj := P.isPrincipalBundle.surjective
  have hkey : ∀ (p : P.TotalSpace) (g : Matrix.orthogonalGroup (Fin n) ℝ),
      frameAndAssociatedBundle.mk n X (1 : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) P
        ((hsurj (P.proj p)).choose, g) = frameAndAssociatedBundle.mk n X 1 P (p, g) := by
    intro p g
    obtain ⟨h, hh⟩ := P.isPrincipalBundle.apply_eq_iff.mp (hsurj (P.proj p)).choose_spec.symm
    rw [← hh]
    exact (Quot.sound ⟨h, by rw [ContinuousMonoidHom.coe_one, Pi.one_apply, one_mul]⟩).symm
  refine ⟨
    { toFun := Quot.lift (fun a : P.TotalSpace × Matrix.orthogonalGroup (Fin n) ℝ =>
        (P.proj a.1, a.2)) ?_
      invFun := fun y => frameAndAssociatedBundle.mk n X 1 P ((hsurj y.1).choose, y.2)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun _ _ => rfl, ?_, ?_⟩
  · rintro a b ⟨h, rfl⟩
    change (P.proj a.1, a.2) = (P.proj (h • a.1), (1 : H →ₜ* _) h * a.2)
    rw [P.isPrincipalBundle.map_smul, ContinuousMonoidHom.coe_one, Pi.one_apply, one_mul]
  · rintro ⟨p, g⟩
    exact hkey p g
  · rintro ⟨x, g⟩
    exact Prod.ext (hsurj x).choose_spec rfl
  · exact continuous_quot_lift _
      ((P.isPrincipalBundle.continuous.comp continuous_fst).prodMk continuous_snd)
  · have hq : Topology.IsQuotientMap (Prod.map P.proj
        (id : Matrix.orthogonalGroup (Fin n) ℝ → Matrix.orthogonalGroup (Fin n) ℝ)) :=
      (P.isPrincipalBundle.isOpenQuotientMap.prodMap IsOpenQuotientMap.id).isQuotientMap
    rw [hq.continuous_iff]
    have heq : (fun y : X × Matrix.orthogonalGroup (Fin n) ℝ =>
        frameAndAssociatedBundle.mk n X (1 : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) P
          ((hsurj y.1).choose, y.2)) ∘ Prod.map P.proj id =
        frameAndAssociatedBundle.mk n X 1 P := funext fun a => hkey a.1 a.2
    rw [heq]
    exact continuous_quot_mk
  · rintro ⟨p, g⟩
    rfl
  · rintro a ⟨p, g⟩
    change (P.proj p, g * a⁻¹⁻¹) = (P.proj p, g * a)
    rw [inv_inv]

/-- For an injective homomorphism the bundle `P` lies in the second component: sending a point
`p` of `P` to the class `[p, 1]` is injective. -/
theorem frameAndAssociatedBundle.mk_one_injective (hρ : Function.Injective ρ) :
    Function.Injective (fun p : P.TotalSpace => frameAndAssociatedBundle.mk n X ρ P (p, 1)) := by
  intro p p' hpp
  obtain ⟨h, hh1, hh2⟩ := (frameAndAssociatedBundle.mk_eq_mk_iff ρ P _ _ _ _).mp hpp
  rw [mul_one] at hh2
  have h1 : h = 1 := hρ (hh2.symm.trans (map_one ρ).symm)
  rw [hh1, h1, inv_one, one_smul]

/-- For the inclusion of the rotation group `SO(n)` in `O(n)`, a homomorphism that is neither
trivial nor onto, the determinant of the second entry is a continuous function on the second
component: the class `[p, g]` is sent to the determinant of `g`. -/
theorem frameAndAssociatedBundle.exists_continuous_det
    (P : PrincipalBundleB (Matrix.specialOrthogonalGroup (Fin n) ℝ) X) :
    ∃ d : (frameAndAssociatedBundle n X
        (FlatFrame.specialOrthogonalInclusion n) P).2.TotalSpace → ℝ,
      Continuous d ∧ ∀ p g,
        d (frameAndAssociatedBundle.mk n X (FlatFrame.specialOrthogonalInclusion n) P (p, g)) =
          (g : Matrix (Fin n) (Fin n) ℝ).det := by
  refine ⟨Quot.lift (fun a : P.TotalSpace × Matrix.orthogonalGroup (Fin n) ℝ =>
    (a.2 : Matrix (Fin n) (Fin n) ℝ).det) ?_, ?_, fun _ _ => rfl⟩
  · rintro a b ⟨h, rfl⟩
    change (a.2 : Matrix (Fin n) (Fin n) ℝ).det =
      ((FlatFrame.specialOrthogonalInclusion n h : Matrix (Fin n) (Fin n) ℝ) *
        (a.2 : Matrix (Fin n) (Fin n) ℝ)).det
    rw [Matrix.det_mul, FlatFrame.coe_specialOrthogonalInclusion]
    have hdet : (h : Matrix (Fin n) (Fin n) ℝ).det = 1 :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp h.2).2
    rw [hdet, one_mul]
  · exact continuous_quot_lift _ (continuous_subtype_val.comp continuous_snd).matrix_det

/-- The bundle associated through the identity of `O(n)` to the first component, the frame
bundle of `X`, is that frame bundle again: the total spaces are homeomorphic over `X`,
compatibly with the actions. -/
theorem frameAndAssociatedBundle.exists_homeomorph_snd_fst :
    ∃ e : (frameAndAssociatedBundle n X (ContinuousMonoidHom.id _)
          (frameAndAssociatedBundle n X ρ P).1).2.TotalSpace ≃ₜ
        (frameAndAssociatedBundle n X ρ P).1.TotalSpace,
      (∀ z, (frameAndAssociatedBundle n X ρ P).1.proj (e z) =
        (frameAndAssociatedBundle n X (ContinuousMonoidHom.id _)
          (frameAndAssociatedBundle n X ρ P).1).2.proj z) ∧
      ∀ (a : Matrix.orthogonalGroup (Fin n) ℝ) z, e (a • z) = a • e z := by
  obtain ⟨e, -, h2, h3⟩ :=
    frameAndAssociatedBundle.exists_homeomorph_of_id (frameAndAssociatedBundle n X ρ P).1
  exact ⟨e, h2, h3⟩

end Associated

section Flat

attribute [local instance] FlatFrame.isContinuousRiemannianBundle

variable {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]

/-- For flat space `ℝⁿ` the first component is the product `ℝⁿ × O(n)`: sending a frame at `x`
to the pair of `x` and the matrix whose columns are the vectors of the frame is a
homeomorphism from the total space onto `ℝⁿ × O(n)`, over `ℝⁿ`, under which the change of
basis by a matrix `a` is right multiplication by `a` on the second factor. -/
theorem frameAndAssociatedBundle.exists_homeomorph_flat
    (ρ : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (P : PrincipalBundleB H (EuclideanSpace ℝ (Fin n))) :
    ∃ e : (frameAndAssociatedBundle n (EuclideanSpace ℝ (Fin n)) ρ P).1.TotalSpace ≃ₜ
        EuclideanSpace ℝ (Fin n) × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ p, (e p).1 = (frameAndAssociatedBundle n (EuclideanSpace ℝ (Fin n)) ρ P).1.proj p) ∧
      (∀ p i j, ((e p).2 : Matrix (Fin n) (Fin n) ℝ) i j = WithLp.ofLp (p.basis j) i) ∧
      ∀ (a : Matrix.orthogonalGroup (Fin n) ℝ) p, e (a⁻¹ • p) = ((e p).1, (e p).2 * a) := by
  refine ⟨
    { toFun := fun p => (p.proj, FlatFrame.toMatrix p.basis)
      invFun := fun q => OrthonormalFrameB.mk q.1 (FlatFrame.ofMatrix q.1 q.2)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  · rintro ⟨x, b⟩
    exact congrArg (OrthonormalFrameB.mk x) (FlatFrame.ofMatrix_toMatrix b)
  · rintro ⟨x, A⟩
    exact Prod.ext rfl (FlatFrame.toMatrix_ofMatrix x A)
  · have h : Continuous fun p : OrthonormalFrameB n
        (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) =>
        (p.proj, fun i => (⟨p.proj, p.basis i⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) :=
      OrthonormalFrameB.isInducing_toProd.continuous
    exact (continuous_fst.comp h).prodMk
      ((FlatFrame.continuous_matrix_of_tangent.comp (continuous_snd.comp h)).subtype_mk _)
  · exact OrthonormalFrameB.isInducing_toProd.continuous_iff.mpr FlatFrame.continuous_frames
  · rintro a ⟨x, b⟩
    refine Prod.ext rfl (Subtype.ext (Matrix.ext fun k j => ?_))
    change WithLp.ofLp (rotateBasis a⁻¹ b j) k =
      ((FlatFrame.toMatrix b : Matrix (Fin n) (Fin n) ℝ) * (a : Matrix (Fin n) (Fin n) ℝ)) k j
    rw [rotateBasis_apply, Matrix.mul_apply]
    change (∑ i, (a : Matrix (Fin n) (Fin n) ℝ) i j •
      (show EuclideanSpace ℝ (Fin n) from b i)) k = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The source's example: the standard frame `(e₁, e₂)` of the flat plane at the point
`(1, 2)` is a point of the first component over `(1, 2)`, the only one with these vectors, and
the change of basis by the quarter turn makes it the frame `(e₂, -e₁)`. -/
theorem frameAndAssociatedBundle.existsUnique_standard_frame
    (ρ : H →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ)
    (P : PrincipalBundleB H (EuclideanSpace ℝ (Fin 2))) :
    ∃! p : (frameAndAssociatedBundle 2 (EuclideanSpace ℝ (Fin 2)) ρ P).1.TotalSpace,
      (frameAndAssociatedBundle 2 (EuclideanSpace ℝ (Fin 2)) ρ P).1.proj p = !₂[1, 2] ∧
      WithLp.ofLp (p.basis 0) = ![1, 0] ∧ WithLp.ofLp (p.basis 1) = ![0, 1] := by
  obtain ⟨e, he1, he2, -⟩ := frameAndAssociatedBundle.exists_homeomorph_flat ρ P
  refine ⟨e.symm (!₂[1, 2], 1), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← he1, e.apply_symm_apply]
  · funext i
    rw [← he2, e.apply_symm_apply]
    fin_cases i <;> simp
  · funext i
    rw [← he2, e.apply_symm_apply]
    fin_cases i <;> simp
  · rintro p ⟨hp1, hp2, hp3⟩
    refine e.injective ?_
    rw [e.apply_symm_apply]
    refine Prod.ext ((he1 p).trans hp1) (Subtype.ext (Matrix.ext fun i j => ?_))
    rw [he2]
    fin_cases j
    · exact (congrFun hp2 i).trans (by fin_cases i <;> simp)
    · exact (congrFun hp3 i).trans (by fin_cases i <;> simp)

/-- The change of basis by the quarter turn `!![0, -1; 1, 0]` sends a frame `(b₀, b₁)` of
the flat plane to the frame `(b₁, -b₀)`. -/
theorem frameAndAssociatedBundle.quarterTurn_inv_smul_basis
    (ρ : H →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ)
    (P : PrincipalBundleB H (EuclideanSpace ℝ (Fin 2)))
    (p : (frameAndAssociatedBundle 2 (EuclideanSpace ℝ (Fin 2)) ρ P).1.TotalSpace) :
    (FlatFrame.quarterTurn⁻¹ • p).basis 0 = p.basis 1 ∧
      (FlatFrame.quarterTurn⁻¹ • p).basis 1 = -p.basis 0 := by
  have key : ∀ j, (FlatFrame.quarterTurn⁻¹ • p).basis j =
      ∑ i, (FlatFrame.quarterTurn : Matrix (Fin 2) (Fin 2) ℝ) i j • p.basis i :=
    fun j => rotateBasis_apply FlatFrame.quarterTurn⁻¹ p.basis j
  constructor
  · rw [key, Fin.sum_univ_two, FlatFrame.coe_quarterTurn]
    change (0 : ℝ) • p.basis 0 + (1 : ℝ) • p.basis 1 = p.basis 1
    rw [zero_smul, one_smul, zero_add]
  · rw [key, Fin.sum_univ_two, FlatFrame.coe_quarterTurn]
    change (-1 : ℝ) • p.basis 0 + (0 : ℝ) • p.basis 1 = -p.basis 0
    rw [zero_smul, add_zero, neg_one_smul]

/-- A vector of length two is not a vector of a frame: no point of the first component over
the flat plane has `2 e₁` as its first vector. -/
theorem frameAndAssociatedBundle.not_exists_basis_zero_eq
    (ρ : H →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ)
    (P : PrincipalBundleB H (EuclideanSpace ℝ (Fin 2))) :
    ¬ ∃ p : (frameAndAssociatedBundle 2 (EuclideanSpace ℝ (Fin 2)) ρ P).1.TotalSpace,
      WithLp.ofLp (p.basis 0) = ![2, 0] := by
  rintro ⟨p, hp⟩
  have h := orthonormal_iff_ite.mp p.basis.orthonormal 0 0
  rw [FlatFrame.inner_tangent, Fin.sum_univ_two, hp] at h
  norm_num at h

/-- For flat space `ℝⁿ`, the frame bundle of `ℝⁿ` itself and the identity of `O(n)`, the second
component is the product `ℝⁿ × O(n)`: there is a homeomorphism from its total space onto
`ℝⁿ × O(n)` that sends the class `[p, g]` of a frame `p` at `x` and a matrix `g` to the pair of
`x` and the product `A g`, where the columns of `A` are the vectors of `p`, and under which a
matrix `a` acts by right multiplication on the second factor. -/
theorem frameAndAssociatedBundle.exists_homeomorph_flat_frames :
    ∃ e : (frameAndAssociatedBundle n (EuclideanSpace ℝ (Fin n)) (ContinuousMonoidHom.id _)
          (orthonormalFrameBundle n (fun x : EuclideanSpace ℝ (Fin n) =>
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))).2.TotalSpace ≃ₜ
        EuclideanSpace ℝ (Fin n) × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ (p : OrthonormalFrameB n (fun x : EuclideanSpace ℝ (Fin n) =>
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
          (g : Matrix.orthogonalGroup (Fin n) ℝ),
        (e (frameAndAssociatedBundle.mk n (EuclideanSpace ℝ (Fin n)) (ContinuousMonoidHom.id _)
          (orthonormalFrameBundle n (fun x : EuclideanSpace ℝ (Fin n) =>
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)) (p, g))).1 = p.proj ∧
        ∀ i j, ((e (frameAndAssociatedBundle.mk n (EuclideanSpace ℝ (Fin n))
          (ContinuousMonoidHom.id _)
          (orthonormalFrameBundle n (fun x : EuclideanSpace ℝ (Fin n) =>
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)) (p, g))).2 :
              Matrix (Fin n) (Fin n) ℝ) i j =
          ∑ k, WithLp.ofLp (p.basis k) i * (g : Matrix (Fin n) (Fin n) ℝ) k j) ∧
      ∀ (a : Matrix.orthogonalGroup (Fin n) ℝ) z, e (a⁻¹ • z) = ((e z).1, (e z).2 * a) := by
  obtain ⟨e₁, h1, -, h1'⟩ := frameAndAssociatedBundle.exists_homeomorph_of_id
    (orthonormalFrameBundle n (fun x : EuclideanSpace ℝ (Fin n) =>
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
  obtain ⟨e₂, h2, h2', h2''⟩ : ∃ e : (orthonormalFrameBundle n
        (fun x : EuclideanSpace ℝ (Fin n) =>
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)).TotalSpace ≃ₜ
        EuclideanSpace ℝ (Fin n) × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ p : OrthonormalFrameB n (fun x : EuclideanSpace ℝ (Fin n) =>
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x), (e p).1 = p.proj) ∧
      (∀ (p : OrthonormalFrameB n (fun x : EuclideanSpace ℝ (Fin n) =>
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)) i j,
        ((e p).2 : Matrix (Fin n) (Fin n) ℝ) i j = WithLp.ofLp (p.basis j) i) ∧
      ∀ (a : Matrix.orthogonalGroup (Fin n) ℝ) p, e (a⁻¹ • p) = ((e p).1, (e p).2 * a) :=
    frameAndAssociatedBundle.exists_homeomorph_flat
      (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ))
      (orthonormalFrameBundle n (fun x : EuclideanSpace ℝ (Fin n) =>
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
  refine ⟨e₁.trans e₂, fun p g => ?_, fun a z => (congrArg e₂ (h1' a⁻¹ z)).trans (h2'' a (e₁ z))⟩
  have h : (e₁.trans e₂) (frameAndAssociatedBundle.mk n (EuclideanSpace ℝ (Fin n))
      (ContinuousMonoidHom.id _) (orthonormalFrameBundle n
        (fun x : EuclideanSpace ℝ (Fin n) =>
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)) (p, g)) =
      ((e₂ p).1, (e₂ p).2 * g) :=
    (congrArg e₂ (h1 p g)).trans (h2'' g p)
  refine ⟨(congrArg Prod.fst h).trans (h2 p), fun i j => ?_⟩
  refine (congrArg (fun A : Matrix.orthogonalGroup (Fin n) ℝ =>
    (A : Matrix (Fin n) (Fin n) ℝ) i j) (congrArg Prod.snd h)).trans ?_
  change (((e₂ p).2 : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)) i j = _
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [h2']

end Flat

section QuarterTurn

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)]

/-- An instance of the rule on a surface, for the identity of `O(2)` and the quarter turn
`q`: the class of the pair `(p · q, 1)` is the class of `(p, q)`, and it is not the class of
`(p, 1)`. -/
theorem frameAndAssociatedBundle.mk_quarterTurn
    (P : PrincipalBundleB (Matrix.orthogonalGroup (Fin 2) ℝ) X) (p : P.TotalSpace) :
    frameAndAssociatedBundle.mk 2 X (ContinuousMonoidHom.id _) P
        (FlatFrame.quarterTurn⁻¹ • p, 1) =
      frameAndAssociatedBundle.mk 2 X (ContinuousMonoidHom.id _) P (p, FlatFrame.quarterTurn) ∧
    frameAndAssociatedBundle.mk 2 X (ContinuousMonoidHom.id _) P
        (FlatFrame.quarterTurn⁻¹ • p, 1) ≠
      frameAndAssociatedBundle.mk 2 X (ContinuousMonoidHom.id _) P (p, 1) := by
  constructor
  · refine (frameAndAssociatedBundle.mk_smul_inv (ContinuousMonoidHom.id _) P p 1
      FlatFrame.quarterTurn).trans ?_
    change frameAndAssociatedBundle.mk 2 X (ContinuousMonoidHom.id _) P
      (p, FlatFrame.quarterTurn * 1) = _
    rw [mul_one]
  · intro h
    obtain ⟨k, hk1, hk2⟩ := (frameAndAssociatedBundle.mk_eq_mk_iff _ P _ _ _ _).mp h
    have hk : k = 1 := by
      change (1 : Matrix.orthogonalGroup (Fin 2) ℝ) = k * 1 at hk2
      rw [mul_one] at hk2
      exact hk2.symm
    rw [hk, inv_one, one_smul] at hk1
    have h1 := P.isPrincipalBundle.eq_one_of_smul_eq hk1
    refine FlatFrame.quarterTurn_inv_ne ?_
    rw [h1]
    exact (inv_eq_one.mp h1).symm

end QuarterTurn

section Library

universe u

open MulOpposite

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
  {H : Type*} [Group H] [TopologicalSpace H]

/-- The first component is the space of frames `OrthonormalFrameBundle` of the tangent bundle:
sending a point to the frame with the same base point and the same vectors is a homeomorphism
from the total space onto `OrthonormalFrameBundle`, under which the change of basis by a matrix
`a` is `OrthonormalFrameBundle.smul`. -/
theorem frameAndAssociatedBundle.exists_homeomorph_orthonormalFrameBundle
    (ρ : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (P : PrincipalBundleB H X) :
    ∃ e : (frameAndAssociatedBundle n X ρ P).1.TotalSpace ≃ₜ
        OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X,
      (∀ p, (e p).proj = (frameAndAssociatedBundle n X ρ P).1.proj p) ∧
      (∀ p i, (⟨(e p).proj, (e p).frame i⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X) = ⟨p.proj, p.basis i⟩) ∧
      ∀ (a : Matrix.orthogonalGroup (Fin n) ℝ) p, e (a⁻¹ • p) = (e p).smul a := by
  refine ⟨
    { toFun := fun p => ⟨p.proj, p.basis⟩
      invFun := fun b => OrthonormalFrameB.mk b.proj b.frame
      left_inv := fun p => rfl
      right_inv := fun b => rfl
      continuous_toFun := continuous_induced_rng.mpr OrthonormalFrameB.isInducing_toProd.continuous
      continuous_invFun :=
        OrthonormalFrameB.isInducing_toProd.continuous_iff.mpr continuous_induced_dom },
    fun _ => rfl, fun _ _ => rfl, ?_⟩
  rintro a ⟨x, b⟩
  refine congrArg (OrthonormalFrameBundle.mk x) (DFunLike.ext _ _ fun j => ?_)
  change rotateBasis a⁻¹ b j = (OrthonormalBasis.ofRepr
    (b.repr.trans (Matrix.orthogonalGroup.toLinearIsometryEquiv n a).symm)) j
  rw [rotateBasis_apply, ← OrthonormalBasis.repr_symm_single]
  change _ = b.repr.symm
    (Matrix.orthogonalGroup.toLinearIsometryEquiv n a (EuclideanSpace.single j 1))
  rw [← b.sum_repr_symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (FlatFrame.toEuclideanCLM_single_apply _ i j).symm

/-- The second component is the extension of the structure group of the library's principal
bundles with a right action: if the total space of `P` is identified with that of a bundle `Q`
of `PrincipalBundle`, over `X` and with `p · h` sent to `op h • e p`, then the second component
of `frameAndAssociatedBundle` is homeomorphic to `PrincipalBundle.extendGroup` of `Q`, the class
`[p, g]` going to the class of `(e p, g)`, over `X` and with the right actions of `O(n)`
matched. -/
theorem frameAndAssociatedBundle.exists_homeomorph_extendGroup
    (ρ : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (P : PrincipalBundleB H X)
    (Q : PrincipalBundle.{u} H X) (e : P.TotalSpace ≃ₜ Q.E)
    (he : ∀ (h : H) (p : P.TotalSpace), e (h⁻¹ • p) = op h • e p)
    (hproj : ∀ p, Q.proj (e p) = P.proj p) :
    ∃ f : (frameAndAssociatedBundle n X ρ P).2.TotalSpace ≃ₜ Q.extendGroup ρ,
      (∀ p g, f (frameAndAssociatedBundle.mk n X ρ P (p, g)) =
        PrincipalBundle.extendGroup.mk ρ (e p, g)) ∧
      (∀ z, PrincipalBundle.extendGroup.proj (f z) =
        (frameAndAssociatedBundle n X ρ P).2.proj z) ∧
      ∀ (a : Matrix.orthogonalGroup (Fin n) ℝ) z, f (a⁻¹ • z) = op a • f z := by
  have h1 : ∀ a b : P.TotalSpace × Matrix.orthogonalGroup (Fin n) ℝ,
      frameAndAssociatedBundle.MixingRel ρ P a b →
      PrincipalBundle.MixingRel ρ Q (e a.1, a.2) (e b.1, b.2) := by
    rintro a b ⟨h, rfl⟩
    refine ⟨h, ?_⟩
    have := he h⁻¹ a.1
    rw [inv_inv] at this
    rw [this]
  have h2 : ∀ a b : Q.E × Matrix.orthogonalGroup (Fin n) ℝ,
      PrincipalBundle.MixingRel ρ Q a b →
      frameAndAssociatedBundle.MixingRel ρ P (e.symm a.1, a.2) (e.symm b.1, b.2) := by
    rintro a b ⟨h, rfl⟩
    refine ⟨h, ?_⟩
    have := he h⁻¹ (e.symm a.1)
    rw [inv_inv, e.apply_symm_apply] at this
    rw [← this, e.symm_apply_apply]
  refine ⟨
    { toFun := Quot.map (fun a : P.TotalSpace × Matrix.orthogonalGroup (Fin n) ℝ =>
        (e a.1, a.2)) h1
      invFun := Quot.map (fun a : Q.E × Matrix.orthogonalGroup (Fin n) ℝ =>
        (e.symm a.1, a.2)) h2
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun p g => rfl, ?_, ?_⟩
  · rintro ⟨a⟩
    change Quot.mk _ (e.symm (e a.1), a.2) = Quot.mk _ a
    rw [e.symm_apply_apply]
  · rintro ⟨a⟩
    change Quot.mk _ (e (e.symm a.1), a.2) = Quot.mk _ a
    rw [e.apply_symm_apply]
  · exact continuous_quot_lift _ (continuous_quot_mk.comp
      ((e.continuous.comp continuous_fst).prodMk continuous_snd))
  · exact continuous_quot_lift _ (continuous_quot_mk.comp
      ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  · rintro ⟨a⟩
    exact hproj a.1
  · rintro a ⟨b⟩
    change Quot.mk _ (e b.1, b.2 * a⁻¹⁻¹) = Quot.mk _ (e b.1, b.2 * a)
    rw [inv_inv]

/-- Every bundle `Q` of `PrincipalBundle`, where the group acts on the right, is a bundle `P`
of `PrincipalBundleB` with the same total space and the same projection, `p · h` being the
same point for both, and the second component for `P` is then the space
`PrincipalBundle.extendGroup` of `Q`, with its class map, its projection and its action. -/
theorem frameAndAssociatedBundle.exists_homeomorph_extendGroup_of_principalBundle
    (ρ : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (Q : PrincipalBundle.{u} H X) :
    ∃ (P : PrincipalBundleB.{_, _, u} H X) (e : P.TotalSpace ≃ₜ Q.E)
      (f : (frameAndAssociatedBundle n X ρ P).2.TotalSpace ≃ₜ Q.extendGroup ρ),
      (∀ (h : H) (p : P.TotalSpace), e (h⁻¹ • p) = op h • e p) ∧
      (∀ p, Q.proj (e p) = P.proj p) ∧
      (∀ p g, f (frameAndAssociatedBundle.mk n X ρ P (p, g)) =
        PrincipalBundle.extendGroup.mk ρ (e p, g)) ∧
      (∀ z, PrincipalBundle.extendGroup.proj (f z) =
        (frameAndAssociatedBundle n X ρ P).2.proj z) ∧
      ∀ (a : Matrix.orthogonalGroup (Fin n) ℝ) z, f (a⁻¹ • z) = op a • f z := by
  have key : ∃ (P : PrincipalBundleB.{_, _, u} H X) (e : P.TotalSpace ≃ₜ Q.E),
      (∀ (h : H) (p : P.TotalSpace), e (h⁻¹ • p) = op h • e p) ∧
      ∀ p, Q.proj (e p) = P.proj p := by
    let act : MulAction H Q.E :=
      { smul := fun h p => op h⁻¹ • p
        one_smul := fun p => by
          change op (1 : H)⁻¹ • p = p
          rw [inv_one, op_one, one_smul]
        mul_smul := fun g h p => by
          change op (g * h)⁻¹ • p = op g⁻¹ • op h⁻¹ • p
          rw [mul_inv_rev, op_mul, mul_smul] }
    have hprin : IsPrincipalBundle H Q.proj := by
      intro x
      obtain ⟨e, hx, he⟩ := Q.exists_trivialization x
      refine ⟨e, hx, fun p hp g => ?_⟩
      have hsrc : op g⁻¹ • p ∈ e.source := by
        rw [e.mem_source, Q.proj_smul]
        exact e.mem_source.mp hp
      refine ⟨hsrc, ?_⟩
      change e (op g⁻¹ • p) = ((e p).1, (e p).2 * g⁻¹)
      refine Prod.ext ?_ (he p hp g⁻¹)
      rw [e.coe_fst hsrc, e.coe_fst hp, Q.proj_smul]
    refine ⟨{ TotalSpace := Q.E, mulAction := act, proj := Q.proj, isPrincipalBundle := hprin },
      Homeomorph.refl Q.E, fun h p => ?_, fun p => rfl⟩
    change op h⁻¹⁻¹ • p = op h • p
    rw [inv_inv]
  obtain ⟨P, e, he, hproj⟩ := key
  obtain ⟨f, h1, h2, h3⟩ :=
    frameAndAssociatedBundle.exists_homeomorph_extendGroup ρ P Q e he hproj
  exact ⟨P, e, f, he, hproj, h1, h2, h3⟩

end Library

end Manifold
