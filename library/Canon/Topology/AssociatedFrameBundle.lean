import Canon.Topology.OrthonormalFrameBundle
import Canon.Lemmas.Topology.PrincipalBundle
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The orthonormal frame bundle of a Riemannian manifold and the associated bundle

The orthonormal bases of the tangent spaces of a Riemannian manifold `X` of dimension `n` form
a principal bundle over `X` for the orthogonal group `O(n)`, which acts by change of basis.
A principal `H`-bundle `P` over `X` and a continuous homomorphism `ρ : H → O(n)` give a second
principal `O(n)`-bundle over `X`, the associated bundle `ρ(P) = P ×_H O(n)`: the quotient of
`P × O(n)` in which `(p · h, g)` and `(p, ρ(h) g)` are identified, on which `O(n)` acts through
the second entry.

## Main definitions

* `Manifold.frameAndAssociatedBundle n X ρ P`: the pair of the orthonormal frame bundle of `X`
  and of the principal `O(n)`-bundle associated to `P` through `ρ`.
* `Manifold.frameAndAssociatedBundle.mk n X ρ P`: the class map `(p, g) ↦ [p, g]` into the total
  space of the second component.
* `Manifold.frameAndAssociatedBundle.associated ρ P`: the principal `K`-bundle associated to a
  principal `H`-bundle `P` through a continuous homomorphism `ρ : H → K`, for any group `K`
  with continuous multiplication.
* `Manifold.frameAndAssociatedBundle.AssociatedSpace ρ P`: its total space, the space of the
  classes `[p, k]`, with the class map `mk`, the projection `proj` and the action of `K`.

## Main results

* `Manifold.frameAndAssociatedBundle.AssociatedSpace.isPrincipalBundle_proj`: the projection of
  the associated space is a principal `K`-bundle.
-/

open Bundle
open scoped Manifold ContDiff

namespace Manifold

section Associated

variable {H K X : Type*} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  [TopologicalSpace X]

/-- The relation on the pairs `(p, k)` of a point of the total space of a principal `H`-bundle
`P` and an element of `K` that identifies `(p · h, k)` with `(p, ρ(h) k)` for every `h` in `H`:
the pair `b` is obtained from the pair `a` by letting an element `h` of `H` act on the point
and multiplying the element of `K` on the left by `ρ(h)`. Here the point `p · h` is `h⁻¹ • p`,
so that `a = (p · h, k)` and `b = (p, ρ(h) k)` are related through `h`. -/
def frameAndAssociatedBundle.MixingRel (ρ : H →ₜ* K) (P : PrincipalBundleB H X)
    (a b : P.TotalSpace × K) : Prop :=
  ∃ h : H, b = (h • a.1, ρ h * a.2)

/-- The total space of the bundle associated to a principal `H`-bundle `P` through a
homomorphism `ρ : H → K`: the space of the classes `[p, k]` of the pairs of a point `p` of the
total space of `P` and an element `k` of `K`, where `[p · h, k] = [p, ρ(h) k]` for every `h`
in `H`, with the quotient topology. -/
def frameAndAssociatedBundle.AssociatedSpace (ρ : H →ₜ* K) (P : PrincipalBundleB H X) : Type _ :=
  Quot (frameAndAssociatedBundle.MixingRel ρ P)

namespace frameAndAssociatedBundle.AssociatedSpace

variable {ρ : H →ₜ* K} {P : PrincipalBundleB H X}

/-- The quotient topology on the space of classes `[p, k]`. -/
instance instTopologicalSpace : TopologicalSpace (AssociatedSpace ρ P) :=
  inferInstanceAs (TopologicalSpace (Quot (MixingRel ρ P)))

/-- The class `[p, k]` of a pair `(p, k)`. -/
def mk (ρ : H →ₜ* K) (P : PrincipalBundleB H X) (a : P.TotalSpace × K) : AssociatedSpace ρ P :=
  Quot.mk _ a

/-- The projection of the associated bundle: the class `[p, k]` is sent to the base point of
`p`. -/
def proj : AssociatedSpace ρ P → X :=
  Quot.lift (fun a : P.TotalSpace × K => P.proj a.1) (by
    rintro a b ⟨h, rfl⟩
    exact (P.isPrincipalBundle.map_smul h a.1).symm)

/-- The action of `K` on the associated space through the second entry: the right action
`[p, k] · g = [p, k g]`, written as the left action in which `g` sends `[p, k]` to
`[p, k g⁻¹]`. -/
instance instMulAction : MulAction K (AssociatedSpace ρ P) where
  smul g := Quot.map (fun a : P.TotalSpace × K => (a.1, a.2 * g⁻¹)) (by
    rintro a b ⟨h, rfl⟩
    exact ⟨h, by rw [mul_assoc]⟩)
  one_smul := by
    rintro ⟨a⟩
    change Quot.mk _ (a.1, a.2 * (1 : K)⁻¹) = Quot.mk _ a
    rw [inv_one, mul_one]
  mul_smul := by
    rintro g g' ⟨a⟩
    change Quot.mk _ (a.1, a.2 * (g * g')⁻¹) = Quot.mk _ (a.1, a.2 * g'⁻¹ * g⁻¹)
    rw [mul_inv_rev, mul_assoc]

/-- An element `g` of `K` sends the class `[p, k]` to `[p, k g⁻¹]`. -/
theorem smul_mk (g : K) (a : P.TotalSpace × K) : g • mk ρ P a = mk ρ P (a.1, a.2 * g⁻¹) :=
  rfl

/-- The projection sends the class `[p, k]` to the base point of `p`. -/
theorem proj_mk (a : P.TotalSpace × K) : proj (mk ρ P a) = P.proj a.1 :=
  rfl

/-- The projection of the associated space is continuous. -/
theorem continuous_proj : Continuous (proj : AssociatedSpace ρ P → X) :=
  continuous_quot_lift _ (P.isPrincipalBundle.continuous.comp continuous_fst)

variable [ContinuousMul K]

/-- The projection of the associated space is a principal `K`-bundle: over the base set of a
local trivialisation `e` of `P`, the class `[p, k]` is sent to the pair of the base point of `p`
and of `ρ(e(p)₂) k`. -/
theorem isPrincipalBundle_proj : IsPrincipalBundle K (proj : AssociatedSpace ρ P → X) := by
  classical
  intro x
  obtain ⟨e, hx, he⟩ := P.isPrincipalBundle x
  -- the value of the chart on a pair
  let f : P.TotalSpace × K → X × K := fun a =>
    if P.proj a.1 ∈ e.baseSet then (P.proj a.1, ρ (e a.1).2 * a.2) else (P.proj a.1, 1)
  have hf : ∀ a b : P.TotalSpace × K, MixingRel ρ P a b → f a = f b := by
    rintro a b ⟨h, rfl⟩
    have hproj : P.proj (h • a.1) = P.proj a.1 := P.isPrincipalBundle.map_smul h a.1
    by_cases ha : P.proj a.1 ∈ e.baseSet
    · have hsrc : a.1 ∈ e.source := e.mem_source.mpr ha
      simp only [f, hproj, ha, if_true]
      rw [(he a.1 hsrc h).2, map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
    · simp only [f, hproj, ha, if_false]
  have hf_mk : ∀ a : P.TotalSpace × K, P.proj a.1 ∈ e.baseSet →
      f a = (P.proj a.1, ρ (e a.1).2 * a.2) := fun a ha => by simp only [f, ha, if_true]
  refine ⟨
    { toFun := Quot.lift f hf
      invFun := fun y => Quot.mk _ (e.toOpenPartialHomeomorph.symm (y.1, 1), y.2)
      source := (proj : AssociatedSpace ρ P → X) ⁻¹' e.baseSet
      target := e.baseSet ×ˢ Set.univ
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := e.open_baseSet.preimage continuous_proj
      open_target := e.open_baseSet.prod isOpen_univ
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_
      baseSet := e.baseSet
      open_baseSet := e.open_baseSet
      source_eq := rfl
      target_eq := rfl
      proj_toFun := ?_ }, hx, ?_⟩
  · rintro ⟨a⟩ ha
    have ha' : P.proj a.1 ∈ e.baseSet := ha
    change f a ∈ e.baseSet ×ˢ Set.univ
    rw [hf_mk a ha']
    exact ⟨ha', Set.mem_univ _⟩
  · rintro y hy
    change P.proj (e.toOpenPartialHomeomorph.symm (y.1, 1)) ∈ e.baseSet
    rw [e.proj_symm_apply' hy.1]
    exact hy.1
  · rintro ⟨a⟩ ha
    have ha' : P.proj a.1 ∈ e.baseSet := ha
    have hsrc : a.1 ∈ e.source := e.mem_source.mpr ha'
    change mk ρ P (e.toOpenPartialHomeomorph.symm ((f a).1, 1), (f a).2) = mk ρ P a
    rw [hf_mk a ha']
    obtain ⟨hsrc', heq⟩ := he a.1 hsrc (e a.1).2
    have h1 : e.toOpenPartialHomeomorph.symm (P.proj a.1, 1) = (e a.1).2 • a.1 := by
      rw [← e.toOpenPartialHomeomorph.left_inv hsrc']
      congr 1
      change (P.proj a.1, (1 : H)) = e ((e a.1).2 • a.1)
      rw [heq, mul_inv_cancel, e.coe_fst hsrc]
    exact (Quot.sound ⟨(e a.1).2, by rw [h1]⟩).symm
  · rintro ⟨x', k⟩ hy
    have hx' : x' ∈ e.baseSet := hy.1
    have hproj : P.proj (e.toOpenPartialHomeomorph.symm (x', 1)) = x' := e.proj_symm_apply' hx'
    change f (e.toOpenPartialHomeomorph.symm (x', 1), k) = (x', k)
    rw [hf_mk _ (by rw [hproj]; exact hx'), hproj]
    have h2 : e (e.toOpenPartialHomeomorph.symm (x', 1)) = (x', 1) :=
      e.apply_symm_apply' hx'
    change (x', ρ (e (e.toOpenPartialHomeomorph.symm (x', 1))).2 * k) = (x', k)
    rw [h2, map_one, one_mul]
  · have hopen : IsOpen ((proj : AssociatedSpace ρ P → X) ⁻¹' e.baseSet) :=
      e.open_baseSet.preimage continuous_proj
    refine (isQuotientMap_quot_mk.continuousOn_isOpen_iff hopen).mpr ?_
    have hcont : ContinuousOn (fun a : P.TotalSpace × K => (P.proj a.1, ρ (e a.1).2 * a.2))
        {a | P.proj a.1 ∈ e.baseSet} := by
      refine (P.isPrincipalBundle.continuous.comp continuous_fst).continuousOn.prodMk ?_
      refine ContinuousOn.mul ?_ continuous_snd.continuousOn
      refine ρ.continuous.comp_continuousOn ?_
      have hmaps : Set.MapsTo (Prod.fst : P.TotalSpace × K → P.TotalSpace)
          {a | P.proj a.1 ∈ e.baseSet} e.source := fun a ha => e.mem_source.mpr ha
      have h1 : ContinuousOn (fun a : P.TotalSpace × K => e a.1)
          {a | P.proj a.1 ∈ e.baseSet} :=
        e.toOpenPartialHomeomorph.continuousOn.comp continuous_fst.continuousOn hmaps
      exact continuous_snd.comp_continuousOn h1
    exact hcont.congr (fun a ha => hf_mk a ha)
  · refine continuous_quot_mk.comp_continuousOn ?_
    refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
    refine e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_fst.prodMk continuous_const).continuousOn ?_
    intro y hy
    exact e.mem_target.mpr hy.1
  · rintro ⟨a⟩ ha
    have ha' : P.proj a.1 ∈ e.baseSet := ha
    change (f a).1 = P.proj a.1
    rw [hf_mk a ha']
  · rintro ⟨a⟩ ha g
    have ha' : P.proj a.1 ∈ e.baseSet := ha
    refine ⟨ha, ?_⟩
    change f (a.1, a.2 * g⁻¹) = ((f a).1, (f a).2 * g⁻¹)
    rw [hf_mk a ha', hf_mk (a.1, a.2 * g⁻¹) ha', mul_assoc]

end frameAndAssociatedBundle.AssociatedSpace

variable [ContinuousMul K]

/-- The principal `K`-bundle `P ×_H K` associated to a principal `H`-bundle `P` over `X` through
a continuous homomorphism `ρ : H → K`: the space of the classes `[p, k]` with
`[p · h, k] = [p, ρ(h) k]`, its projection `[p, k] ↦ π(p)` to `X` and the right action
`[p, k] · g = [p, k g]` of `K`. -/
def frameAndAssociatedBundle.associated (ρ : H →ₜ* K) (P : PrincipalBundleB H X) :
    PrincipalBundleB K X where
  TotalSpace := frameAndAssociatedBundle.AssociatedSpace ρ P
  proj := frameAndAssociatedBundle.AssociatedSpace.proj
  isPrincipalBundle := frameAndAssociatedBundle.AssociatedSpace.isPrincipalBundle_proj

end Associated

/-- The orthonormal frame bundle of a Riemannian manifold `X` of dimension `n` and the principal
`O(n)`-bundle associated to a principal `H`-bundle `P` over `X` through a continuous
homomorphism `ρ : H → O(n)`, as a pair. Its first component is the principal bundle
`Bundle.orthonormalFrameBundle` of the tangent bundle of `X` for the orthogonal group `O(n)`:
the space of the pairs of a point `x` of `X` and an orthonormal basis of the tangent space
`T_x X`, with its projection to `X`, the group acting by change of basis. Its second component
is the principal `O(n)`-bundle `ρ(P) = P ×_H O(n)`: the space of the classes `[p, g]` of the
pairs of a point `p` of `P` and a matrix `g` of `O(n)`, where `[p · h, g] = [p, ρ(h) g]` for
every `h` in `H`, with the projection that sends `[p, g]` to the base point of `p` and the right
action `[p, g] · a = [p, g a]` of `O(n)`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.15
Convention: a right action p · g is written as the left action g⁻¹ • p, as in `PrincipalBundleB`, so a matrix a sends the class of (p, g) to that of (p, g a⁻¹); H is any group with a topology and ρ any continuous homomorphism, the source's H being compact Lie; the metric of X need only vary continuously. -/
noncomputable def frameAndAssociatedBundle (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    {H : Type*} [Group H] [TopologicalSpace H]
    (ρ : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (P : PrincipalBundleB H X) :
    PrincipalBundleB (Matrix.orthogonalGroup (Fin n) ℝ) X ×
      PrincipalBundleB (Matrix.orthogonalGroup (Fin n) ℝ) X :=
  (Bundle.orthonormalFrameBundle n
      (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x),
    frameAndAssociatedBundle.associated ρ P)

/-- The class `[p, g]` of a pair of a point `p` of `P` and a matrix `g` of `O(n)`, as a point of
the total space of the second component of `frameAndAssociatedBundle`. -/
def frameAndAssociatedBundle.mk (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : X => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    {H : Type*} [Group H] [TopologicalSpace H]
    (ρ : H →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (P : PrincipalBundleB H X)
    (a : P.TotalSpace × Matrix.orthogonalGroup (Fin n) ℝ) :
    (frameAndAssociatedBundle n X ρ P).2.TotalSpace :=
  Quot.mk _ a

end Manifold
