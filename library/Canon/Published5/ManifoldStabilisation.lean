import Canon.Lemmas.Bordism.Higher.SubmanifoldPush
import Canon.Published5.ManifoldContinuity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Stabilisation of the spaces of structured manifolds

A closed manifold with a tangential structure in `ℝ^N` is one in `ℝ^(N+1)`, with last coordinate
zero. This stabilises the spaces `Ψ_E(ℝ^N)`, and also their subspaces `ψ_E(N, k)` of manifolds that
extend to infinity in the first `k` directions alone. For `k = 1` these are the long manifolds that
compute the classifying space of the cobordism category, in the limit over `N`.

## Main definitions

* `Published5.stabilise F E d N`: the map `Ψ_E(ℝ^N) → Ψ_E(ℝ^(N+1))`.
* `Published5.longManifolds F E d N k`: the subspace `ψ_E(N, k)` of `Ψ_E(ℝ^N)`.
* `Published5.stabiliseLong F E d N k`: the map `ψ_E(N, k) → ψ_E(N+1, k)`.
-/

open Bundle HigherBord Set Function

noncomputable section

namespace Published5

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ}

section Push

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace ManifoldSpace

/-- A retraction of a linear embedding carries the tangent vectors of an image back to those of
the submanifold. -/
theorem mem_tangentVectors_of_push {A : V →L[ℝ] W} {P : W →L[ℝ] V} (hP : LeftInverse P A)
    (M : ClosedSubmanifold (univ : Set V) d) {q : W × W}
    (hq : q ∈ tangentVectors (M.push A hP.injective).1) :
    (P q.1, P q.2) ∈ tangentVectors M.1 ∧ A (P q.1) = q.1 ∧ A (P q.2) = q.2 := by
  obtain ⟨⟨x, hx, hxq⟩, hu⟩ := hq
  change q.2 ∈ tangentSpace (A '' M.1) q.1 at hu
  rw [← hxq, tangentSpace_image M.2.2.2 A hP.injective hx] at hu
  obtain ⟨u, hu, huq⟩ := hu
  have huq : A u = q.2 := huq
  rw [← hxq, ← huq, hP x, hP u]
  exact ⟨⟨hx, hu⟩, rfl, rfl⟩

/-- The image of a structured manifold under a linear embedding `A` with a retraction `P`. -/
def push (A : V →L[ℝ] W) (P : W →L[ℝ] V) (hP : LeftInverse P A) (M : ManifoldSpace F E d V) :
    ManifoldSpace F E d W where
  manifold := M.manifold.push A hP.injective
  toFun q := M.toFun ⟨(P q.1.1, P q.1.2), (mem_tangentVectors_of_push hP M.manifold q.2).1⟩
  continuous_toFun := M.continuous_toFun.comp (((P.continuous.comp continuous_fst).prodMk
    (P.continuous.comp continuous_snd)).comp continuous_subtype_val |>.subtype_mk _)
  exists_linearEquiv x := by
    have hx : P x ∈ M.manifold.1 ∧ A (P x) = x := by
      obtain ⟨y, hy, hyx⟩ := x.2
      rw [← hyx, hP y]
      exact ⟨hy, rfl⟩
    obtain ⟨b, L, hL⟩ := M.exists_linearEquiv ⟨P x, hx.1⟩
    let T : tangentSpace (M.manifold.push A hP.injective).1 (x : W) ≃ₗ[ℝ]
        tangentSpace M.manifold.1 (P x) :=
      { toFun := fun v => ⟨P v,
          (mem_tangentVectors_of_push hP M.manifold (q := (x, v)) ⟨x.2, v.2⟩).1.2⟩
        map_add' := fun u v => Subtype.ext (P.map_add u v)
        map_smul' := fun c v => Subtype.ext (P.map_smul c v)
        invFun := fun u => ⟨A u, by
          have h : A u ∈ (tangentSpace M.manifold.1 (P x)).map (A : V →ₗ[ℝ] W) := ⟨u, u.2, rfl⟩
          rwa [← tangentSpace_image M.manifold.2.2.2 A hP.injective hx.1, hx.2] at h⟩
        left_inv := fun v => Subtype.ext
          (mem_tangentVectors_of_push hP M.manifold (q := (x, v)) ⟨x.2, v.2⟩).2.2
        right_inv := fun u => Subtype.ext (hP u) }
    exact ⟨b, T.trans L, fun v => hL (T v)⟩

/-- The image under a linear embedding depends continuously on the structured manifold. -/
theorem continuous_push (A : V →L[ℝ] W) (P : W →L[ℝ] V) (hP : LeftInverse P A) :
    Continuous (push A P hP : ManifoldSpace F E d V → ManifoldSpace F E d W) := by
  refine continuous_iff.2 ⟨(ClosedSubmanifold.continuous_push A hP.injective).comp
    continuous_forget, ?_⟩
  have h := (continuous_iff.1 (continuous_id (X := ManifoldSpace F E d V))).2
  refine h.comp (f := fun q : {q : ManifoldSpace F E d V × (W × W) //
    q.2 ∈ tangentVectors (push A P hP q.1).manifold.1} =>
      (⟨(q.1.1, (P q.1.2.1, P q.1.2.2)), (mem_tangentVectors_of_push hP _ q.2).1⟩ :
        {q : ManifoldSpace F E d V × (V × V) // q.2 ∈ tangentVectors (id q.1).manifold.1})) ?_
  exact Continuous.subtype_mk ((continuous_fst.prodMk ((P.continuous.comp
    (continuous_fst.comp continuous_snd)).prodMk (P.continuous.comp
      (continuous_snd.comp continuous_snd)))).comp continuous_subtype_val) _

end ManifoldSpace

end Push

/-- The linear embedding `x ↦ (x, 0)` of `ℝ^N` into `ℝ^(N+1)`. -/
def addLast (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => x i) 0)
      map_add' := fun x y => by
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun c x => by
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp }

/-- The projection of `ℝ^(N+1)` onto the first `N` coordinates. -/
def dropLast (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => x i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp]
theorem addLast_last (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : addLast N x (Fin.last N) = 0 :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

@[simp]
theorem addLast_castSucc (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    addLast N x i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i

/-- Dropping the added coordinate gives back the vector. -/
theorem dropLast_addLast (N : ℕ) : LeftInverse (dropLast N) (addLast N) := fun x => by
  ext i
  exact addLast_castSucc N x i

variable (F E d)

/-- The **stabilisation map** `Ψ_E(ℝ^N) → Ψ_E(ℝ^(N+1))` of the spaces of closed manifolds with an
`E`-structure. It adds a last coordinate, which is zero: a manifold `M` goes to `M × {0}`, and the
structure of `M × {0}` is that of `M`.

See more: S. Galatius and O. Randal-Williams, Monoids of moduli spaces of manifolds, the spaces Ψ_θ(ℝ^n)
See more: schommer-pries-invertible-tft p.21
Convention: the pushforward along the closed embedding x ↦ (x, 0); a structure is a bundle map from the tangent bundle to E, as in Example 2.13 of the second source, and does not depend on the ambient space. -/
def stabilise (N : ℕ) : C(ManifoldSpace F E d (EuclideanSpace ℝ (Fin N)),
    ManifoldSpace F E d (EuclideanSpace ℝ (Fin (N + 1)))) :=
  ⟨ManifoldSpace.push (addLast N) (dropLast N) (dropLast_addLast N),
    ManifoldSpace.continuous_push _ _ _⟩

/-- The **space `ψ_E(N, k)` of manifolds that are long in `k` directions**: the closed manifolds in
`ℝ^N` with an `E`-structure that lie in `ℝ^k × (-1, 1)^(N-k)`, so that they may extend to infinity
in the first `k` coordinates alone. For `k = 1` these are the long manifolds.

See more: S. Galatius and O. Randal-Williams, Monoids of moduli spaces of manifolds, the spaces ψ_θ(n, k)
See more: bokstedt-madsen-cobordism-category-waldhausen p.9
Convention: the manifolds have a structure, as in the first source; in the second they have none. For k > N these are all the closed manifolds, as for k = N. -/
def longManifolds (N k : ℕ) : Set (ManifoldSpace F E d (EuclideanSpace ℝ (Fin N))) :=
  {M | ∀ x ∈ M.manifold.1, ∀ i : Fin N, k ≤ i → |x i| < 1}

variable {F E d} in
/-- Stabilisation keeps the manifolds bounded in the coordinates beyond the first `k`. -/
theorem stabilise_mem_longManifolds {N k : ℕ}
    {M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin N))} (hM : M ∈ longManifolds F E d N k) :
    stabilise F E d N M ∈ longManifolds F E d (N + 1) k := by
  rintro _ ⟨x, hx, rfl⟩ i
  refine Fin.lastCases (fun _ => ?_) (fun i hi => ?_) i
  · change |addLast N x (Fin.last N)| < 1
    simp
  · change |addLast N x i.castSucc| < 1
    rw [addLast_castSucc]
    exact hM x hx i hi

/-- The **stabilisation map** `ψ_E(N, k) → ψ_E(N+1, k)` of the spaces of manifolds that are long in
`k` directions. It adds a last coordinate, which is zero, and keeps the structure.

See more: S. Galatius and O. Randal-Williams, Monoids of moduli spaces of manifolds, the spaces ψ_θ(n, k) -/
def stabiliseLong (N k : ℕ) : C(longManifolds F E d N k, longManifolds F E d (N + 1) k) :=
  ⟨fun M => ⟨stabilise F E d N M.1, stabilise_mem_longManifolds M.2⟩,
    ((stabilise F E d N).continuous.comp continuous_subtype_val).subtype_mk _⟩

end Published5
