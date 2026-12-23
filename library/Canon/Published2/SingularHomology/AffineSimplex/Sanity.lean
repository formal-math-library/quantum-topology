import Canon.Lemmas.SingularHomology.AffineRelative
import Canon.Published2.SingularHomology.AffineSimplex
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Tests for affine singular simplices

* The vertices, the path from `0` to `1` of the line, the image (the convex hull of the vertices),
  the faces and degeneracies, and the images under continuous affine maps; the simplex is injective
  exactly for affinely independent vertices.
* A singular simplex is an affine simplex exactly when it respects convex combinations; the path
  `t ↦ t²` of the line is none.
* In a convex set: the inclusion gives back the affine simplex of the space, the vertices of the
  standard simplex give its identity, and the simplex agrees with the map
  `AlgebraicTopology.affineSimplex`.
-/

noncomputable section

universe u

namespace Published2.SingularHomology.AffineSimplexSanity

open CategoryTheory Simplicial Opposite SingularSimplex

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousSMul ℝ F] {n : ℕ}

/-- The vertices of `[v₀, …, vₙ]` are the given points. -/
theorem affineSimplex_vertex (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    toMap (affineSimplex v) (stdSimplex.vertex i) = v i := by
  rw [affineSimplex, toMap_ofMap, affine_apply]
  simp [Pi.single_apply]

/-- The simplex with vertices `0` and `1` of the line is the path `(t₀, t₁) ↦ t₁`. -/
theorem affineSimplex_line (t : stdSimplex ℝ (Fin 2)) :
    toMap (affineSimplex ![(0 : ℝ), 1]) t = t 1 := by
  rw [affineSimplex, toMap_ofMap, affine_apply]
  simp

/-- The image of the simplex is the convex hull of its vertices. -/
theorem range_affineSimplex (v : Fin (n + 1) → E) :
    Set.range (toMap (affineSimplex v)) = convexHull ℝ (Set.range v) := by
  have h := (Fintype.linearCombination ℝ v).image_convexHull
    (Set.range fun i : Fin (n + 1) => (Pi.single i 1 : Fin (n + 1) → ℝ))
  rw [convexHull_rangle_single_eq_stdSimplex, ← Set.range_comp] at h
  rw [affineSimplex, toMap_ofMap]
  refine Eq.trans (Set.ext fun x => ?_) (h.trans (congrArg _ (congrArg _ (funext fun i => ?_))))
  · exact ⟨fun ⟨t, ht⟩ => ⟨t.1, t.2, ht⟩, fun ⟨t, ht, hx⟩ => ⟨⟨t, ht⟩, hx⟩⟩
  · simp [Fintype.linearCombination_apply, Pi.single_apply]

/-- The `i`-th face of `[v₀, …, vₙ]` leaves out the vertex `vᵢ`. -/
theorem δ_affineSimplex (v : Fin (n + 2) → E) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of E)).δ i (affineSimplex v) =
      affineSimplex fun j => v (i.succAbove j) :=
  SingularSimplex.δ_affineSimplex (.id E) v i

/-- The `i`-th degeneracy of `[v₀, …, vₙ]` repeats the vertex `vᵢ`. -/
theorem σ_affineSimplex (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    (TopCat.toSSet.obj (TopCat.of E)).σ i (affineSimplex v) =
      affineSimplex fun j => v (i.predAbove j) :=
  (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun t => affine_map v i.predAbove t)

/-- A continuous affine map carries the simplex with vertices `vᵢ` to the one with vertices
`f vᵢ`. -/
theorem map_affineSimplex (f : E →ᴬ[ℝ] F) (v : Fin (n + 1) → E) :
    (TopCat.toSSet.map (TopCat.ofHom ⟨f, f.continuous⟩)).app (op ⦋n⦌) (affineSimplex v) =
      affineSimplex (f ∘ v) := by
  refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun t => ?_)
  have h (x : E) : f x = f.linear x + f 0 := congrFun (f : E →ᵃ[ℝ] F).decomp x
  change f (∑ i, t i • v i) = ∑ i, t i • f (v i)
  rw [h, map_sum, Finset.sum_congr rfl fun i _ => congrArg (t i • ·) (h (v i))]
  simp [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]

/-- The simplex is injective exactly when its vertices are affinely independent. -/
theorem injective_affineSimplex_iff (v : Fin (n + 1) → E) :
    Function.Injective (toMap (affineSimplex v)) ↔ AffineIndependent ℝ v := by
  rw [affineSimplex, toMap_ofMap, affineIndependent_iff_of_fintype]
  constructor
  · intro h w hw hv i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
    obtain ⟨c, hc⟩ := (Set.finite_range fun i => |w i|).bddAbove
    have hc' (i : Fin (n + 1)) : |w i| ≤ c := hc ⟨i, rfl⟩
    have hc₀ : 0 ≤ c := (abs_nonneg _).trans (hc' 0)
    let e : ℝ := ((n + 1) * (c + 1))⁻¹
    have he : 0 < e := by positivity
    let b : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.barycenter
    have hb (i : Fin (n + 1)) : b i = ((n : ℝ) + 1)⁻¹ := by
      change ((Fintype.card (Fin (n + 1)) : ℕ) : ℝ)⁻¹ = _
      simp
    let s : stdSimplex ℝ (Fin (n + 1)) := ⟨fun i => b i + e * w i, fun i => by
      have h₁ : -(c + 1) ≤ w i := by linarith [neg_abs_le (w i), hc' i]
      have h₂ : e * (c + 1) = ((n : ℝ) + 1)⁻¹ := by
        simp only [e, mul_inv]
        field_simp
      dsimp only
      rw [hb]
      nlinarith, by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_zero, add_zero]
      exact b.2.2⟩
    have hs : s = b := h (by
      change ∑ i, (b i + e * w i) • v i = ∑ i, b i • v i
      simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hv, smul_zero,
        add_zero])
    have := congrArg (fun t : stdSimplex ℝ (Fin (n + 1)) => t i) hs
    change b i + e * w i = b i at this
    simpa [he.ne'] using this
  · intro h s t hst
    have h₀ : ∑ i, (s i - t i) = 0 := by
      rw [Finset.sum_sub_distrib, stdSimplex.sum_eq_one, stdSimplex.sum_eq_one, sub_self]
    refine Subtype.ext (funext fun i => sub_eq_zero.1 (h _ h₀ ?_ i))
    rw [Finset.weightedVSub_eq_linear_combination _ h₀]
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 hst

/-- A singular simplex is affine exactly when it respects convex combinations of barycentric
coordinates. -/
theorem exists_eq_affineSimplex_iff (s : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    (∃ v, s = affineSimplex v) ↔ ∀ (x y z : stdSimplex ℝ (Fin (n + 1))) (a b : ℝ),
      a + b = 1 → (∀ i, z i = a * x i + b * y i) → toMap s z = a • toMap s x + b • toMap s y := by
  constructor
  · rintro ⟨v, rfl⟩ x y z a b - h
    change ∑ i, z i • v i = a • ∑ i, x i • v i + b • ∑ i, y i • v i
    simp only [h, add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum]
  · intro h
    refine ⟨fun i => toMap s (stdSimplex.vertex i), (TopCat.toSSetObjEquiv _ _).injective
      (ContinuousMap.ext fun t => ?_)⟩
    -- the graph of the simplex is convex and contains the vertices
    let G : Set ((Fin (n + 1) → ℝ) × E) := Set.range fun x => (x.1, toMap s x)
    have hG : Convex ℝ G := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
      exact ⟨⟨_, convex_stdSimplex ℝ _ x.2 y.2 ha hb hab⟩,
        Prod.ext rfl (h x y _ a b hab fun i => rfl)⟩
    obtain ⟨x, hx⟩ := hG.sum_mem (fun i _ => t.2.1 i) t.2.2
      fun i _ => (⟨stdSimplex.vertex i, rfl⟩ : (_, toMap s (stdSimplex.vertex i)) ∈ G)
    have hx₁ : x = t := Subtype.ext ((congrArg Prod.fst hx).trans (by
      rw [Prod.fst_sum]
      funext i
      simp [Pi.single_apply]))
    subst hx₁
    exact (congrArg Prod.snd hx).trans (Prod.snd_sum)

/-- The path `t ↦ t²` from `0` to `1` is no affine simplex. -/
theorem square_ne_affineSimplex (v : Fin 2 → ℝ) :
    ofMap ⟨fun t : stdSimplex ℝ (Fin 2) => t 1 ^ 2,
      ((continuous_apply 1).comp continuous_subtype_val).pow 2⟩ ≠ affineSimplex v := by
  intro h
  have h (t : stdSimplex ℝ (Fin 2)) : t 1 ^ 2 = ∑ i, t i • v i :=
    congrArg (fun s => toMap s t) h
  have h₀ := h (stdSimplex.vertex 0)
  have h₁ := h (stdSimplex.vertex 1)
  have h₂ := h ⟨fun _ => 2⁻¹, by simp, by simp⟩
  simp [DFunLike.coe] at h₀ h₁ h₂
  linarith

section Convex

variable {C : Set E} (hC : Convex ℝ C)

/-- The inclusion of the convex set carries the simplex to the affine simplex of the space. -/
theorem map_affineSimplexIn (v : Fin (n + 1) → C) :
    (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).app (op ⦋n⦌)
      (affineSimplexIn hC v) = affineSimplex fun i => (v i : E) :=
  rfl

/-- The simplex of the unit interval with vertices `0` and `1` is the path `(t₀, t₁) ↦ t₁`. -/
theorem affineSimplexIn_interval (t : stdSimplex ℝ (Fin 2)) :
    (toMap (affineSimplexIn (convex_Icc (0 : ℝ) 1) ![0, 1]) t : ℝ) = t 1 := by
  rw [affineSimplexIn, toMap_ofMap]
  simp [Published3.linearSimplex, affine_apply]

/-- The `i`-th face of the simplex leaves out the vertex `vᵢ`. -/
theorem δ_affineSimplexIn (v : Fin (n + 2) → C) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of C)).δ i (affineSimplexIn hC v) =
      affineSimplexIn hC fun j => v (i.succAbove j) :=
  (TopCat.toSSetObjEquiv _ _).injective
    (ContinuousMap.ext fun t => Subtype.ext (affine_map (fun j => (v j : E)) i.succAbove t))

/-- The vertices of the standard simplex are those of its identity map. -/
theorem affineSimplexIn_stdSimplex :
    affineSimplexIn (convex_stdSimplex ℝ (Fin (n + 1))) stdSimplex.vertex =
      ofMap (.id (stdSimplex ℝ (Fin (n + 1)))) := by
  refine congrArg ofMap (ContinuousMap.ext fun t => Subtype.ext (funext fun i => ?_))
  change (∑ j, t j • (Pi.single j 1 : Fin (n + 1) → ℝ)) i = t i
  simp [Pi.single_apply]

/-- The underlying map is `AlgebraicTopology.affineSimplex`. -/
theorem toMap_affineSimplexIn (v : Fin (n + 1) → C) :
    toMap (affineSimplexIn hC v) = AlgebraicTopology.affineSimplex hC v :=
  toMap_ofMap _

end Convex

end Published2.SingularHomology.AffineSimplexSanity

end
