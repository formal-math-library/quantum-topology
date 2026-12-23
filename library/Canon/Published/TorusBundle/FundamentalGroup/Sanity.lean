import Canon.Published.TorusBundle.FundamentalGroup
import Canon.Published.TorusBundle.Group.Sanity

/-!
# Tests for the fundamental group of a torus bundle

* The covering map identifies `(x, s + 1)` with `(A x, s)` and `(x, s)` with `(x + v, s)`.
* Values of the isomorphism: a straight loop in the fibre is sent to its lattice vector, and the
  loop once around the circle through the zero of the fibre to the generator `(0, 1)`.
* The fundamental group is isomorphic to the group `Published.TorusBundle.BundleGroup A` with the
  generators `t`, `a` and `b` and the relations `a b = b a`, `t a t⁻¹ = a ^ α₁₁ b ^ α₁₂` and
  `t b t⁻¹ = a ^ α₂₁ b ^ α₂₂`, for the matrix `A` with the rows `(α₁₁, α₁₂)` and `(α₂₁, α₂₂)`.
* Example and non-example: the fundamental group is commutative exactly when the monodromy is the
  identity, so the 3-torus is the only torus bundle with commutative fundamental group.
-/

namespace Published.TorusBundle.FundamentalGroupSanity

open Matrix Topology DeckGroup
open scoped MatrixGroups

variable {A : SL(2, ℤ)}

/-- The covering map identifies the points of one fibre that differ by a lattice vector. -/
theorem universalCover_add (x : Fin 2 → ℝ) (v : Fin 2 → ℤ) (s : ℝ) :
    universalCover A (x, s) = universalCover A (x + fun i => (v i : ℝ), s) := by
  rw [universalCover, universalCover, (TorusBundle.torusProj_eq_iff _ x).2 ⟨v, rfl⟩]

/-- The covering map identifies `(x, s + 1)` with `(A x, s)`. -/
theorem universalCover_add_one (x : Fin 2 → ℝ) (s : ℝ) :
    universalCover A (x, s + 1) =
      universalCover A ((A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x, s) := by
  have h := (isQuotientCoveringMap_universalCover A).map_smul (mk 0 1) (e := (x, s + 1))
  rw [← h, smul_def]
  refine congrArg (universalCover A) (Prod.ext (funext fun i => ?_) ?_) <;>
    simp [mk, vec, Matrix.map]

/-- Property. A loop with a lift from `e` to `e'` is sent to the element whose deck transformation
carries `e'` to `e`. -/
theorem fundamentalGroupEquiv_eq {e e' : (Fin 2 → ℝ) × ℝ} (Γ : Path e e')
    (hc : Continuous (universalCover A)) (he : universalCover A e = universalCover A e')
    {g : DeckGroup A} (h : g • e' = e) :
    fundamentalGroupEquiv A e (FundamentalGroup.fromPath ⟦(Γ.map hc).cast rfl he⟧) = g := by
  have hp := isQuotientCoveringMap_universalCover A
  have key : hp.isCoveringMap.monodromy ⟦(Γ.map hp.continuous).cast rfl he⟧ ⟨e, rfl⟩ =
      ⟨e', he.symm⟩ :=
    hp.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩) (ey := ⟨e', he.symm⟩) ⟦Γ⟧ rfl
  rw [fundamentalGroupEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
  refine (hp.fundamentalGroupToMulOpposite_apply_eq_Iff (e := ⟨e, rfl⟩)).2 ?_
  refine Eq.trans ?_ (congrArg Subtype.val key).symm
  change g⁻¹ • e = e'
  rw [← h, inv_smul_smul]

/-- Value. The image of the segment from `(x, s)` to `(x + v, s)`, a straight loop in the fibre, is
sent to the lattice vector `v`. -/
theorem fundamentalGroupEquiv_fibre (x : Fin 2 → ℝ) (v : Fin 2 → ℤ) (s : ℝ)
    (hc : Continuous (universalCover A))
    (h : universalCover A (x, s) = universalCover A (x + fun i => (v i : ℝ), s)) :
    fundamentalGroupEquiv A (x, s) (FundamentalGroup.fromPath
      ⟦((Path.segment (x, s) (x + fun i => (v i : ℝ), s)).map hc).cast rfl h⟧) = mk v 0 := by
  refine fundamentalGroupEquiv_eq _ _ _ ?_
  rw [smul_def]
  refine Prod.ext (funext fun i => ?_) ?_ <;> simp [mk, vec]

/-- Value. The image of the segment from `(0, s)` to `(0, s + 1)`, the loop once around the circle
in the positive direction through the zero of the fibre, is sent to the generator `(0, 1)`. -/
theorem fundamentalGroupEquiv_circle (s : ℝ) (hc : Continuous (universalCover A))
    (h : universalCover A (0, s) = universalCover A (0, s + 1)) :
    fundamentalGroupEquiv A (0, s) (FundamentalGroup.fromPath
      ⟦((Path.segment (0, s) (0, s + 1)).map hc).cast rfl h⟧) = mk 0 1 := by
  refine fundamentalGroupEquiv_eq _ _ _ ?_
  rw [smul_def]
  refine Prod.ext (funext fun i => ?_) ?_ <;> simp [mk, vec]

/-- The hypotheses of the two values hold: the covering map is continuous and identifies the ends
of the two segments. -/
theorem continuous_universalCover : Continuous (universalCover A) ∧
    (∀ x s (v : Fin 2 → ℤ),
      universalCover A (x, s) = universalCover A (x + fun i => (v i : ℝ), s)) ∧
    ∀ s, universalCover A (0, s) = universalCover A (0, s + 1) :=
  ⟨(isQuotientCoveringMap_universalCover A).continuous, fun x s v => universalCover_add x v s,
    fun s => by rw [universalCover_add_one, mulVec_zero]⟩

/-- Comparison. The fundamental group of the torus bundle with monodromy `A` is isomorphic to the
group with the relations `t v t⁻¹ = v A` for the same matrix `A`. -/
theorem nonempty_mulEquiv_bundleGroup (e : (Fin 2 → ℝ) × ℝ) :
    Nonempty (FundamentalGroup (Manifold3.TorusBundle A) (universalCover A e) ≃* BundleGroup A) :=
  (GroupSanity.nonempty_mulEquiv A).map fun φ => (fundamentalGroupEquiv A e).trans φ.symm

/-- Example and non-example. The fundamental group of a torus bundle is commutative when the
monodromy is the identity and in no other case. -/
theorem fundamentalGroup_commutative_iff (e : (Fin 2 → ℝ) × ℝ) :
    (∀ γ δ : FundamentalGroup (Manifold3.TorusBundle A) (universalCover A e), γ * δ = δ * γ) ↔
      A = 1 := by
  rw [← GroupSanity.commutative_iff]
  obtain ⟨φ⟩ := nonempty_mulEquiv_bundleGroup (A := A) e
  exact ⟨fun h a b => φ.symm.injective (by rw [map_mul, map_mul, h]),
    fun h a b => φ.injective (by rw [map_mul, map_mul, h])⟩

end Published.TorusBundle.FundamentalGroupSanity
